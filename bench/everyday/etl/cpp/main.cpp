// Joins the users of an interface with a table of accounts.
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include <nlohmann/json.hpp>

struct Account {
    std::string email, plan;
    long cents;
    std::string seen, segment;
};

std::string contents(const std::string& path) {
    std::ifstream file(path, std::ios::binary);
    if (!file) throw std::runtime_error("cannot read " + path);
    std::stringstream buffer;
    buffer << file.rdbuf();
    return buffer.str();
}

std::string normal(const std::string& text) {
    size_t from = text.find_first_not_of(" \t\r\n"), to = text.find_last_not_of(" \t\r\n");
    if (from == std::string::npos) return "";
    std::string out = text.substr(from, to - from + 1);
    std::transform(out.begin(), out.end(), out.begin(), [](unsigned char c) { return std::tolower(c); });
    return out;
}

// inUtc reads a moment such as 2026-03-09T05:05:18+02:00 and writes it for UTC.
std::string inUtc(const std::string& text) {
    using namespace std::chrono;
    int year, month, day, hour, minute, second, hours = 0, minutes = 0;
    char zone = 'Z';
    if (std::sscanf(text.c_str(), "%d-%d-%dT%d:%d:%d%c%d:%d", &year, &month, &day, &hour, &minute, &second, &zone, &hours, &minutes) < 7)
        throw std::runtime_error("no time: " + text);
    auto offset = std::chrono::hours(hours) + std::chrono::minutes(minutes);
    sys_seconds at = sys_days(std::chrono::year(year) / month / day) + std::chrono::hours(hour) + std::chrono::minutes(minute) + seconds(second);
    at += zone == '-' ? offset : -offset;
    auto midnight = floor<days>(at);
    year_month_day date(midnight);
    hh_mm_ss clock(at - midnight);
    char out[32];
    std::snprintf(out, sizeof out, "%04d-%02u-%02uT%02ld:%02ld:%02lldZ", int(date.year()), unsigned(date.month()), unsigned(date.day()),
                  long(clock.hours().count()), long(clock.minutes().count()), static_cast<long long>(clock.seconds().count()));
    return out;
}

// readRow reads the next row of a table, whose cells may be in quotes.
bool readRow(std::istream& from, std::vector<std::string>& row) {
    row.clear();
    std::string cell;
    bool isQuoted = false;
    for (int c = from.get(); c != EOF; c = from.get()) {
        if (isQuoted) {
            if (c != '"') cell += char(c);
            else if (from.peek() == '"') cell += char(from.get());
            else isQuoted = false;
        } else if (c == '"') {
            isQuoted = true;
        } else if (c == ',') {
            row.push_back(std::move(cell));
            cell.clear();
        } else if (c == '\n') {
            row.push_back(std::move(cell));
            return true;
        } else if (c != '\r') {
            cell += char(c);
        }
    }
    return false;
}

std::string quoted(const std::string& cell) {
    if (cell.find_first_of(",\"\r\n") == std::string::npos) return cell;
    std::string out = "\"";
    for (char c : cell) out += c == '"' ? "\"\"" : std::string(1, c);
    return out + "\"";
}

std::unordered_map<std::string, std::string> readPlans(const std::string& in) {
    std::unordered_map<std::string, std::string> plans;
    for (std::string next = "1";;) {
        auto page = nlohmann::json::parse(contents(in + "/pages/" + next + ".json"));
        for (const auto& user : page.at("data")) {
            std::string email = normal(user.at("email").get<std::string>());
            if (user.at("id").get<long>() != 0 && email.find('@') != std::string::npos)
                plans.try_emplace(email, normal(user.at("plan").get<std::string>()));
        }
        if (page.at("next_cursor").is_null()) return plans;
        next = page.at("next_cursor").get<std::string>();
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::string in = argv[1], to = argv[2];
    auto plans = readPlans(in);
    std::ifstream table(in + "/accounts.csv", std::ios::binary);
    std::vector<std::string> row;
    std::unordered_set<std::string> seen;
    std::vector<Account> accounts;
    readRow(table, row);
    while (readRow(table, row)) {
        if (row.size() != 4) throw std::runtime_error("a row of another length");
        std::string email = normal(row[0]), at = inUtc(row[2]);
        long cents = std::stol(row[1]);
        if (!seen.insert(email).second) continue;
        auto plan = plans.find(email);
        if (plan != plans.end()) accounts.push_back({email, plan->second, cents, at, normal(row[3])});
    }
    std::sort(accounts.begin(), accounts.end(), [](const Account& a, const Account& b) { return a.email < b.email; });
    std::ofstream csv(to + "/accounts.csv", std::ios::binary), json(to + "/accounts.json", std::ios::binary);
    csv << "email,plan,spend_cents,last_seen,segment\n";
    auto all = nlohmann::ordered_json::array();
    for (const Account& a : accounts) {
        csv << quoted(a.email) << ',' << quoted(a.plan) << ',' << a.cents << ',' << a.seen << ',' << quoted(a.segment) << '\n';
        all.push_back({{"email", a.email}, {"plan", a.plan}, {"spend_cents", a.cents}, {"last_seen", a.seen}, {"segment", a.segment}});
    }
    json << all.dump();
    std::cout << plans.size() << " users, " << seen.size() << " accounts, " << accounts.size() << " in both\n";
}
