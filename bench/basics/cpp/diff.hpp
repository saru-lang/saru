#pragma once
#include "texts.hpp"

struct Changes {
    std::vector<bool> gone, added;
};

// The algorithm of Myers. A window has the diagonals from -(d + 1) to d + 1 as they were ahead of
// round d.
Changes myers(const std::vector<std::string_view>& a, const std::vector<std::string_view>& b) {
    const int n = int(a.size()), m = int(b.size()), middle = n + m + 1;
    std::vector<int> far(2 * (n + m) + 3);
    std::vector<std::vector<int>> windows;
    for (bool found = false; !found;) {
        int d = int(windows.size());
        windows.emplace_back(far.begin() + middle - d - 1, far.begin() + middle + d + 2);
        for (int k = -d; k <= d; k += 2) {
            bool is_new = k == -d || (k != d && far[middle + k - 1] < far[middle + k + 1]);
            int x = is_new ? far[middle + k + 1] : far[middle + k - 1] + 1, y = x - k;
            while (x < n && y < m && a[x] == b[y]) x++, y++;
            far[middle + k] = x;
            if (x >= n && y >= m) {
                found = true;
                break;
            }
        }
    }
    Changes out{std::vector<bool>(n), std::vector<bool>(m)};
    int x = n, y = m;
    for (int d = int(windows.size()) - 1; d >= 0; d--) {
        const auto& w = windows[d];
        int k = x - y, at = d + 1 + k;
        int before_k = k == -d || (k != d && w[at - 1] < w[at + 1]) ? k + 1 : k - 1;
        int before_x = w[d + 1 + before_k], before_y = before_x - before_k;
        while (x > before_x && y > before_y) x--, y--;
        if (d == 0) break;
        if (x == before_x) out.added[--y] = true;
        else out.gone[--x] = true;
    }
    return out;
}

u64 compare(const std::string& before, const std::string& after) {
    auto a = lines_of(before), b = lines_of(after);
    Changes changes = myers(a, b);
    u64 gone = 0, gone_size = 0, added = 0, added_size = 0;
    for (size_t i = 0; i < a.size(); i++)
        if (changes.gone[i]) gone++, gone_size += a[i].size() + 1;
    for (size_t i = 0; i < b.size(); i++)
        if (changes.added[i]) added++, added_size += b[i].size() + 1;
    return fold(fold(fold(added, gone), added_size), gone_size);
}

std::string make_lines(u64 n, bool is_changed) {
    std::string out;
    for (u64 i = 0; i < n; i++) out += "line " + std::to_string(i) + (is_changed && i % 20 == 0 ? " changed\n" : "\n");
    return is_changed ? out + "extra tail\n" : out;
}
