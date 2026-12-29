// Joins the users of an interface with a table of accounts.
use chrono::{DateTime, Utc};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::path::Path;

#[derive(Deserialize)]
struct User {
    id: i64,
    email: String,
    plan: String,
}

#[derive(Deserialize)]
struct Page {
    data: Vec<User>,
    next_cursor: Option<String>,
}

#[derive(Deserialize)]
struct Row {
    email: String,
    spend_cents: i64,
    last_seen: DateTime<Utc>,
    segment: String,
}

#[derive(Serialize)]
struct Account {
    email: String,
    plan: String,
    spend_cents: i64,
    last_seen: DateTime<Utc>,
    segment: String,
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().collect();
    let (from, to) = (Path::new(&args[1]), Path::new(&args[2]));
    let plans = read_plans(from)?;
    let (mut accounts, single) = read_accounts(&from.join("accounts.csv"), &plans)?;
    accounts.sort_by(|a, b| a.email.cmp(&b.email));
    let mut table = csv::Writer::from_path(to.join("accounts.csv"))?;
    for account in &accounts {
        table.serialize(account)?;
    }
    table.flush()?;
    std::fs::write(to.join("accounts.json"), serde_json::to_vec(&accounts)?)?;
    println!("{} users, {single} accounts, {} in both", plans.len(), accounts.len());
    Ok(())
}

fn normal(text: &str) -> String {
    text.trim().to_lowercase()
}

fn read_plans(from: &Path) -> Result<HashMap<String, String>, Box<dyn Error>> {
    let mut plans = HashMap::new();
    let mut next = Some("1".to_string());
    while let Some(name) = next {
        let text = std::fs::read(from.join("pages").join(name + ".json"))?;
        let page: Page = serde_json::from_slice(&text)?;
        for user in page.data {
            let email = normal(&user.email);
            if user.id != 0 && email.contains('@') {
                plans.entry(email).or_insert_with(|| normal(&user.plan));
            }
        }
        next = page.next_cursor;
    }
    Ok(plans)
}

fn read_accounts(path: &Path, plans: &HashMap<String, String>) -> Result<(Vec<Account>, usize), Box<dyn Error>> {
    let mut accounts = Vec::new();
    let mut seen = HashSet::new();
    for row in csv::ReaderBuilder::new().trim(csv::Trim::All).from_path(path)?.deserialize() {
        let row: Row = row?;
        let email = normal(&row.email);
        if !seen.insert(email.clone()) {
            continue;
        }
        if let Some(plan) = plans.get(&email) {
            accounts.push(Account {
                email,
                plan: plan.clone(),
                spend_cents: row.spend_cents,
                last_seen: row.last_seen,
                segment: normal(&row.segment),
            });
        }
    }
    Ok((accounts, seen.len()))
}
