use std::collections::HashMap;
use std::fmt;

enum Problem {
    Unknown,
    TooLittle { held: i64 },
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Problem::Unknown => write!(f, "no such account"),
            Problem::TooLittle { held } => write!(f, "only {held} there"),
        }
    }
}

fn withdraw(bank: &mut HashMap<&str, i64>, name: &str, amount: i64) -> Result<i64, Problem> {
    let held = bank.get_mut(name).ok_or(Problem::Unknown)?;
    if *held < amount {
        return Err(Problem::TooLittle { held: *held });
    }
    *held -= amount;
    Ok(*held)
}

fn main() {
    let mut bank = HashMap::from([("ann", 50), ("bob", 20)]);
    for name in ["ann", "bob", "cid"] {
        match withdraw(&mut bank, name, 30) {
            Ok(left) => println!("{name} has {left} left"),
            Err(why) => println!("{name}: {why}"),
        }
    }
}
