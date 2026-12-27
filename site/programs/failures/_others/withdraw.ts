class Unknown extends Error {
  message = "no such account";
}

class TooLittle extends Error {
  constructor(readonly held: number) {
    super(`only ${held} there`);
  }
}

function withdraw(bank: Map<string, number>, name: string, amount: number): number {
  const held = bank.get(name);
  if (held === undefined) throw new Unknown();
  if (held < amount) throw new TooLittle(held);
  bank.set(name, held - amount);
  return held - amount;
}

const bank = new Map([["ann", 50], ["bob", 20]]);
for (const name of ["ann", "bob", "cid"]) {
  try {
    console.log(`${name} has ${withdraw(bank, name, 30)} left`);
  } catch (e) {
    if (!(e instanceof Unknown || e instanceof TooLittle)) throw e;
    console.log(`${name}: ${e.message}`);
  }
}
