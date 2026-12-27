class Unknown(Exception):
    pass


class TooLittle(Exception):
    def __init__(self, held: int):
        self.held = held


def withdraw(bank: dict[str, int], name: str, amount: int) -> int:
    if name not in bank:
        raise Unknown
    held = bank[name]
    if held < amount:
        raise TooLittle(held)
    bank[name] = held - amount
    return bank[name]


bank = {"ann": 50, "bob": 20}
for name in ["ann", "bob", "cid"]:
    try:
        left = withdraw(bank, name, 30)
        print(f"{name} has {left} left")
    except Unknown:
        print(f"{name}: no such account")
    except TooLittle as e:
        print(f"{name}: only {e.held} there")
