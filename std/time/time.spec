# The clock. A program asks for these through os.Time.

type Ask = Now
    | Sleep(ms: int)

const END = 9007199254740992    # every time, in milliseconds since 1970, is less than this
