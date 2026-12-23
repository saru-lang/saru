# TCP connections, with TLS or without. A program asks for these through os.Net.

type Ask =
    # Opens a connection to a host, which is a name or an address such as
    # "127.0.0.1" or "[::1]". The answer is os.Opened with the number of the
    # connection.
      Connect(host: bytes, port: int)
    # The same with TLS. The host must show a certificate for this name that one
    # of the certificates of the system stands for. All that is sent and received
    # after that is encrypted on the way.
    | Secure(host: bytes, port: int)
    | Send(id: int, data: bytes)
    # What comes next, and "" when the other side has ended the connection.
    # Fails with AGAIN after 30 seconds without anything.
    | Receive(id: int)
    | Close(id: int)

const AGAIN = 35
const TIMED_OUT = 60
const REFUSED = 61
const UNKNOWN_HOST = 68
const UNTRUSTED = 80    # the certificate of the host is not good
const BROKEN = 100      # TLS went wrong, or ended without a word that this is the end
