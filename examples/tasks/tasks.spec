# A list of tasks in the file tasks.txt of the current directory.
#
#   tasks               shows the list
#   tasks add WORDS     adds a task
#   tasks done NUMBER   marks a task as done

use std.os
use std.strconv
use std.strings

const FILE = "tasks.txt"

type Task(text: bytes, done: bool)

# The file has a line for each task: "x " and its text when it is done, and
# "- " and its text when it is not. A line that starts in another way is a task
# as well, so nothing that somebody wrote by hand is lost.

def line(t: Task) -> bytes:
    return ("x " if t.done else "- ") + t.text

def write(tasks: list[Task], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return write(tasks, n - 1) + line(tasks[n - 1]) + "\n"

def task(line: bytes) -> Task:
    if line[:2] == "x ": return Task(line[2:], True)
    if line[:2] == "- ": return Task(line[2:], False)
    return Task(line, False)

def read(data: bytes) -> list[Task]:
    return [task(line) for line in strings.split(data, '\n') if line != ""]

# What the arguments ask for.
type Command = Show | Add(text: bytes) | Finish(number: int) | Unclear

def joined(words: list[bytes], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    if n == 1: return words[0]
    return joined(words, n - 1) + " " + words[n - 1]

def command(args: list[bytes]) -> Command:
    if len(args) == 0: return Show
    words = joined(args[1:], len(args) - 1)
    if args[0] == "add" and words != "" and not '\n' in words: return Add(words)
    if args[0] == "done" and strconv.is_number(words): return Finish(strconv.number(words))
    return Unclear

def show(tasks: list[Task], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return show(tasks, n - 1) + strconv.int_text(n) + " " + line(tasks[n - 1]) + "\n"

type State = Fresh | Reading(command: Command) | Saving | Ending(code: int)

def start() -> State:
    return Fresh

def stop(why: bytes) -> os.Next[State]:
    return os.Next(Ending(1), os.Warn(why))

def save(tasks: list[Task]) -> os.Next[State]:
    return os.Next(Saving, os.Write(FILE, write(tasks, len(tasks))))

def perform(c: Command, tasks: list[Task]) -> os.Next[State]:
    match c:
        case Show: return os.Next(Ending(0), os.Print(show(tasks, len(tasks))))
        case Add(text): return save(tasks + [Task(text, False)])
        case Finish(number):
            if number < 1 or number > len(tasks): return stop("there is no task with this number\n")
            return save(set(tasks, number - 1, tasks[number - 1].with(done = True)))
        case Unclear: return stop("usage: tasks [add WORDS | done NUMBER]\n")

def step(s: State, e: os.Event) -> os.Next[State]:
    match s:
        case Fresh:
            match e:
                case Begin(args): return os.Next(Reading(command(args)), os.Read(FILE))
                case _: return stop("the program did not begin\n")
        case Reading(command):
            match e:
                case Got(data): return perform(command, read(data))
                case Failed(error):
                    if error == os.MISSING: return perform(command, [])
                    return stop("cannot read tasks.txt\n")
                case _: return stop("cannot read tasks.txt\n")
        case Saving:
            if e is Fine: return os.Next(Ending(0), os.Done(0))
            return stop("cannot write tasks.txt\n")
        case Ending(code): return os.Next(s, os.Done(code))

program tasks = os.Program(start, step)

# What is written is read again as the same tasks.
law comes_back(tasks: list[Task]):
    require all(not '\n' in t.text for t in tasks)
    check read(write(tasks, len(tasks))) == tasks

def written(ask: os.Ask) -> bytes:
    match ask:
        case Write(path, data): return data
        case _: return ""

# Whatever the arguments are and whatever the file has, a new file has every
# task of the old one.
law no_task_is_lost(args: list[bytes], data: bytes):
    asked = step(Reading(command(args)), os.Got(data)).ask
    before = read(data)
    after = read(written(asked))
    check not asked is Write or len(before) <= len(after) and all(after[i].text == before[i].text for i in range(len(before)))

# If the file is there and cannot be read, it stays as it is.
law unread_is_untouched(args: list[bytes], error: int):
    require error != os.MISSING
    check step(Reading(command(args)), os.Failed(error)).ask is Warn
