package toolchain

import (
	"fmt"
	"os/user"
	"slices"
	"strings"
	"testing"
)

const usersCode = `use std::errors
use std::os::user
use std::strconv

fn say(mut out: bytes, found: Result[user.User, errors.Problem]):
    match found:
        case Ok(u):
            out.append(u.name)
            out.push(':')
            strconv.appendInt(mut out, u.id)
            out.push(':')
            strconv.appendInt(mut out, u.group)
            out.push(':')
            out.append(u.fullName)
            out.push(':')
            out.append(u.home)
        case Err(why):
            out.append(errors.text(why))
    out.push('\n')

fn sayGroup(mut out: bytes, found: Result[user.Group, errors.Problem]):
    match found:
        case Ok(g):
            out.append(g.name)
            out.push(':')
            strconv.appendInt(mut out, g.id)
        case Err(why):
            out.append(errors.text(why))
    out.push('\n')

impl f(id: int) -> bytes:
    mut out: bytes = []
    me = user.current()
    match me:
        case Ok(u):
            say(mut out, user.find(u.name))
            match user.groupsOf(u):
                case Ok(groups):
                    for i in range(len(groups)):
                        strconv.appendInt(mut out, groups[i])
                        out.push(' ')
                case Err(why):
                    out.append(errors.text(why))
            out.push('\n')
            sayGroup(mut out, user.groupWithId(u.group))
        case Err(why):
            return errors.text(why).clone()
    say(mut out, user.withId(id))
    say(mut out, user.find("nobody of this name"))
    sayGroup(mut out, user.findGroup("daemon"))
    sayGroup(mut out, user.findGroup("no\0group"))
    return out
`

func TestUsersAreThoseOfGo(t *testing.T) {
	t.Parallel()
	line := func(u *user.User, err error) string {
		if err != nil {
			return "not found"
		}
		return fmt.Sprintf("%s:%s:%s:%s:%s", u.Username, u.Uid, u.Gid, u.Name, u.HomeDir)
	}
	group := func(g *user.Group, err error) string {
		if err != nil {
			return "not found"
		}
		return g.Name + ":" + g.Gid
	}
	me, err := user.Current()
	if err != nil {
		t.Skip(err)
	}
	groups, err := me.GroupIds()
	if err != nil {
		t.Fatal(err)
	}
	exe := program(t, usersCode, "fn f(id: int) -> bytes:\n    ensure true\n", "f")
	out, err := output(t, exe, "0")
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSpace(out), "\n")
	want := []string{
		line(me, nil), "", group(user.LookupGroupId(me.Gid)), line(user.LookupId("0")), "not found", group(user.LookupGroup("daemon")), "not found",
	}
	if len(got) != len(want) {
		t.Fatalf("got %q", got)
	}
	found := strings.Fields(got[1])
	if found[0] != me.Gid {
		t.Errorf("the first group is %s, not %s", found[0], me.Gid)
	}
	slices.Sort(found)
	slices.Sort(groups)
	if groups = slices.Compact(groups); !slices.Equal(found, groups) {
		t.Errorf("groups %v, not %v", found, groups)
	}
	for i := range want {
		if i != 1 && got[i] != want[i] {
			t.Errorf("line %d is %q, not %q", i, got[i], want[i])
		}
	}
}
