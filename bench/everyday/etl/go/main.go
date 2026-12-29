// Command go joins the users of an interface with a table of accounts.
package main

import (
	"bufio"
	"encoding/csv"
	"encoding/json"
	"fmt"
	"io"
	"log"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"
)

type User struct {
	ID    int64  `json:"id"`
	Email string `json:"email"`
	Plan  string `json:"plan"`
}

type Page struct {
	Data []User  `json:"data"`
	Next *string `json:"next_cursor"`
}

type Account struct {
	Email   string    `json:"email"`
	Plan    string    `json:"plan"`
	Cents   int64     `json:"spend_cents"`
	Seen    time.Time `json:"last_seen"`
	Segment string    `json:"segment"`
}

func main() {
	if err := run(os.Args[1], os.Args[2]); err != nil {
		log.Fatal(err)
	}
}

func run(in, out string) error {
	plans, err := readPlans(in)
	if err != nil {
		return err
	}
	accounts, single, err := readAccounts(filepath.Join(in, "accounts.csv"), plans)
	if err != nil {
		return err
	}
	slices.SortStableFunc(accounts, func(a, b Account) int { return strings.Compare(a.Email, b.Email) })
	if err := writeTable(filepath.Join(out, "accounts.csv"), accounts); err != nil {
		return err
	}
	text, err := json.Marshal(accounts)
	if err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(out, "accounts.json"), text, 0o666); err != nil {
		return err
	}
	fmt.Printf("%d users, %d accounts, %d in both\n", len(plans), single, len(accounts))
	return nil
}

func normal(s string) string { return strings.ToLower(strings.TrimSpace(s)) }

func readPlans(in string) (map[string]string, error) {
	plans := map[string]string{}
	for next := "1"; ; {
		text, err := os.ReadFile(filepath.Join(in, "pages", next+".json"))
		if err != nil {
			return nil, err
		}
		var page Page
		if err := json.Unmarshal(text, &page); err != nil {
			return nil, err
		}
		for _, u := range page.Data {
			email := normal(u.Email)
			if _, ok := plans[email]; !ok && u.ID != 0 && strings.Contains(email, "@") {
				plans[email] = normal(u.Plan)
			}
		}
		if page.Next == nil {
			return plans, nil
		}
		next = *page.Next
	}
}

func readAccounts(path string, plans map[string]string) (accounts []Account, single int, err error) {
	file, err := os.Open(path)
	if err != nil {
		return nil, 0, err
	}
	defer file.Close()
	table := csv.NewReader(bufio.NewReader(file))
	table.FieldsPerRecord = 4
	if _, err := table.Read(); err != nil {
		return nil, 0, err
	}
	seen := map[string]bool{}
	for {
		row, err := table.Read()
		if err == io.EOF {
			return accounts, len(seen), nil
		}
		if err != nil {
			return nil, 0, err
		}
		cents, err := strconv.ParseInt(strings.TrimSpace(row[1]), 10, 64)
		if err != nil {
			return nil, 0, err
		}
		at, err := time.Parse(time.RFC3339, strings.TrimSpace(row[2]))
		if err != nil {
			return nil, 0, err
		}
		email := normal(row[0])
		if seen[email] {
			continue
		}
		seen[email] = true
		if plan, ok := plans[email]; ok {
			accounts = append(accounts, Account{email, plan, cents, at.UTC(), normal(row[3])})
		}
	}
}

func writeTable(path string, accounts []Account) error {
	file, err := os.Create(path)
	if err != nil {
		return err
	}
	defer file.Close()
	w := csv.NewWriter(file)
	w.Write([]string{"email", "plan", "spend_cents", "last_seen", "segment"})
	for _, a := range accounts {
		w.Write([]string{a.Email, a.Plan, strconv.FormatInt(a.Cents, 10), a.Seen.Format(time.RFC3339), a.Segment})
	}
	w.Flush()
	return w.Error()
}
