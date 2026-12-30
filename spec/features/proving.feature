Feature: Proving a package

  @proving/time-follows-updates
  Scenario: The time to prove a function follows the number of its assignments
    Given a function that updates many fields of two elements of a list in turn
    When the package is checked
    Then its claims are proved about as fast as those of a function with few updates

  @proving/names-the-claim-that-fails
  Scenario: A claim that fails after many updates is named without delay
    Given a function that updates many fields of two elements of a list in turn
    And a claim after them that does not hold
    When the package is checked
    Then the check names the claim and shows its goal shortened to what a person can read

  @proving/tells-apart-what-reads-alike
  Scenario: A goal that compares what two types give names the types
    Given a claim that a list of numbers and a text are written as the same JSON
    When the package is checked
    Then the check refuses it with a goal whose two sides differ

  @proving/tables-are-known
  Scenario: What tables and sets do needs no steps
    Given promises of what a table gives after a key was put or removed, for that key and for another
    And loops that put, remove and look up keys in tables and sets
    When the package is checked
    Then all of it is proved without any steps
    And such a promise that leaves out a condition it needs is refused

  @proving/texts-in-steps
  Scenario: A text put together in steps is the one written at once
    Given a promise of a text with whole numbers in it
    And code that appends one part of it after the other
    When the package is checked
    Then the promise is proved without any steps

  @proving/worktrees-share-proofs
  Scenario: What was proved in one worktree is not proved again in another
    Given a package that was proved
    When a copy of it in another directory is checked
    Then all its proofs are used again
    And the copy gets no files of the cache

  @proving/what-is-written-out
  Scenario: A function that gives what is worked out from written texts needs no steps
    Given functions and constants that give the JSON of lists, records, tables and options of written texts
    And a function that gives a list of many texts with values in them
    When the package is checked
    Then all of it is proved without any steps
    And a promise that says another text is refused

  @proving/invariants-are-found
  Scenario: What a promise says of the whole is found of the part that is done
    Given loops without an invariant whose promise says the same of all that they go through
    When the package is checked with these names and with others, on one processor and on many
    Then all of it is proved with the same number of steps, from an empty cache and from a full one
    And the result names what was found of each loop
    And a loop that does something else is refused

  @proving/one-limit
  Scenario: The same package has the same verdict each time
    Given a claim whose proof needs more steps than one claim may take
    When it is checked with kept proofs and without
    Then each check says that it is not proved "within the limit of steps"

  @proving/choices-in-a-row
  Scenario: Many choices one after the other do not double the work
    Given functions with 10, 20 and 40 choices in a row that are right
    When they are checked
    Then all of them are proved
    And the number of claims grows no faster than the number of choices

  @proving/ways-that-meet
  Scenario: What is true in one way only is not taken for true where ways meet
    Given a function with many choices in a row
    And a claim behind them that is wrong in one of the ways
    When it is checked
    Then the claim is refused

  @proving/one-limit-for-a-function
  Scenario: A function that is too much for one check says so
    Given a function through which many ways lead, or with many facts at each line
    When it is checked
    Then it is proved, or the message says to move a part of it into a function or a lemma of its own
    And no claim fails because of what the other claims of the function took

  @proving/steps-in-full
  Scenario: A step that is written out in full passes at the first check
    Given a proof whose steps keep to the rules that the guide lists
    When it is checked
    Then it is proved without a search
    And other names, another order of what is known and facts about something else change nothing
    And a copy with a wrong step is refused

  @proving/kind-of-step
  Scenario: A claim that no rule shows says what kind of step is missing
    Given a claim about a product of two unknowns, a call within a call, one of several cases or a function that only promises
    When it is checked and not proved
    Then the note says which of these it is and what to write

  @proving/all-mistakes-at-once
  Scenario: All mistakes that keep a package from being read are named at once
    Given a package with an unknown name, a wrong type and a syntax error in several functions
    When it is checked
    Then each of them is named
    And nothing is named that only follows from another one

  @proving/laws-of-an-interface
  Scenario: The proofs that an interface asks for are listed as to write
    Given a spec.sa with a type that implements Ordered, and nothing else
    When it is checked
    Then the proof of each law of Ordered is listed, with how it begins
    And the check counts as many failures as it shows

  @proving/style-beside-failures
  Scenario: With --strict the style is named while something is unproved
    Given a function with a name of one letter and a promise that it does not keep
    When it is checked with --strict
    Then the check names both

  @proving/mistakes-in-tests
  Scenario: A check finds what keeps the tests from being read
    Given a package that is proved, with a wrong type in a file of tests/
    When it is checked
    Then the check names the mistake

  @proving/the-others-are-proved
  Scenario: One mistake does not keep the rest of a package from its proofs
    Given a package with a mistake in one function
    When it is checked
    Then the mistake is named
    And the claims of the other functions are proved or refused as without it
    And the function with the mistake is not listed as taken at its word

  @proving/too-weak
  Scenario: A claim that no proof can show says which promise is too weak
    Given a law about a function of which the spec only judges the answer
    And an answer that the function may give for which the law is false
    When the package is checked
    Then this answer is shown
    And it is said that the spec has to say more, which is for whoever writes it

  @proving/lacks-a-require
  Scenario: A function that allows too much says which require it lacks
    Given a function of the spec that goes wrong for an input that its require allows
    When the package is checked
    Then the first message of it shows this input and where the spec goes wrong
    And it names the require to add if that is known, which is for whoever owns the spec
    And nothing of this is said where only the code goes wrong

  @proving/laws-of-other-modules
  Scenario: A law that a module offers helps where the module is used
    Given a module with a public law and a package that uses the module
    When a claim of the package follows from the law
    Then it is proved without a call of the law
    And what the package itself says proves nothing in the module

  @proving/lines-that-help
  Scenario: A check that fails shows the lines that make it pass
    Given a package that lacks an invariant, a decreases, a require or a proof
    When it is checked
    Then lines are proposed that were tried
    And the package passes with them
    And no line is proposed where the code is wrong or a promise is too weak

  @proving/steps-that-help
  Scenario: A check shows the calls of an interface's laws that a claim needs
    Given a loop that writes, reads or does something else that an interface promises
    And no proof in it, or only a part of one
    When it is checked
    Then the calls of the laws are proposed, with names for what variables held before
    And all of these lines are one edit, with which the package passes
    And nothing is proposed where the invariant is wrong or no law shows it

  @proving/parts-of-what-moved
  Scenario: What a value was is known where match move has taken it apart
    Given a function that takes a value apart with "match move" and changes a part of it
    When a proof there speaks of the value
    Then it is its case with its parts as they were then, without a step that says so
    And a claim that it has the parts as they are after the change is not proved
