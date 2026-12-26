Feature: Strings and characters

  @strings/a-literal-follows-its-place
  Scenario: A literal is what its place wants
    Given a program that gives literals to strings, bytes, characters and numbers
    When it runs
    Then each has the type of its place, and a name without a type is a string

  @strings/characters-in-turn
  Scenario: A loop over a string gives its characters
    Given a string with characters of 1 to 4 bytes
    When a loop goes over it
    Then each round has one character, with or without optimizations

  @strings/no-way-around
  Scenario: Bytes that are not text never become a string
    Given a program that puts bytes where a string is wanted, or the other way around within another type
    When it is checked
    Then the check refuses it and says what was expected
