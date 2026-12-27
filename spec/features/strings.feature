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

  @strings/operations-give-strings
  Scenario: What is made of strings is a string
    Given a program that splits, joins, trims and replaces strings
    When it is checked and runs
    Then nothing is left to prove about the text, and no character is cut

  @strings/in-the-formats
  Scenario: A string of a declared type goes to a format and back
    Given a type with fields that are strings
    When a value is written as JSON and read again
    Then the same value comes back, and a text that is not valid UTF-8 is refused with its place

  @strings/written-for-people
  Scenario: What the library writes for people is text
    Given a program that writes times, columns, options, HTML and templates with letters outside of ASCII
    When it runs
    Then all of it is a string, and bytes that are not text stand in it in quotes

  @strings/questions-about-a-text
  Scenario: A text and its bytes answer the same questions alike
    Given a program without a use line that asks strings and bytes with "s.contains(part)", "s.startsWith(part)" and "s.isSameIgnoringAsciiCase(name)"
    When it is checked and runs
    Then both give the same, and of the letters only those of ASCII count as alike
    And a place in a text is only to be had of its bytes

  @strings/letters-of-all-kinds
  Scenario: Small and capital letters are those of all of Unicode, unless the name says ASCII
    Given a program without a use line
    When it asks for "s.toLower()", "s.isSameIgnoringCase(t)" and "c.isLetter()", and for the same of ASCII alone
    Then "É" becomes "é" with the first, and stays with "toLowerAscii"
