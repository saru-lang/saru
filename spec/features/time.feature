Feature: Times and lengths of time

  @time/no-burden
  Scenario: Everyday sums of times need no proof of their size
    Given a function without a "require" that keeps a value for five minutes from now
    When the package is checked
    Then the sum is proved

  @time/stops-at-the-ends
  Scenario: A sum beyond the calendar is its last moment
    Given a moment and a length of time whose sum lies after the year 9999
    When a program adds them
    Then it gets the last moment of that year
    And its promises say the same

  @time/two-types
  Scenario: A moment, a length of time and a number are not taken for each other
    Given a program that adds a number to a moment, or compares the clock with one that only measures
    When the package is checked
    Then the check refuses it and names both types

  @time/formats
  Scenario: A time comes back from a format as it was
    Given a record with a moment and a length of time in it
    When a program writes it as JSON and reads that
    Then it has the same record, to the nanosecond

  @time/in-a-text
  Scenario: A length of time stands in a text as people write it
    Given a program that writes a length of time and a moment into a text with values
    When it runs
    Then the text has "1m30s" and "2026-12-23T19:04:05Z"
    And a promise about that text says the same
