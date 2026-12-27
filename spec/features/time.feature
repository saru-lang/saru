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

  @time/layouts
  Scenario: A layout says how a moment looks as text
    Given a layout with pieces such as "%Y", "%-d" and "%.f"
    When a program writes a moment in it and reads that text
    Then each piece is what C, Python and Rust write for it, and all else stands for itself
    And the moment comes back as far as the layout tells it

  @time/rfc3339
  Scenario: Times that other programs write are read
    Given texts by RFC 3339 with any number of digits after the second, and with "+00:00" or "Z"
    When a program reads them with the layout "time.rfc3339"
    Then it gets the moments that they show, and nothing for a text that shows none

  @time/wrong-layout
  Scenario: A layout that is wrong is refused where it stands
    Given a program with the layout "%Q" or "2006-01-02"
    When the package is checked
    Then the check refuses it without a proof from the author of the program
    And the message has the layout and says how one is written
