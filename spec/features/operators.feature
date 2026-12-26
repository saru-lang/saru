Feature: Operators of a program's own types

  @operators/same-in-promises-and-code
  Scenario: An operator of a type gives the same in promises and in code
    Given a type for moments and one for lengths of time
    When a program adds, subtracts and compares them
    Then its promises about the results are proved
    And running it gives what the promises say

  @operators/refused-with-the-reason
  Scenario: An operation that means nothing is refused with the reason
    Given a type for moments that can be moved by a length of time
    When a program adds two moments
    Then the check refuses it and says what can be added to a moment
