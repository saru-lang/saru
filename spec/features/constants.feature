Feature: Constants

  @constants/of-any-type
  Scenario: A constant holds a list, a record or a case
    Given a constant that is a list of records with texts in them
    When a program reads it and promises speak of it
    Then the program gives what the promises say
    And the constant is not made again when it is read

  @constants/refused-with-the-reason
  Scenario: A constant without a value of its own is refused with the reason
    Given a constant that is made from itself by way of a function
    When the package is checked
    Then the check refuses it and names the function
