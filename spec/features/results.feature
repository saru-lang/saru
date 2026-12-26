Feature: What a function gives

  @results/several
  Scenario: A function gives several values, and its caller names each
    Given a function that promises a lowest and a highest value of a list
    When a program calls it and names both
    Then what the promise says of each is known where the names are used

  @results/refused-with-the-reason
  Scenario: Names that do not fit what a function gives are refused with the reason
    Given a function that gives two values
    When a program names three
    Then the check refuses it and says how many there are

  @results/leaves-from-a-case
  Scenario: A case that has no value to give leaves the function
    Given a value that is chosen by cases
    When one of the cases returns from the function
    Then what follows runs for the other cases only
