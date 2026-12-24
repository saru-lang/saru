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
