Feature: Values in JSON

  @formats/list-by-itself
  Scenario: A text that is a list gives a list of the program's own type
    Given a declared type that goes to JSON and back
    When a program reads a text with a list of such values at the top
    Then it has the list
    And writing the list and reading that gives the same list

  @formats/place-in-a-list
  Scenario: What does not fit in a list is told with its place
    Given a text with a list whose second object lacks a field
    When a program reads it as a list of a declared type
    Then it gets the place in the text, the number of the element and the name of the field

  @formats/no-list-taken-for-a-text
  Scenario: A list of whole numbers is not taken for a text
    Given a program that reads a list of whole numbers from a text that has nothing else
    When the package is checked
    Then the check refuses it and says that the list belongs into a field
