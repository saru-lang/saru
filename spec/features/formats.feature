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

  @formats/list-of-numbers
  Scenario: A list of whole numbers and a text are told apart
    Given a program that reads a list of whole numbers from a text that has nothing else
    When it reads "[1, 2]"
    Then it has the two numbers, and writing them gives "[1,2]"
    And reading a JSON string there says that it is not a list

  @formats/map
  Scenario: An object whose names are not known before gives a Map
    Given a program that reads a Map from strings to numbers, by itself or as a field
    When it reads "{"b": 1, "a": 2}"
    Then it has both entries, "b" ahead of "a"
    And writing the Map gives the members in the same order

  @formats/key-twice
  Scenario: A key that is there twice is an error
    Given a program that reads a Map from strings to numbers
    When it reads "{"b": 1, "b": 2}"
    Then it gets the place in the text and the name that is there more than once

  @formats/keys-that-are-no-names
  Scenario: A Map whose keys are no strings is refused
    Given a type with a field that is a Map from numbers
    When its program is checked and the type is to go to JSON
    Then the check names the field and the type of the keys
