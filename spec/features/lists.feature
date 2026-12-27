Feature: Lists

  @lists/methods-without-a-use-line
  Scenario: What a list can do is a method of it
    Given a program without a use line
    When it sorts, searches and changes a list with "xs.sort()", "xs.index(x)" and "xs.insert(0, x)", and bytes in the same way
    Then promises and code give the same for both
    And a function for any type gives for bytes what was proved of it

  @lists/chains
  Scenario: Code chains methods as a promise does
    Given a function whose promise is "people.filter(f).sortBy(g).map(h)"
    When its code is the same line
    Then the code is proved and gives what the promise says
    And a method that would change a value of somebody else within an expression is refused
