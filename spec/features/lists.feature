Feature: Lists

  @lists/methods-without-a-use-line
  Scenario: What a list can do is a method of it
    Given a program without a use line
    When it sorts, searches and changes a list with "xs.sort()", "xs.index(x)" and "xs.insert(0, x)", and bytes in the same way
    Then promises and code give the same for both
    And a function for any type gives for bytes what was proved of it
