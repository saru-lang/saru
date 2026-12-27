Feature: Calls

  @calls/values-that-are-left-out
  Scenario: A call leaves out what the promise has a value for
    Given a function that promises what a parameter is if nobody gives it
    When a program calls it without that parameter
    Then the program runs as if the call had given the value

  @calls/refused-with-the-reason
  Scenario: A value for calls that leave it out is refused with the reason where it means nothing
    Given an interface that says what a parameter is if a call leaves it out
    When a type that implements it says another value
    Then the check refuses it and names the interface

  @calls/what-the-promise-gives
  Scenario: A method takes and gives the types of its promise
    Given a method whose promise says that it gives a string
    When its code gives bytes
    Then the check refuses it and names both types
