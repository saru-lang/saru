Feature: Building a program

  @building/optimizations-keep-the-meaning
  Scenario: A program gives the same result with and without optimizations
    Given a program that nobody wrote by hand
    When it is built with all optimizations, and again without some of them
    Then both give for every input what the source says

  @building/leaves-out-optimizations
  Scenario: Optimizations can be left out to find a mistake of the compiler
    Given a program that is proved
    When it is built without one optimization, or without all of them
    Then it gives the same result
    And the name of an optimization that does not exist is refused with the names of those that do
