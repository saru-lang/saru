Feature: Testing a program from outside

  @testing/names-what-differs
  Scenario: A test that fails names what came and what was wanted
    Given a program and a test that starts it and wants another output
    When the tests of the package are run
    Then the test has failed with its file, its line and the first difference
    And what the test looks at behind that line is looked at too

  @testing/starts-servers
  Scenario: A test talks to a server that the program is
    Given a program that listens at the address in its arguments
    When a test serves it at test.address and connects
    Then the program answers
    And it has ended when the test has, whether that passes or fails

  @testing/each-alone
  Scenario: Tests do not meet
    Given a test that writes a file and another that looks for it
    When the tests of the package are run
    Then the second one finds nothing, because each has a directory of its own

  @testing/ends
  Scenario: Nothing that hangs keeps the tests from ending
    Given a test whose program goes on for ever, and one that itself waits for ever
    When the tests of the package are run
    Then both have failed, and what the programs had written is shown

  @testing/says-what-it-lacks
  Scenario: A test without what it needs from outside is skipped
    Given a test that needs a server which is not there
    When the tests of the package are run
    Then the test is skipped and says what it lacks
    And only --strict takes that for a failure

  @testing/refuses-what-is-no-test
  Scenario: A test that does not look at a program is refused
    Given a test that starts no program, or one that uses a module of the package
    When the tests of the package are run
    Then none runs, and the message says that this belongs into spec.sa

  @testing/asks-for-what-a-proof-needs
  Scenario: A claim that is not proved in a test leads to a check
    Given a test that reads the second line of an output without a look at how many there are
    When the tests of the package are run
    Then the claim is refused with a line that calls test.check and makes it pass
