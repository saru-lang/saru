Feature: Formatting

  @formatting/changes-nothing-else
  Scenario: saru fmt gives a file its layout and its order and nothing else
    Given a file whose words can be read
    When saru fmt has written it
    Then every name in it is the one that somebody wrote
    And the file means what it meant

  @formatting/leaves-what-it-cannot-read
  Scenario: A file that cannot be read stays as it is
    Given a file with a mistake in how it is written
    When saru fmt reads it
    Then it says where the mistake is
    And the file is not changed
