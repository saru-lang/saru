Feature: Formatting

  @formatting/writes-old-forms-anew
  Scenario: saru fmt brings code to the forms of this version
    Given a file that was written for an older version
    When it uses a word or a sign that has another form now
    Then the check refuses it with a message that shows the new form
    And saru fmt writes the new form and changes nothing that the file means

  @formatting/leaves-names-to-people
  Scenario: A name that is a word of the language now is left to a person
    Given a file that gives a parameter a name that is a type now
    When saru fmt reads it
    Then it says which name that is, and the file stays as it is
