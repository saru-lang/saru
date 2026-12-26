Feature: Coroutines

  @coroutines/gives-its-result
  Scenario: A coroutine gives its result to whoever waits for it
    Given a program that starts a function with "spawn"
    When it calls "wait" on that coroutine
    Then it has the result of the function
    And what the function promises is known of it

  @coroutines/result-says-that-it-failed
  Scenario: Whoever waits decides what a failure means
    Given a coroutine that needs more memory or stack than there is
    When the program calls "result" on it
    Then it gets "Err(Exhausted)" and goes on

  @coroutines/failure-ends-the-program
  Scenario: A failure that nobody handles ends the program
    Given a coroutine that needs more memory or stack than there is
    When "main" calls "wait" on it, or leaves its scope without waiting
    Then the program ends with 4 for memory or 5 for stack

  @coroutines/fails-alone
  Scenario: One request that needs too much does not end a server
    Given a server that starts a coroutine without a name for each connection
    When one of them runs out of memory or stack
    Then that connection is closed
    And the others go on

  @coroutines/sender-has-a-name
  Scenario: Messages that are missing do not go unnoticed
    Given a function that sends messages
    When it is started without a name, outside of a loop that waits for something
    Then "saru check" refuses the program and says to name the coroutine
