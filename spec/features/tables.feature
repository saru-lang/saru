Feature: Maps and sets

  @tables/written-in-braces
  Scenario: A map and a set are written in braces
    Given a program without a use line for them
    When it writes "{"ann": 30, "bob": 25}" and "{1, 2, 3}"
    Then the first is a Map and the second a Set, with the keys in the order of the text

  @tables/a-loop-gives-keys-and-values
  Scenario: A loop gives the keys in the order in which they were first put
    Given a map in which a key was put again
    When a loop goes over it
    Then each round has a key and its value, and the key that came again keeps its place

  @tables/promises-read-as-code
  Scenario: Promises ask a map as code does
    Given promises with "k in m", "m.getOr(k, 0)" and "m.put(k, v)"
    And loops over maps and sets whose invariants speak of the part that is done
    When the package is checked
    Then all of it is proved without any steps

  @tables/collections-read-as-the-language
  Scenario: A sorted map and a deque read as a map and a list do
    Given a map of std::collections::sorted and a deque of std::collections::deque
    When a program goes over them, counts them and asks "k in m"
    Then code and promises mean the same by it, and a loop over the map goes by the order of its keys

  @tables/refused-with-what-to-write
  Scenario: What has no meaning is refused with what to write
    Given "{}", a key that is there twice, "m[k]", a loop with one name over a map, or a name from an older version
    When the package is checked
    Then the check refuses it, and the message says what to write
