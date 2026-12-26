Feature: Packages that a package uses

  @packages/refuses-what-it-does-not-know
  Scenario: A file of a package that is not understood is refused with the place
    Given a package whose file of dependencies has a key that does not exist
    When the package is read
    Then it is refused with the line and the column of that key

  @packages/goes-by-its-own-name
  Scenario: A package that is added goes by the name that it gives itself
    Given a package whose repository has another name than the package
    When somebody adds it without choosing a name
    Then code uses it by the name of the package
    And a package whose name is none that code could use is not added

  @packages/replaced-everywhere
  Scenario: A package can be replaced wherever it is needed
    Given a package that is needed by the package at hand and by another one
    When the package at hand replaces it with a copy on this machine
    Then both use the copy
    And what other packages replace counts for nothing

  @packages/former-files-are-refused
  Scenario: The former file of dependencies is refused with its new form
    Given a package that lists what it needs in the file of an earlier Saru
    When the package is read
    Then it is refused and the new form of its list is shown

  @packages/names-the-version-it-was-written-for
  Scenario: A package that fails names the Saru that it was written for
    Given a package that was written for another version of Saru
    When something in it is wrong
    Then the check names that version

  @packages/upgrade-that-breaks-changes-nothing
  Scenario: An upgrade that breaks another package changes nothing
    Given a package that calls a function of another one
    When the other one is upgraded to a version without that function
    Then the upgrade is refused, naming both packages
    And all files are as they were

  @packages/upgrade-of-what-others-need
  Scenario: A package that only others need can be upgraded
    Given a package that is needed only by another one
    When somebody upgrades it
    Then all that need it get the newest version that is compatible

  @packages/older-version-stays
  Scenario: An older version that stays in use is pointed out
    Given a package that another one needs in an older version
    When the package at hand moves to a version that is not compatible with it
    Then both versions are in use, and it is said for whom the older one stays

  @packages/removed-with-its-digests
  Scenario: A package is removed with all that only it needed
    Given a package that brought another one along
    When it is removed
    Then neither of them is listed any more
