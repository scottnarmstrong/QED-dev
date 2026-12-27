# Generators of the data files behind the four-loop decimals

The decimals of the four-loop groups are proved in `QED/FourLoop/`. Many of the data files there were written by
scripts. This directory has these scripts, one folder for each group, with a README that says what is covered.

| folder | group | files written again and compared with the repository | not covered |
|---|---|---|---|
| [ic/](ic) | I(c), 3 diagrams | 40, all equal byte for byte (2 of them after recorded edits by hand) | none found |
| [iib/](iib) | II(b), 6 diagrams | 225: 224 equal byte for byte (6 of them after a recorded edit by hand), 1 equal except for line breaks | the files for the two ends of the integration, and three files edited later |
| [iva/](iva) | IV(a), 18 diagrams | 359 and one block of numbers, all equal byte for byte | none of the generated files |

The scripts of the groups I(d) and III are not here yet.

In each folder, `python3 regenerate.py` runs the scripts in a temporary directory, compares the result with the
repository and changes nothing in it.

**Lean does not trust these scripts.** The proofs do not use them: the Lean kernel checks every number that they write.
No published value of a coefficient is used.
