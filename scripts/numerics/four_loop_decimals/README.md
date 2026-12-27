# Generators of the data files behind the four-loop decimals

The decimals of the four-loop groups are proved in `QED/FourLoop/`. Many of the data files there were written by
scripts. This directory has these scripts, one folder for each group, with a README that says what is covered.

| folder | group | files written again and compared with the repository | not covered |
|---|---|---|---|
| [ic/](ic) | I(c), 3 diagrams | 40, all equal byte for byte (2 of them after recorded edits by hand) | none found |
| [id/](id) | I(d), 15 diagrams | 407, all equal byte for byte (some of them after recorded edits by hand, listed there), among them the numbers of the decimals | some files edited later or without a script; the README there has the list |
| [iib/](iib) | II(b), 6 diagrams | 297: 280 equal byte for byte (6 of them after a recorded edit by hand), 1 equal except for line breaks, 16 equal except for one empty line | three files edited later; 7 files for the ends of the integration are written by hand |
| [iii/](iii) | III, 150 diagrams | 986 of 1109, all equal byte for byte | the closed system (19 files) is checked, not written again; 104 files are written by hand |
| [iva/](iva) | IV(a), 18 diagrams | 359 and one block of numbers, all equal byte for byte | none of the generated files |

In each folder, `python3 regenerate.py` runs the scripts (for III, a full run takes hours; its README has the parts; for II(b), `run_ends.py` writes the files for the ends of the integration) in a temporary directory, compares the result with the
repository and changes nothing in it.

**Lean does not trust these scripts.** The proofs do not use them: the Lean kernel checks every number that they write.
No published value of a coefficient is used.
