# Generators of files of group I(d)

The group theorem and the decimals of group I(d) are in `QED/FourLoop/SetOneD/`. Much of the data and
certificate files there was written by scripts. These scripts regenerate **407 of them**:

```bash
python3 scripts/numerics/four_loop_decimals/id/regenerate.py
```

The generators run in a temporary directory with a copy of `QED/`, from which the files to be
regenerated are removed first. The result is compared with the repository byte for byte; the exit
status is 1 if a file differs or is missing. A full run takes 16 to 25 minutes with one process
(more on a loaded machine) and less than 2 GB of memory per process. Python 3 with
`python-flint`, `sympy`, `numpy` and `scipy` (tested with Python 3.14, python-flint 0.9, sympy 1.14,
numpy 2.5, scipy 1.18).

**Lean does not trust the scripts.** Every file which they write is checked by the Lean kernel.

## Parts

`regenerate.py NAME ...` runs the named parts only.

The first seven parts read finished files of the repository:

| part | files written | input read from the repository |
|---|---|---|
| `table_checks` | 8 `ElectronTable<word>Check`, 12 `ElectronMassTable<word>Check` | the tables of the same words |
| `inner_terms_d4` | 8 `InnerTerms<word>` | the tables `ElectronTable<word>`, trace tables |
| `inner_terms_d` | `Num/InnerTerms001122`, `010122`, `011022`, `Num/InnerOneLeg`, `Num/InnerOneMass` | tables, trace tables, lists of terms in `Num/` |
| `word_one_data` | `Num/WordOneData{A,B,C}` | `ElectronMassLink<word>`, matchings |
| `red_independence` | `Num/RedIndepData` | `Num/RedSystem` |
| `still_sectors` | `Num/Rel/StillSectors` | `Num/Rel/Exist*` |
| `poles` | `Num/Rel/Poles` | `Num/RedMatrix`, `Num/RedSystem`, `Num/Rel/Sectors`, `Num/Rel/Exist*` |

The other parts form a chain (`chain.py`, scripts in `chain/`), which starts from the definitions of
the diagrams and includes the searches for integration-by-parts relations. A part runs the parts which
it needs. The intermediate results are JSON files in the temporary directory.

| part | files written | needs |
|---|---|---|
| `matchings` | none (trace tables) | |
| `electron_table` | `ElectronTable` | `matchings` |
| `sector_data` | none (subtracted densities, sector decompositions) | `electron_table` |
| `electron_tables` | 8 `ElectronTable<word>`, 8 `ElectronLink<word>` | `sector_data` |
| `mass_tables` | 12 `ElectronMassTable<word>`, 12 `ElectronMassLink<word>` | `electron_table` |
| `d_tables` | 12 `Num/Table<word>` | `mass_tables` |
| `reduction` | none (three-loop relation search) | |
| `relations` | none (sectors and certificates of the words) | `reduction` |
| `sectors` | `Num/Rel/Sectors` | `relations` |
| `exist` | 10 `Num/Rel/Exist*` | `relations` |
| `certificates` | `Num/Rel/CD*`, `CL*`, `CertMoves*`, `CertAll` | `relations` |
| `words` | `Num/WordData*`, `WordRows*`, five `Word<word>`, five `WordCheck<word>` | `relations`, `electron_tables` |
| `word_reductions` | the 55 files of `Num/Red/` | `words` |
| `start_masters` | 20 files: `Num/StartMastersData*`, `Rows`, `One`, `Word`, `WordA` | `relations`, `sector_data` |
| `basis` | none (reduction of all labels to a basis) | `reduction` |
| `closed_system` | none (`closed29.json`, the closed system of differential equations, 5 MB) | `basis`, `relations` |
| `numeric_system` | none (change of variable, start values, numerical solution, weights) | `closed_system` |
| `panels` | `Num/Panel*`, `Num/SystemData` | `numeric_system` |
| `zero_end` | 18 files `Num/Zero*` | `panels` |
| `infinity_end` | 12 files `Num/Infinity*` | `zero_end` |
| `reduction_rows` | `Num/RedRel`, `RedData`, `RedRows`, `RedSlope{A,B,C,D}`, `RedSums{A,B}`, `RedSystem` | `closed_system` |
| `two_loops` | `Num/Rel/Sectors{One,Two,TwoWords}`, `TwoCerts`, `TwoMoves`, `Num/TwoProd`, `TwoRows` | `closed_system`, `start_masters`, `exist` |
| `still` | `Num/Rel/StillCerts*`, `StillMoves0`, `Num/RestMasters` | `closed_system`, `exist` |
| `start_values` | `Num/StartVacuum`, `StartLimitData`, `StartLimit`, `RestConstants`, `StartWords`, `RedZero` | `closed_system`, `start_masters`, `word_reductions` |
| `word_001212` | `Num/Word001212`, `WordCheck001212`, `WordNum001212`, `WordSlope001212`, `WordTree001212{A,B}` | `words` |

The longest parts are `word_reductions` (about 140 s), `start_masters`, `reduction` and `relations`
(about a minute each). The parts that read the repository take 20 s together. The parts `panels`,
`zero_end`, `infinity_end` and `reduction_rows` with all parts which they need took 14 minutes on a loaded
machine, most of it in `basis` and `closed_system`.

Besides Lean definitions, the chain reads these files of the repository: `Num/StartTable`, `Num/StartZeta`, `Num/ZeroTerms` (read by `zero_end`), `TraceMassTable.lean`
(the table of the traces with a mass insertion), `Num/StartLimitData.lean`, the hand-written
`Num/Word010122`, `Word011022`, `WordCheck010122`, `WordCheck011022` (used as templates for the other
words) and the files of this group which earlier parts do not write.

Some of the files of the last four parts are Lean proofs with data filled in: the text of the proofs
is a template inside the script (`rest/lean/RestMasters.head`, `startval/vacuum.py`, `limit.py`,
`restconst.py`, `red/zero.tmpl`, `two1/rows_head.txt`, `rows_tail.txt`). The 8 integers which
`chain.py` gives to `emit_wordrow.py` are the integer factors of `16 redQ` in the data of the words.

## Stored inputs

* `chain/id/dec/word/split/num.txt` (196 kB), `slope.txt` (20 kB): the trees of monomials of the two
  large checks of the word `001212`. They were printed by the Lean program `dump.lean.txt` in the same
  directory, which is **not replayed**.

* `chain/id/dec/word/E_011022.json` (19 kB): the value of the word `011022` as a combination of
  integrals. `emitE.py` computes this for the other seven words; this one was written by an earlier
  form of the script with another order of the lines.
* `chain/id/dec/par/system36.json` (2 kB): **not replayed**. The labels of 36 convergent integrals used to
  close the system. They were chosen from the output of computations modulo a prime which are not part
  of this chain.
* `chain/id/dec/masters_labels.json` (1 kB): the labels of the 38 master integrals, a choice made
  during the reduction.

## Changes made after generation

`regenerate.py` applies these replacements (`HAND_EDITS` in `chain.py`) before comparing. They change
comments and line breaks, except as said:

* `ElectronTable.lean`: a reference added and a line break moved.
* `Num/RedSlope{A,B,C,D}.lean`, `Num/RedSystem.lean`: a doc comment reworded or re-wrapped.
* `Num/StartLimit.lean`: line breaks.
* `Num/StartVacuum.lean`: line breaks, and in the proofs `try ring` replaced by `ring`.

In `Num/ZeroData`, `ZeroLeadData`, `InfinityData` and related files long lines were re-wrapped after
generation. `chain/id/dec/num/leand.py` does this re-wrapping itself (function `fold`); its rule was
reconstructed from the files.

`poles_head.lean.txt`, `cert_all_head.lean.txt` and `cert_all_foot.lean.txt` are fixed texts of
generated files. The list of subtraction terms (`terms.py`) and the weight functions (`weights.py`)
are written by hand; the generators check the identities between them and the tables.

## Not covered

* `Num/InnerTerms001212`, `001221`, `010212`, `012012`, `012021`: changed after they were generated
  (theorems removed or moved, a proof rewritten, an import added).
* Of the closed system, the script which checked the Taylor coefficients of `taylor.json` against the
  certificates of the points at rest is not part of the chain, so this check is not made. The agreement
  of the files does not depend on it.
* `Num/StartMassValue`: written by a script from a template, then changed by hand (lines re-wrapped and
  one proof step rewritten). `Num/StartMastersExist`: the template of the script is lost.
* `Num/Rel/Link`, `Slope`, `Num/TwoWords`, `Num/RestValues`, and the other files `Num/Start*`,
  `Num/Rest*`: no script which writes them in their present form was found.
* All other files are written by hand, or there is no record that they were generated; no exact count
  of generated files is claimed.

The regeneration shows that the files follow from the inputs named above. It is not a proof check.
