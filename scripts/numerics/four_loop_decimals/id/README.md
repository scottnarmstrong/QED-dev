# Generators of files of group I(d)

The group theorem and the decimals of group I(d) are in `QED/FourLoop/SetOneD/`. Much of the data and
certificate files there was written by scripts. These scripts regenerate **293 of them**:

```bash
python3 scripts/numerics/four_loop_decimals/id/regenerate.py
```

The generators run in a temporary directory with a copy of `QED/`, from which the files to be
regenerated are removed first. The result is compared with the repository byte for byte; the exit
status is 1 if a file differs or is missing. A full run takes about 7 minutes with one process and
less than 1 GB of memory per process. Python 3 with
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

The longest parts are `word_reductions` (about 140 s), `start_masters`, `reduction` and `relations`
(about a minute each). The parts that read the repository take 20 s together.

Besides Lean definitions, the chain reads these files of the repository: `TraceMassTable.lean`
(the table of the traces with a mass insertion), `Num/StartLimitData.lean`, the hand-written
`Num/Word010122`, `Word011022`, `WordCheck010122`, `WordCheck011022` (used as templates for the other
words) and the files of this group which earlier parts do not write.

## Stored inputs

* `chain/id/dec/word/E_011022.json` (19 kB): the value of the word `011022` as a combination of
  integrals. `emitE.py` computes this for the other seven words; this one was written by an earlier
  form of the script with another order of the lines.
* `chain/id/dec/masters_labels.json` (1 kB): the labels of the 38 master integrals, a choice made
  during the reduction.

## Lines edited by hand

Two doc comments of `ElectronTable.lean` were edited after generation (a reference added, a line
break). `regenerate.py` applies these two replacements (`HAND_EDITS` in `chain.py`) before comparing.

`poles_head.lean.txt`, `cert_all_head.lean.txt` and `cert_all_foot.lean.txt` are fixed texts of
generated files. The list of subtraction terms (`terms.py`) and the weight functions (`weights.py`)
are written by hand; the generators check the identities between them and the tables.

## Not covered

* `Num/InnerTerms001212`, `001221`, `010212`, `012012`, `012021`: changed after they were generated
  (theorems removed or moved, a proof rewritten, an import added).
* `Num/RedRel`, `RedData`, `RedRows`, `RedSlope*`, `RedSums*`, `RedSystem`, and the numbers of the
  decimals (`Num/Panel*`, `Num/Zero*`, `Num/Infinity*`, `Num/SystemData` and related files): their
  generators start from the stored results (5 MB) of a further computation which has not been prepared
  for this repository.
* The remaining relations (`Num/Rel/StillCerts*`, `StillMoves*`, `TwoCerts`, `TwoMoves`, `Sectors{One,
  Two,TwoWords}`, `Link`, `Slope`), the remaining start values (other `Num/Start*`, `Num/Rest*`), and
  `Num/Word001212`, `WordCheck001212`, `WordNum001212`, `WordSlope001212`, `WordTree001212*`: the
  generators have not been prepared for this repository.
* All other files are written by hand, or there is no record that they were generated; no exact count
  of generated files is claimed.

The regeneration shows that the files follow from the inputs named above. It is not a proof check.
