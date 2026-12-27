# Generators of Lean files of group II(b)

These scripts write 225 of the files in `QED/FourLoop/SetTwoB/`:

| Files | Number | Directory |
|---|---|---|
| `TwinSpaceData`, `Rows`, `FlowData`, `FlowValue` | 4 | `angular/` |
| `TwinSpaceSystemData`, `TeleSystem`, `TeleRows`, `TeleCertA`, `TeleCertB`, `TeleTotal` | 6 | `telescope/` |
| `TwinSpacePathData`, `PathRowsA`, `PathRowsB`, `PathRowsC` | 4 | `telescope/` |
| `TwinSpaceTables` | 1 | `tables/` |
| `TwinPanel0` to `TwinPanel13` (all files of the 14 panels) | 141 | `panels/` |
| `TwinStartPanel0` to `TwinStartPanel6`, `TwinStartRegular` | 69 | `start_panels/` |

```bash
python3 scripts/numerics/four_loop_decimals/iib/regenerate.py
```

It runs everything from scratch in a temporary directory, in the order of the table (with `start_values/` before
`panels/`), and compares with the repository. One process, about 22 minutes, less than 8 GB of memory.
Python packages: `python-flint`, `sympy`, `numpy`, `scipy` (run with Python 3.14, python-flint 0.9.0, sympy 1.14.0,
numpy 2.5.5, scipy 1.18.1). Intermediate results are Python pickle files made and read by these scripts in the
temporary directory; none is stored here. `--keep DIR` keeps them.

## Differences handled by the script

* `TwinPanel8Int` to `TwinPanel13Int`: the line `attribute [local irreducible] scale in` was added by hand before the
  theorem `passage`. `regenerate.py` adds it before comparing.
* `TwinSpaceTables`: long lines were broken differently afterwards. This one file is compared with white space ignored.

All other listed files agree byte for byte.

## Stored input

`angular/relations.json` lists which total-derivative relations are used for three of the four graphs. It was found by
a randomized search (`angular/relation_search.py`); a new run of the search finds other, equally valid choices, which
give other files. The relations and the multipliers computed from them are checked exactly over the rationals.

## The ends of the integration (`ends/`, `run_ends.py`)

The 79 files `TwinEndFar*`, `TwinEndNear*`, `TwinStartFarEnd*` and `TwinStartNearEnd*`:

* 72 are written by the programs in `ends/`.
* 7 are written by hand: `TwinEndFarRowLow`, `TwinEndFarMatch`, `TwinEndFarStartTest`, `TwinEndFarValue`,
  `TwinEndNearMatch`, `TwinEndNearStartTest`, `TwinEndNearValue`.

```bash
python3 scripts/numerics/four_loop_decimals/iib/regenerate.py --keep WORK
python3 scripts/numerics/four_loop_decimals/iib/run_ends.py WORK
```

`run_ends.py` holds the run order and all parameters; its arguments `t`, `u`, `y` select single chains. It writes to
`WORK/out_ends` and compares with the repository. The order and parameters were put together from the logs and the
intermediate files of the original runs. Some parameters are not recorded in any log and were inferred: the minimal bit
sizes of `end_data` and `t_data`, the scales of `t_tables`, and `SIGX`, `TX` of `near_tables` (from the sizes printed
by the original run). The agreement below is the check of these choices.

| Chain | Files | Byte for byte | One empty line differs |
|---|---|---|---|
| `t`: `TwinStartFarEnd*`, `TwinStartNearEnd*` | 34 | 20 | 14 |
| `u`: `TwinEndFar*` | 17 | 17 | 0 |
| `y`: `TwinEndNear*` | 21 | 19 | 2 |

So all 72 were replayed. The 16 which differ in one empty line each are `TwinStart{Far,Near}End{End,Error0,Error1,Lead,
System,Value0,Value1}` and `TwinEndNear{System,SystemLow}`; whether they were edited by hand or the program changed after
they were written is not known.

Both commands were run one after the other on an empty `WORK` directory, with no file taken from elsewhere, and gave
the counts of the table; `regenerate.py` gave 224 files equal byte for byte, `TwinSpaceTables` equal up to line breaks
and indentation, and no file which differs. The run of `run_ends.py` took about 8 minutes.

## Not covered

* `TwinSpaceTraceBase`, `TwinSpaceTraceMain`, `TwinSpaceFiniteMoment`: edited after generation.
* Other files in which single numbers or formulas were obtained by computer, but which were written by hand.
* Files of this folder that belong to the general four-loop files (see `scripts/numerics/four_loop/`).

Lean does not trust these scripts: the kernel checks every number in the generated files through the theorems that use
it. Some of the starting values are computed here without error bounds; the Lean proofs check them independently.
