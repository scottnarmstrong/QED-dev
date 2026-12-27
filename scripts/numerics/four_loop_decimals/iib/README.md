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

## Not covered

* The two ends of the integration (`TwinEndNear*`, `TwinEndFar*`, `TwinStartNearEnd*`, `TwinStartFarEnd*`). Their
  generators are not included: they depend on intermediate files from a long sequence of runs with parameters chosen by
  hand, which has not been turned into a replayable chain.
* `TwinSpaceTraceBase`, `TwinSpaceTraceMain`, `TwinSpaceFiniteMoment`: first written by scripts, then edited against
  compiler warnings.
* Other files in which single numbers or formulas were obtained by computer, but which were written by hand.
* Files of this folder that belong to the general four-loop files (see `scripts/numerics/four_loop/`).

Lean does not trust these scripts: the kernel checks every number in the generated files through the theorems that use
it. Some of the starting values are computed here without error bounds; the Lean proofs check them independently.
