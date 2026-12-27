# Generators of the files of group IV(a)

The decimals of the coefficient of group IV(a) are proved in `QED/FourLoop/SetFourA/Num/`. The data files
there were written by scripts. These scripts write all of them again:

```bash
python3 scripts/numerics/four_loop_decimals/iva/regenerate.py
```

The scripts run in a temporary directory and the result is compared with the repository byte for byte.
No file of the repository is changed. The exit status is 1 if a file differs. Python 3 with `python-flint`
and `sympy` (tested with Python 3.14, python-flint 0.9, sympy 1.14).

**Lean does not trust the scripts.** Every number which they write is checked by the Lean kernel.

## What is generated

| files in `SetFourA/Num/` | scripts |
|---|---|
| `TableData` | `exact_coefficients`, `weighted_table`, `write_table_data` |
| `ReductionData{Root,Angle,Rest}` | `field_system`, `field_pivots`, `field_certificates`, `write_reduction_data` |
| `NodeTableData` | `write_node_table` |
| `TailTable` | `write_tail_table` |
| `Grid/` (353 files) | `choose_grid`, `grid_rows`, `node_model`, `gauss_rules`, `grid_files` |
| one block of numbers in `EvalNumbers` | `write_bernoulli` |

No stored data is needed. The scripts read `TableData.lean`, `TotalProof/LblRemNum.lean` and, for a
part of the grid, the committed `Grid/` files. The loop functions and coefficient forms in
`electron_forms.py` and the closed form in `closed_form.py` are transcriptions of Lean definitions.

## Run time

On one processor core, the files outside `Grid/` take about two minutes. Almost all the time of a full
run is spent on the rows of the grid, some hours of processor time: with `--jobs 16` a full run took 18
minutes on a shared machine. `--jobs N` sets the number of
parallel processes (default 2; each needs about 30 MB), and with `--work DIR` a stopped run can be
continued. To check a part:

```bash
python3 scripts/numerics/four_loop_decimals/iva/regenerate.py --no-rows       # all files outside Grid/
python3 scripts/numerics/four_loop_decimals/iva/regenerate.py --rows 1 2      # also Grid/Rows1, Rows2
```

## Result of the last full run

All 359 whole files agree byte for byte (353 of `Grid/`, `TableData`, three `ReductionData` files,
`NodeTableData`, `TailTable`), and so does the block in `EvalNumbers`. The run computed the rows in two
parts: it was stopped once and continued with `--work`.

## Remarks

* A full run writes and compares all files of `Grid/`. A run with `--rows` compares only the named
  `Rows` files; which rows a file contains is then read from the committed file.
* One line break in the header text of `NodeTableData.lean` was changed by hand after the file was
  first generated. The script writes the committed form.
* Not covered: the rest of `EvalNumbers.lean` and all other files of the folder, which are written by
  hand.
* No published value of the coefficient is used.
