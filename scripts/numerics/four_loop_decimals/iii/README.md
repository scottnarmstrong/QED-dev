# Generators of files of group III

These scripts write generated Lean files of `QED/FourLoop/SetThree/Num/`. This command writes the files again in a temporary directory and compares them with the repository byte for byte:

    python3 regenerate.py            all parts (several hours)
    python3 regenerate.py h0 exist   some parts; --list shows them, --work DIR keeps the intermediate files

It needs Python 3 with numpy, scipy, sympy and python-flint, and a C++ compiler (`CXX`, default `g++`). It reads only files of the repository and writes nothing into it. The order inside of the facet rows and of the factors can depend on the versions of these libraries, so another version can give another file that Lean accepts as well.

Lean does not trust the scripts. Every table is checked by the theorems that use it.

| Part | Files written | Read from the repository |
|---|---|---|
| `h0`, `a0`, ... (19 pairs of a family and a massive photon) | `Cut<PAIR>/`: the reduction of the bare density of the pair to master integrals, modulo a power of `d - 4` | the label tables of the families (`QED/ThreeLoopE/SetECert*`, `SetETraceRemainder*`, `SetETraceKinematics`), the files of `scripts/numerics/set_e_completions/data`, `Sectors` |
| `rows_a0_G1`, ... (23 groups) | `Rows<PAIR>/<GROUP>/`: the values of single labels in master integrals | the labels, the orders and **the list of relations used**, from the files of the group itself; the sign of each denominator |
| `PoleAll`, `PoleBGHJ`, `PoleKey`, `PoleH0` | the tables of the pole orders at `d = 4`, without `Orders.lean` | `Sectors`, and **which labels occur**, from the tables themselves |
| `exist` | `ExistA` to `ExistJ`, `ExistCt`, `Ct/Exist`: every label has a value | `Sectors`, `Ct/Sectors` |
| `families` | `FamilyA` to `FamilyJ`, without `FamilyH` | nothing; the text is a template |
| `mirror` | `Mirror/A, C, CTree1, CTree2, G, H, I`: pairs that are mirror images | as for the pairs |
| `constants` | `Constants` | nothing |
| `row_table` | `RowTable`, `RowTable/A0, A1, C0, C1`: the list of all rows | the theorems `row` of `Rows*/` |
| `special_rows` | `FinStep/SpecRed, SpecRows, SpecSlope` | other files of `FinStep` and `System` |
| `reductions` | `FinStep/RedA0, RedA1, RedC0, RedC1`: the checks between the rows and the closed system | `FinStep/Red, Slopes, Lev`, `Rows*/`, `scripts/numerics/four_loop/set_three_denominators.json` |
| `finstep` | `FinStep/Red, Slopes, Lev, Pairs, Check0` to `Check18, CheckV, CtRow, PairCert0` to `PairCert7, PairCerts` | the closed system (`System/Data*`, `AssemblyKeys`), `ProductRows`, `CtRed/`, the certificates in `Rows*/` and `Cut*/`, `Sectors`, `AssemblyData`, `AssemblyOrders`, `FinStep/Vertex` |
| `counterterms` | `CtRed/` without `Basic`, `Limit`, `Slope`: the counterterms in 14 integrals | the label tables of `QED/ThreeLoopE`, `Sectors` |
| `start` | `StartSectors`, `StartTables`, `StartTablesLow`, `StartLabels`, `StartMasters`, `StartProducts`, `StartB58`, `StartRed/B6, B58, B58Data*`: the integrals on the mass shell for the start values | as for the pairs, `Sectors` |
| `assembly` | `ProductRows`, `AssemblyKeys, Pairs, Equal, Orders`, `FarSectors, FarTables, FarLabels`, `FinStep/LevProd, LevHolds, LevLink`: products of integrals, equal labels, and the labels for a large photon mass | `Sectors`, `System/Key`, `Cut*/`, `Rows*/`, `CtRed/Moves`, `FinStep/Lev`, `FinStep/Red` |
| `final_tables` | `FinalA`, `FinalRows`, `FinalTables`, `FinalTablesFirst`, `Join/`, `CentreData` | the matrix of the closed system, `System/DataB*`; for `CentreData` also the text of the file, in which only the three residues are written |
| `end_rows` | `EndRows/AtInfinity, AtZero, AtOne, AtSixteen` without `Sol*`: the rows of the conditions at the singular points | the matrix of the closed system |
| `solution` | `EndRows/At*/Sol*`, `Disc/`, `CentreKernelData`, `CentreNumbers`, `LinearSystem`: the approximate solutions on the discs of the path and at both ends, and the linear system for their coefficients | the matrix of the closed system |

What is taken from the files themselves is a choice, not a result: the relations of a row and the labels of a pole table. The solutions, the coefficients, the certificates and the pole orders are computed.

## The steps for a pair

`solve_pair.py` solves the pair from the beginning.

1. `relations.py` writes the relations from integration by parts, the vanishing sectors and the target, `symmetries.py` (with `graphpoly.py`) the pairs of equal integrals.
2. `lap3.cpp` finds by elimination modulo a prime which relations are needed. `want.py` asks for the derivatives of the masters, too.
3. `cert.py` solves these relations exactly over the polynomials in `d` and `T`, and checks the solution exactly.
4. `low.py` reduces it modulo a power of `d - 4`.

Then `pair_small.py` or `pair_large.py` writes the certificate (`cut.py`, `emit.py`, `link_emit.py`, `changes.py`), `value_small.py` or `value_large.py` the comparison with the labels of the bare density (`target.py`, `link.py`), and `pair_pole.py` the limit `d → 4`. `rows.py` does the same for the rows, with `reduce_labels.py` and `group.py`. `paths.py` has the places of all files and reads the families.

The times are in the section "What was compared".

## The finite step

`finstep.py` writes 34 files of `FinStep/`. They contain the comparison of the vertex, and of the derivatives of the 91 masters, with the closed system. It starts from the solutions of the 19 pairs (`solve_pair.py`) and of the single labels (`rows.py`), and makes those which are missing. Then:

1. `finstep_data.py` collects these solutions, the closed system, the products and the counterterms in one file. Labels with the same graph polynomials, masses and powers are identified. 87 integrals remain.
2. `finstep_values.py` reduces everything to the 87 integrals and solves for the multipliers of the masters, for 140 values of `T` and modulo six primes near 2^61, as series in `d - 4` (`finstep_series.py`).
3. `finstep_exact.py` finds the exact rational functions of `T` from these values. This is a reconstruction, not a proof; the proof is the check of the files by Lean.
4. `finstep_lean.py` writes the reductions and the finite checks, `finstep_certs.py` the comparison with the counterterms and with the certificates of the pairs.

It needs python-flint. `finstep.py 6` was tested from an empty folder with the solutions of the pairs and of the labels: 8 minutes with 6 processes (37 minutes of processor time), at most 1.5 GB of memory for all processes together (0.9 GB for the largest), 310 MB of disk for its intermediate files. All 34 files were the same as in the repository, byte for byte. The solutions take 1.4 GB of disk and are not included in these times; see the other parts.

## The numerical solution

The parts `final_tables`, `end_rows` and `solution` need only the matrix `A` of the closed system `F' = A F` in `d = 4`, from `System/DataB*`.

- `chain.py` finds the solution with the conditions at `T = 0, 1, 4, 16` and infinity, in balls (python-flint), and `columns.py` writes it as polynomials with integer coefficients on all discs, with 25 solutions of the homogeneous system. `gen_discs.py` writes the discs.
- `end_cert.py`, `end_lean.py`, `inner_rows.py`, `inner_lean.py` write the rows at the singular points, `truth.py`, `fit.py`, `lattice.py`, `sol_lean.py` the approximate solutions at zero and infinity.
- `errors.py`, `points.py`, `gen_paths.py`, `make_system.py` compute the errors in the integers of the Lean tests, and the linear system.

The numerical solution is only a proposal. No statement in Lean depends on its origin or on the balls: the kernel tests the residual of every polynomial, the growth on every segment and every condition. The value of the coefficient that others published is not an input of any script. The weights are found with floating point numbers, so another machine can give other weights which Lean accepts as well.

## Checked, not regenerated: the closed system

The matrices `C` and `D` and the numerators of `B` of the closed system `F' = B F` (up to terms which vanish at `d = 4`; `System/DataC*`, `DataD*`, `DataB*`) are **not** made by a script here. `regenerate.py system` calls `solution/system.py`, which reads these numbers from the Lean files. It tests in exact arithmetic that `C' + C D = B C + R`, where `R` has only positive powers of `d - 4`, computes the denominators, the orders of the poles and the row of the vertex, and writes `System/Key`, `Data`, `DataB*`, `DataC*`, `DataD*`, `DataV` again. That these files agree shows only that the numbers pass the test and that the format is understood. It does not show where the numbers come from, so they are not counted as regenerated.

The programs that found the numbers are in `origin/`, **not replayed**. `origin/README.md` has the steps and says how the basis was chosen. The parts `final_tables`, `end_rows` and `solution` start from the numerators of `B`, so they are regenerated only relative to these numbers.

## What was compared

All 986 files that the parts write, except `system`, were the same as in the repository, byte for byte (95.0 MB of the 97.7 MB in 1109 files). 19 files with 1.8 MB are checked, not regenerated, and 104 files with 0.9 MB are written by hand. The tests were made in several runs, not in one run of all parts. Times are for one machine with other jobs on it; every solver of a pair stayed below 8 GB.

| Part | Test | Time |
|---|---|---|
| the 19 pairs | solved from the beginning: relations, symmetries and the exact solution are the same as those from which the files were written. The Lean files were written from the stored solutions. For the pairs named in the next line the whole part ran in one command | h0, h1, j0, j1, j2, b0, b1, b2, g0: 1 to 2 minutes each; g2: 3; a1, i0, a0: 5 to 6; d0, d1: 8; i1: 12; c0: 20; c1: 25; d2: 26 |
| `h0`, `j0`, `g0`, `rows_a0_G1`, `rows_a1_G1` | one command in an empty folder | 34 s, 39 s, 88 s, 10 s, 9 s |
| the 23 groups `rows_*` | solved from the beginning. For `rows_c1_G5` and `rows_c0_G8` the files were written in a second run from the new solutions | 21 groups: 2 minutes or less each; `c1_G5`: 13 minutes; `c0_G8`: 24 |
| `PoleAll`, `PoleBGHJ`, `PoleKey`, `PoleH0`, `exist`, `families`, `mirror`, `constants`, `special_rows`, `row_table`, `final_tables`, `reductions` | one command in an empty folder (`reductions` alone) | 2 minutes together |
| `counterterms`, `start`, `assembly` | one command in an empty folder | 28 s, 183 s, 51 s |
| `end_rows` and `solution` | one command in an empty folder; at most 1.7 GB | 45 s, 23 minutes |
| `finstep` | in an empty folder, with the solutions of the pairs and rows from the tests above; that it makes missing solutions itself was not tested | 8 minutes with 6 processes |
| `system` | a check only, see above | 3 s |

## Written by hand

These files have no generator. The texts between the data in the generated files were written by hand, too; the scripts contain them, or copy them from the repository (`CentreData`). Some contain a few numbers that were computed with small programs for one use, which were not kept (for example the rows in `System/StartRows`).

- the statement and the end of the proof: `Statement`, `Closing`, `Numbers*`, `ConstantsStart`, `Bare`, `Labelled`, `Comb`;
- the sectors and their use: `Sectors`, `Exist`, `PoleSquare`, `PoleOrders`, `PoleAll/Orders`, `PoleKey/Orders`, `SectorSlope`, `FamilyH`, `Mirror/Relations`, `RowTable/Basic`, `CutRow`, `LinkI0`, `Mass*`, `Packed*`, `Ct/` without `Ct/Exist`;
- the closed system: `System/Checks`, `Identity*`, `Packed`, `PackedRow`, `StartRows`, and `SystemRows`, `Limit*`, `FiniteStep*`, `Path*`;
- the assembly: `Assembly`, `AssemblyBad, Data, Final, Numbers, Parts, System, Zero`, `FarLimit`, `FarRelation`;
- the parts of other folders: `CtRed/Basic, Limit, Slope`, `StartRed/Basic`, `StartChecked`, `StartOneLoop`, `StartSpecial`, `StartUnit`, `StartValues`, `EndRows/Inner, Link, SolConditions, Solution, System`, `Centre*` without the three files above, and `FinStep/Basic, Vertex, Orders, PairBase, SpecBase, ExactBase, Cert, CertDen, CertExtra`.
