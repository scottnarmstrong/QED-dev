# Group V programs for the 478 diagrams

Sets 1, 2, 4, 5 and 6 form one sum of 478 diagrams. Shared steps also cover the 40 diagrams of set 3. **None of these programs is part of a proof.** Lean checks the submitted output and assumes nothing about the programs. The rational path matrix is complete. The 478 relation certificate, numerical row and final proof remain unfinished.

The [source index](INDEX.md) lists every program, header and template with its size, inputs and outputs. Counts and CPU hours below come from the project notes of 29 December 2026. Estimates are marked.

## Working layout

Set `QED_WORK` to an absolute working directory before changing folders. It defaults to the current directory. Merge the contents of the numbered folders under `$QED_WORK/plans/v`. Relative names still depend on the calling directory. The Atlas goes under `$QED_WORK/QED-four-loop-study`. Some temporary files default to the root.

This collection cannot run alone. It omits data, JSON settings, working trees, executables and resource wrappers (`bin/off`, `bin/offs`). The sources expect Linux, Bash, Python with NumPy, SciPy, SymPy, mpmath and python-flint, C++17 or C++20, GMP and, for some builds, x86 vector instructions. Some drivers expect a virtual environment or helpers from earlier groups.

## Calculation order

1. **Diagrams and projection.** The 74 pairings at seven positions give 518 diagrams and 269 mirror representatives. From external words, maps and jobs, `tr.cpp` and the export and counterterm programs produce projected bare polynomials and 129 products.
2. **Packed traces.** `textgen4.py` supersedes version 3. It writes Lean runs for words. The factor programs pack 553 lines of 295 factors. Runs and theorems took 2.16 hours for sets 1, 4, 5 and 6. Estimates for all five are 3 hours plus 0.3 for factors.
3. **Joint sum.** Combine 249 weighted words and 369 signed products on 17 hosts. `compare.py` checks their sum against external `d12456.d`. Of 2,034,934 rows, 118,095 vanish, leaving 1,916,839. Estimates are 87 MB of target text and 0.2–0.35 hours for host sums. The host proofs are in progress.
4. **On shell.** The shared search found 22,346,337 relations. Twelve between sectors reduce 295 functions to 283. `set1x` replaces slot 211 of `set1w`. Checks used primes 65519 and 65521.
5. **Off shell.** Run 4c after 4b. Keep the final nine exchanges. Six relations leave 884 functions, 857 in the closed system. The search took about 32 hours, including 11.6 for step 3. **After step 8 use step 9’s repaired `P2.poly` with `P.lab` and `P.rows`.** The off-shell scripts 11–12 need intermediate files from the abandoned step 10.
6. **Coefficients.** Replay the joint relations using external pivot and series programs. Recover 283 provisional rational coefficients from three primes and check a fourth. The joint target is 16 times the independent sum. Divide by 196608 for the contribution.
7. **Relation certificate.** `final.sh` partitions rows. `writeall.py` needs exact multipliers, writes Lean tables and compares unpacked rows. The partition used a preliminary list. A table check alone cannot establish the target.
8. **Path functions.** Generate labels, bounds and Lean tables for 857 functions, including 17 squares. The 392 sectors use 224 factors. Row insertion needs a new method. The general `path/factors.py` has a syntax error and is omitted. Separate `chain/factors` programs handle the common list.
9. **Matrix and constants.** Sampling and taking the limit at dimension four replace repeated prime-power extraction. `MATRIX884.pkl` has 130,300 entries, 126,707 in the closed system (13.1 hours). Both references agree. The 101 constant combinations give exact checks (about 2 hours including an early attempt).
10. **Integral tests.** Growth bounds took 6.1 hours. Monte Carlo at one mass (1.34 billion samples, about 1.9 hours) gave 847 clear, seven weak and three inconclusive rows. This is statistical evidence.
11. **Numerical row.** `start.sh` uses matrix and growth data for 97 start solutions and a 468-function subsystem. The search additionally needs target weights. Use `tay3.cpp` for `tay` and retain the 478-specific `blk.py`. Estimated cost is 50–100 hours.
12. **Lean output.** `chain/run.sh` uses set settings, numerical files and templates for legs, endpoints, joins and errors. The set 3 checks took 0.85 hours. The preliminary estimate for one joint row is 5–11 hours.
