# Independent reproduction of the set (e) family integrals: files needed to rerun

All paths are relative to this folder. Python 3 with numpy and mpmath; a C++17 compiler. No project file is read.

## Sources (needed)
| file | role |
|---|---|
| `gen.py` | Dirac traces (Chisholm, d = 4), F₂ projector with the Δ derivative by completing the square, vertex blocks only. `python3 gen.py X` → `T_X.txt` for X = 1, 2a, a, c, d, f |
| `tconv.py` | `python3 tconv.py X` converts `T_X.txt` into the format `S_X.txt` read by the integrator (X = a, c, d, f) |
| `gen2.py` | the same trace code (it executes parts of `gen.py`, so both must be present), plus one-loop self-energy blocks with on-shell row and true insertion, two-loop self-energy blocks with sharp mass, nested letters, and the soft letters C, D, E and nested ones, with exact denominators. `python3 gen2.py X` → `S_X.txt` for X = 1, 1m, 2a, 2b, b, e, g, h, i, j |
| `null.json` | contains `0`. Read by `gen2.py j`: coefficient of an optional residual-mass term on the soft line. It is 0 in all runs, so that term is not in the f3j table |
| `integ4.cpp` | the integrator: tropical-sector Monte Carlo, exact scale integral; U, Φ, y, C, Z from exact integer polynomials; double-double where the sum cancels by more than 10⁸. Self-contained |

Build: `c++ -O3 -std=c++17 -ffp-contract=off -o integ4 integ4.cpp` (on macOS also add `-isystem $(xcrun --show-sdk-path)/usr/include/c++/v1 -nostdinc++` if the C++ headers are not found). Do not use `-ffast-math`: the double-double sums need exact IEEE rounding.

Run: `./integ4 S_X.txt LOG2N SEED 1e13 .5 .7`. Arguments: log₂ of the number of points, seed, cancellation cut, slope scale, slope cap. Add an 8th argument to print the slope table. The output line `value V +- E` is in code units. In units a₃ the family value is −V/3, and the f2b integral is +V/3. Each run is single-threaded; 2^25 points take 4 to 8 minutes on an Apple M1-class core.

## Production (as used)
- Families a, h, j, i, g and f2b: seeds 201–204. b, e, and the second f3a run: seeds 401–404. c, d, f: seeds 301–302. All with `25 SEED 1e13 .5 .7`.
- `jobs3`, `jobs5`, `jobs6` are the command lists. Outputs go to `prod4.out`, `prod5.out` and `prod6.out`.
- `fin4.py` and `fin5.py` compute value and error. Error = max(combined batch error, chunk scatter/√k).

## Checks (optional)
- `ev.py`: Python evaluator of a table, term by term (used by the checks).
- `soft.py`, `soft3.py`: the D letters, monomial by monomial against the one-loop F₂ polynomial. `soft2.py`: the C letters against α₀ × the two-loop F₂ density. `soft5.py`: factorization of the E letters.
- `zchk.py`, `ddcmp.py`: 80-digit evaluation of single points against the integrator. This needs a helper binary `idd`, built by `sh mkidd.sh` (set CXXFLAGS for the macOS header path if needed).
- `ttest.py`: traces against explicit 4×4 γ matrices.

## Superseded, not needed
`integ.cpp`, `integ2.cpp`, `integ2c.cpp`, `integc.cpp` and `integ3.cpp`, with their binaries. The first two use numerical inversion, which loses digits where one line parameter dominates. `dd.py` and `poly.py` are the patch scripts that turned `integ2c.cpp` into `integ4.cpp`. Also superseded: `gen2_before_be.py`, `iz*.cpp`, `prod.out`, `prod_v1.out`, `r_*.out`, `cls.py`, `x.py`, `soft4.py` (an invalid test, superseded by `soft5.py`).
