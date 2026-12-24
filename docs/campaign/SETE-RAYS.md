# Complete fans (F) and ray margins, two and three loops

2026-12-24. Offline, no Lean. **Not a proof.** Marks: [C] computed, [A] argued, [O] open. Repo and published scripts untouched; `work/` is a copy.

## Result

- Two loops: `rays.json` is confirmed exactly, and our engine has margin >= 1 on every ray, at d = 4 and d1 = 987654321.
- Three loops: the complete fan (F) was computed for **all ten families** (84 to 240 rays). It is small.
- Our earlier ray lists did **not** contain all rays of (F): 36 to 123 per family are missing at bound 3.
- On all rays of (F), missing ones included, the margin is >= 1 at both d. No nonpositive margin.
- So, up to exactness (mod p, random points, two values of d), hypothesis (V) of Theorem R holds on the complete fan for the letters of `scan.py` / `hscan.py`.

## 1. Convention [C]

alpha_i -> t^(v_i) alpha_i, t -> 0, measure included, in M3.md, `rays.json` and our engine alike. No sign change.
Check on f2b of j2, bare graph: order 0 at (1,1,1,1) and (0,1,0,1), order -1 at (-2,0,-1,0), nothing at the reversed rays. This agrees with the table in M3.md.

## 2. Two loops

| | j2 f2a | j2 f2b | y2 f2a | y2 f2b |
|---|---|---|---|---|
| rays, `rays.json` | 58 | 28 | 42 | 30 |
| my fan of the polynomials in densities.txt: rays / maximal cones | 58 / 406 | 28 / 82 | 42 / 272 | 30 / 94 |
| same set of rays | yes | yes | yes | yes |
| my fan from my own letters | 58 | 30 | 42 | 30 |
| min margin, d = 4 / d1 | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 |
| rays with a term of order <= 0 (M3: 12, 7, 5, 4) | 12 | 7 | 5 | 4 |
| missing from our old list, bound 3 | 14 | 8 | 10 | 8 |

- The two extra rays of my f2b, (0,-2,-1,-1) and (0,-1,-1,-1), come from 1 + a0 (term PA on shell in A). For j2 that term is zero, so M3 rightly has no such polynomial.
- On the missing rays no term has order <= 2; they are harmless.
- Controls, both d: each letter removed, and each single term removed, fails in all four classes. (DA and DAC of j2 f2b removed together still cancel; known.)

## 3. Three loops

Letters as in `scan.py` / `hscan.py`: sharp damping, on-shell row with the insertion in one-loop self-energy blocks, soft letters. (F) contains, for every term and exponent class: U_X of every block; for a block with exponent F/U: F, U, F+U; for a sharp block: sum a_l and 1 + sum a_l.

| family | lines | polynomials | rays of (F) | max. cones | critical rays | missing, bound 2 / 3 | of the latter: critical / with some order <= 2 | min margin on missing (bound 2 list), d = 4 / d1 | min margin on all, d = 4 / d1 |
|---|---|---|---|---|---|---|---|---|---|
| f3c | 8 | 13 | 107 | 4542 | 2 | 39 / 39 | 0 / 9 | 2 / 2 | 1 / 1 |
| f3d | 8 | 22 | 158 | 11874 | 5 | 67 / 67 | 0 / 12 | 2 / 2 | 1 / 1 |
| f3f | 8 | 22 | 158 | 11874 | 5 | 67 / 67 | 0 / 12 | 2 / 2 | 1 / 1 |
| f3j | 6 | 19 | 95 | 1212 | 7 | 47 / 43 | 1 / 4 | 2 / 2 | 1 / 1 |
| f3a | 8 | 28 | 220 | 19781 | 6 | 96 / 96 | 0 / 15 | 2 / 2 | 1 / 1 |
| f3i | 7 | 24 | 240 | 7426 | 6 | 137 / 123 | 0 / 2 | 2 / 2 | 1 / 1 |
| f3g | 7 | 23 | 196 | 5370 | 6 | 100 / 97 | 0 / 2 | 2 / 2 | 1 / 1 |
| f3b | 7 | 28 | 199 | 6811 | 9 | 96 / 83 | 1 / 3 | 2 / 2 | 1 / 1 |
| f3e | 7 | 28 | 199 | 6811 | 9 | 96 / 83 | 1 / 3 | 2 / 2 | 1 / 1 |
| f3h | 6 | 17 | 84 | 1068 | 7 | 39 / 36 | 2 / 4 | 2 / 2 | 1 / 1 |

- d1 = 987654321 (a random element mod p). "Critical": some single term has order <= 0 (d = 4). Bound 2 / 3: the entry bounds of the old scans.
- Critical rays that the old lists (bound 3) missed: f3h (-2,0,-4,-1,0,-2) and its mirror (-2,-4,0,-1,-2,0); f3j (-2,-4,0,-1,-2,0); f3b (-4,-2,0,-2,-2,-1,0); f3e (-2,0,-4,-1,0,-2,-2). These are ordered two-soft rays. Margin 2 on each.
- Why rays were missing: entries above the bound, and ties between single exponent pieces. The old lists used only the total exponent of each class. The rays (-1,...,-1) and similar ones are of this kind.
- **Rays with photon entries of opposite sign do exist at three loops**, unlike at two: 10 in f3b, 10 in f3e, 8 in f3i, 1 in f3j, 0 elsewhere. Margin >= 2 on all of them (d = 4).
- Scaling directions (1,...,1) and (-1,...,-1) are rays of every fan.

Controls on the rays where the bare margin is <= 0, both d:
- every letter removed (soft ones included): fails, all ten families;
- every single term removed: fails, except BD, ABD, BDE, ABDE in f3b and the mirror terms AD, ABD, ADE, ABDE in f3e. **Those terms vanish identically** (raw coefficient 0 at 3 random points, both d), so removing them changes nothing. In f3h terms are grouped, and only letters were removed.

Robustness: all rays again at d = 4 with a second random point, and (except f3h, which uses other code) a wider engine window: identical margins.

## 4. How the fan was computed

`ref.cpp`. Start with the n+1 simplicial cones on n of the vectors e_1..e_n, -(1,...,1); they cover R^n. Cut every cone by every polynomial into all its full-dimensional pieces (double description, integers).
A ray of (F) is a one-dimensional cone of the refinement, so it is an extremal ray of some piece. The start fan can add rays; an exact rank test (tight differences have rank n-1) removes them. This argument gives completeness [A], given a correct program.
No Qhull, no floating point in this step. Largest case: f3a, 22,634 pieces, 2 seconds.

Checks [C]:
- shuffled polynomial order: same list, all families;
- brute force over a box with the rank test: same list inside the box. Box 5-6 (two loops), 4 (f3h, f3j), 3 (f3b, f3e, f3g, f3i), 2 (f3a, f3c, f3d, f3f). The box holds all rays for two loops and f3a, c, d, f, h; outside it lie 17, 17, 26, 49, 1 rays of f3b, e, g, i, j. (The brute force uses floating-point rank.)

## 5. Form of the letters (condition 1 of M3.md, section 5)

- All polynomials in (F) have nonnegative coefficients [C].
- The code writes a soft lift as raw x N lU^m / (lN U^m), and lN has mixed signs. That would be a bad denominator. It cancels: the raw term is proportional to lN/lU^m in the soft parameters, tested at random points for every lifted term of f3b, e, g, i, j at both d. Lift U = block U.
- f3h: the outer-loop form uses only the denominators U_X listed in (F) [A].

## 6. Exact, and not

| | status |
|---|---|
| ray lists, polynomials | exact integers |
| margins | mod 2^61-1, one random point (two at d = 4), d = 4 and one random d |
| cancellation of lN, identically vanishing terms | mod p, random points |

## 7. Not done [O]

- Proof of (V): needs exact arithmetic in alpha and d, or enough points against a degree bound. d is not symbolic here. No second prime.
- Property (F) was not tested cone by cone at three loops; it holds by construction of the refinement.
- Step 4 of Theorem R needs kappa = max |ord U_X| for the d-interval; not computed.
- Theorem R itself was not refereed here. That these integrals are the regulated functions is not addressed.
- Coefficient changes and insertion controls were not repeated on the new rays. Margins still cannot see the insertion coefficient (REPORT-SHARP.md).
- The letters are those of the scan code; I did not compare them again with the Lean definitions.

## 8. Files

`getpolys.py`, `m3polys.py`, `ref.cpp`, `check.py`, `cmp2.py`, `conv.py`, `marg.py`, `crit.py`, `cancel.py`, `lifts.py`, `zero.py`, `robust.py`, `jobs.sh`; `polys/` (polynomials with names), `rays/*.txt` (rays of (F), one per line, order of lines in `polys/*.json`), `rays/missing_*.json`, `log/`.

    for x in a b c d e f g h i j; do python3 getpolys.py $x; ./ref polys/$x.txt 0 1 0 100 sig > rays/$x.txt; done
    python3 marg.py b 4 scan ; python3 marg.py b 4 list ; python3 marg.py b 4 ctrl
