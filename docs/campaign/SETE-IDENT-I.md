# IDENT-I: the f3i data are the Lean density `iSharp`

Lean side: `SetEF3iSharpDefs.lean` and the label tables, origin/he6 876a3bb3. Data: `m3/exact/at/f3i.json`, md5 6109842725e6034054a4b23383d7562b.
Marks: [C] exact computation, [H] by hand, [S] estimate. Nothing was run in Lean.

## 1. Verdict

**The data sum is 2 · `iSharp` d α, exactly, for all d and all α, term by term for all 12 terms** [C]. The 40 atoms are all used and all have a relation. There is no mismatch.

- 2 = `scale` of the file. With `Data.dens` of `SetEThmRDefs` defined as for f3g (no division by `scale`), this reads `Data.dens = 2 · iSharp`.
- `iConst d = setEConst d / 2` is neither in the data nor in `iSharp` (at d = 4 it is 1/6144).
- The proof is an equality of polynomials with rational coefficients and d as a variable, plus identities of rational functions of α. No sampling and no modular arithmetic.
- 38 altered inputs: 37 rejected, 1 accepted. The accepted one changes nothing, see section 4.
- This proves the identity of data and definition. It does not test the definition itself, nor the scaleless labels at d ≠ 4, which the Lean file lists as not verified.

## 2. Term table

`iNum`: 1137 labels (1103 + 34), 98975 terms, 12416 monomials without d, degree 10 in d.

| data term | Lean | sign | Lean numerator | monomials in the data | terms with d | degree in d |
|---|---|---|---|---|---|---|
| 1 | one, false | + | `iNum` | 12416 | 98975 | 10 |
| A | a, false | − | part c33³ | 73 | 673 | 10 |
| B | b, false | − | part c22³ | 73 | 673 | 10 |
| P | p, false | − | part of weight 4 in c22, c23, c33, at `iShift` | 221 | 1809 | 10 |
| PA | pa, false | + | c33³ of the P part, at `iShift` | 15 | 135 | 10 |
| PB | pb, false | + | c22³ of the P part, at `iShift` | 15 | 135 | 10 |
| C | one, true | − | `iSoftNum iNum` | 909 | 5316 | 9 |
| AC | a, true | + | `iSoftNum` of A | 12 | 96 | 9 |
| BC | b, true | + | `iSoftNum` of B | 12 | 96 | 9 |
| PC | p, true | + | `iSoftNum` of P | 87 | 660 | 9 |
| PAC | pa, true | − | `iSoftNum` of PA | 6 | 51 | 9 |
| PBC | pb, true | − | `iSoftNum` of PB | 6 | 51 | 9 |

U and exponent agree for every term, including the damping α1, α2.

## 3. Relations

The loop momenta of the data are those of Lean, so the relations are much simpler than for f3g.

- **Term 1.** s1 = t6, s2 = t7, s3 = t8; 2c11 = t0, 2c12 = −t1, 2c13 = −t2, 2c22 = t3, 2c23 = −t4, 2c33 = t5. So the data of term 1 are `iNum` read off, monomial by monomial:
  data coefficient · 2^(number of c) = 2 · (−1)^(number of c12, c13, c23) · coefficient of `iNum` [C].
- **P, C, PC.** s1 = t28, 2c11 = t27, Y2 = t52, Y3 = t53, 2c22 = t31, 2c23 = −t32, 2c33 = t33. In P also t29 = Y2·t27, t30 = Y3·t27, t34 = Y2(1 − s1), t35 = Y3(1 − s1): exactly the entries of `iShift`.
- **A.** s1 = t10, s2 = t16, 2c11 = t9, 2c12 = −t11, 2c22 = t13, 2c33 = t15; s3 = c13 = c23 = 0.
- **B.** s1 = t19, s3 = t26, 2c11 = t18, 2c13 = −t21, 2c33 = t24, 2c22 = t22; s2 = c12 = c23 = 0.
- **PA, AC, PAC.** s1 = t28, 2c11 = t27, 2c22 = t36, 2c33 = t15, c23 = 0, Y3 = 0. The fraction Y2 is t55 in AC and PAC; in PA it occurs only as t39 = Y2·t27 and t40 = Y2(1 − s1).
- **PB, BC, PBC.** Mirror image: 2c22 = t22, 2c33 = t42, Y2 = 0; Y3 = t57, t43 = Y3·t27, t47 = Y3(1 − s1).

**Symmetry k2 ↔ k3** (lines 1↔2, 4↔6, 7↔8). The label table, `iNum` and the data of term 1 are exactly symmetric [C]: s2↔s3, c12↔c13, c22↔c33. There are no exceptional monomials, unlike f3g.

**The soft operation simplifies.** At the soft point (s1 = c11 = c12 = c13 = 0, the rest free), all six top parts vanish identically, and so do their derivatives in s2 and s3 [C, `soft_i.py`]. Hence
`iSoftNum (iTop u) q` = (2 s1 − s1² + d c11)/2 · (∂₀ `iTop u`)(soft point).
The two terms with q1 and q2 in the definition contribute 0.

## 4. Controls

`controls_i.py`: the unchanged file is accepted. Of 38 altered runs (34 on the data, 4 on the Lean side) 37 are rejected, each in the expected terms.

- Data: one integer + 1 and one exponent piece dropped, in each of the 12 terms; wrong U; wrong sign; 8 atoms with one coefficient + 1.
- Lean side: shift without the factor 1 − s1; d c11 dropped in E[D3]; a wrong line in A: all rejected.
- Accepted: the derivative in s2 left out of `iSoftNum`. This is a true identity, as the last paragraph of section 3 shows, not a blind spot.

The term-by-term comparison uses my own transcription of the Lean definitions (`lnum_i.py`). A second route to `iNum` (expansion into scalar products, then the Gaussian mean) gives the same polynomial, coefficient by coefficient [C]. Both routes read the same label tables.

## 5. Path for a Lean proof

**Main point.** Because the loop basis is the same on both sides, no shift lemma (G0), no change of basis and no `hSub` are needed for term 1. The table to be checked is the data of term 1 itself.

Steps in the cost model of IDENT-G.md (one f3h check = 0.26 M):

| step | steps |
|---|---|
| expansion, one power of d per check | 0.04 to 0.16 M, 6 checks, 0.71 M in total |
| mean, d symbolic, by multidegree | 10.2 M in 268 components, the largest 0.22 M |
| **the same with the symmetry** | **5.9 M in 152 components; 27 checks of at most 0.22 M** |
| mean at one integer d, by multidegree | 1.63 M; 11 nodes 17.9 M, 13 nodes 21.2 M |
| one integer d, everything at once (f3h style) | 1.84 M per node, about 7 f3h checks each |

The degree bound that Lean gets from the labels is 12 (13 nodes); the true degree is 10. Symbolic d is cheaper by a factor of about 1.8 to 2.

*Alternative basis (k1, k12, k13).* The mean costs 7.6 M (4.6 M with the symmetry, 23 checks) and the expansion 0.41 M, but `gPhi_gE` and one more table with 82003 integers and a substitution are then needed. I recommend the basis of Lean.

| # | statement | degree in d | size | method |
|---|---|---|---|---|
| I1 | integrand of `iNum` = table R | 5 | 19365 terms, 4399 monomials | 6 kernel checks (`eExpand`), one power of d each |
| I2 | `gE` R_n = T_n for each multidegree n, T = data of term 1 | 10; per component 2 to 10 | T: 98975 integers; largest component 1808 terms | 27 checks with the symmetry; `eMean`, d symbolic |
| I3 | R is symmetric under k2 ↔ k3, and `gE` commutes with this | – | – | general lemma for permuted loop momenta (`gPhi_gE`), and a check of the label table. Without it: about twice the checks |
| I4 | `iNum` = Σ T_n, and data of term 1 = 2 `iNum` with r = 2c and signs | 10 | 12416 monomials | reading off (factor and sign per monomial) |
| I5 | values: `gPt` at α = relations of section 3 | no d | 9 for term 1; 7, 6 and 5 for the smaller blocks | `field_simp; ring`, as `gPt_fh` |
| I6 | `iTop u` = filtered table | 10 | 673, 673, 1951, 144, 144 terms | filter of T by weight; no new mean. `weightedHomogeneousComponent` of a packed list |
| I7 | A, B: filtered table = data | 10 | 73 monomials each | reading off, s3 = c13 = c23 = 0 |
| I8 | P, PA, PB: filtered table at `iShift` = data | 10 | 1951 → 1809 terms, 0.04 M steps; 144 → 135, 0.002 M | 1 small check each (`hSub` with the list `iShift`) |
| I9 | soft simplification: `iTop u` vanishes at the soft point | 10 | filter: no monomial free of s1, c11, c12, c13 | one decidable check on T |
| I10 | C, AC, BC, PC, PAC, PBC: E[D3]/2 · ∂₀ at the soft point = data | 9 (the row: 8) | rows with 1772, 32, 32, 220, 17, 17 terms, times 3 | 1 small check for all; the rows are the monomials of T with s1¹ and without c11, c12, c13 |
| I11 | U and exponents of the 12 forests | no d | U: 24 terms, F: 60 terms, the rest smaller | `simp [gU, gF, ...]; ring` |
| I12 | evaluator `Data.tval` | – | general, shared with f3g (G13) | by hand, once |
| I13 | assembly `Data.dens = 2 · iSharp` | – | – | `iSharp`, `iUV`, I4 to I12 |

About 38 kernel checks, none above one f3h check, 6.7 M steps in total, that is about 26 f3h checks [S: memory and time follow the steps only roughly].

- **Fit to `fhNum_block`:** the closest of the three families. For term 1 the block variables are the Lean variables themselves; for the other forests `hB` is the list `iShift` or the soft point.
- **Digits:** the largest exponent in `iNum` is 12 (in s1), below the bound 16 of `domSmall`. Digits 0 to 8 and 9 (d) suffice for all terms.
- `iNum` has the common factor (d − 1)(d − 2). It is not visible in the labels, so it saves no work.

## 6. Files

In `m3/ident/`: `lnum_i.py` (Lean side), `ident_i.py` (comparison), `controls_i.py`, `soft_i.py`, `misc_i.py` (read-off rule, second route, degrees), `cost_i.py`, `cost_i2.py`, `cost_i3.py`; outputs `*.out`. Run with `PYTHONPATH=../exact/site`; the comparison takes about 1 s.
