# IDENT-B: the f3b data are the Lean density `bSharp`

Lean side: `SetEF3bSharpDefs.lean`, `SetEF3bSharpTable.lean` and the label tables, origin/he6 876a3bb3. Data: `m3/exact/at/f3b.json`, md5 50ad5796fb94a251f9a359975fe53163.
Marks: [C] exact computation, [H] by hand, [S] estimate. Nothing was run in Lean. I did not build the data file. I read the builder's transcription `leandef_b.py` beforehand, but my programs do not use it.

## 1. Verdict

**The data sum is 4 · `bSharp` d α, exactly, for all d and all α, term by term for all 20 terms** [C]. All 36 atoms are used and have a relation. There is no mismatch.

- 4 = `scale` of the file. With `Data.dens` as for f3g (no division by `scale`): `Data.dens = 4 · bSharp`.
- The family constant is `setEConst d / 2` (1/6144 at d = 4). It is neither in the data nor in `bSharp`; the Lean file mentions it in words only.
- `bScale` (1/16, 1/2, 1/2, 1/32 for D, E, BE, DE) is part of the Lean term and is included in the comparison.
- 56 altered inputs (50 on the data, 6 on the Lean side): all rejected.
- This proves the identity of data and definition. It does not test the definition, the insertion table `bDelLabels`, or the scaleless labels at d ≠ 4.

**The points asked for** [C]:

- *Omitted forests.* The numerators of BD, ABD, BDE and ABDE are identically 0, both the leading rows and the insertion parts.
- *Insertion.* `bIns` of BE evaluates to 0. The zeros that the definition sets by hand are true zeros: `bDel` has weight at most 3 in c22, c23, c33 (P needs 4), and `bOpD` of `bDel` is 0, hence also DE.
- *Order of D and E.* In Lean and in the data, **D comes first and E acts on the term of D**: `bOpE (bOpD …)`. The opposite order gives a different polynomial (2586 terms against 372), and is rejected as a control. If "D after E" was meant as an order of execution, that wording is wrong.

## 2. Term table

`bNum`: 909 labels (788 + 121), 53715 terms, 6941 monomials without d, degree 10. `bDel`: 113 labels, 2044 terms, 325 monomials, degree 8. "Integers" counts the nonzero coefficients in the data.

| data term | Lean | sign | bScale | monomials | integers | degree in d |
|---|---|---|---|---|---|---|
| 1 | one, false | + | 1 | 6080 | 47311 | 10 |
| P | p, false | − | 1 | 4 | 40 | 10 |
| B | b, false | − | 1 | 64 | 600 | 10 |
| A | one, true: leading row | − | 1 | 1214 | 10086 | 10 |
| A:os | one, true: Δ(f/V + ρ), on-shell | − | 1 | 1950 | 13572 | 10 |
| A:fw | one, true: −Δ f/V, exp(−α2) | − | 1 | 650 | 4740 | 10 |
| PA | p, true: leading row | + | 1 | 2 | 21 | 10 |
| BA | b, true: leading row | + | 1 | 15 | 146 | 10 |
| BA:os | b, true: Δ(f/V + ρ) | + | 1 | 24 | 193 | 10 |
| BA:fw | b, true: −Δ f/V | + | 1 | 8 | 67 | 10 |
| D | d, false | − | 1/16 | 444 | 2254 | 7 |
| AD | d, true: leading row | + | 1/16 | 148 | 842 | 7 |
| E | e, false | − | 1/2 | 252 | 1488 | 9 |
| AE | e, true: leading row | + | 1/2 | 84 | 549 | 9 |
| AE:os | e, true: Δ(f/V + ρ) | + | 1/2 | 198 | 1050 | 8 |
| AE:fw | e, true: −Δ f/V | + | 1/2 | 66 | 372 | 8 |
| BE | be, false | + | 1/2 | 18 | 150 | 9 |
| ABE | be, true: leading row | − | 1/2 | 6 | 54 | 9 |
| DE | de, false | + | 1/32 | 126 | 600 | 7 |
| ADE | de, true: leading row | − | 1/32 | 42 | 228 | 7 |

Insertion parts that vanish and are absent from the data: PA, AD, ABE, ADE. U and exponent agree for every term.

## 3. Relations

Block variables of `bPt S a`: z, w, p, q, y, u, x. Write x' = 1 − x.

- **Term 1.** t0 = 2(p + y²w), t1 = 2yw, t2 = 2x'yw, t3 = 2w, t4 = 2x'w, t5 = 2(u + x'²w), t6 = q − yz, t7 = z, t8 = x'(1 − z).
- **Term 1 in Lean's ten variables** (loop basis k1, k2, k' = p − k2 − k3, the momentum of line 6): s1 = t6, s2 = t7, s3 = 1 − t7 − t8; with r00 = t0, r01 = −t1, r02 = t2, r11 = t3, r12 = −t4, r22 = t5: 2c11 = r00, 2c12 = r01, 2c13 = −(r01 + r02), 2c22 = r11, 2c23 = −(r11 + r12), 2c33 = r11 + 2r12 + r22. Data term 1 = 4 · `bNum` at these relations [C].
- **A, D, AD.** t9 = 2(p + y²w), t10 = 2yw, t11 = 2w, t12 = q − yz, t13 = z, t14 = x', t15 = 2u; in A also t34 = 2x'w, t35 = 2x'yw, t36 = x'(1 − z).
- **P** (z = y = 0): t17 = 2w, t18 = 2x'w, t19 = 2(u + x'²w), t20 = q. **PA:** t37 = 2w, t38 = 2x'w, t15 = 2u, t20 = q.
- **B:** t25 = 2p, t26 = 2w, t27 = 2x'w, t28 = 2(u + x'²w), t31 = z, t33 = x'(1 − z). **BA:** t25, t41 = 2w, t42 = z, t43 = 2x'w, t44 = x'(1 − z), t14, t15.
- **E, BE, DE and with A:** t25 = 2p, t41 = 2w, t42 = z, t55 = q, t14 = x', t15 = 2u.
- **Mass shapes:** f/V = f · t15, with x = 1 − t14 in f and ρ. Same f and ρ as in f3g.

**Eleven of the twenty terms are renamed parts of another term** [C, `filt_b.py`], up to the sign:

| term | part of |
|---|---|
| A | term 1, first power of t5 |
| P | term 1, weight 5 in t3, t4, t5 |
| B | term 1, third power of t0 |
| PA; BA | P, first power of t19; B, first power of t28 |
| BA:os; BA:fw | A:os; A:fw, third power of t9 |
| AD, AE, ABE, ADE | D, E, BE, DE, first power of t15 |

So only term 1, Δ, and the rows of D, E, BE, DE need a computation.

**Hard row of D in closed form** [C]. The coefficient of z q² at z = w = p = q = y = 0 is
−1024 (d − 1)(d − 2) [(d − 2) x³ − (d² − 4) u x + 4(d − 2) u − 4x].

**Soft letters.** `bBlk bNum`, its p³ part, the D term and `bBlk bDel` all vanish at z = w = 0, so E takes the true leading coefficient [C]. For D the lowest soft order of `bBlk bNum` is 3 (with weights 1 for z, q, y and 2 for w, p), the same as that of E[D3 D4 D5] [C].

There is no symmetry of the label table to use, unlike f3g and f3i.

## 4. Controls

`controls_b.py`: the unchanged file is accepted, all 56 altered runs are rejected in the expected terms.

- Data: one integer + 1 and one exponent piece dropped, in each of the 20 terms; wrong U; wrong sign; 8 atoms with one coefficient + 1.
- Lean side: E before D; d·w dropped in the row of E; ρ dropped; `bScale` of D wrong; insertion of B dropped; line 6 still tied to k2 after contraction of A.

Second route [C]: the mean of the expanded integrand in the basis k1, k2, k3 equals `bNum` from the `gOp` recursion, coefficient by coefficient. Both read the same label tables.

## 5. Degrees in d and cost

Cost model of IDENT-G.md, in steps; one f3h check = 0.26 M.

| identity | degree in d | d symbolic | at one integer d | interpolation |
|---|---|---|---|---|
| expansion of the labels | 5 | 0.40 M in 6 checks of 0.02 to 0.10 M | 0.10 M | 6 nodes: 0.60 M |
| mean, by multidegree | 10; per component 3 to 10 | 3.73 M in 136 components, largest 0.14 M | 0.60 M | 11 nodes: 6.6 M; 13 nodes: 7.8 M |
| Δ: expansion and mean | 4 and 8 | 0.15 M | 0.03 M | 9 nodes: 0.27 M |
| row of E (z¹w⁰) | 8 | 0.06 M | – | – |
| row of D (z q²) | 4 | 0.02 M | – | – |

The bound for the degree of `bNum` that follows from the labels is 12 (`bDel`: 9). Symbolic d is cheaper everywhere, as for f3g and f3i.

**Choice of basis.**

| basis | mean | table | extra |
|---|---|---|---|
| k1, k2, k3 (Lean) | 4.56 M | 53715 integers, not the data | substitution into the data |
| k1, k2, k2 + k3 | 3.55 M | 44978 integers, not the data | `gPhi_gE` and a substitution |
| **k1, k2, p − k2 − k3 (data)** | 3.73 M | **47311 integers, the data of term 1 itself** | shift lemma G0, shared with f3g |

**Avoid the full `bBlk bNum`.** It costs 2.46 M steps and has 52775 terms. It is not needed: term 1 goes through `aeval_bBlk` (already proved), the rest through truncated parts.

## 6. Lemmas

| # | statement | size | method |
|---|---|---|---|
| B0 | shift lemma, as G0 | general | shared with f3g |
| B1 | integrand of `bNum` in the data basis = table R | 8120 terms, 1779 monomials | 6 kernel checks, one power of d each |
| B2 | `gE` R_n = T_n per multidegree, T = data of term 1 | 47311 integers | about 25 kernel checks, d symbolic |
| B3 | term 1: point values, U, exponent | 9 relations | **mostly proved:** `gPt_eq_bPsi`, `aeval_bBlk`, `bU_one`, `bE_one`; left: the t-relations in block variables, by `ring` |
| B4 | top parts: a letter on `bBlk N` is a filtered part of T (A, P, B), and again for PA, BA | 1214, 4, 64, 2, 15 monomials | general top-part lemma, then a filter of the table |
| B5 | `bDel` = table Δ | 113 labels, 2044 terms | 1 kernel check, 0.15 M |
| B6 | Δ·(f/V + ρ) and Δ·f/V = data A:os, A:fw; p³ parts = BA:os, BA:fw | 13572 and 4740 integers | 1 to 2 kernel checks (`oMul`), then a filter |
| B7 | row of E: z¹w⁰ of `bBlk N` from the monomials without c12, c13, c22, c23 and with s2 at most to the first power | 368 terms (Δ: 51) | general truncation lemma, 1 kernel check of 0.06 M |
| B8 | row of D = the closed form of section 3 | 16 terms | 1 small check, 0.02 M |
| B9 | E[D3 D4 D5] = table | 132 terms | shared with f3g: the same Lean polynomial [C] |
| B10 | D, E, BE, DE, AE:os, AE:fw = data; the `A` versions by a filter | 2254, 1488, 150, 600, 1050, 372 integers | small checks, `ring` |
| B11 | `bIns .be` = 0 | no monomial of the p³ part of `bDel` has z¹w⁰ | decidable on the table |
| B12 | U and exponents of the other 13 forests | at most 19 and 44 terms | `field_simp; ring`; from the block formulas `bU`, `bEO`, `bEA` |
| B13 | evaluator `Data.tval` | general | shared |
| B14 | assembly `Data.dens = 4 · bSharp` | – | `bSharp`, `bPair` |

About 37 kernel checks, none above one f3h check, about 4.5 M steps in total, that is 17 to 18 f3h checks [S].

- **Digits:** in term 1 the largest exponent is 7 in the data basis; in block variables it is 12 (z). Both are below 16. Block variables use digits 0 to 6.
- **Fit to `fhNum_block`:** good. `bPsi` is the list `hB`, and `gPt_eq_bPsi` is `gPt_fh`. For term 1 the data basis replaces the substitution.
- The omitted forests need no lemma, since `bSharp` does not contain them.

## 7. The three families together

| lemma | f3g | f3b | f3i | build once |
|---|---|---|---|---|
| evaluator `Data.tval` of a term from a packed polynomial | G13 | B13 | I12 | yes |
| expansion, one power of d per check | G1 | B1 | I1 | yes, `eExpand` with the coefficient list as argument |
| mean by multidegree, d symbolic: `gE` respects the splitting, sum of the components | G2 | B2 | I2 | yes, on top of `gE_monomial_hom`, `eMean_sound` |
| shift lemma | G0 | B0 | not needed | yes |
| linear change of loop momenta (`gPhi_gE`, exists) | G1 | B1 | not needed for the mean | exists |
| symmetry by a permutation of loop momenta | k0 ↔ k1 | none | k2 ↔ k3 | yes, once for a general permutation |
| top part = filter of a packed table | G5, G7 | B4 | I6, I7 | yes |
| substitution of a point (`hSub` with the list as argument) | G6, G8 | B6, B7 | I8, I10 | yes |
| mass shapes f, ρ and products with Δ | G10 | B6 | none | yes, for f3g and f3b |
| table of E[D3 D4 D6] (f3g) = E[D3 D4 D5] (f3b) | G11 | B9 | none | yes, the identical polynomial [C] |
| soft row of first order | none | B7 | I9, I10 | the truncation lemma, yes |

**Shared data between f3g and f3b** [C, `link.py`]: the numerators of D and of AD are the same polynomials in both families, after renaming the atoms (e00, e01, e11, f0, f1, q, y → t11, t10, t9, t13, t12, t15, t14) and with the sign of t13 reversed. The same holds for P and for PA (sign of t20 reversed, overall sign −1). The insertions Δ, term 1 and the A terms are different. The densities are not the same, because the powers ν sit on different lines.

**Sizes.**

| | f3i | f3b | f3g |
|---|---|---|---|
| integers of term 1 | 98975 | 47311 | 53161 |
| mean, steps | 10.2 M; 5.9 M with symmetry | 3.7 M | 4.3 M; 2.4 M with symmetry |
| checks of the mean | 27 with symmetry | 25 | 17 with symmetry |
| largest component | 0.22 M | 0.14 M | 0.15 M |
| shift lemma, insertion | no, no | yes, yes | yes, yes |
| soft letters | C | D, E, DE | D |
| point relations already in Lean | no | yes, for term 1 | no |

**Recommended order: f3i, f3b, f3g.**

1. *f3i* needs the fewest new lemmas: evaluator, expansion, mean by multidegree, filter, one small substitution. No shift, no insertion, and data term 1 is `iNum` read off. It fixes the common pipeline. Its computation is the largest, but no single check is larger than an f3h check. Start with a single multidegree component as a test of the real memory, before anything else.
2. *f3b* adds the shift lemma, Δ with the mass shapes, and D, E. Its point relations are already proved for term 1.
3. *f3g* then has almost everything: G0, G10, G11 and the P numerators come from f3b, the symmetry lemma from f3i. New are its own tables T and Δ and the relations.

If the symmetry lemma turns out to be awkward, f3b can go first: it needs none, and its largest component is the smallest of the three.

## 8. Files

In `m3/ident/`: `lnum_b.py` (Lean polynomials), `ident_b.py` (comparison), `controls_b.py`, `misc_b.py` (vanishing forests, orders, term 1), `filt_b.py`, `link.py` (shared terms), `cost_b.py`, `cost_b2.py`; outputs `*.out`. Run with `PYTHONPATH=../exact/site`; the comparison takes about 1 s.
