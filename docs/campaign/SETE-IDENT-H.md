# IDENT-H: the Lean density `fhSharp` of f3h, exactly, and a comparison program for the data

Lean side: `SetEF3hSharpDefs`, `SetEF3hSharpTable`, `SetEF3hNumEq`, `SetEF3hSharpLift`, origin/he6 05476874. The f3h data file of he6 is not here yet.
Marks: [C] exact computation, [H] by hand, [S] estimate. Nothing was run in Lean.

## 1. Results

1. **Lean side complete** [C]. All 16 terms of `fhSharp` are exact polynomials in block variables, with d as a variable. They fall into 9 classes (U, exponent).
2. **`fhSharp` = the scan representation hs.py, exactly over Q(d)**, in all 9 classes [C]. Before, this was known mod p only. It is an independent check of the definition: hs.py was built from its own traces and letters.
3. **`fhNum_block` confirmed independently for all d** [C]: my `gOp` transcription of `fhNum`, put into block variables, equals (d − 2) times the table `fhTabN` after the outer mean, 6940 terms.
4. **The comparison program `cmp_h.py` is ready.** It accepts any atoms and any splitting of terms. It passes on three test files made from the Lean side, and rejects all 31 altered inputs that must fail.
5. **Order −1 and order 0 are both covered**, because the comparison is an equality of functions, not of leading parts. Section 5 says where the order −1 occurs.

## 2. Definition in block variables

Classes (m1, m2), one letter per self-energy block (block 1 = lines 1, 4; block 2 = lines 2, 5):

| m | meaning | exponent of the block | δ in b |
|---|---|---|---|
| K | not contracted | e²/(a + e) | yes |
| F | contracted, on shell (`p` = true) | e²/(a + e) | no |
| S | contracted, sharp (`p` = false) | a | no |

- w = 1/(a + e), x = e/(a + e), δ = ae/(a + e), for (a, e) = (α1, α4) and (α2, α5). Relation: **w δ = x(1 − x)**.
- b = α3 + sum of δ over the K blocks; r = 1/(α0 + b), y = b r.
- U = (α1 + α4)(α2 + α5)(α0 + b); exponent = b²/(α0 + b) + the two block parts.
- Prefactor ∏ α^(ν−1), ν = (1,1,1,4,2,2).
- **Outer mean:** M(i,j) = mean of D0^i D3^j, a polynomial in r, y, d. M(0,1) = 2y − y² + d r/2, M(1,0) = −y² + d r/2. 17 pairs (i, j) occur; together 688 terms, at most 105 each, degree i + j in d.

**Relation to the ten Lean variables** (s = y_i, c = r_ij/2), class KK [C; `gPt_fh` in Lean]:

| variable | value |
|---|---|
| s1; s2; s3 | y; x1(1 − y); x2(1 − y) |
| 2c11; 2c12; 2c13 | r; −x1 r; −x2 r |
| 2c22; 2c23; 2c33 | w1 + x1² r; x1 x2 r; w2 + x2² r |

**Constants.** 1/∏Γ(ν) = 1/6 is not in `fhSharp`. The family constant is `setEConst d / 6`, that is 1/18432 at d = 4. The factor d − 2 of the tables is inside `fhSharp` (in `fhShape`).

## 3. The 16 terms

Entries: monomials without d / terms with d, after the outer mean, factor d − 2 included. In brackets the same before the outer mean (D0, D3 as symbols).

| term | sign | class: size |
|---|---|---|
| 1 | + | KK: 945 / 6940 [496 / 2774] |
| A | − | FK: 460 / 2968 [265 / 1402]; SK: 238 / 1837 [126 / 792] |
| B | − | KF, KS: as A, mirrored |
| AB | + | FF: 175 / 976 [200 / 940]; FS, SF: 110 / 721 [60 / 349]; SS: 52 / 423 [24 / 172] |
| C | − | FF: 390 / 2136 [97 / 478] |
| CA | + | FF: 220 / 1278 [65 / 325]; SF: 136 / 829 [28 / 156] |
| CB | + | FF, FS: as CA, mirrored |
| CAB | − | FF: 200 / 1134 [75 / 362]; FS, SF: 80 / 513 [20 / 115]; SS: 28 / 197 [4 / 26] |
| D (= D − BD) | − | KF: 104 / 460 [24 / 96]; KS: 52 / 256 [12 / 54] |
| CD | + | FF: 160 / 754 [32 / 136]; FS: 80 / 417 [16 / 76] |
| AD, CAD | +, − | FF: 36 / 144; FS: 18 / 81; **they cancel** (`fhSoft_eq`) |
| E, CE, BE, CBE | as D, CD, AD, CAD | mirrored; BE and CBE cancel |

26 pieces (term, class) remain after the cancellation. Sum by class:

| class | after the outer mean | before | degree in d |
|---|---|---|---|
| KK | 945 / 6940 | 496 / 2774 | 9 |
| FK, KF | 472 / 3006 | 273 / 1429 | 9 |
| SK, KS | 232 / 1812 | 122 / 776 | 9 |
| FF | 308 / 1797 | 212 / 1019 | 8 |
| SF, FS | 136 / 882 | 62 / 365 | 9 |
| SS | 44 / 372 | 20 / 146 | 9 |

**Symmetry 1 ↔ 2** (α1 ↔ α2, α4 ↔ α5, `fhSwap`): `fhNum`, `fhTabN`, `fhTabAB` and `fhSharp` are exactly symmetric [C]. Six classes remain to be checked: KK, FK, SK, FF, SF, SS.

**The C letter and its Taylor step** [C]

- `fhMomC` keeps the orders 2i + j ≤ 2 (D0 counts 2, D3 counts 1) after the expansion of exp(−δ D3).
- The quadratic term δ²/2 is never used: no row of the three tables has i = j = 0. Leaving it out changes nothing. The linear term is needed.
- Each of C, CA, CB and most of CAB contains D3, D3² and (in FF) D0. **In the sum C − CA − CB + CAB only D3² remains, in every class and for every d.** This is the statement of `SetEF3hRepair` at d = 4, now for all d. The sum has 57 / 289, 18 / 103, 18 / 103 and 4 / 26 entries in FF, FS, SF, SS.

## 4. Independent check against hs.py

Objects `m3/exact/hx/hobj_true.pkl` (from `hxobj.py`, md5 169d021c9c1db61497c984089d7ffaab), compared before the outer mean, modulo w δ = x(1 − x). Program `hs_h.py`, output `hs_h.out` [C].

| comparison | result |
|---|---|
| `fhSharp` = hs "all" | equal in 9 of 9 classes, no factor |
| term 1 = hs "bare" | equal |
| 1 − A − B + AB = hs "uv" | equal in 9 classes |
| without D, CD, AD, CAD = hs "noD" | equal in 9 classes |
| without the nested soft terms CD, CAD, CE, CBE, against hs "noCD" | **different** in FF, FS, SF, SS |

The last line is no error in the total. hs.py applies D also to the sharp part of A, he6 does not. The difference has only the power D3¹, which T_C leaves unchanged, so it cancels against the nested term in either version. A comparison must therefore use the full sum, not single soft terms.

Controls that must differ, and do: wrong insertion coefficient, C missing, BE missing, A scaled by 8/7.

*Limits.* The two sides share the same certificate labels and scaleless labels for term 1. The traces of the insertions and the letters are separate programs.

## 5. Where order −1 occurs

`ray_h.py`, exact, on 7 of the 10 rays where the earlier exact ray test found a piece of order −1; the other 3 are mirror images [C]. Orders of the functions, classes merged by the leading exponent:

| ray u_C = (−2,0,0,−1,0,0) | order |
|---|---|
| each single term | −1 (class SS of AB and CAB: 0) |
| 1 − A − B + AB | 0 |
| C − CA − CB + CAB | 0 |
| (1 − A − B + AB) minus the C sum | ≥ 1 |
| D with CD; E with CE | ≥ 1 |
| `fhSharp` | ≥ 1 |

- **The order −1 cancels inside {1, A, B, AB} alone, inside the four C terms alone, and inside {D, CD}, {E, CE}. Only order 0 needs C.** The sentence in REPORT-EXACT.md that the order −1 part of the unsubtracted term cancels only against the C terms should be corrected.
- On the other 6 rays tested every single term, as a function, has order ≥ 1. The order −1 found there belongs to single monomials of that representation.
- So for the theorem at order −1 the groups on u_C can be kept small. Whether single monomials of he6's file have order −1 on more rays depends on their atoms.

## 6. The comparison program

`python3 cmp_h.py FILE [scale]`, about 1 s. FILE is a json with the keys `P`, `atoms`, `nu`, `terms` (as f3i.json), or a Lean file with `def … : Data := ⟨…⟩`.

- **Method.** In each class the coordinates α1 + α4, x1, α2 + α5, x2, α0 + b, y make all six α polynomials (a birational change). Every atom N/P becomes a quotient of polynomials, and the class sums are compared as rational functions with d as a variable. No sampling.
- **Tolerant to** the choice of atoms, the splitting and the order of terms, common scale, another `nu` (the difference is multiplied in).
- **Strict:** U and exponent of every data term must be those of one of the nine classes, as functions of α. Otherwise the term is reported as UNKNOWN CLASS and the file is rejected.
- **Output:** equality per class; for each data term, whether it is a single Lean piece or a natural group (A + E, B + D, C sum, AB − C sum, …); the scale. If the file has no scale, it is read off in class KK and then used in all others.
- *Restriction:* a file whose terms have a U different from the nine by a constant or a monomial would be rejected and must be looked at by hand. The Lean parser expects one literal, not a list put together from several definitions.

**Tests** (`gen_h.py`):

| file | content | result |
|---|---|---|
| test_h1.json | 26 terms, one per piece, 14 block atoms, scale 2 | accepted, all 26 terms identified |
| test_h2.lean | 10 terms, term 1 in r_ij and y_i (2098 monomials), FF split at random with different atoms, scale 4 not given | accepted, scale found |
| test_h3.json | ν = (1,1,1,3,2,2), the missing α3 as an atom | accepted |

2 is the smallest scale with integer coefficients in block atoms.

**Controls** (`controls_h.py`, 41 runs):

- Accepted, as they should be: unchanged; permuted; a term added and subtracted.
- 31 altered inputs or demands, all rejected: integers, missing terms, signs, exponents, U, atoms, `nu`, scale.
- 7 wrong Lean sides: 6 rejected; "quadratic Taylor term dropped" is accepted, since that term is never used (section 3).

## 7. Lemmas for Lean

| # | statement | size | status |
|---|---|---|---|
| H1 | `fhNum` at `gPt` = (d − 2) · `fhTabN` with `fhMom` | 12 kernel checks, 50 s and 6.8 GB each (he6 status) | **proved** (`fhNum_block`) |
| H2 | `fhBare` = term 1 in block variables | – | **proved** (`fhBare_eq_termUv`) |
| H3 | AD and CAD cancel | – | **proved** (`fhTermCAD_eq`, `fhSoft_eq`) |
| H4 | U and exponent of the class KK | – | **proved** (`gU_fh`, `gF_fh`, `fhBare_shape`) |
| H5 | `fhSharp` as `fhBare` minus the rest | – | **proved** (`fhSharp_eq_first`) |
| H6 | U and exponent of the data = `fhU`, `fhE` for the nine classes | small rational identities | open; `field_simp; ring` |
| H7 | data atoms = block variables (w, x, r, y, δ) in each class | about 8 per class | open; as `gPt_fh` |
| H8 | the 17 moments M(i,j) as polynomials in r, y, d | 688 terms, the largest 105 | open; from `fhMomA`. For fixed n the packed form `hMom` exists |
| H9 | no table row has i = j = 0, so `fhMomC` = truncation plus the linear Taylor term | 557 rows | open; `decide` |
| H10 | class numerators = data, for six classes | 14809 terms after the mean; largest KK 6940, FK 3006 | open; d symbolic, one check per class or per (i, j) |
| H11 | the other three classes by `fhSwap` | – | open; symmetry of `fhTabN` and `fhTabAB` as lists, `decide` |
| H12 | evaluator `Data.tval` | – | shared with f3g, f3b, f3i |
| H13 | assembly: `Data.dens` = scale · `fhSharp` | – | open |

- **No new Gaussian mean over three loops is needed**, since H1 is proved. This makes f3h the cheapest of the four families.
- *Advice for the data:* use the block atoms w, x, r, y, δ also for term 1. If term 1 is written in r_ij, y_i (2098 monomials), a table of `fhNum` itself is needed. H1 gives only its block form, so another substitution check comes on top.
- H10 is easiest before the outer mean: compare the coefficients of M(i,j), at most 496 monomials per class, if the data keep the products of moments together. Otherwise use H8 and compare after the mean.
- Degree in d: at most 9 after the mean, and the class numerators contain the factor (d − 2).

## 8. Files

In `m3/ident/`: `lnum_h.py` (`fhNum`, tables), `lean_h.py` (the 16 terms), `hs_h.py` (against hs.py), `ray_h.py` (orders), `cmp_h.py` (comparison), `gen_h.py`, `controls_h.py`, `test_h1.json`, `test_h2.lean`, `test_h3.json`; outputs `*.out`. Run with `PYTHONPATH=../exact/site`.

## Comparison with the data file of he6 (f3h.json, he6-scheme-notes f3b0b1e3)

Exact, d symbolic: (d - 2) * Data.dens d alpha = 2 * fhSharp d alpha, in all 9 classes. As stated in its README, Data.dens = 2 * fhSharp is false: the ratio Data.dens / fhSharp is 2/(d - 2) in every class (1 at d = 4). The tables `fhTabN` leave out the factor d - 2, which `fhTermUv` and the soft terms restore, and the file leaves it out too. Controls: 42 of 42 altered copies rejected (coefficients, signs, terms left out, every atom, the scale). Programs: conv_h.py, cmp_h.py.
