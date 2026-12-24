# IDENT-G: the published f3g data are the Lean density

Lean source: origin/he6 at 876a3bb (`SetEF3gSharpDefs`, `SetEF3gSharpTable`, `SetEGaussLift`, `SetEGaussRun`, `SetEThmRDefs`). Data: `m3/exact/at/f3g.json`, md5 cfbf7804ae5ba7d23c906a934475135b.
[C] = exact computation, [H] = by hand, [S] = estimate or suspicion.

## 1. Verdict

For every complex d and all positive α:

    Data.dens d α = 4 · fgSharp d α                                                        [C, exact, not mod p]

- Nothing fails to match: 10 of 10 terms, 44 of 44 atoms, all exponents, all U.
- The constant 4 is the `scale` field and nothing else. 1/∏Γ(ν_i) = 1/2 and `setEConst d` are in neither side. The family density is `setEConst d / 2 · fgSharp d = setEConst d / 8 · Data.dens d`. At d = 4 that is 1/6144 · fgSharp = 1/24576 · Data.dens.
- The parameter powers ∏α_i^(ν_i − 1) are the same factor on both sides, ν = (1,1,1,2,3,2,2).
- What is exact: Lean's `gOp`/`gOpPow` recursion was transcribed literally and run over Z[s,c,d] on the Lean tables (882 + 127 + 114 labels), with d a variable. The data were built by another method (Stein recursion on collected momenta), so the two sides do not share the Gaussian step.
- What is not covered: the transcription Lean → Python is mine and was read, not checked by Lean. No Lean was run. The relation of the label tables to a trace is outside this statement.

## 2. Term table

"mon" = numerator monomials in the JSON; "core" = terms of the common polynomial in the core symbols and d. Every line: U equal, exponent equal, numerator equal [C].

| data term | Lean expression | sign | U | exponent | mon | core |
|---|---|---|---|---|---|---|
| 1 | `aeval (fgPt .one) fgNum` | + | U_G | F_G/U_G | 6626 | 53161 |
| P | `aeval (fgPt .p) (comp fgWtP 5 fgNum)` | − | U_P·U_03 | a1 + a2 + a3²/U_03 | 4 | 40 |
| Q | `aeval (fgPt .q) (comp fgWtQ 5 fgNum)` | − | U_Q·U_16 | a0 + a2 + a6²/U_16 | 8 | 40 |
| A | `fgLead .a` | − | U_A·U_2 | a2 + F_2/U_2 | 1311 | 8464 |
| A:os | `Δ·(u f + ρ)` | − | U_A·U_2 | a5²/U_A + F_2/U_2 = `fgEX .d` | 2094 | 15030 |
| A:fw | `−u f Δ` | − | U_A·U_2 | a2 + F_2/U_2 | 698 | 5240 |
| PA | `fgLead .pa` | + | U_A·U_146·U_03 | a1 + a2 + a3²/U_03 | 2 | 21 |
| QA | `fgLead .qa` | + | U_A·U_034·U_16 | a0 + a2 + a6²/U_16 | 2 | 21 |
| D | `aeval (fgPt .d) fgNumD` | − | U_A·U_2 | a5²/U_A + F_2/U_2 | 444 | 2254 |
| AD | `fgLead .ad` | + | U_A·U_2 | a2 + F_2/U_2 | 148 | 842 |

- Each JSON numerator is 4 · sign · (Lean expression).
- The Lean term `fgTerm .a` is the sum of three data terms: A:os (first line of `fgNumX .a`), and A + A:fw (second line).
- U_A = a2+a5, U_03 = a0+a3, U_16 = a1+a6, U_146 = a1+a4+a6, U_034 = a0+a3+a4. U_2, F_2: the two-loop graph of the lines 0,1,3,4,6. The power is U^(−d/2) in all terms.

## 3. The exact proof

Per forest: choose core symbols, write (φ) Lean's ten variables and (ψ) the data atoms as polynomials in the core symbols, then compare two polynomials in the core symbols and d. α enters only in the values of the core symbols.

### Relations

Below, r.., m.. are the JSON atoms (signs as in the JSON); y = a2/U_A, q = 1/U_A, x = 1 − y = a5/U_A.

**Term 1** (new loop momentum k5 = k0+k1+k2−p in place of k2); φ:

    s1 = −m0                    c11 = r00/2                 c22 = r11/2          c12 = −r01/2
    s2 =  m1                    c13 = −(r02+r00−r01)/2      c23 = −(r12+r11−r01)/2
    s3 = 1 + m0 − m1 − m2       c33 = (r22+r00+r11−2r01+2r02+2r12)/2

  ψ: u0 = r00 − r01, u1 = r11 − r01. These are the only extra atoms (14 of the 6626 monomials).

**P**: s1 = −P.m0, s2 = s3 = c12 = c13 = 0, c22 = P.r11/2, c23 = −(P.r12+P.r11)/2, c33 = (P.r22+P.r11+2 P.r12)/2, c11 = 1/(2U_03) (drops out).
**Q**: the mirror image, s2 = Q.m1; ψ: Q.u0 = Q.r00 (the same function twice in the JSON; this joins 8 monomials into 4).
**A, A:os, A:fw, AD** (point `fgPt .a`): s1 = −f0, s2 = f1, c11 = e00/2, c12 = −e01/2, c22 = e11/2, c13 = c23 = 0, u = q.
  - `fgShift` is then polynomial in these and y.
  - ψ: A.r00 = e00, A.r01 = e01, A.r11 = e11, A.m0 = f0, A.m1 = f1, A.r22 = q, **A.r02 = −y(e00−e01), A.r12 = −y(e11−e01), A.m2 = y(1+f0−f1)**.
**D** (point `fgPt .d`): the same with s3 = x = 1 − y and c33 = q/2.
**PA**: s1 = −PA.m0, s2 = 0, c22 = PA.r11/2 with PA.r11 = 1/U_146; ψ: PA.r22 = q, **PA.r12 = −y·PA.r11**. **QA**: mirror image, QA.r02 = −y·QA.r00.

Size of these identities: linear relations among numerators over one common U (at most 20 monomials of degree 3), or a product of two fractions (y times a U_2-atom). None needs more than `field_simp; ring` [H].
No determinant relation (r00·r11 − r01² etc.) is used anywhere.

### Run

    cd m3/ident; PYTHONPATH=../exact/site python3 lnum.py && PYTHONPATH=../exact/site python3 ident.py       (5 s, 0.6 GB; 1 s)

`ident.out`: ALL True, 10 terms covered.
Controls (`controls.out`): 24 altered files, all rejected, the unchanged one accepted: one integer +1 in each of the 10 terms, 4 dropped exponent pieces, a wrong U, the sign of D, and 8 atom numerators. For atom m2 the program stopped with an error, because no sign fits the relation for s3; the other 23 were reported as False.

## 4. Path for a Lean proof

### How it was done before

- **f3h, term 1**: `SetEF3hNum` (check and soundness), `SetEF3hNumChk` (12 kernel checks), `SetEF3hNumEq` (`fhNum_block`). Chain at one integer d = n: `eExpand` (labels → scalar products), `hMean` (Gaussian mean), `hSub` (block variables), compare; then interpolation in d. "About 7 GB each" according to the file header. This is already proved on he6.
- **f3a, f3c, f3d**: only degree bounds and top parts are checked (`eBound`, `eTop` with `eTop_sound`), modulo variables that vanish on the block. This is the form needed for P and Q.
- General and reusable: `gE_gScal` (`fgNum` is `gE` of the integrand), `gPhi_gE`, `gPhi_gScal` (linear change of loop momenta), `gE_monomial_hom` (multidegree is preserved), `eExpand_sound`, `eMean_sound`, `eTop_sound`, `hSub_sound`, `aeval_gDim`.

### Copying f3h does not scale

Cost model [C for the counts, S for the memory]: I counted cells and merges of `eRun` for the f3h check and for f3g (`cost.py`, `cost2.py`, `cost3.py`).

| step | steps |
|---|---|
| one f3h check (d = 5), the right side `hRhs` not counted | 0.26 M |
| f3g mean at one d, everything at once | 1.6 M, i.e. about 6 f3h checks; needs 11 values of d |
| f3g mean, d symbolic, everything at once | 9.8 M |
| **f3g mean, d symbolic, by multidegree in (k0,k1,k5)** | 4.3 M in 147 components, the largest 0.15 M |
| the same with the symmetry k0 ↔ k1 | 2.4 M in 81 components; 17 checks of at most 0.15 M |
| f3g expansion, one coefficient of d^j at a time | 0.04 to 0.13 M each, 6 checks |

Keeping d symbolic and splitting by multidegree is the decisive point: `gE` preserves the multidegree, so each component is a separate small check, and no interpolation is needed.

### Lemmas

| # | statement | size | method |
|---|---|---|---|
| G0 | shift lemma: s_a → s_a + w_a after `gE` equals u_a → u_a − w_a, q_ab → q_ab + w_a u_b + w_b u_a − w_a w_b before it | general, no data; about the length of `gPhi_gInU`/`gPhi_gE` | by hand, induction as for `gPhi_gE`. Checked on fgNum [C] |
| G1 | integrand of `fgNum` in the basis (k0,k1,k5) = table R | R: 9715 terms, 2060 monomials without d | 6 kernel checks (coefficient of d^j, j = 0..5), `eExpand` |
| G2 | `gE` R_n = T_n for each multidegree n | T: 53161 integers in total, the largest component 1260 terms | about 17 kernel checks with the symmetry, about 29 without; `eMean` with `ks = []` |
| G3 | numerator of data term 1 = 4 T, with r = 2c, signs, u0, u1 | 6626 monomials; only 14 are expanded | 1 kernel check, or read T_n directly from the data in G2 (no second table) |
| G4 | values: `gPt` at α = the relations for term 1 | 9 + 2 identities | `field_simp; ring`, as `gPt_fh` |
| G5 | P: `eTop` with ω = (0,1,1), N = 10, ks = [1,2,4,5]; result q_P | q_P: 124 terms; mean 0.21 M steps, plus the expansion | 1 kernel check (`eTop_sound`). It repeats the expansion: at most 0.59 M steps more, less with the truncation (not measured). Cheaper: filter the part of weight 10 from T; this needs a short lemma that the change of basis keeps the top part. Q: by symmetry or a second check |
| G6 | q_P at the point = data P (4 monomials); lead of q_P = data PA (2) | 40 and 21 terms | 1 small kernel check each (`hSub`), or `ring` |
| G7 | c33 occurs in `fgNum` only to the first power, so `fgRow` = ∂/∂c33 at the shifted point, divided by 2 | power ≤ 1 [C]; follows from degree 3 in k2 | degree bound with ω = (0,0,1) (`eBound`), then algebra |
| G8 | letter A: ∂T/∂c33, substitute m2, r02, r12 by the y-relations = data A | 11189 terms in, 8464 out; 0.06 M steps | 1 or 2 kernel checks (degree 0 and 1 in k5) |
| G9 | `fgDel` = table Δ | 114 labels, Δ 2269 terms; 0.23 M steps | 1 kernel check |
| G10 | Δ·(q f + ρ) = data A:os, −Δ q f = data A:fw | 15030 and 5240 integers | 1 or 2 kernel checks (`oMul`) |
| G11 | E[D3 D4 D6] = table (132 terms); times `fgHard` at the point = data D; its lead = data AD | 2254 and 842 integers | 1 small kernel check |
| G12 | U and exponents of the 8 forests | U_G: 20 terms, F_G: 47 terms | `simp [gU, gF, ...]; ring`, as `fgUX_one`, `fgEX_d` |
| G13 | evaluator: `Data.tval` of a term from a packed polynomial at the values of its atoms | general, no data | by hand, once for all families; `evC` ↔ digit 9, `evA` ↔ digits 0 to 8 |
| G14 | assembly: `Data.dens = 4 · fgSharp` | – | `fgSharp`, `fgNumX`, G3 to G13 |

- No identity is expanded in α. α occurs only in G4, G12 and the small relations of section 3.
- About 35 kernel checks. All stay below one f3h check in steps, except possibly G5 if it repeats the expansion. Total about 3.5 to 4.1 M steps without the comparisons, that is 14 to 16 f3h checks; f3h itself used 12 [S: memory and time follow the steps only roughly; nothing was run in Lean].
- G0 can be avoided: take the linear basis (k0,k1,k0+k1+k2) with the existing `gPhi_gE`, and shift m2 only after the mean. This needs a second table of 50876 integers and one more substitution check. I recommend G0.

### Remarks on the data

- `fgNum`, `fgDel` and the label table are exactly symmetric under k0 ↔ k1 (lines 0↔1, 3↔6, 7↔8) [C]. The JSON of term 1 is symmetric except for the 14 monomials with u0, u1. To use the symmetry in G2, expand those 14 first.
- Packing: all exponents stay at most 10 in R and T (`pack.py`), below the bound 16 of `domSmall`.
- Digits 0 to 8 and 9 (d) are enough for every check: letter A uses s1, s2, c11, c12, c22, y; q is a common factor. u0 and u1 have no digit of their own; they are expanded in G3.

## 5. Degree in d of G1 to G11, and interpolation against symbolic d (added in round 12)

Programs `degd.py`, output `degd.out` [C]. Steps are cells plus merges of the cost model of section 4; one f3h check is 0.26 M. The memory of a check was not measured.

**Degree and number of nodes.** The true degree of `fgNum` is 10. The bound that Lean gets in the way of `jDeg_fhNum` (degree of the label coefficient plus number of insertions) is 12. So interpolation in the f3h style needs 13 integer values of d, or 11 if the degree 10 is proved separately. `fgNum`, `fgDel` and `fgNumD` have the common factor (d − 1)(d − 2). This does not save nodes, because the factor is not visible in the labels.

| # | degree in d | steps, d symbolic | steps at one integer d | interpolation in total | cheaper |
|---|---|---|---|---|---|
| G1 | 5 (degree of the label coefficients) | 0.59 M; 0.04 to 0.13 M per power of d | 0.13 M | 6 nodes: 0.79 M | symbolic, one power of d per check |
| G2 | 10; per multidegree 3 to 10 | 4.33 M (2.44 M with the symmetry) | 0.67 M by multidegree, 1.57 M all at once | 11 nodes: 7.4 M; 13 nodes: 8.8 M; all at once with 13 nodes: 20 M | symbolic, by multidegree |
| G3 | 10 | reading off, plus 14 expanded monomials | – | – | symbolic |
| G4 | d does not occur | – | – | – | – |
| G5 | 10; q_P has the factor (d−1)(d−2)⁴(d+2)(d+4)(d+6) | 0.21 M plus the expansion | not measured | – | symbolic, or filter T |
| G6 | 10 | 40 and 21 terms | – | – | symbolic, or `ring` |
| G7 | no identity in d (a degree bound in c33) | – | – | – | – |
| G8 | 10 | 0.06 M | not measured | – | symbolic |
| G9 | 8 | 0.23 M | 0.048 M | 9 nodes: 0.44 M | symbolic |
| G10 | 10 (Δ: 8, f: 2, ρ: 1) | 15030 and 5240 integers | – | – | symbolic |
| G11 | 7 (E[D3 D4 D6]: 3, `fgHard`: 4); AD: 7 | 2254 and 842 integers | – | – | symbolic |

**General reason.** For a substitution or a comparison, a polynomial with M monomials without d and degree D has at most (D + 1)·M terms. Interpolation touches (D + 1)·M terms, so it is never cheaper there. For the means the measured factor is 1.7 to 2. Interpolation has one advantage: a single check is smaller. In G2 a complete check at one d is 0.67 M steps by multidegree, against 4.33 M. But the multidegree already splits the symbolic check into parts of at most 0.15 M.

**If he6 wants integer d anyway:** G1 and G2 can be done with `hLab n`, `hExp n`, `hMean n` as they are. The cost is 13 values of d with about 1.7 M steps each (6 to 7 f3h checks each), or the same split by multidegree.

**Does the list fit the style of `fhNum_block`?** Yes, with one difference.

- `fhNum_block` says: `fhNum` at `gPt` = (d − 2) · table in block variables. The relations φ of section 3 are exactly what `hB` and `gPt_fh` are there. The statement for f3g is: `fgNum` at `gPt` = value of the data term at its atoms.
- *Term 1:* `hB` would be the linear relations φ in the 9 symbols r00, r01, r02, r11, r12, r22, m0, m1, m2, plus d: exactly 10 digits. In the basis (k0,k1,k5) `hSub` is not needed at all, since the mean already comes out in these symbols. This is the difference: the block variables enter before the mean (G0, G1) and not after it.
- *P, Q:* 4 symbols and g, plus d. *A, D, AD:* 7 symbols (e00, e01, e11, f0, f1, q, y), plus d. *PA, QA:* 4 symbols and g, plus d. All fit into the 10 digits, and `hSub` with another list `hB` does G6, G8 and the point of G11.
- For symbolic d use `eMean` in place of `hMean n`, and leave out the `JDeg` part (`jDeg_fhNum`, `jDeg_fhEv`). `hSub` has no d in it and is the same in both cases.
- `hB`, `hSub` and `hRhs` are written for f3h (`hB` is fixed inside `hSub`). They need the list as an argument.
