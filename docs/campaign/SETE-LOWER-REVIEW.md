# Review of LOWER.md (630662b)

Refute-first, 2026-12-24. Marks: [C] verified by computation, [H] verified by hand, [S] suspected.
Own scripts and outputs are in `review/`. The author's programs were read, not run (python-flint is not installed here).

## Verdict

| part | verdict |
|---|---|
| Choosing l real | **no objection** |
| §1 W1, W2, (D4) | **HOLD** |
| §2 labels, input 6 | **HOLDS; closed** |
| §3 Theorem L and the Corollary | **HOLD** |
| §4 (L2), input 19 | **HOLDS** |
| §5 (D1), input 13 | **HOLDS WITH ONE REPAIR** (gluing at a_i = 1, finding 1) |
| §5 (L3), input 20 | **HOLDS**, given the same repair; real d on both sides of 4 |

No wrong constant, sign or table entry was found.

## 0. The filter l

No objection [H]. In `isFormFactorPair_vertexSetE_pauli_limit_of_remainders` l is implicit and occurs only in hl, hDR, hcross and hasm. The conclusion, h1, hN and hN0 do not contain it.
- Take l = image of the punctured neighbourhood of 0 in R under R -> C (or one side only). It is NeBot and <= the punctured neighbourhood in C.
- The **same** l must be used in hDR, hcross and hasm. `aSharp_hDR`, `cSharp_hDR` and `dSharp_hDR` are stated for every such l.
- Then (D), (L3) and Prop. I are needed for real d only, and finding 1 of REVIEW-GAP5 is void. The complex-d supplement in LOWER §1 is correct but not needed.
- The majorants may stay on a complex ball; Theorem R uses one.

## 1. Labels

- **Bare terms** [C, `own2l.py`]. Own gamma-matrix traces modulo a prime, in dimensions 3, 4, 5, 6, continued in d. The degree in d is at most 2 (two photon index sums), and the fourth dimension is a spare that agreed. Own Gaussian mean, at three random points with random d, compared with the bare term "1" of `densities.txt`:

| | j2 f2a | j2 f2b | y2 f2a | y2 f2b |
|---|---|---|---|---|
| density / own numerator | 8 | -8 | 4 | -4 |

  The sign of the f2b rows is the factor of the extra odd denominator power. So F1 is p_mu Gamma^mu with projector p-slash + 1, and Sigma is the on-shell trace, as claimed.
- **P rows** [C]. Same test for the part of first order in the external momentum (Sigma) and of order 0 (F1): ratios 8, -8, 4, -4.
- **D rows** [C, `drow.py`]. M_D is 8 times 16(J22+J121+J112+J211) + 32 J31, lifted to the parent, for f2a and f2b.
- **F2 with one mass insertion** [C, `x2p6.py`]. The table used for the counterterms agrees with explicit traces at d = 4, 6, 8 to 1e-8 or better. Round 1 had d = 4 only.
- **F'** [C]. Row AF of `densities.txt` comes from the trace with an insertion. It equals -8 m1 F' with F' taken as minus the h-derivative of the slope of Sigma_1. This also tests W2 at h != 0 at one loop, which LOWER §7 lists as untested. W2 at two loops is needed at h = 0 only.
- Not redone by me: F1 of f2a, f2b **with** a mass insertion. It is not used in hcross.

**Formula (1) of §1** [H]: correct, from N gamma_mu N = 2 q_mu N + D gamma_mu.

**Theorem L** [C, `faces_num.py`]. All 17 product rows by own quadrature at fixed (a0, a1), symmetrised, at d = 3.83 and 4.31: relative differences at most 1e-8 (f2a) and 1e-11 (f2b).

## 2. (D1): findings

**The fans are right** [C, `fans.py`, own code]: f2a 13 rays, 12 polar; f2b 10 and 9; P terms 17 and 12, 12 and 8. No polar ray has photon entries of both signs. Largest |h| is 4, so the next pole is at |d-4| = 1/2.

**A shorter proof that covers all insertions** [H + C]. In all four fans the polar rays with h = 0 are exactly unit vectors. On a unit vector U does not vanish, so every numerator that is polynomial in r and y is regular there, and the order is at least nu_i >= 1. So the table is not needed for the conclusion: F1, F2, Sigma, slopes, any number of insertions and all labels are covered at once. Pi'_2 is covered twice, since it equals -F_{1,2} as a density.

**1. MEDIUM, repaired here. The gluing at a_i = 1 uses a domain that is not shown to be non-empty.** DR1-v2 §3 works "on {Re L_r > 0 for the rays of sigma}", with regulators on photons only. One cone can contain rays with opposite signs of the same photon: in f2a the pair (1,1,1,1,1) and (-2,-2,-1,-1,-1), and eight other pairs [C]. For this pair 2 L_1 + L_2 does not contain delta at all. So the conditions can contradict each other when L_r is taken with the minimal order of the numerator. This affects LOWER, the a2 note and the three-loop bare case alike.
*Repair* [H].
1. Split the numerator into monomials. For one monomial L is linear on the cone sigma.
2. By Farkas, {L_r > 0 for all r} is empty only if some w != 0 in sigma has all photon entries 0 and order <= 0.
3. Such a w moves electrons only, at fixed photon parameters. In the polar cone this forces w >= 0 and h(w) = 0, so the order is at least the sum of nu_i w_i > 0. Contradiction.
4. For the P terms (massless electrons) w may have negative entries. Use the numerator combined over U^k; its monomials have positive order there (`convP.out`, mode Q).

So the common domain is non-empty for every monomial, and §3 of DR1-v2 then works as written, with letters as well.

**2. LOW. Three-loop letters, single families.** LOWER proves (D1) for all *factors*. v5 §4 step 1 applies (D4) family by family, which needs (D1) for the letters of each family before Theorem S is used.
*Repair* [H]. Apply (D4) once, to the sum of J_f over the ten families. The letters then enter only through their symmetrised sum, which is a polynomial in the factors covered by LOWER. No other step changes. My scan of round 5 found no obstruction for single letters either.

With 1 and 2 the argument for (D1), including the cuts a_i = 1 and the letters, is complete.

## 3. (L2) and (L3)

- **(L2)** [H + C]. Lemma C is enough: absolute convergence of every term, then Fubini with the electrons first. It agrees with my round 5 scan (every term of order >= 1 with R).
- **(L3)** [H]. At fixed real d != 4 the DR value of q_d is the integral of q_d: (D4) needs integrability, which (L1) gives, and (D1), which holds for 0 < |d-4| < 1/2. No limit in d is taken here, so both sides of 4 are treated alike.
- **Radii.** j2, y2: 1/4 (M3), inside 1/3 (common domain) and 1/2 ((D1)). a2: 1/5. F, F', j1: any r < 1. Use r = 1/5 for all.

**3. LOW. Order of the steps in (L3).** The Corollary holds only after symmetrisation, but the regional weight is not symmetric. So step 2 is false on a single region (the a2 audit has the same remark, R1). Put step 4 first: by (D3) DR[q_d] = DR[sym q_d]; then use the Corollary and (D2) for the sums over all regions.

**Values** [C]. Both columns are mine. IBP: `dr_val.py`, own reduction, own finite master integral, one-loop functions in closed form, V2 and Q2 from ROUTE §2. Density: `dens_int.py`, double precision, reads only `densities.txt`.

| d | j2 density | j2 IBP | LOWER, IBP | y2 density | y2 IBP | LOWER, IBP |
|---|---|---|---|---|---|---|
| 3.9 | 53.2231 | 53.2238481 | 53.2238482 | -15.1648 | -15.1653024 | -15.1653024 |
| 4.1 | 40.5979 | 40.5979231 | 40.5979231 | -13.3934 | -13.3933825 | -13.3933825 |

The density values have a grid error of about 1e-3 at d = 3.9. The signs of F_{1,2} and Sigma_2 are fixed by one loop; the other choices miss by about 10^4.

**One-loop majorants** [H]. I read PROOF-SOFT §10, which was open on my list. F and F' are bounded by x^{Re d - 4} after the V integral. For j1 the rates at V -> 0 and V -> infinity are right. The values 2, 4, 9/2 are right. All three hold for |d-4| < 1. The closed form of j1 gives 4.8259 at d = 3.9, as my IBP does.

**4. LOW. Files.** `dint.out` prints 0.000000 for d = 4.0, because the program has Gamma(4-d) there. Remove these rows, or mark them invalid.

## 4. Updated list for hcross, on paper

**Closed**
1. Real to complex d: void with l real.
2. (L2) for F, F', j1, j2, y2.
3. (L3) for F, F', j1, j2, y2.
4. (D1) at two loops, with insertions, and for the letters: closed with repairs 1 and 2, which must be written into DR1 and v5.
5. (N) for F1, F2, Sigma of f2a, f2b at every d.
6. Majorants of F, F', j1.
7. W1, W2, (D4), also at two loops.
8. a2 gluing: AUDIT-A2 (01c3499) finds that it holds with repairs R1 to R3. I read that audit only.

**Still to write (no open mathematics seen)**
1. Repairs 1 to 3 above, and R1 to R4 of AUDIT-A2.
2. Mirror argument for the UV letters of f3f (from f3d) and f3e (from f3b).

**Still open**
1. (FAM) for f3b, g, h, i (e by mirror): exact (V) and the cone certificate. This is the main item.
2. O2 to O6 and O12 of H3 where the evidence is modulo a prime. For the D rows of f2a and f2b, O12 now has a second check, also modulo a prime.

**Lean only**: unchanged from REVIEW-GAP5 §6. The final theorem also needs hmodel, hDR, hasm, h1, hN, hN0.

## 5. Not checked

- `n_two.py` against the Lean targets, `tr3.cpp` (three loops), the counts of `conv.py`: read, not rerun.
- V2 and Q2 from ROUTE: used in both IBP columns, so their test is the agreement with the density integral.
- Prop. I and Theorem S: read in earlier rounds, not re-derived.
- My trace tests are at random points modulo a prime. The exact statement is the author's.
