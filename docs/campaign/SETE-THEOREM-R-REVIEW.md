# Review of M3.md, refute-first

2026-12-24. Main object: section 2a at d3821cc (holomorphy and Schwarz). The older version (smoothness and division lemma, 1a1e5b8) is covered at the end.
Marks: [C] verified by computation, [H] verified by hand, [S] suspected.

## Verdict

| object | verdict |
|---|---|
| Theorem R, section 2a | **HOLDS**, for any number of loops |
| Division lemma and older proof | **HOLDS**; superseded |
| Theorem M3 for j2, y2 (radius 1/4, exponent 1 - 3|d-4|) | **HOLDS**, given `densities.txt` |
| Use for (FAM) at three loops | **HOLDS WITH GAPS**: the radius 1/4 fails as written for six families (finding 1), (V) is not exact, and the letters must be identified |
| Rays with photon entries of opposite sign | need nothing extra |

## Section 2a, line by line [H]

- **Radius of the disc.** With rho < 1, every monomial of L_P that contains some z_i has modulus <= rho * c_m, for all other t in (0,1] and all other z in their discs. rho depends only on finitely many coefficients, not on t or d. The proof puts all z_I to 0 at once, so it needs no induction over variables.
- **Units.** At z_I = 0, L_P is real and >= c. Hence Re L_P >= c/2 on the polydisc: no zeros, and the principal power is holomorphic. |L^(-d/2)| <= |L|^(-Re d/2) e^(pi |Im d|/4), uniform for d in a compact set. For real t the product of the principal powers is the original power.
- **Sign property.** The minimal monomial of A+B lies in A or in B. If it lies in A, ord_j A <= ord_j B for all j; if in B, the reverse. This uses only positive coefficients, so it is forced by A+B, for each piece separately, in every cone, mixed or not. Several pieces cause no problem: a piece with all e_j <= 0 and some e_j < 0 has e_i = 0 for each i outside J_X, by definition of J_X. No essential singularity can occur in a non-flat variable.
- **Flat pieces.** Re(L_A/L_B) >= c0/2 and the prefactor is real. The bound C_N prod_J t_j^N follows. Integer exponents are used in t^(-|e|) >= 1/t; they hold because rays are integer.
- **Step 2.** ord_j(lead_i P) = ord_j P is correct, also for products. The orders of E0 are minima over positive summands. Pieces of positive order at v_i cannot be flat anywhere in the cone. So a class fixes (kappa, J). The class must be compared as functions of all variables, as M3 states.
- **Step 3.** The common factor (lead U)^(-d/2) e^(-E0) is the same within a class, so counting orders at d = 4 is right. The sentence "an identity, so it also holds when they are complex" needs one more line; see finding 3.
- **Step 4.** Order of operations: set z_1 = t_1 for all z_2, z_3, ... in their discs, then z_2, and so on. Each step keeps the supremum over the remaining discs, so the product bound is right. Variables with t_i >= rho cost a constant.
- **Noncritical rays.** (V) is trivial there and the same step gives t_i^(>=1). Flat rays give t_j^N. So every ray gets a positive exponent and nothing extra is needed.
- **Step 5.** sum |x_i| <= V sum s_j is right. (1 - 6/8)/11 = 1/44 is right. kappa must include flat rays or N must be raised; at two loops both maxima agree: 6, 6, 4, 6 [C].
- **Simplicial subdivision.** Non-unimodular cones are harmless: the exponents <m, v_j> are integers, and the proof is pointwise, so neither a Jacobian nor a multiplicity enters.
- **Signed numerators** (r01, or numerators with d-dependent signs) need not be in the fan. They are Laurent polynomials in t.

## Rays with photon entries of opposite sign [H, C]

The proof uses only the integers ord_j and (V). It never asks whether a ray is UV or soft. I computed the lowest order of each *single* term on these rays at d = 4 with the scan code (mod p, one point):

| family | such rays | lowest single-term order | smallest full margin |
|---|---|---|---|
| f3b | 10 | 1 | 2 |
| f3e | 10 | 1 | 2 |
| f3i | 8 | 1 | 2 |
| f3j | 1 | 1 | 2 |

No single term has order <= 0 there, so no cancellation is used on them. The sentence in M3 section 2, "the fan has no ray on which one photon goes to 0 and the other to infinity", is false at three loops and is not used in 2a. Mark it "two loops only".
The splitting argument for the regulated integrals (DR-split) is separate. There too, only rays where a single term has order <= 0 matter, and none of these is one [S: not re-derived for the finer fan].

## Findings

**1. HIGH for three loops, easy repair. The radius 1/4 does not carry over.** The bound of Theorem R is t^(1 - kappa|d-4|/2). For six of the ten families kappa = max|ord prod U| is larger than 6 [C]:

| family | c | d | f | a | h | b | e | g | i | j |
|---|---|---|---|---|---|---|---|---|---|---|
| kappa, non-flat (term, ray) pairs | 6 | 6 | 6 | 6 | 10 | 10 | 10 | 10 | 10 | 14 |
| kappa, all pairs | 6 | 6 | 6 | 6 | 10 | 10 | 10 | 10 | 20 | 16 |
| V | 15 | 15 | 15 | 15 | 15 | 19 | 19 | 19 | 29 | 21 |

For f3a, c, d, f the stated bound works at 1/4. For f3b, e, g, h, i, j the exponent there is negative (kappa = 10: 1 - 5/4). Two repairs:
- take a radius < 2/kappa per family; any positive radius serves the limit d -> 4; or
- keep the margin per ray. If all orders < m_j cancel on ray j, Schwarz gives |S| <= C prod t_j^(m_j). The condition is m_j > kappa_j|d-4|/2 on each non-flat ray. With the computed margins this holds for |d-4| < 1/3 in all ten families [C], so 1/4 is then allowed. The margin m_j must be the one for symbolic d, not for d = 4: on 4 to 10 rays per family the two differ. I used the smaller of d = 4 and random d. On flat rays take N large.

**2. HIGH, known. (V) is not proved at three loops.** The scans use random points mod one prime and two values of d. This is strong evidence, not a proof.

**3. LOW. Step 3, complex variables.** Add: the coefficient of z_i^k is a Cauchy integral of a bounded, separately holomorphic function, so it is holomorphic in the other z's. It vanishes for real positive values, hence identically, 0 included. LEAN.md proposes continuity at 0; that also works. Alternatively punctured discs suffice, since the supremum ignores one point.

**4. LOW, wording.** (a) "Flat on no other face" should say that no factor singular in t_j remains for j outside J_X. (b) "N >= 1" should be N >= 1 + max kappa_j/8 on flat rays, if kappa is taken over non-flat pairs only. (c) Section 5 of M3 still says that no three-loop fan is known.

**5. MEDIUM. Soft lifts in the scan code.** The code divides by lN, whose sign is not fixed. The true letter has no such denominator only if the raw term is proportional to lN/lU^m. REPORT-RAYS tests this at random points; the proof needs it as a polynomial identity.

I found no counterexample to Theorem R.

## Is (V) in cert.py the (V) of the theorem? Yes [H]

- d and alpha are ring variables, so it is exact. All orders from the lowest up to 0 are computed, not only the leading one.
- Classes are keyed by the leading product of U, its order and the exact E0. This is the partition of the theorem.
- Terms with a negative exponent order are skipped; that is right, they are flat.
- Weak point: a monomial of M with a variable missing from the term's table is dropped silently. I checked that this never happens in `densities.txt` [C]. Make it an error.

Independent check [C], own code (`check.py`, `fv.py`), input only `densities.txt` and `rays.json`: all coefficients nonnegative; one nu per density; (F) has 0 failures; every facet is shared by exactly two cones with opposite normals and 400 random points lie in exactly one cone, so the cones cover the space; margins >= 1 on all rays, mod p, at two random points (one with d = 4, one with random d). Leaving out any one term is detected in all 37 cases.

## What the scans show

- **Old lists (entries bounded): not complete.** I found missing rays by sampling cones in f3a, c, d, e, g, i, j, for example 1036 in f3e at bound 2, with entries up to 60 [C]. So "a scan on the complete list" did not describe those scans.
- **New lists (REPORT-RAYS): confirmed** for f3b, e, g, h, i, j. Sampling 1,000 to 4,000 maximal cones per family with a separate program (Qhull) found every listed ray and no other [C]. For f3a, c, d, f this check did not finish; not checked.
- Grouping by (value of the constant part of Phi, leading U) at a random point is the partition of the theorem, up to accidental collisions mod p.
- **num+den is needed.** For g = a b^-1 e^(-a/b) e^(-a-b) with measure da db/(ab) and the pieces a/b, a/1, b/1, the axis rays have positive order or are flat, but the ray (1,1) has order 0. The integral diverges logarithmically (3.45, 8.04, 17.25 at cutoff 1e-2, 1e-4, 1e-8) [C]. That ray enters only through a+b = num+den.
- **On-shell row e^(-V x^2)** = e^(-a_q^2/V): the piece has num a_q^2, den V. It has the required form, provided a_q^2 + V is in (F). `getpolys.py` adds F, U and F+U for each such block.
- **T_C letters**: exponents are the block's F/U or a sharp sum, denominators are block U's. Form is right once finding 5 is settled.
- **f3h, C2**: four exponent classes, all with F/U or sharp pieces; denominators a0+a3, V1, V2 and the full U. Form is right [H, from reading hs.py]; signed delta polynomials are numerators. Several orders occur, so (V) must cover all orders <= 0; `hscan.py` does.

## What is still needed for (FAM): conditions a program can check

For each family, with data given as polynomials over Q:

1. **Form.** Each term is sign * c * prod alpha^(nu-1) * prod U^(-d/2) * e^(-sum A/B) * M, with the same integer nu for all terms. M is a polynomial over Q[d] in atoms N/P. All U, A, B, P have coefficients >= 0. Every variable used in M is defined.
2. **Lifts.** For each soft lift, the raw numerator is divisible by lN, as a polynomial identity.
3. **Cover.** A finite list of simplicial cones with integer rays and nonzero determinant covers R^n (decision tree, or each facet paired with opposite normals plus one point covered once). It need not be the normal fan.
4. **(F) per cone.** For each U, A, B, P one monomial is minimal on all rays of the cone. For each piece A/B the numbers ord_j A - ord_j B have one sign. This replaces A+B.
5. **(V) per ray and class.** For non-flat terms, grouped by equal lead prod U and equal E0 as functions, all coefficients of order <= m_j - 1 sum to 0 in Q(alpha)[d], with m_j >= 1. Either symbolically, or by evaluation with a proved degree bound and controlled primes.
6. **Groups per cone.** All terms of a class at v_i have the same (kappa, J). This follows from 4 and 5; checking it saves a proof.
7. **Radius.** A rational r > 0 with m_j - |kappa_j| r/2 > 0 for all non-flat (term, ray) pairs.
8. **Identification (not a ray check).** The sum of the terms equals the family's density with the D-70 letters: on-shell rows with the insertion, T_C(T_D N), C2 of f3h. The margins do not see the insertion coefficient, so a scan cannot replace this. The regulated functions must be the integrals of R_u g with a common factor 0 <= R_u <= 1.

## Older version (1a1e5b8)

Smoothness on the closed box holds: a flat factor and all its derivatives beat every power of the flat variables, and the exponent is smooth in the others. The division lemma is correct, with vanishing orders depending on the group. Step 2 there grouped by kappa only; that suffices for smoothness. "Each R(T_X) is bounded on its own" is true cone by cone, not as one global decomposition. Finding 1 applies to it as well.

## Not checked

Exact (V) at three loops; the traces and letters behind `densities.txt`; the identification in item 8; (F) cone by cone at three loops; the trees in LEAN.md.

Process note: for a short time three processes ran instead of the allowed two, because an earlier background job was still alive.
