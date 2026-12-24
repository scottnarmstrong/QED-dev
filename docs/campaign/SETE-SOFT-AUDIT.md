# Set (e): independent audit of the soft-sum proof (PROOF-SOFT-v2.md, 665b63e)

Date: 2026-12-24. Auditor: a separate agent of the laptop session that had worked on neither side's argument, with
its own code. It did not see the earlier reader's verdict or the first version. Offline; **no Lean**.
The orchestrator checked findings 2 and 3 by hand and read finding 5 against the proof; the auditor's numerical
tests were not rerun. Scripts named below are in the auditor's scratch folder, not in the repository.


Marks: [C] verified by my own computation, [H] checked by hand, [S] suspected.

## Verdict: SOUND WITH GAPS
Theorem S is correct as a statement about the **chain densities** (electron-integrated, UV letters = true counterterm insertions, canonical labels).
I found no wrong step in sections 2-7. It is **not** yet a statement about the ten family packets (H3), nor about the point (d,0,infinity).
"E = 0" is therefore proved for the chain system only.

What is claimed: at fixed positive photon parameters, after electron integration and symmetrisation over photon names,
sum_{b,e,g,h,i,j} [sum T_C N + sum (T_D N - T_DC N)] = S1 J2 + S2 F, J2 = K_{2,2} - S1 F.
S2 is *defined* as S1^2 + X_{F1}/8, so the content is exactly (i) one-soft sum = S1 K_{2,2} and (ii) two-soft sum(F2) = F x two-soft sum(F1)/8.
E = 0 cannot detect a wrong nested rule used on both sides; only integrability (rule 4) can.

## Findings, by severity
1. **H3 is open, and it carries the link to Lean.** [H] See the list below. I tested it only for f3h at d = 4, where it holds [C].
2. **Point (d,0,inf) (sections 0, 13; ASSEMBLY 1, 4, 5).** Separate terms converge for no d. "Integrate the difference" makes E = 0 empty there: the formula
   a3 = sum I_f - j1 a2 - j2 F + y2 F' at (d,0,inf) needs one linear functional for bare, face and lower-loop terms. Missing: that functional, or E = 0 at (d,lambda,inf), d < 4,
   plus a3(d,lambda,inf) -> a3(d,0,inf) as lambda -> 0 (ROUTE-A 3a says it is not proved). [H]
3. **T_C is not uniquely defined by rule 3 of section 1.** p.k must be replaced by (k^2-D)/2 *before* truncating. Counterexample inside the proof: in Lemma M the terms
   8 p.k/D^3 + 4/D^2 both have order 0. Kept as they stand they give 4k^2/D^3, whose integral (photon cancelled: 4 int 1/D^3) is not 0. Then f3i, f3j would leave m_res x a finite constant
   and E would not vanish. With canonical monomials in (k^2, D) the result is 0. Labels in the D_i satisfy this automatically, but the definition must say it. [H; the zero itself C]
4. **The soft terms of section 1 and the forest lists differ.** Section 1 applies T_C, T_D to N with *all* its UV letters; the lists have no {D,P} or {C,P} with the soft photon inside P
   (e.g. f3g P, Q with D). The proof says only "in no forest with it". Needed: these terms vanish. Argument: the UV coefficient of P is homogeneous of log type; for a_s -> inf at fixed inner
   photon its order is >= 0, and each electron line carrying only s adds nu >= 1, so the block has order >= 1; the contracted graph has order >= 0 up to the unit insertion, which has no F2. [H, not computed]
5. **Lemma F2 is stated for F2 family densities and a1 >= a2 >= 1.** j2 is an F1 function, so its soft integrability is not covered; nor is a1 -> inf with a2 <= 1.
   For the charge side the needed input (no negative order after rows) is true: [C] for f2a, f2b. The estimate still has to be written. ASSEMBLY lists the j2 majorant as open.
6. **Finite regulators (sections 0, 7).** "For which the terms converge" is not proved. It can be avoided: with a symmetric cut-off a_i > eta and lambda > 0 all terms are finite and E_eta = 0
   exactly, so only (I') for the subtracted sum is needed. This should be written. [H]
7. Imported steps. ROUTE-A Prop. I: proved in the cited file *given* (N); (N) is a computation, not a proof; (I') is assumed. CHAIN 1-5 (rows, insertion, gaps, pairs): proved there, and recomputed here.
   ANALYSIS 1-3 (Gaussian bounds, Taylor remainders used in section 8): argued there in outline; I read it and found no error, but did not referee it line by line.
8. Minor. (a) Section 5: "with fixed names the sum is k2F(V1)-k1F(V2), not zero" depends on the naming. Naming the hard photons by first opening gives b = -k1V2, e = -k2V1, h = k1V2+k2V1:
   zero without symmetrising [C]. (b) The nested rule matters only for f3h (and f2b): in b, e, j the exact T_C(T_D) equals the product label [2,2,0] [H]. So packets that lift the product there are fine.
   (c) ASSEMBLY 5 still quotes (H4) and PROOF-TWOSOFT; it should cite H1-H3 of v2.

## Definitions against D-68 / D-70 [H]
On-shell mass with true insertion M/2 + cG, c = (d-2)^2/(4(d-1)); sharp factor on the subtracted leading part; shape (d+2)x-4; sharp mass in P of f3i, f3j; P before A; soft letters undamped;
T_DC = T_C(T_D N): all agree. Mixed terms with a sharp factor on a soft photon: f3b {D,B}, f3e {D,A} vanish singly by counting (block order >= 2, rest >= -1); f3h {D,A}, {E,B} do not vanish singly but
drop out of T_D - T_DC. For f3h the packet's own data confirm this [C]. The laptop applies A to D instead of D to T_A; the result is the same in f3h [C].

## Hypotheses
H1, H2: hold for the D-70 definitions (not for the Lean pilots f3c, f3j, which use other damping; ASSEMBLY says so). H3: open.
**What a family must prove for H3:** (a) labels + completion = full trace for complex d near 4; (b) each UV letter, integrated over its block, equals the sharp constant (or on-shell mass x true insertion) times
the reduced graph *with its remaining letters*; (c) every coefficient of soft order <= 0, for every photon and pair, is removed or shown to vanish, including letters not in the forest list;
(d) each soft letter is the exact label in canonical monomials, with the hard factor integrating to the chain value (k, F2(V), F); (e) T_DC as rule 4, sharp factors outside; (f) Fubini at a_i > eta, then (I').
Plausible for all: (a), (b) have support in the cited computations. h is confirmed below. j is the simplest (labels [2,0,2], (1,2)). g has no one-soft letter. b, e are the least tested:
their one-soft letter has one self-energy and one vertex end, checked by the authors only for bare/mass rows at d = 4, 7, 9, 11. i needs that P leaves nothing in T_C.

## Own tests (own code from the words; explicit gamma matrices; one-loop blocks integrated numerically) [C]
| test | result |
|---|---|
| rows: residue k of the rowed self-energy, end block = -k, d = 4, 5, 6 | agree to 1e-8 or better |
| one-soft F2, disjoint hard photons, all words/gaps/soft choices; d = 4 (two points), 5, 6, 4.37 | orders -2, -1 vanish per family; order 0: a = 0 (noise up to 4e-5 at d = 5), b+e+h = 0 with sums 1e-9 to 1e-8 (d = 4), 4e-7 (d = 5), 8e-7 (d = 6, terms only 0.1), 1e-9 (4.37); terms at d = 4 are 20-50 |
| two connected hard photons, random covariant blocks, d = 4, 5 | mu-block gives 4 sigma F2(V) (ratio 1 - 6e-9 at d = 4); random two-loop ends, two-loop self-energy, leftover mass: 0; two insertions: -8/D^3 |
| one-soft F1 (f2a, f2b), d = 4, 5, 6 | S1 K_{1,1}, ratio 1 to 1e-11 |
| two-soft F2, D12 independent of D1+D2; d = 4 (two points), 5, 4.37 | every family = 16F x table of section 6 to about 1e-6, with and without soft rows; F1 side equals the table; difference < 1e-6 relative |
| packet data of f3h, d = 4 (polynomials of SETE-MARGINS-SHARP 5 and hs.py) | 768K = -4[k1V2+k2V1] at 3 points (1e-8); T_D - T_DC with all sharp factors = -16F([3,0,1]-[3,1,0]+J1(J2-U2)) (1e-8) |
| section 9, S2, section 10 | F, F', j1 = 2, 4, 9/2; remainder of rule 4 falls like a1^(-3/2); 8(B-...) integral -10.79, -11.55 at cut-offs e^10, e^14, tending to 8-2pi^2; f3h power -257.399 = 48(-8m1m2+8(m1V2+m2V1)) |

Controls, all fail as they should: no rows (-504 at d = 4); vertex rows omitted (5.96, 12.7 at d = 4; 4.59 at d = 5; 1.43 at d = 6; 2.9 at 4.37 in units /((d-1)(d-2))); family g or b omitted (78-370 against 4e-4 or less);
nested term as product of leading coefficients in f3h: at a1 = 1000, -1.05e-4 against -8.2e-7, a tail 1/a1, hence a logarithm.
Scripts: eng.py, one.py, t1.py, t1b.py, t1d.py, t2.py, charge.py, two.py, twob.py, two_d.py, scal.py, s2.py, c2h3.py, hsrun/dint.py, hsrun/ctrl.py.

Limits of these tests: rows were inserted as counterterms, that is H3 was assumed, except for f3h. d = 4.37 is by polynomial interpolation in the gamma dimension (stable under a change of nodes).
Connected two-loop blocks were random covariant matrices, not the actual integrals. Placements with a hard block over two or more skeleton points were dropped by power counting. Numerical, not exact arithmetic.
The f3h packet test uses the authors' polynomials and helper code; only integrals and chain values are mine.

## Use in ASSEMBLY
Model path: E = 0 is needed exactly at each (4,lambda,Lambda), so no uniformity in lambda is needed for E; uniformity sits in (F2), j2, y2. Still to show:
(1) H3 for each of b, e, g, h, i, j (h at d != 4); (2) (I') on the model side; (3) finding 2 for (d,0,inf); (4) (F2) for all parameters; (5) j2, y2 majorants; (6) TOT-M, TOT-D.

## Not checked
H3 for b, e, g, i, j; f3h at d != 4; numerators (N); values j2*, y2*, c, E_f3c, E_f3j; TOT-M; any majorant; section 11 beyond reading; terms {D,P}, {C,P} numerically; ANALYSIS in detail.
I did not see the earlier reader's verdict or the first version of the proof. Quotations of an earlier audit inside ROUTE-A were seen and not used.

# Follow-up, 2026-12-24 (version 3 of the proof, absent terms)
- **Finding 4 closed numerically.** The absent terms {P,D}, {Q,D}, {PA,D}, {QA,D} (f3g), {P,D}, {PA,D}, {P,E}, {PA,E} (f3b), {P,D}, {PB,D}, {P,E}, {PB,E} (f3e), {P,D}, {PA,D} (f3j) have positive soft order or vanish, at d = 4 and one random d. f3i has none; f3h was not part of this test.
- **Other one-soft faces.** In f3b, f3e, f3g the P and Q terms have order at least 1 for each photon and every choice of soft electron lines, same two d.
- **Lemma P0'** is stated too widely: it does not cover the true on-shell row of a one-loop self-energy, and its rule 1 damps with electron lines, against D-70. Not proved until repaired.
- **Findings 3, 5, 6:** repaired in version 3 at fixed parameters. The mixed UV and soft region stays open.
- Ray tests, not proofs. Scripts: branch set-e-study-scripts, sharp/absent.py and sharp/onesoft.py.

# Verdict on version 4 of the proof and version 3 of the family statement, 2026-12-24
## 1. The lists

| family | forests | letters |
|---|---|---|
| f3a | 1, P, Q, A, B, AB, PA, QB | all vertex blocks, sharp; no mass row, no soft letter |
| f3b | 1, P, B, A, PA, BA; D, AD, BD, ABD; E, AE, BE, ABE; DE, ADE, BDE, ABDE | on-shell row in A; true insertion nonzero **only in A, BA, AE**; BD, ABD, BDE, ABDE are zero |
| f3g | 1, P, Q, A, PA, QA; D, AD | on-shell row in A; true insertion nonzero **only in A** |
| f3h | {1, A, B, AB} x {1, C, D, E, DC, EC} | on-shell rows in A and B; T_DC = T_C(T_D N) |
| f3i | 1, P, A, B, PA, PB; C, PC, AC, BC, PAC, PBC | A, B vertex blocks; P sharp mass; no on-shell row |

**f3h can be defined with 16 terms instead of 24.** T_C leaves the term {D,A} unchanged, so {D,A} and {D,C,A} cancel exactly. The same holds with B added, and for the mirror. So {D,A}, {D,A,B}, {D,C,A}, {D,C,A,B}, {E,B}, {E,A,B}, {E,C,B}, {E,C,A,B} can be dropped.

- The function is the same, so this does not change D-70. The order of A and D then does not matter, and O6' is not needed for f3h.
- We confirmed the identity with our own scan letters, at d = 4 and one random d. The control, T_C on the full D term, is not the identity.
- T_C must still act on the full D term, with its [3,1,0] part.

## 2. To correct before the definitions are frozen

- [ ] **T1. Order of nested blocks.** `PROOF-SOFT-v4.md`, rule 1, says "inner block first". D-70.2 says P before A for f3j. D-70 rules. It matters in f3j only.
- [ ] **T2. Completion, O1 of `H3-v3.md`.** `SetETraceRemainder*` is specialised to d = 4 in **every** family. The table that depends on d is `f3xScalelessCompletion` in `SetETraceCompletion*`, and it exists for all ten families, f3b and f3e included. It is equal to our fitted tables. A definition for d near 4 has to use the completion.
- [ ] **T3. Sign of the f3h C2 letter**, section 1 of `H3-v3.md`: `-4 [k1 V2 + k2 V1] * sigma`. The sign -4 belongs to the Euclidean label J(1,2). Since sigma = -J(1,2), it is **+4** with sigma.
- [ ] **T4.** Please write the lists into H3, and say that each photon of a block is damped **once**. Rule 1 taken literally would damp the inner photon of PA twice.
- [ ] **T5.** "A unit insertion has no letter" is true only after the electron integration. The terms PC, PAC, PBC of f3i are not zero pointwise and must stay in the definition.
- [ ] **T6.** The paragraph "Consequence" in section 7.1 still puts f3h {D,A}, {D,C,A} under Lemma V alone.

## 3. f3e from f3b, f3f from f3d

We tried to refute this and could not.

- The traces agree under the Lean permutation with d symbolic: 909 labels for f3e and f3b, 2715 for f3f and f3d.
- Every forest and every letter has its mirror: f3b (A, B, P, D, E) goes to f3e (B, A, P, D, E), and f3d (A, P, Q) to f3f (A, Q, P).
- **One thing depends on the labelling:** the sum b + e + h = 0 at each point, and "label by label" in Theorem 2. With f3b in the place of f3e it vanishes only after symmetrisation. So rename the photons at the level of the family integrals, or symmetrise first.

## 4. The two lemmas

- [ ] **P1: true, but the written proof covers other cases.** In f3b, f3e and f3g every P and Q is a **vertex** block at one end of the outer photon, with the external vertex outside it. Version 4 treats a block that contains the external vertex, and a self-energy block. Neither occurs there. Proof that works: the block constant is proportional to gamma_nu, so the reduced graph is the one-loop F2 density `alpha V^(-h) [4x - 2(d-2)x^2] exp(-V x^2)`. After the electron integration it is O(a^(-(Re d - 1)/2)). The auditor checked all eight terms against this density to 12 digits, at d = 3.6, 4 and 4.37.
- [x] **P0', step 2: right.** The bound decreases in every photon parameter, so it is uniform for a_s >= eta, but not as eta goes to 0. It is a statement after the electron integration and gives no pointwise bound.
- [ ] In PA of f3j the on-shell row carries `exp(-V x^2)` for photon 2, so "all photons of the block are damped" is false there. It is harmless, because photon 2 is never soft in f3j. Please say so.

## 5. The family statement

No objection of substance. **We would call `H3` final once T1 to T3 are corrected and the lists are written in (T4).**

## How far this was checked

- We confirmed T1, T2, the convention for sigma behind T3, and the identity for f3h ourselves. The rest is the auditor's work.
- One correction on our side: our review of version 3 had accepted the damping of all lines of a block. That was wrong; the photon parameters only, as in D-70.
- Not checked: K1 and K3 on f2a, (FAM), (I'), the mixed region of Lemma F2 (e).


# The rule for k1.k2 and the five Lean definitions, 2026-12-24

All five definitions agree with the scans: f3a dfb9a42, f3b 62371fe, f3g f3f9ad3, f3h 9c14e9c, f3i 11f9bc6. Reruns by the orchestrator: same result. Lean formulas transcribed by hand; Lean was not run.

## Marked-word rule for k1.k2, and the Lean definitions of f3i, f3a, f3g, f3b
### 1. Is the splitting 2k1.k2 = D12 - D1 - D2 used in a truncation? NO. Theorems 1, 2, S2, F2(c) and c belong to the marked-word rule.
- E = 0 / Theorem 2 [C, two.py]: numerators carry k1.k2 as r^2 cos (true order 2); D12 in denominators is an independent symbol, deliberately not D1+D2; orders by a contour in the common scale. Exactly the marked-word rule.
- Theorem 1, Lemma M, insertion/soft row, finding 3 [H]: one soft photon; only p.k = (K-D)/2 occurs.
- T_C table [H]: k1.k2 occurs only after Taylor expansion in k1, averaged to (p.k1)(p.k2). T_C1([3,0,1]-[3,1,0]) = -(1-p.k2)[2,2,0].
- h pair = -(D1+2k1.k2)[3,1,1]: an identity used for a bound AFTER truncation. Consistent.
- X = 2k1.k2[3,1,1]: T_C1 X = -p.k2 [2,2,0], T_C2 X = 0 [H]. int(X - T_C1 X) = 1.0989, 1.2066, 1.2286 at cutoffs e^{+-8}, e^{+-12}, e^{+-16}; Aitken 1.2343; pi^2/8 = 1.2337 [C, pi8.py, numerical support, not a proof].
- It is not a missing term of S2 or E: the exact marked labels [3,0,1]-[3,1,0] contain -X, so its contribution is already inside 8 - 2pi^2 and c. A packet that uses the literal rule would shift by a finite amount.
- CORRECTION OF MY v3 REVIEW (d): I endorsed H3-0 ("unique basis, substitution before truncation") without restriction. True for p.k, wrong for k1.k2 (pieces of order 0, true order 1). H3-v3/v4 need this restriction,
  and "never lowers omega" holds for p.k only.
### 2. Lean definitions against scan.py [C, mod 2^61-1]
t2lean/leanside.py: my transcription of iTerm, aTerm, fgTerm, bTerm, with label tables parsed from the four commits; moments by own Stein recursion (t2lean/wick.cpp; = the literal gOp in 3 tests, gop.py).
wk/t2cmp.py: each term against scan.py's pieces() at ray zero (own label tables from the trace, eng4). Compared per forest and per exponential: exponent, U, coefficient. The absolute normalisation is 1 (Lean omits 1/prod Gamma; so does the scan).
Two random points at d = 987654321 (generic d mod p), one at d = 4:
- f3i 11f9bc6: 12 of 12 equal, PC, PAC, PBC present and nonzero. f3a dfb9a42: 8 of 8. f3g f3f9ad3: 8 of 8. f3b 62371fe: 14 of 14; the four omitted (BD, ABD, BDE, ABDE) are zero in the scan. bIns of BE evaluates to 0, as it must.
Controls that fail as they must: completion table left out (all four families); extra electron damping in P (i); wrong sign of c12 (i); P degree 5 for 6 in PA (a); d=4 rho at generic d (g); factor of BE (b).
By reading only: the signs of the sums iSharp, aSharp, fgSharp, bSharp (= (-1)^{number of elements}); iConst = setEConst/2, and prod Gamma = 2 (i, g, b), 1 (a).
Not covered: Lean itself was not run (hand transcription); f3h (he6-f3hdef 9c14e9c) not compared; equality of definitions says nothing on integrability.

## Lean definition of f3h (he6-f3hdef, 9c14e9c): AGREES with hs.py T['all']
[C, mod 2^61-1; wk/hcmp.py, t2lean/hside.py] two random points at d = 987654321, one at d = 4. Each class (exponent, U) compared separately.
- Bare, independent of hs.py: objs.numer trace table (scan) with my Stein engine = fhBare (Lean labels + completion) = fhTermUv .one (fhTabN).
- Full density: 9 of 9 classes equal, ratio 1. Also equal: T_A, T_B, T_AB; UV sum; C2; T_C of each of 1, A, B, AB; D letter; T_C(D letter); -Dt+CD; mirror -Et+CE. The 12 Lean terms left by fhSoft_eq (= 16 forests) give the same sum.
- Damping: exponents equal in all classes, so photon parameter once per sharp block, on-shell exponent otherwise.
- [3,1,0]: T_C acts on it and returns it, so AD = CAD and the pair cancels.
- One term differs, harmless: hs.py takes DA = T_A(T_D N) (A after D, 4 classes), Lean takes T_D(T_A N) (UV first as in the rule, 2 classes). Each is invariant under T_C and cancels against its own C term.
  So the full density does not test the order. Lean's AD coefficient was checked separately: H = G (soft coefficient of the A row = hard factor of D), and fhOs = d w/2 + 2x - x^2 is the exact lift of the D2 label.
- Controls that fail: no T_C on [3,1,0]; A after D in the D term only (C term unchanged); f, rho of d = 4 at generic d (passes at d = 4, as it must); completion omitted.
- Constant: prod Gamma = Gamma(4)Gamma(2)Gamma(2) = 6 [H]; neither density contains 1/6. setEConst(4) = 1/3072 in Lean, so 1/18432. The value of setEConst itself was not checked.
By hand: all formulas of SetEF3hSharpDefs were transcribed to Python; all tables (f3hTarget, f3hScalelessCompletion, fhTabN, fhTabA, fhTabAB) were parsed from the commit. Lean not run.
Reference dependence: the subtraction terms are compared with hs.py only; its insertions come from the trace (objs.numer), its T_C rule (orders <= 2) is the same rule as Lean's, so that rule is not independently tested here.

## Review of PROOF-SOFT-v5.md (7c45353) and FIN.md (e8a345b)
### 1. PROOF-SOFT-v5
- (a) Lemma P1: CORRECT for P, PA, PB, Q, QA in b, e, g, complex d with 3 < Re d < 5. Words, position of mu, K gamma_nu, one-loop density and rate a^{-(d-1)/2} rechecked [H]; numerics p1.py (d = 3.6, 4, 4.37; real d only).
  Gap (low, wording): the statement covers b, e, g only. v5 dropped the general form of v4, so the outer photon of P, Q in f3a, c, d, f has no lemma ("no soft face" speaks of the letters).
  The same proof applies: same position of the block. [C, p1acdf.py, d = 4.37] ratio 1 to 12 digits for a P, Q, PA; c P, Q; d P, Q, PA; f P, Q. Add these families to the statement.
- (b) Renaming: use is CORRECT. w_eta has the cut a_i > eta and e^{-lambda^2 a}; every term is absolutely integrable (Lemma R_eta 1), so each moved term may be renamed. Reversal 0 1 1 2 0 2 -> 0 1 0 2 2 1 with (2,0,1)->(0,1,2) and the blocks agree [H].
  2b + h = k2V1 - k1V2 [H]. Only for photon-symmetric weights: at (d,0,inf) with unequal regulator powers the exponents must be permuted as well; one sentence is missing.
- (c) f3j, photon 2 in PA: CORRECT, order 1 [H]. The remark names X = {1}, {0,1} only. For {2} and {0,2}: the row factorises from the photon-0 factor, C on photon 0 makes that O(a0^{-(d-1)/2}), so the product is integrable. Add this.
- (d) Consequence: CORRECT, three kinds separated properly, 16 terms correct with {D,A} defined as the row label.
- (e) P0' step 2/3: correct for a_s >= eta. Step 4(i) lists only f3i, f3j as families with a letter for s'; b {B} (letter E), e {A} (letter E), h (letter C) belong there too (forests BE, AE exist). Wording only.
  Marked-word wording in sections 1, 5, 6, 8, 9 consistent; nothing else found broken. Leftover "canonical", H3-v2, GAP-v2 only in the history sections 15, 16.
### 2. FIN.md
- The copy ends before the three-loop sum: neither 2.8112 +- 0.0148 nor the table of ten values is in it. The verdict below is on the procedure and on the number as quoted by the coordinator.
- Procedure: SOUND. Rule, target error and definitions precede the sum. Later changes (sigma enlarged, new runs for c, e, i) were made after seeing family values and passes, but before a sum, and are disclosed. They were triggered by scatter, not by distance from the target.
  Deviation 0.0085 = 0.6 sigma; with the smaller shift error 0.0092 still 0.9 sigma. So the enlargement does not make the PASS. The Tp_c miss is explained by an independent quadrature and recorded.
  Blinding is weak: single-family values had been read before.
- Normalisation 1/64 = 48/3072: consistent.
- Cannot detect: (i) an error of c or of the ten integrals below about 0.03-0.045 (2-3 units of a3); e.g. a slip of 1/2 in j1 times a2* is 0.043; (ii) errors that cancel between families; (iii) a change of definition made in both c and the letters (harmless for a consistent scheme);
  (iv) errors in the Lean densities other than f3c, f3j (natural, not lifted densities were integrated; rows of b, e, g, h compared at fixed photons); (v) majorants/absolute integrability; (vi) anything at d != 4, the point (d,0,inf), the photon-mass limits.
- Independent reproduction [C, fin/gen.py, fin/integ.cpp]: own traces (Chisholm), own F2 projector (Barbieri-Remiddi, Delta by completing the square), own forests, tropical-sector Monte Carlo in double precision. No table or code of the project. Sign and factor (-1)^n/3 from the one-loop F.
  units a3 = 64 fin f:   one loop 2.0002(4) [2];   f2a 1.4982 +- 0.0033 [1.4933];
  f3c -121.561 +- 0.068 (second run, other sampling and cutoff: -121.61 +- 0.12); FIN M2: -121.490 +- 0.066. AGREES (0.06 percent).
  f3d 76.27 +- 0.33, f3f 76.28 +- 0.23 (mirror pair agrees). FIN shows only its early test values 79.9 +- 2.1, 72.8 +- 1.1, 80.0 +- 4.0; compare with run M.
  Disclosure: I had read their f3c value before running; nothing was adjusted to it. An early version of my generator (derivative as S gamma S) failed the one-loop test and was replaced before any three-loop comparison was kept.
  Not reproduced: self-energy blocks, on-shell rows, sharp-mass P, all soft letters (families b, e, g, h, i, j), and f3a.
- Lesson of that failure: in the form with an extra propagator the F2 integrand is only conditionally convergent on the soft side after the scale integral, and gives a wrong finite value (one loop: 0 instead of 2). FIN's one- and two-loop tests exclude this for its densities.

Added by the orchestrator: the final values in FIN.md (section 3, errors by its rule) are f3c -121.490 +- 0.115, f3d 76.104 +- 0.162, f3f 76.164 +- 0.164. All three agree with the values above.

## Extension: families with self-energy blocks and soft letters (own code), plan fixed before looking at FIN-latest.md

**Plan, fixed before the production runs and before opening FIN-latest.md.**
- Families: f3a, f2b (test, 2.0000), f3h, f3j, f3i, f3g. Tables: `fin/gen.py` (f3a), `fin/gen2.py` (others). Integrators `fin/integc`, `fin/integ2c`.
- Per family 4 chunks of 2^25 points, seeds 101–104, cut 1e13, WSCALE 0.5, CAP 0.7 (the sampler was chosen on 2^20-point pilots by error, all pilots listed below).
- Value = mean of the 4 chunks × (−1)^n/3. Error = max(combined batch error, chunk scatter/√4). Pilots are not combined with it. No change of tables or rule after the comparison.
- Seen before this plan: own pilots (units a₃): f3a ≈ 43.2 ± 0.7 (2^26, old sampler), f3h ≈ 34 ± 2, f3j ≈ 5 ± 2, f3i ≈ 17 ± 2.5, f3g ≈ 4.7 ± 1.1, f2b 1.998 ± 0.008.
  From the old FIN.md: tests f3a 45.1 ± 5.3, 45.4 ± 4.7, f3i 18.5 ± 6.5, 17.7 ± 7.9, and the value f3i 17.732. For f3g, f3h, f3j no reference value seen.
- Two code errors were found by the slope table (not by a value) and fixed before this plan: an array overflow in integ2.cpp; one power of α₀ too many in the f3h D/E nested letter.
- **Numerical failure in the first production run, repaired before any comparison.** Four f3h chunks finished (units ×(−3): −100.22 ± 0.87, −100.58 ± 1.17, −99.66 ± 0.94, −98.38 ± 0.89), four f3j chunks gave −22.39 ± 0.87, −14.1 ± 7.6, −23.0 ± 1.0 and 164 ± 185: single points with garbage weight. Cause (shown on the points with 80 digits): U, y, C computed by numerical inversion lose all digits where one line parameter dominates by more than 10^8. New `integ4.cpp`: U, C, y, Z, Φ from exact integer polynomials (Cauchy–Binet, symbolic cancellation), double-double sum where |Σ| < 10⁻⁸ Σ|terms|; agrees with 80 digits to 10⁻⁹ relative on the 37 worst f3j points. Tables and rule unchanged; all chunks repeated with new seeds 201–204. The first-run chunks do not enter the values.

**Own values, written before opening FIN-latest.md** (4 × 2^25 points, seeds 201–204, integ4; units a₃; f2b: integral)

| family | value | error (rule) | parts |
|---|---|---|---|
| f2b | 2.000 | 0.006 | batch 0.004, scatter 0.006 |
| f3a | 42.985 | 0.204 | batch 0.204, scatter 0.135 |
| f3h | 33.673 | 0.159 | batch 0.149, scatter 0.159 |
| f3j | 7.490 | 0.142 | batch 0.142, scatter 0.019 |
| f3i | 17.927 | 0.171 | batch 0.171, scatter 0.133 |
| f3g | 4.210 | 0.097 | batch 0.077, scatter 0.097 |
Thu Dec 24 17:35:23 CET 2026

**Comparison with FIN-latest.md, opened after the values above were written.** (reference error = error by their rule × 64; in brackets with their shift error)

| family | own | he6 | difference | σ |
|---|---|---|---|---|
| f2b | 2.000 ± 0.006 | 2 (exact) | 0.000 | 0.0 |
| f3a | 42.985 ± 0.204 | 43.361 ± 0.315 (0.115) | −0.376 | −1.0 (−1.6) |
| f3h | 33.673 ± 0.159 | 33.728 ± 0.367 (0.141) | −0.055 | −0.1 (−0.3) |
| f3j | 7.490 ± 0.142 | 7.630 ± 0.561 (0.237) | −0.140 | −0.2 (−0.5) |
| f3i | 17.927 ± 0.171 | 17.732 ± 0.265 (0.073) | +0.195 | +0.6 (+1.1) |
| f3g | 4.210 ± 0.097 | 4.338 ± 0.214 (0.055) | −0.128 | −0.5 (−1.2) |

- Soft coefficients from the own traces, looked at after the code was fixed: D (f3g [1,1,2], f3h [3,0,1] and its row, f3j [2,0,2]) = 16 × the one-loop F₂ polynomial, monomial by monomial; C (f3i, f3j) = 4.000000 × α₀ × two-loop F₂ density at 3 random points each.
- f3c, f3d, f3f repeated with integ4 (2 × 2^25, seeds 301, 302), NOT blind, because the old integrator had the same inversion weakness: values in fin/prod5.out, printed by fin/fin5.py.
- Limits: slope tables test uniform scalings of parameter subsets only; the forest lists and the choice of labels are taken from the documents; f3b and f3e have no own run, so the letters with labels [2,1,1], [1,2,1] are not tested by a value.
| f3c | -121.580 | 0.114 | batch 0.114, scatter 0.070 |
| f3d | 76.129 | 0.135 | batch 0.135, scatter 0.035 |
| f3f | 76.334 | 0.193 | batch 0.119, scatter 0.193 |

## f3b, f3e, second f3a run, and the independent total. Rules fixed before these runs (17:50)

- **Not blind.** FIN-latest.md had been opened (17:36) before this part, and he6's f3b 21.086 and f3e 21.264 had been seen.
- **f3b and f3e** are built separately in `fin/gen2.py`, each in its own photon names, not by the mirror identity. Each family has these letters:
  - the one-loop self-energy with its on-shell row and the true insertion (A on k₁ in f3b, B on k₀ in f3e);
  - the end vertex block (B, A) and the two-loop vertex block P (sharp), and the nested letters PA, BA (f3b) and PB, AB (f3e);
  - with μ inside the photon around μ: D, E, E∘D, and E with the end-block letter.
  Checks:
  - The slope tables give minimum median slopes 0.978 (b) and 0.996 (e).
  - D coefficients, taken from the trace: [1,2,1] (b) and [2,1,1] (e), each 16 × the one-loop F₂ polynomial, monomial by monomial (`soft3.py`).
  - E factorizes exactly into a soft factor and a hard factor at fixed photon parameters (`soft5.py`, ratio 1 to 10⁻¹⁵). No hand coefficient enters.
  - The other tables are unchanged (md5 before and after the edit).
- **Runs:** 4 × 2^25 points each, seeds 401–404, integ4 with `1e13 .5 .7`. f3a: 4 further chunks, seeds 401–404. The f3a value is the mean of all 8 chunks, fixed in advance.
- **Error rule** per family: max(combined batch error, chunk scatter/√k).
- **Total** = Σ of the ten own values/64, with the per-family errors added in quadrature (independent seeds). Members:
  - c, d, f: the integ4 repeats (prod5);
  - a: 8 chunks;
  - b, e: prod6;
  - g, h, i, j: prod4.
  Prediction 2.802738.
| family | own (a3) | error | chunks | he6 | diff/σ_comb |
|---|---|---|---|---|---|
| f3a | 43.266 | 0.151 | 8 | 43.361 | -0.27 |
| f3b | 21.025 | 0.192 | 4 | 21.086 | -0.16 |
| f3c | -121.580 | 0.114 | 2 | -121.490 | -0.55 |
| f3d | 76.129 | 0.135 | 2 | 76.104 | +0.12 |
| f3e | 21.308 | 0.202 | 4 | 21.264 | +0.15 |
| f3f | 76.334 | 0.193 | 2 | 76.164 | +0.67 |
| f3g | 4.210 | 0.097 | 4 | 4.338 | -0.54 |
| f3h | 33.673 | 0.159 | 4 | 33.728 | -0.14 |
| f3i | 17.927 | 0.171 | 4 | 17.732 | +0.62 |
| f3j | 7.490 | 0.142 | 4 | 7.630 | -0.24 |
f3a run 1 (201-204) 42.985 ± 0.204; run 2 (401-404) 43.548 ± 0.221
mirror f3b − f3e = -0.283 ± 0.279
**total of ten own values (1/64 units): 2.80912 ± 0.00786; prediction 2.802738; difference +0.00638 = +0.81σ**;  χ² against he6 per family 1.6 for 10

(Table above: the own values written first, then the he6 column added from FIN-latest.md; σ_comb = own error ⊕ he6's error by their rule.)

**Comparison and limits of the total.**
- The two f3a runs differ by 0.563 ± 0.30 (1.9σ). The rule fixed in advance (mean of 8 chunks) gives 43.266 ± 0.151, −0.3σ from he6. The difference between the runs points to errors near the upper end of what is quoted.
- Mirror pair, computed separately: f3b − f3e = −0.28 ± 0.28 (1.0σ) [verified by computation].
- Total of the ten own values = 2.80912 ± 0.00786 (1/64 units), against the prediction 2.802738: +0.81σ.
- What the total tests: a₁-side value of c to about ±0.008 at 1σ, with densities, letters and soft coefficients that do not use project tables or code. All ten families are from integ4.
- Limits:
  1. Not blind for b and e, nor for the second f3a run, nor for c, d, f with integ4.
  2. c, d, f have only 2 chunks, so their scatter has 1 degree of freedom; there the batch error decides.
  3. The forest lists, the assignment of labels to families, and rule F0 are taken from the documents.
  4. Convergence is supported only by sampling and by the slope tables (uniform scalings of parameter subsets). There is no majorant.
  5. Everything is at d = 4 and λ = 0, Λ = ∞: nothing about DR, finite regulators or TOT-D.
  6. The f3i/f3j residual-mass term on the soft line has no separate letter (coefficient 0). It is integrable without one in my representation, by the slopes only.
  7. The errors assume independent chunks; heavy tails are not excluded (the largest single-point share is ≤ 8·10⁻³ of a chunk).
- Rerun instructions: `fin/README.md`.
