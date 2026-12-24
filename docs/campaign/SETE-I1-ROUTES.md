# Set (e): the integral I₁, archive of the offline work

Date: 2026-12-24. **Offline computations and arguments, not Lean proofs.** The Lean target is open.
The earlier running worker reports are kept unchanged in [SETE-I1-ROUTES-LOG.md](SETE-I1-ROUTES-LOG.md);
where the two differ, this file is right. Scripts and data named in those reports are not in the repository, apart from the two
certificates in `scripts/numerics/set_e_i1_certificates/`.

Marks: **[L]** proved in Lean; **[E]** exact offline computation (rational or symbolic arithmetic); **[N]**
numerical; **[A]** argued on paper, not refereed unless said; **[O]** open. An [E] value obtained through
the word-integration program is only as good as that program (gap G4). Where notes disagree, the final
audit of the old route is followed, and this is said.

Notation: z_k = ζ(k), L = log 2, A4 = Li4(1/2), A5 = Li5(1/2), FP = finite part.

## 1. Target and link to Lean

    int J3 = π² ζ(3)/2 − 5 ζ(5) = −5 z5 + 3 z2 z3 = 0.747274275175038722934428892170...
    i1PInt 0 = −int J3 = 5 ζ(5) − π² ζ(3)/2 = −0.747274275175...

- Lean target **[O]**: `i1PInt 0 = setELaurentI1 0`, where `setELaurentI1` is the constant
  −π² `zeta3`/2 + 5 `zeta5` (the LR96 value). It is the one master input left in
  `tendsto_setECombination_physical_of_I1`; `hasTruncLaurent_setEMasterI1_of` also takes analyticity at 0.
- **[L]** `i1PInt_zero_eq_unitElectronPeriod`: `i1PInt 0` is minus the integral over the positive
  4-dimensional orthant, in the gauge y₂ = 1, of `i1LastPhotonGrouped`;
  `integrableOn_i1UnitElectronPeriod` gives integrability. `i1PInt_zero_eq_groupedElectronPeriod` is the
  same statement in the gauge y₀ + y₄ = 1.
- J3 is the offline form of that density. With α = y0y2+y0y3+y1y3, β = y1y3+y1y4+y2y4, δ = α−β, and
  v_i = a_i + b_i x the affine forms of `i1LastAffine`, group i (i = 0..7) carries log v_i:

      T(P,Q;i) = log a_i log|r_Q/r_P| + Re Li2(1−r_P/r_i) − Re Li2(1−r_Q/r_i)
      r_i = a_i/b_i   (no Li2 terms if b_i = 0)
      J3 = y2/(2δ) [Gb/β² + Ga/α²] + Σ_rows d_(r,P) Σ_i sign_i [log a_i/r_P + log|r_P/r_i|/(r_P − r_i)]
      Gb = T(10,8;0)−T(10,8;2)+T(8,13;4)−T(8,13;6)+T(9,10;1)−T(9,10;3)+T(9,13;7)−T(9,13;5)
      Ga = T(8,11;0)−T(8,12;2)−T(8,11;4)+T(8,12;6)+T(11,9;1)−T(12,9;3)−T(11,9;5)+T(12,9;7)

  The coefficients d and signs of the rows are in `SetEI1J3Def.lean`.
- **[L]** (added later on 2026-12-24) The identity `i1LastPhotonGrouped` = J3 holds almost everywhere, and `i1PInt 0` = −int J3
  (`i1PInt_zero_eq_neg_integral_i1J3`, `SetEI1J3*.lean`; the row coefficients d are in `i1J3D`). Before that it was checked numerically only (20–30 digits
  at two points; the audit compares J3 with quadrature of Q/(U F²) to 14 digits). 

## 2. The old route (recommended)

"Old" means the route from J3 with no preliminary integration by parts.

### 2.1 Steps

1. Chart y = (ut, p(1+t), 1, t, q(1+t)), Jacobian t(1+t)², a bijection of the orthant. A = group 0 of
   J3, B = groups 1–7. Only A + B is integrable; A and B separately diverge. **[E]**
2. At fixed p, q: finite parts over t and u of A + B give the ordinary integral; both groups take the
   same principal value at u = p/q. For A the order u, t needs no correction. **[A]**, the order change
   checked **[N]**.
3. Two changes of order for A, then four integrations of A (order u, p, q, t; 30, 199, 130, 44 terms).
4. B in two charts with w = 2/g + 1/g², integrations t, u, s: for p > q, p = s+(1+s)w, q = s; for p < q,
   p = s/(1+w), q = s+w. On both sides c² = (1+p)/(1+q) = (1+w)^(±1).
5. The cut in (s,w) is changed to the common cut (p first, then q): four corrections.

The assembly, words listed from inner to outer:

    int J3 = FP(u,p,q,t) A + S1 + S2 + B> + B< + E1' + C3 + C4' + C6'

**Swap rule [A; second reader, below].** Call f of class E if it is locally bounded and at both 0 and ∞
differs from a polynomial in log x (one for each end) by a power of x. If F(x,y) = Σ a_i(x) b_i(y)
+ 1_{y<1} Σ_k (log y)^k h_k(x/y) + R(x,y) (finite sums; a_i, b_i, h_k in E; R integrable for dx dy/xy), then

    FP_y FP_x F − FP_x FP_y F = Σ_k FP_v [ h_k(v) (−log v)^(k+1)/(k+1) ]        (dx/x etc.)

S1, S2 are its two uses: (t,p) at (∞,0) and (t,q) at (0,0).
**Change-of-cut corrections [A]**, from the second finite-part theorem (compare two sets of endpoint
weights face by face; L = log of the radial variable):

    E1' = − int Σ_k f_k(c) (−2 log c)^(k+1)/(k+1)          f_k: coefficient of log^k s ds/s, s → 0, p<q
    C3  = + int Σ_k g_k(q) (−log(1+q)/2)^(k+1)/(k+1) dq    g_k: c → ∞, q fixed, p>q, polynomial in log c
    C4' = − int Σ_k e_k(p) (log(1+p)/2)^(k+1)/(k+1) dp     e_k: c → 0, p fixed, p<q, polynomial in log c
    C6' = − Σ_{sides, j} FP int H_j(v) (−log V)^(j+1)/(j+1) dv/v

For C6': r = 2/g, v = s/r, H_j the coefficient of L^j dlog r dlog v at r → 0; V = v for p>q, 1+v for p<q.

### 2.2 The final pieces

| piece | value | mark | terms |
| --- | --- | --- | --- |
| A | 21/2 z5 + 4 z2 z3 | [E] | 30 → 199 → 130 → 44 |
| S1 | 11/4 z5 + 3/2 z2 z3 | [E] | 17 |
| S2 | −2 z2 z3 | [E], recomputed by a second reader | 1 (input 201) |
| C3 | 5/4 z5 − 11/2 z2 z3 | [E] | 18 |
| C4' | −15/4 z5 − z2 z3 | [E] | 36 |
| B> (p>q) | 5.90060848185662 | [N]; integrand [E] | 293 → 7,833 → 7,483 → 1,047 |
| B< (p<q) | 6.24571014902236 | [N]; integrand [E] | 322 → 7,743 → 8,306 → 778 |
| E1' | −10.24230485026177 | [N]; integrand [E] | 75 |
| C6' | −6.371799822341515 | [E] | input 151+36 and 155+40 |

    C6' = 67/16 z5 + 117/16 z2 z3 − L⁴/12 − 5/2 z2 L² − 463/80 z2² − 2 A4 − 9/2 z2 L − 9/8 z3

The two sums that close the route, each **[E]** as an identity between word expansions:

    A + S1 + S2 + C3 + C4' = 43/4 z5 − 3 z2 z3            (certA.jsonl, 99 rows)
    B> + B< + E1' + C6'    = −63/4 z5 + 6 z2 z3           (raw_cert.jsonl, 549 rows)

### 2.3 Certificates

Each row is one of the identities for iterated integrals on [0,1] with letters 0, ±1, ±i (pullback under
y → (1−x)/(1+x); pullback under y → x²; signed stuffle minus shuffle), possibly shuffled with a further
word, times a rational. The checkers verify in exact arithmetic that the rows sum to the stated difference;
they do not search, fit or use floating point. They do **not** prove the three identities (the audit
tested them to 6·10⁻⁵¹, **[N]**) or that the input words are the integrals (G4).

- `raw_cert.jsonl`: D 149, S 220, P 180 rows; input `raw4.jsonl`, 750 entries (558 words).
- `certA.jsonl`: D 51, S 24, P 24 rows, letters 0, ±1; input `Awords.json`.

### 2.4 Audit verdict

**Confirmed with gaps**: nothing was found wrong; value and certificate are confirmed; the finite-part
matching is confirmed numerically and proved only in sketch; no step rests on a numerically identified
constant. The audit tested the change-of-cut corrections and S1, S2 as sums, not term by term; its total
from its own quadratures is 0.7472744 against 0.7472743.

Gaps, true numerically and **[O]** as proofs:

- **G1** expansions polynomial in logs with smooth coefficients, uniform at the corners, for A after u
  and after u, p, and for B after t, u (B2).
- **G2** that FP_q FP_p of A2 + B2 is the ordinary integral, though neither is integrable alone.
- **G3** vanishing of the nonintegrable coefficient of B2 on the diagonal p = q (argued by continuity).
- **G4** the integration steps are exact computations by one program, checked at points only.
- **G5** the corner u, t → ∞ of the fibre, which the gluing note did not treat (it called (∞,0) the only
  mixed corner). On the rays tested the density is linear in the logs, so it gives no correction.

Second reader of the swap rule: confirmed as stated; one repair in the y-first step (the constant term
must be taken in log δ for the lower cut δ, not in the upper cut; the difference dies under the outer FP);
S2 recomputed without the rule, to 48 places. The hypotheses cannot simply be weakened (counterexamples
for infinite sums, o(1) errors, a missing 1_{y<1}, a second scale x ≈ y²).

**Not covered by the swap rule**: E1', C3, C4', C6' (they compare two cuts, not two orders: edge scales
change by c², (1+q)^(−1/2), (1+p)^(−1/2), and C6' by v or 1+v), their vertex normalisations and the face
with pq finite; the (u,t) interchange with its principal value; for S1, the further FP in q and uniformity
in q. 

Update, later on 2026-12-24: paper proofs of G1, G2, G3, G5 and of the change-of-cut theorem ("G6") were written
and audited independently: **proved on paper, conditional on G4**, after repairs. The audit also tested C3, C4', E1'
and C6' one by one with its own quadratures; all agree. G4 stays open; the identity `i1LastPhotonGrouped` = J3 is now proved in Lean.
The proofs are not in the repository.

### 2.5 What a Lean proof needs beyond elementary steps

- Finite parts in two variables: swap rule, change-of-cut theorem, expansions of words at corners. No
  precedent in the repository; the widest uncertainty.
- Letters vanishing inside the range of integration, in the t and u steps (t: 1 of 26 letters per side,
  46 terms; u: 5 and 6 of 22 letters, 2,468 of 7,833 and 2,398 of 7,743 terms), and one principal value.
  `MovingWordFamily` requires positive moving letters. No design has been tested.
- A packed kernel certificate with a soundness theorem (prototype only), for sums of thousands of terms.
- Words with letters ±i, an Abel-type limit for the stuffle (158 of the 180 stuffle rows), weight 5.

## 3. The new route (fallback)

J3 = I1 − div(K u), with K = y2/(2δ) (Gb/β + Ga/α), u = ∂₄/(y1+y2) + ∂₀/(y2+y3) **[E]**, pointwise
check **[N]**. I1 has weight one. The boundary faces y4 = 0 and y0 = 0 give int J3 = int I1 + 2 int B3
(boundary limits **[A]**). The domain is cut at D = y0y4 − y1y3 = 0, and on each side I1 = P + Q with
both parts absolutely integrable.

### 3.1 Solved, and not

| piece | value | status |
| --- | --- | --- |
| P, D<0 | 8.815731343208843281 | closed form **[E]** |
| Q, D<0 = G1 + G2 | −8.006949496865750171 | exact up to two one-variable integrals **[E]**; values **[N]** |
| P, D>0 | −5.871052604905145066 | closed form **[E]**, derived twice |
| Q, D>0 ("block A") | 8.169598963759273309 | closed form **[E]** (order changes **[A]**), 108 places **[N]** |
| 2 int B3 | −2.360053930022182631 | absolutely convergent pieces, 130 digits **[N]**; no closed form |
| sum | 0.747274275175038722 | agrees with the target **[N]** |

    P(D<0) = 2 [L⁵/60 − 5/3 z2 L³ − 49/40 z2² L + 11/8 z2 z3 + 365/64 z5 − 2 A5]
    P(D>0) = L⁵/15 − 2/3 z2 L³ − 49/10 z2² L + 3/8 z2 z3 + 27/4 z5 − 8 A5
    Q(D>0) = −57/4 z5 + 15/8 z2 z3 + 8 A5 + 79/10 z2² L + 2/3 z2 L³ − L⁵/15
    all of D>0 = −15/2 z5 + 9/4 z2 z3 + 3 z2² L                                          [E]

**Only numerical [N], derivation [O].** With G1 split into an even part G1_EE and the rest, closed forms
of the following were found by integer-relation search (PSLQ) at 100 or more digits:

    block B:  G1_EE + 2 int B3 = (6195 z5 − 19440 z2 z3 − 9600 A5 + 720 z3 L² − 3576 z2² L
                                  − 2240 z2 L³ + 80 L⁵)/1920
    B and C:  G1 + G2 + 2 int B3 = (−4275 z5 − 960 z2 z3 + 1920 A5 − 264 z2² L + 1600 z2 L³ − 16 L⁵)/480

Block C is G1_rest + G2, the difference of the two lines (one note labels the second line itself C).
G1_rest and G2 each contain ±(4/27) π³ Cl₂(π/3); the open statement for C is that G2_strange (42 terms)
+ G1_rest_strange (202 terms) is alternating. For B no derivation is known. int B3 alone satisfies no
relation with the alternating constants at the precision tried (PSLQ evidence, not proof), which suggests
it cannot be derived alone. With the second identified form the pieces give the target exactly; that is
not a proof. ("Block A" here is not the group A of section 2.)

### 3.2 Convergence

- D<0: fan certificate for P **[E]**. Q = I1 − P is as integrable as I1, whose convergence on this side
  rests on power counting along rays **[N]**.
- D>0: I1 has an exact ray certificate **[E, A]**, and the split was audited with independent code: confirmed, no error found. Its estimate 1 was
  re-checked exactly; estimate 2, only sketched in the original, was then proved with 13 fan
  certificates (**[A]** with exact certificates; a second reading is **[O]**).

### 3.3 Why it is the fallback

Two of its three final blocks have no derivation; its last letters lie over ℚ(√5, i, i√3) and further
fields (D<0: √−7 and a quartic); the golden-ratio point of the last step must be passed by continuation of
the sum; the P side needs a different change of fibre variables for each term. Block A itself uses one
change of order with a finite-part correction at infinity, so the new route does not avoid that theory
entirely. Its size estimate overlaps that of the old route (section 5).

## 4. Corrections of earlier statements

1. The listed exact value of C6' omitted the weight-3 terms −9/2 z2 L − 9/8 z3. They cancel against
   terms of B> + B< + E1'; the numerical total was unaffected.
2. Term counts of the p<q chart are 322 → 7,743 → 8,306 → 778. The earlier 328 and 6,959 were wrong
   (the audit first copied them, then corrected them from the stored data).
3. The change of gauge to y₂ = 1 is **already in Lean** (`i1PInt_zero_eq_unitElectronPeriod`). The first
   form of the audit listed it as missing.
4. "B> + B< + E1' + C6' = −63/4 z5 + 6 z2 z3 is not proved" (555 words, 40 digits) is superseded by the
   exact certificate. No unproved constant relation remains in the old route.
5. Closed values of A, E1, C4 quoted for the first derivation (another order, golden-ratio chart) were
   PSLQ identifications. The final route does not use them.
6. The separate values Q3_EE and Q3_rest of block A are **finite parts**; the separate improper integrals
   diverge. Their sum converges and is unchanged.
7. Early values of groups 1–7 (1.36006..., 5.0118...) were wrong: a principal-value pole was ignored.
8. The estimate of about 180,000 lines applied a per-term rate to mostly generated data; the estimate of
   15,000 lines for the integration-by-parts version was withdrawn before the route was complete.

## 5. Size, and what is approved

All line counts are **estimates**, not measurements.

| | old route | new route |
| --- | --- | --- |
| total Lean lines | 32,000–72,000 (12,000–28,000 generated) | 37,000–83,000 |
| largest sum before a step | 8,306 terms | 10,967 terms |
| largest items | B charts 6,000–14,000 each; finite parts 6,500–15,500 | D<0 9,500–21,500; D>0 Q 8,500–19,500 |
| least certain item | finite-part theory | final constants, 4,500–12,000 |

Basis: term counts of the word program; the rate of the I₇ proof (3,054 lines, of which 336 are data);
a packed-certificate prototype (573, 1,037, 1,854 terms at weight 2–3 check in 64, 114, 206 s, about
0.11 s per term, up to 10.2 GB). At weight 4 cost follows the number of products: one check of 617 terms
did not finish in 600 s in one piece, while its final sum cut into six took 121 s (the merge was not run),
so the largest weight-4 sums must be cut. Total kernel time, extrapolated: several hours of one process
for either route. The ranges overlap; size alone does not decide.

**Approved (author, 2026-12-24): only the first Lean step**, the swap rule and the instance
S2 = −2 ζ(2)ζ(3), in two packets capped at 3,000 lines together, raised by the author to 4,200 the same day (estimated 1,600–2,900; the lemma on
expansions of words is the uncertain part). It tests whether the finite-part theory is affordable: if the
hypotheses follow from one general lemma on words, take the old route; if each letter or face needs its
own argument, reconsider the new one. It covers S1 and S2 only, not the change of cut. **The full proof of
I₁ is not approved**; it comes back to the author with the measured cost. Result: the step is
proved in Lean (`s2_hasIterFP`; 4,081 lines, against an estimate of 1,600–2,900).

## 6. Earlier routes, not used

- The first Lean route (145 files `SetEMastersI1[A-Z]*.lean`, 21,469 lines) stopped at quadratic letters
  and non-integrable pieces. Its reductions, including the two theorems of section 1, are reused.
- The dispersive method of Laporta and Remiddi (Phys. Lett. B 356, 390): cuts and outer integrals agree
  numerically with the two-loop vertex and the target, but no explicit form of the key function was found.
- Splits of J3 into charts with constants at the golden ratio and at i, and splits I1 = P + Q over the
  whole domain without the cut at D = 0: superseded by sections 2 and 3.
