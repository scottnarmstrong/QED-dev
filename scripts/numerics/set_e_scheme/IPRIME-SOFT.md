# The soft terms at fixed regulators (Proposition C)

schemeB, 2026-12-24; repaired the same day after a second reading (changes in §7). Paper only: no Lean, no commit. Scripts and outputs: folder `iprime` of the schemeB packet.
Marks: [P] proved here by hand; [X] exact enumeration; [N] numerical; [A] taken from elsewhere.
AUDIT, AUDIT-V5 = the audits of the iprime packet; INPUTS = `LAPTOP-TOTM-INPUTS.md` (Propositions A, B); PS = `PROOF-SOFT-v6.md`.
**Second reader (AUDIT-V5):** the splitting lemma (§3) and joint integrability (§2) hold; the three repairs asked for are made here.

## 0. Result

1. **Proposition C holds.** I tried to refute it and could not. At d = 4 and fixed 0 < λ < Λ < ∞ every soft term of f3b, e, g, h, i, j, every label of S₁ and S₂, and every letter of a₂, j₂, y₂ converges absolutely **by itself**. No grouping is needed. (For f3h the terms D and E are the groups D − BD, AD − ABD and their mirror images, as in Lean; see §3.)
2. I had found the same argument independently (contour estimate of Proposition A). The version in AUDIT §4 is shorter, and I adopt it. Three things had to be added:
   - *Joint* integrability in all Schwinger parameters (electron and photon). The Lean integral ∫J_f is of this kind, so "electrons first" is not enough.
   - A proof of its step 4, with a check on the packets' definitions (§3).
   - Step 5 (deleting the extra pairs of D and DC) is not needed for convergence.
3. **No cut-off η is needed at all.** The pointwise identity is integrated directly against R_u. So (I′), Lemma R_η and (FAM) leave row M1 (§5).
4. The worry about [2,1,1] with undamped photons is unfounded. Without Pauli–Villars only [3,0,1], [3,1,0] and their mirror images diverge in the ultraviolet, and their difference converges. So a grouping matters only for Λ → ∞, not for η → 0.

## 1. Attempts to refute

| attack | result |
|---|---|
| A soft label diverges in a subintegration | Not with Λ < ∞: each photon gives (1+\|k\|)⁻⁴. With Λ = ∞ the k₂ integral of [3,0,1] and of [3,1,0] diverges logarithmically; [2,1,1], [1,1,2], [1,2,1], [2,0,2] converge. [N] table below |
| S₁ has density const/a, integral ln(Λ²/λ²) | False (also AUDIT R5). The density is −4J(a), J(a) = ∫β(a+β)⁻²e^{−β²/(a+β)}dβ, which is ~ ln(1/a) at 0 and ~ 1/(2a) at ∞. At λ = 0.7, Λ = 3: ∫reg·J = 0.6173606, not ½ln(Λ²/λ²) = 1.455 [N, `s1_eta.out`] |
| The list of labels is incomplete | All irreducible two-photon words with every place of the vertex give exactly [2,1,1], [1,1,2], [1,2,1], [3,0,1], [2,0,2] [X, `words2.out`]. Word 1122 is reducible; with a hard interval over its cut it has at most 3 poles, so ω > 0. Rows give [3,1,0]; T_C gives [2,2,0], p·k₂[2,2,0], [3,1,0] (`soft/tc_labels.out`) |
| f3h has a further two-soft term X, not in the list | X is common to T_D(N) and T_D(T_BN) and cancels identically (`DEF.md` of the f3hdef packet, §4). The Lean density does not contain it. It would converge too: both momenta occur in its denominators |
| A label has a photon that occurs in no denominator | No: see §2.3 |
| T_C, T_D coefficients are not hard functions, or depend on soft variables | Tested on the definitions: §3 |
| One soft term of a family diverges on a UV ray | No. All rays with entries 0, 1, 2 (f3b, g, i: 2059; f3h, j: 665), each soft term separately, d = 4: least margin **1** with the Pauli–Villars weight, 0 without it [N, `rays_uv_{b,g,h,i,j}.out`] |

*Cut-off integrals* over {a_i > η}, λ = 0.7, Λ = 3 [N, `s2_eta.out`, trapezoid rule; the grid error is about 10⁻³]:

| η | 10⁻¹ | 10⁻² | 10⁻³ | 10⁻⁵ | 10⁻⁶ | Λ = ∞, η = 10⁻³ → 10⁻⁶ |
|---|---|---|---|---|---|---|
| [2,1,1] | 0.20025 | 0.24485 | 0.24592 | 0.24593 | 0.24593 | 0.4137 → 0.4191 |
| [1,1,2] | 0.13123 | 0.15707 | 0.15751 | 0.15752 | 0.15752 | 0.2538 → 0.2556 |
| [2,0,2] | 0.15524 | 0.19590 | 0.19693 | 0.19695 | 0.19695 | 0.3554 → 0.3609 |
| [3,0,1] | 0.34161 | 0.54478 | 0.57012 | 0.57271 | 0.57274 | 2.1410 → 4.7560, **diverges** |
| [3,1,0] | 0.44245 | 0.66107 | 0.68665 | 0.68924 | 0.68927 | 2.3104 → 4.9262, **diverges** |
| [3,0,1] − [3,1,0] | | | | | | −0.1694 → −0.1702 |
| S₂ | 2.55989 | 3.10157 | 3.11082 | 3.11090 | 3.11090 | 5.0888 → 5.1197 |

The limits agree with the auditor's contour values (0.246, 0.1575, 0.197, 0.573, 0.690).

## 2. Proposition C

**Setting.** d = 4, 0 < λ < Λ < ∞, R_u(a) = ∏_i reg(a_i), reg(a) = e^{−λ²a} − e^{−Λ²a} ≥ 0. A *term* is one entry T_S, T_X T_S or T_{DC}T_S of a family's forest list, or of the densities of a₂, j₂, y₂, S₁, S₂, as a function of all its Schwinger parameters (α, a), powers α^{ν−1}/Γ(ν) included.

**Proposition C [P, given (N), Prop. I(a), Propositions A and B].** For every term T,

    ∫ R_u(a) |T(α, a)| dα da < ∞.

### 2.1 Three estimates (from Proposition A)
On the contour k_i⁰ → σ + ik_i⁴, with 0 < σ < min(λ, 2/n), c ≥ 1 photons over a line and K the sum of their momenta:
- (E1) *Line.* Re D ≥ c₀(1+|K|²) and |D| ≤ C Re D.
- (E2) *Lifted line.* For every integer r ≥ 0: ∫α^{ν−1}Γ(ν)⁻¹|D^r e^{−αD}|dα = |D|^r(Re D)^{−ν} ≤ C(1+|K|²)^{r−ν}. For r = ν this is a constant; for r > ν it grows, and the line must not be estimated alone (§2.4). A numerator taken from the line costs at most C(1+|K|).
- (E3) *Photon.* ∫reg(a)|e^{−ak²}|da ≤ C(1+|k|)⁻⁴.

At fixed (α, a) the Gaussian momentum integral is the same on the shifted contour. So |T(α, a)| is at most the integral of the modulus over the contour, and Tonelli gives joint integrability in (α, a) as soon as the momentum integral of the product of these bounds is finite.

### 2.2 One soft photon
A kept monomial is K^iD^{−n} with order 2 + 2i − n ≤ 0, so n ≥ 2 + 2i. (Terms of lower order have larger n.) By (E1)–(E3) its integrand is at most C(1+|k|)^{−4+2i−2n} ≤ C(1+|k|)⁻⁸. This covers σ, J, U, S₁ and every T_C label. ∎

### 2.3 Two soft photons

| label | line for k₁ | line for k₂ |
|---|---|---|
| [2,1,1], [2,2,0], [3,1,0] | D₁ | D₂ |
| p·k₂[2,2,0] | D₁ | D₂⁻² with p·k₂: at most C(1+\|k₂\|)⁻³ |
| [1,1,2], [1,2,1] | D₁ | D₂ |
| [2,0,2], [3,0,1] | D₁ | D₁₂ |
| images under k₁ ↔ k₂ | the same, exchanged | |

All other lines are bounded. What is left is at most

    C ∫∫ (1+|k₁|)⁻⁴ (1+|k₁|)⁻¹ (1+|k₂|)⁻⁴ (1+|k₂+w|)⁻¹ dk₂ dk₁,     w ∈ {0, k₁},

finite by Hölder (4/5 + 1/5), uniformly in w. The labels of S₂ are these labels and products of one-photon labels. ∎

### 2.4 Hard factors
By §3, a soft term is a finite sum of products (label density in the soft parameters) × h(α_h, a_h) × ∏(UV block densities), in separate parameters.
- *h* is a Taylor coefficient at zero soft momentum of a hard amplitude on shell. A derivative in a soft momentum acts on a numerator or on e^{−αD}. The second gives α∂D, which costs |∂D|/Re D ≤ C. So Proposition A(c), with every line covered by a hard photon, bounds ∫R_u|h|. For h take the whole numerator, not single labels (AUDIT R3), because contracted lines have r ≥ ν. With I the trace integrand and N_lift = I·∏_eD_e^{ν_e} the lifted numerator,

      ∫∏_eα_e^{ν_e−1}Γ(ν_e)⁻¹|N_lift e^{−Σα_eD_e}|dα = |I|·∏_e(|D_e|/Re D_e)^{ν_e} ≤ C|I|,

  and Proposition A applies to I. This uses (N) as an identity of integrands.
- *Sharp UV block densities:* Proposition B with (E2).
- *On-shell row part* Ins·[u f + ρ]e^{−Vx²}: a massive one-loop density, Proposition A at n = 1. If its photon is soft (rule 5 of PS §1), it is the row label [3,1,0] of §2.3.

R_u is a product over photons, so the integral of a product is the product of the integrals, each finite. UV terms without soft letter and the bare terms are the same argument without a label. ∎

## 3. Step 4: the coefficients are hard functions

**Lemma [P, given (K1) of `H3-v4.md`].** Let X be the soft set and S compatible with X. Then T_XT_S is a finite sum of products as in §2.4. **For f3h** and X = D the statement is about the groups T_D(N) − T_D(T_BN) and T_D(T_AN) − T_D(T_AT_BN), that is D − BD and AD − ABD, and about their mirror images for X = E. T_D(N) alone also contains the two-soft term X of §1, which cancels in the group. J_f contains only the groups.

*Proof.*
1. Fix all (α, a) and the soft momenta κ, and integrate the hard momenta. By Prop. I(a) the UV blocks of S separate. A line covered by no hard photon keeps its factor e^{−α_eD_e(κ)} and numerator; the soft photons keep e^{−a_xκ_x²}. All the rest is one function H(κ; α_h, a_h). It is entire in κ, because it is a Gaussian integral.
2. *T_C.* The rule expands in κ with the D_e of the soft lines exact, averages over the directions transverse to p, replaces p·k by (K − D)/2, and truncates by order. Only H and the soft numerators are expanded. So each kept monomial K^iD^r(soft exponentials) has as coefficient a finite linear combination of ∂_κ^βH(0; α_h, a_h). These depend on the hard parameters only. The rule p·k → (K − D)/2 is linear in the monomials with constant coefficients, so it cannot mix soft variables into the coefficients.
3. *T_D.* By definition T_DN = c_D·Λ_D, with c_D := lead_D(N)/lead_D(Λ_D), the coefficient at the true leading order. By step 2's argument the leading part is a finite sum Σ_wc_w ⊗ (label w) with hard c_w. **By (K1) of `H3-v4.md` it has the one label Λ_D**, so c_D is a combination of ∂_κ^βH(0). (With two labels the quotient would depend on the soft parameters.) The product k₁·k₂ stays in the label and is not split (rule H3-0); the kept labels contain it no longer.
4. *T_{DC} = T_C(T_DN) = c_D·T_C(Λ_D):* T_C acts on the label only, and gives the labels of §1.
5. *Row part in X:* its photon is soft, so it belongs to the label, not to H. ∎

**Check on the definitions [N].** For each soft term I evaluated the writers' exact formulas on 26 soft × 26 hard random points and computed the rank of the matrix. A finite sum of r products has rank ≤ r; a term that does not split has full rank.

| family | terms | soft parameters found | rank |
|---|---|---|---|
| f3b | E, BE, AE, ABE, DE, ADE | a₁, α₅ | 1 |
| | D, AD | a₀, a₁, α₃, α₄, α₅ | 1 |
| f3g | D, AD | a₀, a₁, α₃, α₄, α₆ | 1 |
| f3h | C, AC, BC, ABC | a₀, α₃ | 3 |
| | DC, EC | a₀, α₃ | 2 |
| | ADC, BEC | a₀, α₃ | 1 |
| | D, AD; E, BE | a₀, a₁, α₃, α₄; a₀, a₂, α₃, α₅ | 1 |
| f3i | C, AC, BC, PC, PAC, PBC | a₀, α₃ | 1 |
| f3j | C, AC, CD, ACD, PC, PAC | a₀, α₃ | 1 |
| | D, AD | a₀, a₁, α₃, α₄ | 1 |

With every other set of soft electrons that was tried the rank is 25 or 26, and a bare term has rank 26 (controls, f3b and f3h). The first pivot after the rank is below 10⁻⁴⁹. (`split_rank_{b,g,h,i,j}.out`)
AUDIT-V5 §2 repeats the test on the Lean definitions with an independent evaluator, exponentials and the true mass insertion of `jSharp` included: the same ranks for all 36 soft terms. One more cut is found: DE, ADE of f3b also split with the soft set a₀, α₃, α₄.
So the splitting holds exactly where the lemma says, also for the terms where the rules p·k → (K − D)/2 and T_C(T_DN) matter (f3h).

## 4. What this gives

**Corollary [P, given the inputs of Prop. C].** Fix 0 < λ < Λ.
1. J_f R_u is integrable in the packet's own parameters, for all ten families, and ∫R_uJ_f = Σ_T ±∫R_uT, term by term.
2. S₁, S₂, F, F′, j₁, a₂, j₂, y₂ at (4, λ, Λ) are absolutely convergent integrals, and each product of lower functions is the integral of the product density.
3. Theorem S holds pointwise in the photon parameters after the electron integration and the renaming of photons (PS §5, §7.3). By 1, 2 and the symmetry of R_u it integrates to **Σ_f∫R_u(soft terms of f) = S₁J₂ + S₂F at (4, λ, Λ)**. No η occurs.

*Comparison of the two routes to E = 0 at fixed regulators.* Lemma R_η needs a cut-off, (I′) and (FAM). Prop. C needs none of them, and is shorter.

*Not affected.* (FAM) is still needed for λ → 0 and Λ → ∞ (hmodel) and for d near 4 (hDR, and B.3 on the DR side). Prop. C gives no uniformity in (λ, Λ) and says nothing at (d, 0, ∞).

## 5. Row M1 with Proposition C

> **M1.** For m > 0, e ≠ 0, 0 < λ < Λ, λ < 2: Σ_f rm_f + ctCoeff = (1/64)(−j₁a₂ − j₂F + y₂F′)(4, λ, Λ), exactly.

It needs, all at d = 4:
1. TOT-M with inputs (i)–(iii);
2. (N) for the ten families and for the two-loop graphs;
3. Prop. I(a), (c), V♯ = W♯, and the forest identity for the UV letters;
4. (H1)–(H3) for the sharp letters, which give Theorem S;
5. Propositions A, B, C;
6. the ring identity (AUDIT-5A §1).

It does **not** need hdiag, (FAM), (I′), Lemma R_η, or a majorant of a₂, j₂, y₂. (Those majorants are needed for the limit of the right side.) The complete deduction is in `ASSEMBLY-GAP-v6.md`.

## 6. Limits of this file

- Proposition A is used with the repairs R1, R2, R6 of AUDIT. (H1)–(H3), (N) and Prop. I are used as given.
- The rank test (60 digits) and the ray test are floating-point computations at random points, for f3b, g, h, i, j (f3e is the mirror image of f3b). The proof does not rest on them. The ray lists are not complete fans.
- For f3j my rank and ray tests used numerators without the exponentials and without the true mass insertion. AUDIT-V5 has closed this gap: rank 1 on the Lean density. Its ray test on the Lean terms also lets electron parameters tend to infinity: least margin 1 with the regulators, each soft term alone [N, not a complete fan].
- For f3i my ray test sets the variables that vanish at the soft point to 0, as the definition does.
- (K1) is used as given. Its evidence is exact modulo a prime (`H3-v4.md`, O4), plus the rank tests.
- The repairs of §7 have not been read again.

## 7. Changes after the second reading (AUDIT-V5)

| # | place | change |
|---|---|---|
| S1 | §3 step 3 | "c_D is hard" is not a consequence of step 2; it uses (K1) of `H3-v4.md` |
| S2 | §3 lemma, §0 | for f3h the lemma is stated for the groups D − BD, AD − ABD and their mirror images |
| S3 | §2.1, §2.4 | (E2) for every integer r ≥ 0; the hard factor is estimated with the whole lifted numerator, by (N) as an identity of integrands |
| – | §3, §6 | results of the second reader on the Lean definitions |
| – | throughout | references to the current versions; no local paths |
