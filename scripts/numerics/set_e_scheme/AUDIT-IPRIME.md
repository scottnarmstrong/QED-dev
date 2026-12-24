# Audit of LAPTOP-TOTM-INPUTS.md, section 3 (with 1.2 step 4 and 2.2)

Second reader, 2026-12-24. Refute first. No Lean build, no commit. Scripts and outputs: `plans/iprime/audit/`.
Marks: [P] proved by hand here; [N] numerical; [X] exhaustive enumeration; [L] read in the Lean source (worktree `wt/f3d`), not built.

## 0. Result

**No step is wrong in a way that changes a conclusion.** Propositions A and B hold. Repairs, most serious first:

| # | place | repair |
|---|---|---|
| R1 | Prop. A, the shift | The contour is used as the definition. That it equals the Feynman iε function is only asserted ("the usual contour rotation"). Proof in §1.1 |
| R2 | Prop. A (c) | Uniformity is written for h only. Derivatives in the transfer and in p need a bound in a neighbourhood of the rest pair. §1.5 |
| R3 | table, "each is a constant of B times a function of A" | True for the whole reduced numerator, not for single labels; it is a finite sum over tensor structures; the on-shell mass row is Prop. A, not B. §3 |
| R4 | table, row 4 | Proved for the **sharp** letters. The f3c pilot has another damping; it needs one more line. §3 |
| R5 | remark on S₁ | The reason is false: the density of S₁ is not const/a. The conclusion (convergence) is true and has a short proof. §4 |
| R6 | definition of F_{i,n}, Σ_n | "One-particle irreducible, external legs amputated" is missing in section 0. It is needed: a line with c = 0 has Re D = \|ℓ\|² with ℓ = 0, so D = 0 |

**The [O] row can probably be closed** (§4): at fixed 0 < λ < Λ < ∞ every soft term converges absolutely, by the estimate of Prop. A. Then (FAM) is not needed at fixed (λ, Λ) for any family. This is a new argument of mine, given (H1)–(H3), and has had no second reader.

## 1. Proposition A

### 1.1 Step 1, the shift: holds with repair

*Checked.*
- For P = (1, 0): D = 1 + (P−ℓ)² = 1 − (1 − cσ − iℓ⁴)² + |ℓ⃗|². So Re D = 1 − (1−cσ)² + |ℓ|², |Im D| = 2|1−cσ||ℓ⁴|. Correct.
- cσ(2−cσ) > 0 needs 0 < cσ < 2, and c ≤ n, σ < 2/n give it. The bound δ₀ is the minimum over c = 1, …, n.
- |Im D| ≤ 2|ℓ| ≤ 1 + |ℓ|², so |D| ≤ C Re D.
- *c = 0 does not occur.* An uncovered internal line can be cut. Enumeration of all chord words, self-energy and vertex, n ≤ 4: every irreducible word has 1 ≤ c ≤ n on every line (74 of 105 self-energy words and 518 of 945 vertex words at n = 4) [X, `graphs.out`]. Self-energy insertions on an internal line are covered as well.
- *p² = −1.* The external line has no propagator. An internal line has momentum p − ℓ with c ≥ 1, so the point ℓ = 0 is moved off the shell by σ. This is why σ > 0 is needed: at σ = 0, D vanishes at ℓ = 0 (only integrably at n = 1, but the modulus bound of step 3 is lost).
- The same bound is a Lean theorem for the F₂ families at n = 3: `exists_contour_bound` (SetEThreeFubBound.lean) with `ShiftThree`: 0 < βₛ < λ, Σβₛ < 2 [L].

*Gap.* "Shift every k_i⁰" is not justified for F₁, Σ, n = 3 or h ≠ 0.

**Repair R1 [P].** Put k_i⁰ = σ + a t_i, one a ∈ ℂ for all photons, and integrate the energies first, at fixed spatial momenta and Feynman ε > 0. Every denominator has the form ω² − (b + a t)² − iε (t → −t if needed):
- photon: b = σ, ω² = |k⃗|² + λ² or Λ̂²;
- electron: b = E − cσ, ω² = (1+h)² + |P⃗ − ℓ⃗|², t the sum of the covering t_i;
- always b² < ω².

1. *a = 1.* The original integral, after a real translation of the energies.
2. *From a = 1 to 1 + i, ε > 0 fixed.* No denominator vanishes. If the imaginary part 2(xt+b)yt + ε is 0 with a = x + iy, y > 0, x = 1, then −b < t < 0 or the reverse, so |t + b| < |b| and the real part is ≥ ω² − b² > 0. At y = 0 the imaginary part is −ε. So |D| ≥ c(1 + t²) on the path, with c depending on ε and the spatial momenta. Each photon difference is ≤ C(1 + t_i²)⁻² and each electron line ≤ C, so the integrand is dominated by ∏(1+t_i²)⁻² for all a on the path. The a-derivative of a^n·f(at) is a total divergence in t, so the integral does not change. The arcs are included in this argument.
3. *ε → 0 at a = 1 + i.* For a = x + iy the identity
   y Re D − x Im D = y(ω² − b² + |a|²t²) + xε
   gives |D| ≥ (y/|a|)(ω² − b² + |a|²t²) ≥ c(δ₀ + |ℓ|²) for y > 0, x ≥ 0, uniformly in ε ≥ 0. Then step 3 of Prop. A gives an integrable majorant in all momenta, and dominated convergence applies.
4. *From a = 1 + i to i at ε = 0.* The same lower bound holds along the path. ∎

This is the scheme of Lean's `ShiftBound.tendsto` (SetECtProjContour.lean), which is stated for any number of loops [L]. The remark in the text is therefore right that only the instances F₁, Σ, n = 3 are not in Lean; the mechanism is.

[N] `labels.out`, `two_*.out`, at λ = 0.7, Λ = 3:
- one loop, 1/D²: the contour integral is 0.61736061169 at σ = 0.1, 0.3, 0.5, 0.65, and the parametric integral is 0.61736061169. Control σ = 0.9 > λ: 0.38986, a different value, as it must be.
- two loops, five labels D₁^{−i}D₂^{−j}D₁₂^{−k}, σ = 0.2 and 0.45: contour and parametric values agree to 0.5% or better (Monte Carlo).

### 1.2 Step 2, photons: holds

- Modulus e^{−a(|k|²−σ²)}, reg ≥ 0 because λ < Λ̂. The result is (Λ̂²−λ²)/((|k|²+λ²−σ²)(|k|²+Λ̂²−σ²)) ≤ C(1+|k|)⁻⁴, C → ∞ as σ → λ.
- Joint integrability is Tonelli for the modulus; positivity of reg is what allows the photon parameter to be integrated without loss.

### 1.3 Step 3, order of integration: holds

- *Distinct lines.* Left ends are distinct vertices, and the segment after a left end exists because the right end comes later. If the next vertex is the external one, e_i is the segment up to it. Verified for all irreducible words with n ≤ 4, crossed and nested: the e_i are distinct, i ∈ cov(e_i), and all other photons on e_i have smaller number [X].
- *Triangular structure.* k_n occurs in e_n only among e₁, …, e_n. The line e_i for i < n does not contain k_n.
- *Hölder.* 4/5 + 1/5 = 1, 4·(5/4) = 5, 1·5 = 5, and ∫(1+|k|)⁻⁵d⁴k < ∞. The L⁵ norm is translation invariant, so the bound is uniform in w.
- *Other lines.* Each is ≤ C(1+|ℓ|)/(δ₀+|ℓ|²) ≤ C′. A self-energy has 2n−1 ≥ n lines, so the choice is possible.

### 1.4 Step 4, (b): holds

0 ≤ w_η ≤ w₀ and w_η → w₀ on a_i > 0. By (a) and Fubini the electron-first integral at fixed photon parameters exists for almost every a. At fixed positive (α, a) the Gaussian momentum integral is the same on the shifted and the unshifted contour (entire integrand, positive definite form), so the density in (b) is the usual U, Φ density.

### 1.5 Step 5, (c): holds with repair

- *Insertions, any number, and any number of derivatives.* S = (k̸+M)⁻¹, so ∂S = −S(∂k̸)S, and higher derivatives are sums of longer products. The second derivative in the transfer (the projector divides by q²) and mixed derivatives in (h, q) are covered. State this.
- *h near 0.* (1+h)² − 1 ≥ −2|h|, so |h| ≤ δ₀/4 suffices.

**Repair R2 [P].** Let the line momentum be P − ℓ, P = (E, P⃗) real, |E−1| ≤ ε, |P⃗| ≤ ε ≤ ½. From (|1−cσ|+ε)² ≤ (1−cσ)² + 2ε + ε² and |P⃗−ℓ⃗|² ≥ (1−ε)|ℓ⃗|² − ε + ε²,

    Re D ≥ δ₀ − 2|h| − 3ε + (1−ε)|ℓ|².

For |h| ≤ δ₀/8 and ε ≤ δ₀/12 this is ≥ δ₀/2 + |ℓ|²/2, and |D| ≤ C Re D as before. So one integrable function dominates the integrand and its derivatives in a neighbourhood of (rest, rest, h = 0). This covers boosted p′, and z = −√(−p²) near −1 for Σ′. ∎

*Two densities for one derivative.* Differentiating N e^{−αD} gives (∂N − αN∂D)e^{−αD}; the product −S∂k̸S gives another density, with two parameters. Both obey the bound (∂N/D and N∂D/D² are ≤ C), and both have the same integral over the electron parameters at fixed momenta. So the cut-off function, electrons first, does not depend on the choice. The same holds for lifted numerators: ∫α^{ν−1}|X|e^{−α Re D} costs |D|^r/(Re D)^ν ≤ C(Re D)^{r−ν}, which is where |D| ≤ C Re D is used. The text states that bound but not its use.

### 1.6 Does dominated convergence give what PROOF-SOFT section 9 needs?

**Yes, for the bare part, and only that is asked.** Step 3 of Lemma R_η needs Σ_f∫w_η(bare f) → Σ_f∫(bare f): Prop. A at n = 3. The two items of (I′) in ASSEMBLY-GAP-v4 §5a are Prop. A for F_{2,3}, and for F_{1,1}, F_{1,2}, m₁, m₂, F_{2,1}, F_{2,2} and their h-derivatives; ctCoeff_η is a polynomial in these. Two conditions remain outside: (N), that the study's density is this function's density, and that the family has the full projected numerator.

*Remarks after Prop. A.* Merging: holds (|∫f| ≤ ∫|f|). The reference to `integral_eq_pvL` agrees with the source as read.

## 2. Proposition B: holds

- *Photon.* 1/(ℓ²+1+λ²) − 1/(ℓ²+1+Λ̂²) ≤ C(1+|ℓ|)⁻⁴ also at λ = 0. **λ = 0 is allowed.** No shift is needed: masslessness and zero external momentum make every exponent real.
- *Electron.* ∫|ℓ|e^{−αℓ²}dα = |ℓ|⁻¹. A mass insertion (term linear in m) gives ℓ⁻². The derivative gives γe^{−αℓ²} and 2αℓ̸ℓe^{−αℓ²}, both C|ℓ|⁻² after the α-integral.
- *One loop.* r³·r⁻² at 0, r³·r⁻⁶ at ∞. Converges.
- *Classes at two loops* [X, `graphs.out`]. All irreducible words, vertex and self-energy with its extra denominator on any line, give (c₁,c₂,c₃) ∈ {(1,1,2), (1,2,1), (2,0,2), (2,1,1), (3,0,1)}. Sum 4, maximum 3. With both photons oriented along the electron line only ℓ₁+ℓ₂ occurs, never a difference, so L₃ covers crossed and nested blocks.
- *Polytope.* On Σc = 4, 0 ≤ c ≤ 3, a vertex has two coordinates in {0,3}. (0,0,4) and (3,3,−2) are excluded, so exactly the six permutations of (3,1,0). Weighted AM–GM is correct.
- *{a,b} = {1,2}.* ∫(1+|ℓ|)⁻⁴|ℓ|^{−c}: r^{3−c} at 0 and r^{−1−c} at ∞, finite for c = 1, 3 (it fails at c = 0 and c = 4).
- *L₃ and ℓ_i.* The other momentum occurs only in L₃, so the first integral is sup_w∫(1+|ℓ|)⁻⁴|ℓ+w|^{−c}, finite for 0 < c < 4 (maximal at w = 0 by rearrangement). Then as before.
- *Nested blocks.* The inner constant times k̸ or m replaces the electrons it removes; the outer block is one-loop with |ℓ|⁻².
- *(D2).* With undamped photon it is Prop. A, n = 1. [N] The lifted row α[u f₄ + ρ₄]V⁻²e^{−Vx²} and the unlifted on-shell density 2(1+x)V⁻²e^{−Vx²} have equal α-integrals at a = 10⁻³, 0.1, 1, 30 (ratio 1 to 12 digits). So the row is the on-shell self-energy, electrons first.

## 3. The table

| row | verdict |
|---|---|
| (I′) for F_{1,n}, F_{2,n}, Σ_n, insertions, derivatives | holds, with R1, R2, R6 |
| V♯, W♯, Q♯ | holds, given Prop. I(c); also at λ = 0 |
| bare terms and UV letters, term by term | holds with repair R3 |
| f3a, c, d, f without (FAM) | holds for the sharp letters; R4 for the pilot |
| soft terms [O] | correctly marked; can be upgraded, §4 |
| lim_η Σ_f∫w_ηJ_f if S₁, S₂ converge | holds: by E_η = 0 the soft sum is (S₁)_η(J₂)_η + (S₂)_ηF_η, and J₂ = K_{2,2} − S₁F converges by rows 1–3 and S₁. It is also conditional on (H1)–(H3) and (N), which the row does not say |
| six families one by one need (FAM) or convergence of each soft term | holds as stated; the second alternative is available, §4 |
| λ → 0, Λ → ∞, d near 4 need (FAM) | holds |

**R3 [P, given (N)].** Prop. I(a) gives T_S = Σ_j B_j(α_γ, a_γ)·C_j(α_out, a_out), a finite sum over tensor structures (γ_ν, k̸, m). Each B_j is jointly integrable by B, or by A at n = 1 for the on-shell mass row. For C_j take the reduced graph's *whole* numerator: by (N) it is ≤ C∏(1+|ℓ_e|) times powers |D_e|^r for the lift, and |D| ≤ C Re D cancels these. Then A applies to C_j, w_η factorizes, and the product converges. If the numerator is split into single labels this can fail: a label with a contracted line (power n ≤ 0) can grow in momentum. So "termwise" means letter by letter, not label by label.

**R4 [P].** The f3c pilot damps with e^{−F_γ/U_γ} ≤ 1 and not with e^{−Σa}. For λ > 0 the estimate of B needs no damping, since the photon alone gives 1/(ℓ²+λ²) − 1/(ℓ²+Λ̂²) ≤ C(1+|ℓ|)⁻⁴. So the row holds for the pilot too, but not as a consequence of the text (it fails at λ = 0).

## 4. S₁, S₂ and the soft terms

**R5.** "By scaling its density is const/a" is true for eikonal lines only. The letters have exact D = K − 2p·k (PROOF-SOFT-v5 §1). The density is proportional to J(a) = ∫β(a+β)⁻²e^{−β²/(a+β)}dβ, which is ~ ln(1/a) as a → 0 and ~ 1/(2a) as a → ∞ [N, `labels.out`: J(10⁻⁸) = 16.84, J(10⁻⁴) = 7.64, aJ(a) = 0.49998 at a = 10⁶]. So the value ln(Λ̂²/λ²) is not the value of ∫reg·J. Convergence holds: J is integrable at 0 even without reg. [N] The cut-off errors of ∫reg·J at η = 10⁻¹, …, 10⁻⁴ are 5.4e−2, 1.5e−3, 2.5e−5, 3.5e−7.

**Proposition C (proposed; [P] given (H1)–(H3), (N), Prop. I(a),(c); not audited).** Let d = 4, 0 < λ < Λ̂ < ∞. After the electron integration every soft term of f3b, e, g, h, i, j, and S₁, S₂, is absolutely integrable against ∏reg(a_i), so its cut-off integral converges as η → 0.

*Proof.*
1. A soft line has D = 1 + (p−K)², the massive denominator of Prop. A with c = 1 or 2. On the same contour |D| ≥ c(1+|K|²), and the photon with reg gives C(1+|k|)⁻⁴.
2. *One soft photon.* A kept monomial has order 2 + pow − n ≤ 0, with n powers of 1/D and numerator of size (1+|k|)^{pow}. So n ≥ 2 + pow, and the monomial is ≤ C(1+|k|)^{−4+pow−2n} ≤ C(1+|k|)⁻⁸. This contains J (S₁) and U.
3. *Two soft photons.* The labels are [2,1,1], [1,1,2], [1,2,1], [2,0,2], [3,0,1], [3,1,0] and their images under T_C, [2,2,0], p·k₂[2,2,0], [3,1,0]. In each, both momenta occur in a denominator, so one line for each photon can be chosen as in step 3 of Prop. A, and the same Hölder step applies. The numerator p·k₂ ≤ C(1+|k₂|) stands against D₂⁻². So the labels, and S₂ = 8B − 16(J₁U₂ + U₁J₂), converge absolutely.
4. *Hard factor.* The coefficient of a label is a finite sum of products of irreducible hard pieces, taken at p on shell with derivatives in p, and of UV block constants. These are integrable by A(c) and B. The on-shell row part is A at n = 1.
5. The equal extra pairs of D and DC are deleted first, as Theorem 2 and Lemma V of PROOF-SOFT require. w_η is a product. ∎

[N] `two_*.out`: ∫|·| over the contour at σ = 0.45 is 0.25, 0.16, 0.21, 0.66, 0.76 for [2,1,1], [1,1,2], [2,0,2], [3,0,1], [3,1,0]; the values with cut-off η = 0.01 are within 6% of the limits.

*Consequence, if C survives an audit.* At fixed (λ, Λ) every term of J_f converges, for all ten families. Row 5 becomes [P], and (FAM) can be dropped from row M1 of ASSEMBLY-GAP-v4 at fixed (λ, Λ), provided ∫J_f is read electrons first (or J_f is known to be absolutely integrable in the packet's own parameters). (FAM) is still needed for λ → 0, Λ → ∞ and d → 4.
*Weakest point:* step 4 uses that the T_C, T_D coefficients are exactly such hard functions. That is steps 2–4 of Lemma F1 and the values (2) of PROOF-SOFT-v5, which I read but did not re-derive.

## 5. Section 1.2 step 4: holds with repair

- Dominated differentiation is correct by A(c). Say that mixed derivatives (h and transfer) are included; this is covered by §1.5.
- At h = 0 the value is the contour integral by Lean (`PauliValue.contour`, shifts 0 < σ < 1, σ < λ, σ < Λ̂, the same as σ < min(λ, 2/n) for n = 2) [L].
- For h ≠ 0 there is no Lean statement, and ∂_hF needs F(h) for h near 0. If F(h) is defined by iε, use R1 with ω² = (1+h)² + |ℓ⃗|².
- Lemma 0, with signs, and ½∂_h²(AB): recomputed, correct.

## 6. Section 2.2: holds

- *Step 1.* (1/i)S·iΠ·(1/i)S = (1/i)SΠS; `fermionCt` gives Π = −(δ₂p̸ + δm m). `IsShellZero` in the source is f(−M) = 0, f′(−M) = 0 for f(z) = A(−z²)z + B(−z²)M, applied to `innerSE` − (e⁴d₂p̸ + e⁴d_m m) [L]. Hence Γ = z + 1 − f, Γ(−1) = 0, Γ′(−1) = 1.
- *Step 2.* Powers of 1+δ: 2n − (2n−1) = 1 and (2n+1) − 2n = 1. The three conditions follow.
- *Step 3.* h₁ = π₁, z₁ = π₁′ = −F_{1,1}. Correct.
- *Step 4.* Recomputed by hand: 2z₁π₁ − z₁π₁ = z₁π₁ and 3z₁F_{1,1} − 2z₁F_{1,1} = z₁F_{1,1}; the coefficients agree with the expansion of the three conditions, and 1+δm = (1+δ)(1+h) gives h₂ + z₁h₁. The tables of `innerSE` and `innerVtx` agree with the source [L].
- ∂_zπ₁ and ∂_h∂_zπ₁ at the shell exist by A(c) with R2.

## 7. Not checked

- No Lean file was built, and no axioms were checked. Lean statements were read in the worktree `wt/f3d`, not in the commit 26371fc that the text cites.
- Sections 1.1 (theorem table), 1.2 steps 1–3 and 5, and 1.3 (scripts `exact.py`, `counting.py`, which are not in this folder).
- `level_zero`, `total_eq_noLoopRemainder`, `existsUnique_isInnerSplit`, beyond reading some of the statements.
- Prop. I, (N) and (H1)–(H3): used as given. Prop. C depends on all of them.
- No three-loop integral was computed. The two-loop numerics are for scalar labels, not for F_{1,2}, F_{2,2}, Σ₂ with their numerators.
- PROOF-SOFT sections 3–8 were read for the list of labels, not audited.
