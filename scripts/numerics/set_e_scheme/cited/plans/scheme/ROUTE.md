# Scheme comparison for set (e): the large-Λ part

Packet `scheme`, stage 1. **Draft 5, 2026-12-24**: draft 4 with the repairs asked for by `plans/softaudit/AUDIT.md` (section 6b, answers in section 10), and with the **engine warning** in section 5: some margin rows are void. No Lean here. Not refereed.
The infrared step and the deduction of `hresM` and `hresD` belong to packet `schemeB`. **(HE₆), `hresM` and `hresD` are open.**

Marks: **[P]** proved on paper here; **[X]** computed exactly (computer algebra); **[N]** numerical;
**[S]** taken from the study `SETE-RESIDUAL.md`, not re-derived; **[H]** hypothesis, not proved by anybody.

> **Added 2026-12-24.** `ASSEMBLY.md` puts this into the shape of the Lean theorem, with c = −1.897759229 for the sharp scheme. It fixes the nested soft term as T_C applied to the full D letter, T_C(T_D N); T_D T_C with separate lifts leaves a logarithm for the label (3,1).
> The mentions of `SOFT.md` and of the open step P-d3 below are older than `PROOF-SOFT.md`, `PROOF-TWOSOFT.md` and their audit.

## 0. Summary

1. **Theorem A** replaces the large-Λ part of section 9c. In both schemes one subtracts the *same* zero-momentum constants
   V♯, W♯, Q♯, computed with massless electrons and an extra photon mass 1. V♯ = W♯ holds for every photon
   propagator, so on-shell renormalization cancels them exactly at finite regulators. What is left is a convergent integral
   with one integrand for both schemes; the "soft region bound" is then dominated convergence.
2. **(I) is now proved** (Proposition I, section 3a): at fixed photon parameters every subtraction term is absolutely integrable in the
   electron parameters, for 3 < d < 5, all ten families and both lower orders. It is no longer a hypothesis.
3. Theorem A is still **conditional** on UV majorants at fixed λ > 0 (UV_λ) [H] and on a mild photon-side input (I′). It is for **fixed λ > 0**, with
   a constant depending on λ, and does not give the joint limit in `hresM` (section 6).
4. **With sharp damping, f3a, f3c, f3d, f3f contribute nothing to the defect E** [P, given (I′)]. They have no self-energy block. With the true mass insertion,
   E of the other six is exactly the defect of the soft sums. `plans/schemeB/SOFT.md` finds that this defect is 0, under conditions and with one step only argued;
   that result is **not yet audited** (section 6a).
   **The Lean pilots f3c and f3j do not use the sharp damping.** For them E changes by the finite numbers
   E_f3c = 32.9978291 and E_f3j = −176.9416386 (units of a₃; section 6b) [N].
5. Two loops: the residual is exactly −67/3 with the damped soft terms and −127/3 with the undamped ones, in both schemes [X].
6. The proof uses bare quantities and full sums only. It does not use the face-by-face pairing of
   `SETE-RESIDUAL.md` 9b.2, which fails in DR for f3j (`plans/f3jcoef/NOTE.md`).

## 1. Quantities and normalization

- Regulator `u = (d, λ, Λ)`: d near 4, photon mass λ = m_γ, Pauli–Villars mass Λ ≤ ∞, electron mass 1.
  Photon propagator (Euclidean, Feynman gauge) `Δ_u(k²) = 1/(k²+λ²) − 1/(k²+Λ²)`; the second term is absent for Λ = ∞.
  In the photon Schwinger parameters a_i this is the factor
  `R_u = ∏_i (e^{−λ²a_i} − e^{−Λ²a_i})`, and 0 ≤ R_u ≤ 1.
- **Model**: `(4, λ, Λ)`, Λ < ∞. **DR(λ)**: `(d, λ, ∞)`, d ≠ 4. Massless DR: `(d, 0, ∞)`, by continuation.
- Loop measure `d^dk/π^{d/2}`, so x counts (α/4π) per loop. At d ≠ 4 a factor Γ(1+ε)ⁿ is removed,
  d = 4 − 2ε; it does not change limits of finite quantities.
- `F_i,n(u; h)`, i = 1, 2: n-loop unrenormalized form factors at q → 0 of the open electron line, no fermion
  loop, external momentum on the shell of mass 1, internal lines of bare mass 1 + h.
  `F̂_i(x; h) = Σ xⁿ F_i,n(u; h)`.
- `h(x) = h₁x + h₂x² + …` is the on-shell shift of the bare mass. **Sign:** the study's `m_n` and its
  insertion F′ both carry the opposite sign: `h_n = −m_n` and `F_{2,1}′ = −∂_h F_{2,1}` [X, one loop].
- `a(x) = F̂₂(x; h(x)) / (1 + F̂₁(x; h(x))) = Σ xⁿ a_n(u)`, which is the study's formula for a₃ [S; `ring4.py` rerun].
- To the frozen normalization: `64π⁶F₂/e⁶ = a₃/64`. The three-loop factor is inferred, not checked
  (`SETE-NORMALIZATION.md`).

## 2. The subtraction constants

**Definition.** For a photon propagator Δ let Δ♯(k²) = Δ(k² + 1). With massless electrons and Δ♯, the 1PI
self-energy and vertex at zero momentum, to first order in p and m, are
`Σ♯ = W♯ p̸ + Q♯ m`, `Γ♯^μ = V♯ γ^μ`, with `V♯ = Σ xⁿ V♯_n(u)`, and so on.
They are infrared finite: every photon is massive, and the massless electron lines are integrable at this order.

**Lemma 1 (V♯ = W♯) [P].** Let d = 4 and Λ < ∞. Then V♯_n = W♯_n for every n, for each self-energy graph and the sum of its
vertex insertions. *Proof.* Route p along the electron line. ∂S(k+p)/∂p_μ is, up to the common factor, the
insertion of γ^μ at zero momentum on that line. Hence ∂Σ♯/∂p_μ = Γ♯^μ(p, p) as an identity in p; put p = 0. Another
routing gives the same Σ♯ by translating the loop momenta, which is allowed because the regulated photon falls like k⁻⁴ and all
(sub)integrals converge absolutely. ∎ The proof does not use the form of the photon propagator.

For DR only n ≤ 2 is needed, and there V♯ = W♯ is the exact computation below [X]: V♯_n(d, λ, ∞) = (1+λ²)^{−nε} V_n(d).
(Three-loop constants never enter: they multiply F_{2,0} = 0, or belong to order x⁴.)

**Closed forms [X]** (`ward_symbolic.py`; symbolic d; W computed with a different routing, partly through the
photons, so V = W is a real check). Photon mass 1, weight +1 for each photon, loops not divided by Γ(1+ε)ⁿ:

    g₁ = Γ(2−d/2),   g_A = Γ(d/2)Γ(2−d/2)Γ(4−d),   g_B = Γ(2−d/2)²
    V₁ = W₁ = 2(d−2)/d · g₁                 Q₁ = 2d/(d−2) · g₁
    both photons massive:
      V₂ = W₂ = [4(d²−5d+10) g_A + 2(d³−11d²+40d−52) g_B] / (d(d−2)(d−3))
      Q₂ = 4(d²−5d+2)/((d−2)(d−3)) g_A + 2(d³−5d²+14d−20)/((d−2)²(d−3)) g_B
    first / second photon massive, the other massless (g_A only), here already with the PV sign −1:
      V₂ = W₂ = −2(d³−10d²+28d−20)/(d(d−2)(d−3)),   Q₂ = 2(d²−8d+8)/((d−2)(d−3))
      V₂ = W₂ = −2(2d³−15d²+34d−20)/(d(d−2)(d−3)),  Q₂ = −2(d²−6d+4)/(d−3)

- V₂ = W₂ holds in each of the three assignments and for the rainbow and crossed graphs separately.
- For photon mass M multiply V_n, W_n, Q_n by M^{−2nε}. Section 9c uses these with M = Λ (V₁, W₁, Q₁ then carry −1);
  here only the first two-loop line and the one-loop line are used, with M² = 1 + λ².
- Model, one loop, exact at finite λ, Λ: V♯₁ = T, Q♯₁ = 4T, `T = ln((1+Λ²)/(1+λ²))` [X].

## 3. The exact identity

Define y by `1 + h = (1 + y)(1 + W♯)/(1 + Q♯)` and

    R₂(x; y) = F̂₂(x; h) / (1 + V♯),     1 + R₁(x; y) = (1 + F̂₁(x; h)) / (1 + V♯).

**Lemma 2 [P].** For every regulator u, exactly, `a = R₂(x; y)/(1 + R₁(x; y))`, where y(x) is the value at
the on-shell h(x). *Proof.* The factor 1 + V♯ cancels. ∎

**Lemma 3 (R is the subtracted integral).** *Multiplicative part [P].* Give every internal vertex the factor (1+V♯)⁻¹ and every
k̸ the factor (1+W♯)⁻¹. A graph with n photons has 2n internal vertices and 2n internal lines, so by Lemma 1 these factors
cancel and x is not rescaled. This is the only place where V♯ = W♯ is used, and it is essential. The factor
left in R belongs to the external vertex. Since 1/(1+V♯) times (1+V♯) is 1, R is the function whose vertex and
self-energy subgraphs are subtracted at the sharp point: the forest sum over the operators T_γ below.

*Parametric part.* Let D_i be the denominators, ν the parent powers, N the merged numerator (a polynomial in the D_i), so that the
density is ∏ α_i^{ν_i−1}/Γ(ν_i) times the Gaussian integral of N e^{−Σα_iD_i}. For a vertex or self-energy block γ put ω = 0 or 1.
- *External momenta of a block.* For a self-energy block these are its line momentum k **and the momentum q of the external field**. The F₂ projector takes one derivative in q, and
  d/dq acts on the term linear in k + q/2, which has the leading order ω = 1. This term belongs to T_γ. T_γ is always taken from the full merged density, which contains it.
- *T_γ is the leading coefficient* [P]. Scale α_i → s²α_i on γ and the loop momenta ℓ of γ by 1/s. The integrand becomes a power of s
  times the integrand with the external momenta (k, and q) and the masses of γ multiplied by s. So the critical coefficient along γ, the
  one the study subtracts, is the Taylor coefficient of order ω in (k, q, m), Gaussian-integrated over ℓ. (For ω = 1 the order-0 term is odd in ℓ and drops.)
  T_γ is this coefficient times exp(−Σ_{photons of γ} a_i).
- *Its integral is constant × reduced graph* [P]. At fixed photon parameters this is Proposition I(c) below; there is no contact term.
  Then integrate over the photon parameters with R_u, on {a_i > η}, and let η → 0. This uses
  **(I′)**: each regulated bare or lower-loop function is the limit of its cut-off integral, electrons integrated first.
- For real d ≠ 4 use the Gram-matrix measure of the loop momenta, positive for d > 3; then continue in d.

*Checks.* At two loops the vertex and self-energy faces equal V♯₁F_{2,1} each, and W♯₁F_{2,1} plus the mass insertion, exactly in ε and in the model [X].
At three loops schemeB reports the same for the blocks A and PA of f3j to 25 digits, and for P to quadrature accuracy [N].

## 3a. Proposition I: integrability in the electron parameters

Setting: a graph of F₁, F₂ with n ≤ 3 photons, or of the self-energy with n ≤ 2; S a forest of vertex and self-energy blocks; T_S its iterated leading term.
Photon parameters a_i > 0 are **fixed**; α_e ≥ 0 are the electron parameters. The parent power of every photon is 1 (true in all ten families), so
no photon line is lifted.

**Input (N).** The merged numerator is, as a polynomial in the momenta, the trace projector of the graph. Hence each electron numerator enters once, and
by Cauchy–Schwarz the unlifted numerator is at most C∏_e(|ℓ_e| + m). For the ten families this is the statement that labels plus completion are the full d-dimensional trace.
It is a **checked input** at every d, not proved in Lean: computed for all ten families, confirmed by a second computation with d symbolic (`SETE-MARGINS-D.md` section 1) and by explicit matrices in
dimensions 11, 12, 13 (audit, item 8). It is still an assumption for F₁ and the self-energy of f2a, f2b at d ≠ 4, which enter j₂, y₂ and (UV_λ).

**Proposition I [P, given (N)].** Let 3 < d < 5.
(a) T_S is a finite sum of products ∏_γ B_γ(α_γ, a_γ) · C(α_out, a_out), over the blocks of the forest and the reduced graph.
(b) ∫|T_S| ∏dα_e < ∞. On {a_i ≥ η} it is bounded by a polynomial in the a_i.
(c) ∫T_S ∏dα_e = (zero-momentum constant of each block, with photon functions e^{−a_i k²}) × (reduced graph with fixed photon parameters).

*Proof of (a).* By the scaling statement of Lemma 3, T_γ is the Taylor coefficient of order ω in the momenta k entering γ and in the masses of γ. It is a polynomial in k,
so the Gaussian integral over the momenta of γ separates. Iterate over the forest. For the sharp terms the order does not matter (they are Taylor coefficients in independent scalings).
For the on-shell mass density see the definition of T_{PA} in section 6a; it is a product of the same form, so (b) and (c) hold for it as well: its block factor contains e^{−Vx²}
and is integrable in α_e by the bound on Φ.

*Proof of (b), reduced factor C.* U ≥ ∏a_i > 0, because U = det(diag(a) + a positive semidefinite matrix). So C is a polynomial in α, over a power of U, times e^{−Φ}.
Let photon i carry ℓ_i away from the electron line between its two ends. Then D_e = ℓ_e² − 2p·ℓ_e with ℓ_e = Σ_{i covers e} ℓ_i, and p² = −1 gives

    Φ = sup over real ℓ of 2Σ_e α_e v_e·ℓ − Σ_i a_iℓ_i² − Σ_e α_e (v_e·ℓ)²,      v_e·ℓ = Σ_{i covers e} ℓ_i.

Put all ℓ_i = τ/n with 0 < τ ≤ 1. Each electron is covered by 1 to n photons, so u = v_e·ℓ ∈ [τ/n, 1] and 2u − u² ≥ u. Hence Φ ≥ (τ/n)Σα_e − (τ/n)²Σa_i, and the best τ gives

    Φ ≥ min( (Σα_e)² / (4Σa_i),  Σα_e / (2n) ).

So C decays exponentially in α_out at fixed a, and its integral grows at most polynomially in a. An electron outside γ is covered by a photon outside γ, since a photon of γ covers only
electrons of γ. So the bound applies to the reduced graph. Mass insertions only add powers of α_e.

*Proof of (b), block factor B_γ.* Here Tonelli is used in the momenta. In γ the electrons are massless and the external momenta zero, so e^{−α_eℓ_e²} ≥ 0 and

    ∫∏_{e∈γ} (α_e^{ν_e−1}/Γ(ν_e)) |B_γ| dα_e ≤ ∫ |F_γ(ℓ)| e^{−Σa_iℓ_i²} dℓ,    |F_γ| ≤ C ∏_e|ℓ_e|^{−1} · (Σ_e|ℓ_e|^{−1})^ω.

The lift is harmless: ∫α^{ν−1}e^{−αD}/Γ(ν) = D^{−ν} cancels the extra factors of D in N, and in the order-ω term a derivative falls on N, or on e^{−αD}
and gives a factor α∂D. Each is at most a constant times |ℓ_e|^{−1} times the order-0 bound. The Gaussians control large ℓ. It remains to look at ℓ_e → 0.
- *One loop.* A vertex has 2 electrons, a self-energy 1 and ω = 1. Both give |ℓ|^{−2}, integrable for d > 2.
- *Two loops.* Every ℓ_e is ±ℓ₁, ±ℓ₂ or ±(ℓ₁ ± ℓ₂) for one fixed sign, according to the photons that cover e. Let c_j be the exponent of class j. In each case Σc_j = 4 < 2d: a vertex has
  4 electrons, a self-energy 3 and ω = 1. Moreover c_j ≤ 3 < d. Indeed, not all electrons lie in one class, because each photon covers an electron and
  the two photons have different end points. So a class holds at most 3 of the 4 electrons, or 2 of the 3, plus one from ω.
  These two conditions suffice: the two larger of the three |ℓ| are comparable. In the region where class j is the smallest, integrate first over it
  (c_j < d), then over the other momentum (Σc_j < 2d).
- *Nested blocks.* The inner block has the one-loop bound with k = ℓ₁ and a factor |ℓ₁|^{ω}. This replaces the electrons it removes, so the outer integral is again |ℓ₁|^{−2}.
- *External vertex inside a self-energy block.* It adds an electron and lowers ω to 0; the count is the same. *The q-derivative inside a self-energy block* replaces the factor from ω
  = 1; the count is again the same, and the term is kept.
- *External vertex or q-derivative inside a vertex block.* Two more powers of the scale: subleading, absent from T_γ (the audit confirms s⁶ against s⁴ for f3c P).
For non-integer d split ℓ into its part along the outer vectors (at most 3 for one-loop blocks, 2 for two-loop blocks) and the rest. The Gram measure is positive for d > 3, and the
powers are the same. ∎

*Proof of (c).* For B_γ the bound allows Fubini in (ℓ, α_e), and the α-integral at fixed ℓ restores the propagators. By rotation and Dirac
algebra the result is Vγ^μ, or W times the slashed line momentum (including its q-part) plus Qm. For C the lift is undone line by line. Let G(α) be the Gaussian integral of X e^{−ΣαD}, so that inserting D_e^r is
(−∂/∂α_e)^r G. Let the parent power be ν and the label power n = ν − r. Integrating by parts in ∫α^{ν−1}/Γ(ν) (−∂)^r G dα, with G and its derivatives decaying at infinity by the bound on Φ:
- n ≥ 1: no boundary term, and the result is ∫α^{n−1}/Γ(n) G dα;
- n = 0: **the result is the boundary term** G(α_e = 0), the reduced integral with line e contracted, which is what the label means;
- n < 0: it is (−∂)^{|n|}G at α_e = 0, the contracted integral with D_e^{|n|} in the numerator, again the meaning of the label.
All these values are finite, because U ≥ ∏a_i > 0 also at α_e = 0. ∎

*Remark.* The proof fails if the photon parameters are not held fixed first: the bound is not uniform as a_i → 0. That is where the ultraviolet problem sits, and it is left to (UV_λ).
**Status of (I′), and the order of limits.** The block constants converge absolutely in the model (photon ~ ℓ⁻⁴), and in DR for 3 < d < 4 if the block has no self-energy inside.

| regulator | (I′) term by term |
|---|---|
| model, 0 < λ < Λ < ∞ | argued: every block has negative degree, and Φ with e^{−λ²Σa} controls large parameters |
| DR, λ > 0, d slightly below 4 | argued: linear divergences vanish after the Gaussian mean, the rest converges for d < 4 |
| DR, λ = 0, f3a, f3c, f3d, f3f | argued for d slightly below 4: no soft letter |
| DR, λ = 0, f3b, f3e, f3g, f3h, f3i, f3j | **false**: the infrared needs d > 4, the ultraviolet d < 4 |

So on the DR side every identity of this file is used at **λ > 0, d < 4 fixed**. The order is: identity at λ > 0; then λ → 0 at fixed d, for the *subtracted* functions only; then d → 4.
The step a₃(d, λ, ∞) → a₃(d, 0, ∞) (massless DR) is **not proved**. A route [A]: for fixed non-integer d each bare function has an expansion Σ_k λ^{k(d−4)}h_k(d) + o(λ^{1/2}), k ≥ 0,
with h₀ the massless DR value. In a₃ the terms k ≥ 1 diverge as λ → 0 for d < 4. If a₃ has a finite limit (admissibility), they cancel, since their exponents are different, and the limit is the
polynomial in the h₀, that is massless DR. The expansion needs a proof.

**Checks** (`integrability_check.py`, `vertex_faces.py`)
- Class counts of every UV block of the ten families: at most 3, and 3 occurs only in f3b, f3e, f3g [X]. These are electron counts; with ω = 1 included, 3 also occurs in P of f3j. The bound on Φ holds at 4,000 random points per family; the
  least ratio is 2.4 [N].
- For f3a, f3c, f3d every one-letter face, and every nested or product face AB, PA, QB (f3a), PA, QA (f3d), equals block × … × lower graph at random points mod 2⁶¹ − 1, with the full lifted
  densities at d = 4 [X mod p]. The one-loop block is 24/(a+α+α′)⁵ in the variables of the parent lift; its integral with weight αα′ is exactly 1/a, which is V₁ at fixed a.
- Two-loop vertex blocks at **fixed photon parameters, without a regulator**. Left: the face density from the Lean labels, integrated over the electron parameters. Right: the vertex
  constant from an own radial integration of the trace strings of `heavy2.py` [N].

| block | photons (a₁, a₂) | face integral | vertex constant | ∫\|·\| |
|---|---|---|---|---|
| f3a P | (1, 1); (1, 2.7); (1, 0.1) | 0.7725887222; 0.2175310098; 9.6823955695 | the same | equal to the value |
| f3a Q | (1, 1); (1, 2.7); (1, 0.1) | 0.7725887222; 0.3315997451; 3.2753696002 | the same | equal to the value |
| f3c P, Q | (1, 1); (1, 2.7); (1, 0.1) | −0.7725887222; −0.2483603977; −3.8578265065 | the same | 0.909; 0.293; 4.599 |
| f3d P | (1, 1); (1, 2.7); (1, 0.1) | 0.9314718056; 0.2936539842; 9.9851507477 | the same | equal to the value |
| f3d Q | (1, 1); (1, 2.7); (1, 0.1) | 0.7725887222; 0.2175310098; 9.6823955695 | the same | equal to the value |

  Photons are listed by line number. Agreement is to 9 or more digits (the accuracy of the quadrature), including sign and normalization.

## 4. Theorem A

Write `𝓡I(d; α)` for the density of a function in Schwinger parameters, for R_u = 1, after this subtraction.

**Hypothesis (UV_λ) [H].** For the coefficients of x³ in R₂ and of x^n, n ≤ 2, in R₁, R₂ and the on-shell self-energy, with
the y-derivatives that occur (at most two), and for each λ > 0, there are r > 0, δ > 0 and G_λ with

    |𝓡I(d; α)| e^{−λ²Σa_i} ≤ G_λ(α)  for |d−4| < r,    ∫ G_λ (1 + Σ_i a_i^{−δ}) dα < ∞,

𝓡I is measurable in α and analytic in d. Nobody has built such a majorant; the evidence is in section 5. (I′) is assumed as well.

**Theorem A (large Λ at fixed λ). Conditional on (UV_λ) and (I′).** Fix λ > 0. Then
1. a₃(d, λ, ∞), defined for real d < 4 near 4, extends analytically to a neighbourhood of d = 4. In
   particular its poles cancel. Call the value a₃^{DR}(λ).
2. `|a₃(4, λ, Λ) − a₃^{DR}(λ)| ≤ C(λ) Λ^{−2δ}` for Λ ≥ 2 + λ.

*Order of limits:* λ is fixed; on the model side d = 4 and Λ → ∞; on the DR side Λ = ∞ and d → 4. **Nothing is claimed about
C(λ) as λ → 0**; this proof gives no uniform bound, since G_λ keeps the infrared singularities of the unsubtracted soft regions.
The same statement holds for a₁ and a₂.

*Proof [P, given (UV_λ), (I′)].* Every coefficient r(u) of R₁, R₂ and of the subtracted self-energy equals
`∫ R_u 𝓡I(d; α) dα`. At Λ = ∞ the integrand is dominated by G_λ and analytic in d, so r(d, λ, ∞) is analytic near 4.
At d = 4, `0 ≤ e^{−λ²Σa} − R_u ≤ e^{−λ²Σa} Σ_i e^{−(Λ²−λ²)a_i}` and `e^{−ca} ≤ C_δ (ca)^{−δ}`, so
`|r(4, λ, Λ) − r(4, λ, ∞)| ≤ C Λ^{−2δ}`. The shell condition for y is `y_n = polynomial in subtracted
self-energy coefficients of order ≤ n and y_j, j < n`; so y₁, y₂ have the same two properties. By Lemma 2, a₃ is one
fixed polynomial in these numbers. ∎

**Corollary (the form of section 9c) [P, given (UV_λ), (I′)].** With `Z = (1 + V♯_{mod})/(1 + V♯_{DR})`, the model functions
at (4, λ, Λ) and the DR functions at (d, λ, ∞), at mass parameters h with equal y, satisfy
`F̂₂^{mod} = Z F̂₂^{DR} + (1+V♯_{mod})·o(1)` and `1 + F̂₁^{mod} = Z(1 + F̂₁^{DR}) + (1+V♯_{mod})·o(1)`, coefficient by coefficient.
The o(1) is that of R_i before multiplication by the divergent constants. The insertion is δ₁ = δ₂ = Z − 1 with a mass
insertion. The ratio a does not see Z. The claim "bare = bare + O(1/Λ)" is therefore safe only for R_i and a, not for the bare F_i.

## 5. Checks

**Values**

*Definition of the two-loop residual.* `res := a₂ − I(f2a) − I(f2b)`, units x² with x = α/4π per loop, F_{2,1} = 2, no closed fermion loop. a₂ = −31 + 20π²/3 − 8π²ln2 + 12ζ(3) = −5.506662199. I is the subtracted
integral at d = 4, λ = 0, Λ = ∞. Equivalently res = Σ_{S≠∅}(−1)^{|S|+1}T̂_S + m₁F2m − F_{1,1}F_{2,1}, with the **full on-shell** m₁, F2m = −F′ (→ −4), in either scheme. f2a has the letters P, Q; f2b has A, D.
*Undamped* soft term D: (1/2)⟨D₃⟩ times the leading coefficient. *Damped*: the original one, with the extra factor (U_lead/U)⁴.

| res | damping of P, Q and of A's graph and contact part | mass part of A | soft term D | I(f2a) | I(f2b) |
|---|---|---|---|---|---|
| −67/3 | e^{−Φ} | leading part only ("K mass"), e^{−Φ} | damped | 7.826671134 | 9 |
| −127/3 | e^{−Φ} | leading part only, e^{−Φ} | undamped | 7.826671134 | 29 |
| −15 | sharp, e^{−a} | leading part only, e^{−a} ("sharp mass") | undamped | 1.493337801 | 8 |
| −10 | sharp | **row M**: (M/2)[u f_d + ρ_d]e^{−Vx²}, with u N s_d e^{−a} | undamped | 1.493337801 | 3 |
| −9 | sharp | **true insertion**, (D2) of section 6a | undamped | 1.493337801 | 2 |

*Source of the entries.* The residuals: next table. I(f2b) = 29 and 8 are computed directly (`e_f3j.py`). 2 = 8 − (3/2)·4 and, independently, 131/9 − 1 − (4/3)(26/3). The value 3 = 2 + (1/3)(3/2)·2, and 9 and I(f2a), follow from the residuals and a₂.
With sharp damping I(f2b) does not depend on the lift of f2b (8 with ν = (1,1,3,2) and with (1,1,3,3)). **With e^{−Φ} it does**: 29 against 34.6667. So a comparison with e^{−Φ} must also state the lift; the table uses the native one.

| check | result | mark |
|---|---|---|
| two-loop residual, undamped soft term, study's damping e^{−Vx²}, DR | a rational function of ε, regular, value **−127/3** at ε = 0 | [X] |
| same, model, limit (λ, 1/Λ) → 0 | ln Λ² and ln λ² cancel, **−127/3** | [X] |
| damped minus undamped soft faces, both schemes | exactly +20, so the original residual is **−67/3** | [X] |
| sharp damping, sharp mass, both schemes | **−15** | [X] |
| sharp damping, true mass insertion on shell | **−9** = −15 + (3/2)·4 | [P] |
| sharp damping, study's lifted on-shell row M (contact part sharp) | **−10** = −15 + (3/2)(10/3); found by schemeB. M is 2·(mass insertion) − (2/3)·(graph), not the pure insertion | [P] |
| Theorem A for the one-loop numbers of a₂ (`thmA_twoloop_check.py`): E = y₁∂_hF_{2,1} − R_{1,1}F_{2,1} at λ = 0.5 | DR 2.0421128385234602921262…; model differs by −9.6e−5, −2.0e−10, −4.0e−22 at Λ = 10³, 10⁶, 10¹² | [N] |
| two-loop mass shift y₂ with the one-loop mass on shell, DR | both poles cancel; −14.05853560044257721549…, fitted by (39 − 37π² − 72ζ(3) + 48π² ln 2)/6 | [N], with m₂ from [S] |
| the same number by quadrature at d = 4 without regulator (`mu2_quad.py`, `work/qc.py`) | −(20.174007 − 6.115474) = −14.058533 | [N], 6 digits |

The last two rows are the first test of a *two-loop* scheme constant: the DR limit equals the d = 4 integral to which the model converges by R_u ≤ 1.
A complete a₂ or a₃ at finite (λ, Λ) was not computed.

**Ray margins, sharp damping** (`sharp_margins.py`, mod p; the study's order engine and data, new code for the exponents) [N]

Mass rows. *none*: the family has no one-loop self-energy block. *sharp*: mass part subtracted at the sharp point like the k̸ part (Q♯).
*M*: the study's lifted on-shell row. **The true mass insertion was not tested in any run.** Two-loop self-energy blocks (P of f3i, f3j) always have the sharp mass.
"Bound" is the largest ray entry enumerated. All runs in the table ran to the end of their list of vectors.

**WARNING: some rows do not count.** The laptop session found that the study's engine (`eng3` with `forest.py`), on which `sharp_margins.py` is built, can silently drop series terms when the soft terms or the self-energy prefactor have
negative order. So the λ = 0 rows of f3b, f3g, f3i, f3j (and f3e as mirror of f3b) are **void**: they are kept as a record and are no evidence. By the same report f3a, f3c, f3d, f3f, f3h are not affected.
The λ > 0 rows have no soft terms and, being run with `FULLM=1`, no on-shell self-energy prefactor, so neither trigger occurs in them [read from the code, not rerun].

| family | forest | λ | d | mass row | vectors | bound | min margin | counts? |
|---|---|---|---|---|---|---|---|---|
| f3a | UV | > 0 | 4 | none | 108 | 1 | 1 | yes, no trigger |
| f3a | all letters (UV only) | 0 | 4 | none | 126 | 1 | 1 | yes |
| f3b (f3e mirror) | UV | > 0 | 4 | sharp | 114 | 2 | 1 | yes, no trigger |
| f3b | all letters | 0 | 4 | M | 1543 | 2 | 1 | **NO (engine)** |
| f3c | UV | > 0 | 4 | none | 82 | 2 | 1 | yes, no trigger |
| f3c | all letters (UV only) | 0 | 4 | none | 109 | 3 | 1 | yes |
| f3d (f3f mirror) | UV | > 0 | 4 | none | 143 | 2 | 1 | yes, no trigger |
| f3d | all letters (UV only) | 0 | 4 | none | 90 | 1 | 1 | yes |
| f3g | UV | > 0 | 4 | sharp | 107 | 2 | 1 | yes, no trigger |
| f3g | all letters | 0 | 4 | M | 1286 | 2 | 1 | **NO (engine)** |
| f3h | UV | > 0 | 4 | sharp | 60 | 4 | 1 | yes, no trigger |
| f3h | all letters | 0 | – | – | not run | – | C₂ must be recomputed first | – |
| f3i | UV | > 0 | 4 | none | 116 | 2 | 1 | yes, no trigger |
| f3i | all letters | 0 | 4 | none | 337 | 2 | 1 | **NO (engine)** |
| f3j | UV | > 0 | 4 | sharp | 58 | 4 | 1 | yes, no trigger |
| f3j | UV | > 0 | random mod p | sharp | 55 | 3 | 1 | yes, no trigger |
| f3j | all letters | 0 | 4 | M | 679 | 3 | 1 | **NO (engine)** |
| f2a: F₂; F₂ + mass insertion; self-energy | UV | > 0 | 4 | none | 60; 60; 60 | 4 | 1 | yes, no trigger |
| f2a: F₁ | UV | > 0 | 4 | none | 58 | 3 | 1 | yes, no trigger |
| f2b: F₂; F₂ + mass insertion | UV | > 0 | 4 | sharp | 27; 27 | 4 | 1 | yes, no trigger |
| f2b: F₁; self-energy | UV | > 0 | 4 | sharp | 26; 26 | 3 | 1 | yes, no trigger |

| control | result |
|---|---|
| f3h, UV, λ > 0, sharp mass, **B terms left out**, bound 2 | margin 0 on 1 of 35 vectors: **fails, as it should** |
| f3j, all letters, λ = 0, row M, **D terms left out**, bound 2 | **does not count (engine)**; it was inconclusive anyway: 102 of the 104 vectors of one third done, no failure |
| f3j with the study's damping e^{−Φ}, row M, λ = 0, bound 2 | **does not count (engine)**; margin 1 on 121 of 157 vectors |

The f3h control stands. The λ = 0 rows that count (f3a, f3c, f3d) have no failing control in this table. f3e and f3f were not run; they rest on the mirror symmetry. At random d the engine keeps the power U⁻² of d = 4.
Margins on rays are not a majorant.

**`SETE-MARGINS-D.md` section 4** (study's damping, random d) lists scans with minimum margin 1 for all ten families. **Only those of f3a, f3c, f3d, f3f, f3h stand.** Those of f3b, f3e, f3g, f3i, f3j contain soft terms and used the same engine, so they do not count,
nor do their controls. An earlier draft of this file called the scans complete for all ten families; that is withdrawn.

**New interim result of the laptop session [S]: reported to us, not checked by us.** Setting: sharp damping, true insertion, undamped soft letters, exact powers of U, λ = 0, three values of d.

| families | reported |
|---|---|
| f3a, f3c, f3d, f3f, f3h, f3i, f3j | margin 1, complete scans |
| f3g, f3b | partial, at one d only |
| f3e | not done |

- *Agreement with (D2).* They also find that the leading part in T_A must carry e^{−a_A}; without it the margin is 0. (D2) has this factor on the leading part.
- *Limit.* **Margins do not see the insertion coefficient.** So this supports the powers and the exponentials of (D2), but not the value c = (d−2)²/(4(d−1)) nor the choice of Ins against row M. Those rest on the algebra of section 6a and on the two-loop values.

**What else in this file rests on that engine** (imports traced; nothing rerun)

| statement | uses `forest.py` / `eng3`? | consequence |
|---|---|---|
| λ = 0 rows of f3b, f3g, f3i, f3j and the two f3j controls | yes, with soft terms | void |
| other margin rows, f3h control | yes, without the triggers | stand |
| section 6: margins of row M "carry over" to the insertion | rested on the void rows | replaced by the interim result [S] |
| section 6: the study's margin 1 for j₂ and y₂ [S] | study's two-loop scans load `forest.py` | not relied on until rechecked |
| section 3a: factorization and block integrals of f3a, f3c, f3d; κ_P, E_f3c (`vertex_faces.py`, `kappa_f3c.py`) | yes, for leading UV coefficients only; no soft term, no self-energy block | stand: unaffected families; integrals match an own momentum-space computation, and κ_P the audit's separate code |
| section 3a: class counts and the bound on Φ (`integrability_check.py`) | imports the block lists only | stand |
| section 6a: one-soft faces at d = 7, 9, 11 (`SETE-MARGINS-D.md` section 3) [S] | not known to us, the scripts are not published | not used in any proof here |
| **two-loop values** (`two_loop_exact.py`, `damped_exact.py`, `two_loop_sharp.py`), y₂, V♯ and W♯, Theorem A check | **no** | stand |
| n♯, g♯, b, E_f3j (`e_f3j.py`) | no | stand |

The two-loop residuals **−9, −10, −15**, and **−127/3** for the study's damping, are now also reproduced independently [S, reported by the coordinator].

## 6. What Theorem A does not give: the joint limit

`hresM` is a limit along `𝓝[>] 0 ×ˢ atTop`: m_γ and Λ are independent. Theorem A together with "a₃^{DR}(λ) → massless
value" gives only the iterated limit (Λ first). The joint limit needs in addition, for example, that
`a₃(4, λ, Λ) → a₃(4, 0+, Λ)` as λ → 0 **uniformly in Λ ≥ Λ₀**. A bare remainder like λ^s ln Λ would not suffice. This gap is also in
section 9c.

**A form that would give it (schemeB's part).** Keep the study's soft subtractions, with the sharp damping and the one-loop mass on shell. Then

    a₃ = J₃ − j₁ a₂ − j₂ F_{2,1} + y₂ ∂_hF_{2,1} + E(u),     a₂ = J₂ − j₁ F_{2,1} + E₂(u),

with J, j the subtracted integrals and y₂ as above. Suppose each is **∫R_u g_d with |g_d| ≤ G for all complex |d − 4| ≤ r, G integrable and free of λ, and g_d analytic in d**, and suppose its value at (d, 0, ∞) is
*defined* as ∫g_d. Then its limit is joint in (λ, 1/Λ), because 0 ≤ R_u ≤ 1, and equals the d → 4 limit; both are ∫g₄. A bound for real d only would not identify ∫g_d with a value defined by continuation in d.
- E and E₂ are the defects of the subtraction against true counterterm insertions; see section 6a.
- **The mass insertion is defined through row M.** With the non-mass shape s_d(x) = (d+2)x − 4 write the leading part of a one-loop self-energy block as (M/2)f_d + N s_d,
  f_d = 2 + (d²−4)x/2. Put `Ins := M/2 + (d−2)²/(4(d−1)) · G`, with G the density of the reduced graph. For λ > 0 its integral is F′ (at two loops), and Ins has the powers of the parent lift.
  The plain mass derivative is **not** admissible: at λ = 0 its x-integrand is identically 0, while its value tends to 4. Ins gives 10/3 + 2/3 = 4 directly at λ = 0.
  F′ in the formula above always means ∫Ins.
- So row M and the insertion differ by a density times the reduced graph, with coefficient (d−2)²/(4(d−1)), and this does not change the powers. For the insertion itself the only margin evidence is the interim result of section 5 [S]; margins do not see the coefficient. With the old shape 3x − 2 this is false at d ≠ 4.
- This form needs, beyond the family packets, majorants for j₂ and y₂. The study reports margin 1 for its versions [S], but with the engine of the warning in section 5, so this does not count until rechecked.

**Remark on `hresD` [P].** Given `hDR`, `hasm`, `hM`, `hN` and `hN0`, `hresD` holds automatically with
c = a1SixSetE − Σ fin f, since Σ rd = Σ dr − Σ(dr − rd). So the content of the comparison is that `hresM` holds with this same c. This does
not prove `hresM`, and using (HE₆) for that would be circular.

## 6a. The defect E with the true mass insertion

### Definitions (exact; used by the proof and for margin runs)

Notation for a one-loop self-energy block A with photon a_A and electron α: V = a_A + α, x = α/V. The leading part of the density along A, common weight removed, is u(c₀ + c₁x) with u = 1/V. Write

    c₀ + c₁x = (M/2) f_d + N s_d,    f_d = 2 + (d²−4)x/2,    s_d = (d+2)x − 4,
    M = ((d+2)c₀ + 4c₁)/((d+2)(d−1)),    N = (M − c₀)/4,    ρ_d = x(2−x)(2+(d−2)x).

**(D1) Insertion.** G is the density of the reduced graph (A contracted to a point on its line), **in the parent lift**, that is with the same powers of the remaining lines as in the family. For f3j this is f2b on
the lines 0, 1, 3, 4 with ν = (1, 1, 3, 3), not its native (1, 1, 3, 2). Then

    c = (d−2)²/(4(d−1)),    **Ins := M/2 + c G = ( M + (d−2)²/(2(d−1)) · G ) / 2.**

**(D2) The operation T_A.** Sharp leading part, plus (on-shell mass density minus its leading part times e^{−a_A}) times Ins:

    T_A = u[(M/2)f_d + N s_d] e^{−a_A} + Ins·{ [u f_d + ρ_d] e^{−Vx²} − u f_d e^{−a_A} }
        = **Ins·[u f_d + ρ_d] e^{−Vx²}  +  u[N s_d − c G f_d] e^{−a_A}.**

The second line shows that the mass part is exactly (on-shell density) × Ins. The rest is the sharp graph part, with integral −W♯G. "Mass part" always means the coefficient of Ins in the basis (G, Ins);
its sharp value is Q♯ − W♯, not Q♯. The bracket { } is the density of −y₁, with integral 3/2 at d = 4.

**(D3) Vertex blocks and two-loop self-energy blocks.** T_γ is the leading part times e^{−Σ_{photons of γ} a_i}. The two-loop blocks P of f3i, f3j keep the sharp mass; the on-shell value enters through y₂.

**(D4) Nested blocks.** For P ⊃ A: **T_{PA} := T_A(T_P N)**, with M, N, G formed from T_P N, and T_P G for the graph. T_A keeps its two pieces, and they have **different exponentials**:

| piece of T_{PA} (f3j: A = {2,5}, P = {1,2,4,5}) | block A | other photon of P | outside P |
|---|---|---|---|
| Ins·[u f_d + ρ_d] | e^{−Vx²} | e^{−a₁} | e^{−F/U} of the reduced block {0,3} |
| u[N s_d − c G f_d] | **e^{−a₂}** | e^{−a₁} | the same |

The opposite order, the leading part along P of the on-shell density, would drop e^{−Vx²} and ρ_d and leave the divergent defect Q♯₁y₁F′ (audit, item 1). In f3b, f3e, f3g the mass row of A is subleading along the
vertex block P, and in f3h the blocks are disjoint, so there the order does not matter.

**(D5) General rule for exponentials.** A block of the forest partition that lies in no UV element carries e^{−F/U}. Otherwise it carries e^{−(its photons)}, except in the Ins piece of a self-energy block, which is on shell.
This is the function `options` of `sharp_margins.py`, with 'M' the on-shell choice and 'N' the sharp one.

**(D6) Soft letters.** Undamped, as in the family packets. They act on G as on the family. E.g. T_C of f3j is (1/2)(2z − z² + d/(2T)) times the coefficient of z¹T⁰, with e^{−F/U} on {0,3}.

*What `sharp_margins.py` implements.* Its 'M' row has weight M/2 and its 'N' row is N s_d. That is **row M, not (D2)**. See also the engine warning in section 5. For (D2) replace M/2 by Ins, and N s_d by N s_d − c G f_d. Line 66 has the old shape 3z − 2, which is right only at d = 4.

Use these with the sharp damping in every UV block. Write K_f for the resulting UV-subtracted family f (no soft letters), and I_f for the interior integral. By definition J₃ is the x³ coefficient of K₂/S.

**Proposition E [P, given (I′) and (N)].** For λ > 0, with d = 4, Λ < ∞, or 3 < d < 4, Λ = ∞ (at λ = 0 only as a limit, section 3a):
1. Σ_f K_f is the x³ coefficient of R₂(x; y₁x). The UV part of the defect vanishes, family by family and not only in the sum.
2. **For f3a, f3c, f3d, f3f: I_f = K_f if the family packet uses the sharp damping, so they contribute 0 to E**, whatever mass row is chosen elsewhere.
3. `E(u) = Σ_{f ∈ b,e,g,h,i,j} (soft terms of f) − S₁J₂ − S₂F_{2,1}`, where "soft terms of f" is Σ(−1)^{|S|+1}T̂_S over the forests with a soft letter.

*Proof.* (1) By Proposition I(c), each T̂_S is a product of the constants V♯, W♯, Q♯ of its blocks, or y₁'s one-loop on-shell value, and the reduced graph. This is the same product that the expansion
of R₂(x; y₁x) assigns to that forest (Lemma 3, multiplicative part; the audit confirms the sum over all forests symbolically, `bphz.py`). (2) The letter lists of these four families contain no soft letter, so I_f is the UV-subtracted integral K_f. All their
blocks are vertex blocks (two electrons for one loop, four for two), hence there is no mass row. (3) From K₂/S,
J₃ = K_{2,3} − S₁J₂ − S₂F_{2,1}, with K_{2,3} = Σ K_f, and I_f = K_f − (soft terms of f). ∎

- *Checks for (2)*: the exact factorizations and the table in section 3a, at d = 4, for all faces of f3a, f3c, f3d; f3f by mirror symmetry. The remaining integral over the photon
  parameters is the same on both sides, so the check does not depend on λ or Λ. At d ≠ 4 the audit checked f3c P numerically (d = 3.3, 3.7, 4.6).
- **"E = 0 at three loops" is therefore equivalent to the soft-sum identity** Σ soft terms = S₁J₂ + S₂F_{2,1}. This file does not prove it; it is schemeB's input (b).

**Input from `plans/schemeB/SOFT.md` (not yet audited): E = 0**, at every regulator, as one identity of densities in the photon parameters. It is the result of exact computations mod p at random d and random photon masses,
not a paper proof. `plans/softaudit/AUDIT.md` read an earlier version. It confirmed the W♯ cancellation in the f3h, f3b, f3e group and, by own code, that the tree has no F₂ face; it did not recompute the central cancellation, and it did not reach
the f3i, f3j and two-soft groups. The result is conditional on:
- **(H1)** soft letters undamped, or with a damping that depends only on the soft photon and the soft lines. (D6) satisfies this. The study's damping, which depends on the whole graph, does not.
- **(H2)** mass row T_AΣ = W♯(q̸ − 1) + Σ_os. This is (D1), (D2).
- **(H3)** the F₂ projector of `f3jcoef/trace2b.py` and of the certificate targets, which kills F₃ in the amplitude.
- **(H4)** the identity is read pointwise in the photon parameters (random photon masses, uniqueness of the Laplace transform).
- Proposition I(c) for the nested UV letters, and three computed "no F₂ face" facts.
- **Open step P-d3**, argued and not run: T_D T_C f = T_{D/C}(T_C f) for the one-soft terms nested in D. It assumes that the parametric face is the leading asymptotic coefficient of the electron-integrated density.
- The integration by parts in the hard loop momenta (Lemma H there) is argued, not proved.

Even with E = 0, the defect of the campaign is Σ_f E_f as long as the pilots keep their damping (section 6b).
- The bare one-soft faces of f3h C₂, f3b E, f3e E are now known at d = 7, 9, 11 (`SETE-MARGINS-D.md` section 3; engine not known to us, see section 5). That does not close the identity: the values use row M, and the nested terms are not covered.

## 6b. What the pilots' damping costs

The Lean definitions of f3c (`cTermP`, `cTermQ`) and f3j (`jTerm`) damp a block with e^{−F_γ/U_γ}, and f3j uses row M. Put `E_f := I_f(sharp, true insertion) − I_f(pilot)`, with the same soft letters. Then

    E(u) = [soft-sum defect of the sharp system] + Σ_f E_f(u).

The first term is 0 if the input from SOFT.md holds (section 6a).

**General identity [P].** **Primed operators are the sharp ones** (A′ = T_A of (D2) with the true insertion, P′ damped by e^{−a₁−a₂}); **unprimed operators are the pilot ones** (A with row M on shell, P with e^{−F_P/U_P}).
The soft letters C, D are the same in both. The identity below is I(primed) − I(unprimed); with the roles exchanged it has the wrong sign.
- f3c: `E_f3c = 2 κ_P(u) F_{2,1}(u)`, with `κ_P(u) = ∫ R_u B_P (e^{−F_P/U_P} − e^{−a₁−a₂})`. This is exact at every regulator, by the factorization T_P = B_P × F_{2,1}. P and Q are mirror images [X, d = 4].
- f3j: its forests are (1−A)(1−P−D)(1−C), and T_C commutes with T_A, T_P. Hence

      E_f3j = − (A′−A)(1−P′−D)(1−C) N − (1−A)(P′−P)(1−C) N.

  *Proof.* Put f(A, P) = (1−A)(1−P−D)(1−C)N. Then f(A′,P′) − f(A,P) = [f(A′,P′) − f(A,P′)] + [f(A,P′) − f(A,P)]. The mixed term f(A,P′), pilot A after sharp P, cancels.
  In the first bracket P is sharp, in the second A is the pilot's. ∎ Each term is a **convergent block difference times a subtracted lower graph**.

**f3c, value [N].** With α = a₁+s₁, β = a₂+s₂, s = s₃ (electron sums per momentum class) B_P depends only on (α, β, s). At d = 4 κ_P is a 4-dimensional projective integral, −∫B_P[ln(F_P/U_P) − ln(a₁+a₂)]:

    κ_P = 8.249457270,     **E_f3c = 4κ_P = 32.997829081**     (0.515591079 in the Lean unit a₃/64).

The audit has 8.24946 from separate code and the Lean table. I found no reliable closed form.

**f3j, value [N].** Integrate A′−A over its block at d = 4. The one-loop constants are ∫(on-shell − sharp mass) = 3/2 and ∫s₄V^{-1}(e^{−a} − e^{−Vx²}) = 4/3, both exact. With c = 1/3 this gives

    E_f3j = − (4/3)·n♯ − (1/2)·g♯ − b
    n♯ = 62.106315023 = (480 + 8π²)/9 (fit, 10 digits)   contact function N of A, with (1−P′−D)(1−C)
    g♯ = 8.000000000                                     f2b with sharp subtractions and sharp mass
    b  = 90.133218560                                    (1−A)(P′−P)(1−C)N
    **E_f3j = −176.941638590**                           (−2.764713103 in the Lean unit)

- *Checks* (`e_f3j.py`, `work/e_checks.py`). The other ordering, −(A′−A)(1−P−D)(1−C) − (1−A′)(P′−P)(1−C), uses different integrals and gives the same number to 11 digits. The same code gives 29 for f2b with the
  study's damping and K mass, which is the study's value. At two loops it gives the contact integral 26/3 exactly, so f2b goes from 131/9 (pilot terms) to 131/9 − 1 − (4/3)(26/3) = 2; independently 8 − (3/2)·4 = 2.
- *The D term.* By (D1), Ins(T_D N) = M/2 + c·T_D G with G **in the parent lift**, so both parts must vanish.
  - M-part: the A-row of T_D N is proportional to s_d (pure contact), so M = 0 for every d.
  - Graph part [X, d symbolic; `work/lift_D_check.py`]: **T_D G = 0 in the parent lift, for every d.** In the double-soft region a₀, a₁ ~ L², a₃, a₄ ~ L, with the powers of d = 4, a monomial of weight w = b + c + 2j + 2k contributes L^{p−w}, where α₄^p is
    the prefactor: p = 2 in the parent lift, p = 1 unlifted. T_D keeps w ≤ p. The lifted G has 1,217 terms and least weight 3; the part with w ≤ 2 is the zero polynomial in d. The unlifted G has 365 terms and least weight 2.
    So G is one power below the critical order in both forms.
  - Hence g♯ has **no D column**, D enters only n♯, and E_f3j does not change. Also T_C commutes with the lift [X], and g♯ is 8.0000000 in both forms [N].
- *What supports the value.* The two orderings share the input polynomials and the outer quadrature. The audit confirmed the constants 3/2 and 4/3, the arithmetic, the operator order and the identification with `jTerm`; it did **not** recompute n♯ and b.
  An independent computation of these two numbers is missing.
- *Shared input*: the polynomials of f3j and f2b in `plans/f3jdom`. The f3j branch now uses s_d; at d = 4 both shapes agree, so the number does not depend on this.
- Together the two pilots shift e* by −143.943809509 (−2.249122024 in the Lean unit). This is not small, so it must not be forgotten in (DEF).

**Is the value the same in both schemes?** Yes, **if** the following holds (wording of the audit):

> each difference E_f(u) = ∫R_u g_d with |g_d| ≤ G for complex |d − 4| ≤ r, G integrable, g_d analytic in d.

- *Definition.* **E_f(d, 0, ∞) := ∫g_d.** For f3j it cannot be defined as a difference of the separate terms: at λ = 0 they converge for no d (section 3a). For f3c, which has no soft letter, they do converge for d slightly below 4 [argued], and the two definitions agree there. For λ > 0 the value is ∫R_u g_d.
- *Model path*: d = 4, (λ, 1/Λ) → 0 jointly. R_u → 1 and 0 ≤ R_u ≤ 1, so the limit is ∫g₄. All λ-dependence sits in R_u, also that of the dampings.
- *DR path*: λ → 0 at fixed d, then d → 4. The first limit is ∫g_d and the second ∫g₄, by the same G. Complex d makes ∫g_d analytic, so it is also the value obtained by continuation from ∫R_u g_d at d < 4, λ → 0. With real d only, an extra analyticity argument is needed.
- G must cover the d-dependence of everything in g_d: the pilot polynomials, the shape s_d, c = (d−2)²/(4(d−1)), and the soft letters C, D in n♯, g♯ and b.

This does not use (HE₆). **No such G is proved for E_f3c or E_f3j.** Until then, equality in the two schemes is only expected. I did not compute E_f at d ≠ 4 or at finite (λ, Λ).

**What a bridge lemma needs.**

| | f3c | f3j |
|---|---|---|
| face identity | T_P = B_P × F_{2,1} density, for complex d near 4 (exact at d = 4; numerical at d ≠ 4, audit) | product form of A, P, PA; T_C commutes with T_A, T_P (checked exactly in d) |
| block majorant | \|B_P\| \|e^{−F_P/U_P} − e^{−a₁−a₂}\| integrable, uniformly for complex d near 4 | the same for the one-loop A′−A and for (1−A)(P′−P), where A removes the inner divergence |
| lower-graph majorant | one-loop F_{2,1}: elementary | the densities n♯ and g♯, two loops, with soft terms C, D, at λ = 0 |
| size | one four-electron block | the larger part: about that of a two-loop family |

- *f3c block, sketch [A].* After the scale integral one needs ∫\|B_P\|(1 + \|ln(F_P/U_P)\| + \|ln(a₁+a₂)\|) over the simplex. Section 3a gives min((Σα)²/(4Σa), Σα/4) ≤ F_P/U_P ≤ Σα, so
  the logarithms are bounded by logarithms of Σa and Σα. B_P has no divergent subgraph, so the strict inequalities of the power count leave room for them.
- *What Lean has now* (branch `he6`, 3ba22e6; statements read, not rebuilt). `cSub_dominated`: one integrable bound for the pilot density of f3c, all complex |d − 4| ≤ 1/48. `jSub_dominated`: the same for f3j, |d − 4| < 1/50, new shape (d+2)x − 4;
  `jSub_dominated_reg` includes any factor in [0, 1]. Measurability and continuity in d are there too. Both are at λ = 0.

| step | discharged? |
|---|---|
| the **pilot** integrals I_f3c, I_f3j are admissible: joint limit in the model, d → 4 at λ = 0 | **yes**, all hypotheses are in Lean; the limits themselves are an application of dominated convergence that I did not find in the repository |
| analyticity in d of the pilot integrals | the bound is there; pointwise analyticity is elementary, but Lean states only continuity |
| E_f3c: face identity T_P = B_P × F_{2,1}, bound for the block difference (κ_P) | **no**: the theorem bounds the sum bare − P − Q, not P alone or a change of damping |
| E_f3j: bounds for A′ − A and (1−A)(P′−P), for n♯, g♯, b | **no** |
| a bound for the sharp densities, hence (UV_λ) | **no**. For f3c it would follow from the pilot bound plus the block-difference bound |
| the other eight families, the lower orders, E = 0, a₃(d, λ, ∞) → massless DR | **no** |

  By subtraction, E_f is admissible as soon as the **sharp** density with its soft letters has such a bound: the pilot half is done. So one more domination run per pilot replaces the bridge.
- *Consequence.* The pilots need not be redone. For f3c the bridge is cheap. For f3j compare its cost with a second domination run for the sharp density: if n♯, g♯ and b need three separate majorants, the rerun may be cheaper. For the **eight
  other families** the sharp damping avoids the bridge altogether.

## 7. Gaps, for the referee

1. **(UV_λ) is a hypothesis**; Theorem A rests on it. (I′) is assumed, and (N) is a checked input for the ten families but an assumption for F₁ and the self-energy of f2a, f2b at d ≠ 4. (I) is proved in section 3a.
2. **Attack first:** the numbers n♯ and b in section 6b, which nobody has recomputed independently. Then the λ → 0 step of section 3a.
   The identity for E_f3j, the operator order, the match with `jTerm` and E_f3c are confirmed by `plans/softaudit/AUDIT.md`. The parent-lift computation T_D G = 0 is new and not audited.
3. The step from bare d < 4 integrals to the merged density uses continuation label by label; the merged density is what (UV_λ) bounds.
4. Not proved here: that a₃(4, λ, Λ) is the model sum of `SetEAssemblyLimit.lean` (up to the factor 64), and that massless DR is `setECombination`.
   These belong to `FamilyFixedLink` and `hasm`.
5. Ray margins with soft terms: our rows for f3b, f3e, f3g, f3i, f3j are void (section 5). The laptop's new scans are interim and unchecked; f3b and f3g are partial, f3e is missing.
6. The joint limit and λ → 0 are open here. The soft-sum identity E = 0 is an input from `plans/schemeB/SOFT.md`: conditional on (H1)–(H4), step P-d3 only argued, not yet audited (section 6a).
   The bounds for E_f3c and E_f3j that make their values scheme-independent are not proved (section 6b).
7. The closed forms and V₂ = W₂ use the study's trace builder (`heavy2.py`) for the integrands. The Gamma-function reduction is new code.
8. y₂ in DR uses the closed form of m₂ from the study.

**Where section 9c needs correction.** (a) It gives no bound uniform in λ, so it yields the iterated limit and not the joint one.
(b) "Equal up to O(1/Λ)" is safe for a₃ and for the subtracted functions; for bare functions the error is multiplied by divergent constants.
(c) Its bare comparison needs three-loop UV majorants at λ > 0, in addition to the family majorants, unless the latter imply them.

## 8. Lean targets, if the proof survives review

    sharp_ward_one, sharp_ward_two      V♯_n = W♯_n, n = 1, 2: d = 4 with Pauli–Villars, and DR from the closed forms
    ratio_eq_sharp_ratio                Lemma 2 as a polynomial identity through x³ (ring)
    phi_lower_bound                     Φ ≥ min((Σα)²/(4Σa), Σα/(2n)): elementary, reusable for the family majorants
    sharpFace_integrable                Proposition I(b)
    sharpFace_eq (per block)            Proposition I(c)
    pilotBridge_f3c, pilotBridge_f3j    section 6b: E_f has the same limit on both paths
    exists_dom_sharp (per object)       (UV_λ): ten families (seven up to mirror), and F₁, F₂, ∂_hF₂, self-energy of f2a, f2b
    tendsto_a3_model, tendsto_a3_DR     Theorem A, from dominated convergence (`SETE-FAMILY-LIMITS.md`, `interior_limits`)

- *Who defines the faces:* `rm f` and `rd f` should be "value minus interior integral" for the subtraction used by the family packet, in both schemes.
- *Existing material* (statements read, not rebuilt): `QED.GradedProof.WI2.d₁_eq_d₂_one'` is the two-loop Ward identity on shell in the
  model, not at zero momentum; `tendsto_ladderLabelCombination_closed` is the DR ladder limit; `exists_dom_xTermS` is a majorant for the crossed graph.
- *Size.* The two-loop ladder bridge is about 3,600 lines, the crossed bridge about 3,200 (with certificates), the WI2 files 8,800. By that
  measure the eight two-loop objects are of the order of 10,000 to 25,000 lines. The three-loop majorants cannot be sized before the f3j pilot reports.
- *Alternatives.* Section 9c as written needs the same majorants plus an expansion by regions. Comparing the 12 + 2 two-loop blocks one by one needs each
  finite part in both schemes. The e^{−Φ} damping needs about eight two-loop conversion integrals that the sharp damping avoids.

## 9. Scripts

`two_loop_exact.py`, `damped_exact.py`, `two_loop_sharp.py`, `ward_symbolic.py`, `mu2_check.py`, `mu2_quad.py`, `thmA_twoloop_check.py`,
`vertex_faces.py`, `integrability_check.py`, `e_f3j.py`, `kappa_f3c.py`, `work/e_checks.py`, `work/lift_check.py`, `work/lift_D_check.py`, `sharp_margins.py` (`LAM=1 FULLM=1` for the rows with λ > 0); outputs in `work/`. `study/` is a copy of `origin/set-e-study-scripts`; the label data are read from the Lean files.

## 10. Answers to the audits

**First audit** (`plans/schemeaudit/AUDIT.md`)

| item | answer |
|---|---|
| 1 nested {P, A} of f3j | **accepted**; T_{PA} := T_A(T_P N) with the on-shell density kept (section 6a). "Mass part" is Q♯ − W♯, the insertion coefficient |
| 2 q-derivative in a self-energy block | **accepted**; q is an external momentum of the block (Lemma 3, section 3a) |
| 3 pilots' damping | **accepted**; summary corrected, values and bridge in section 6b |
| 4 shape at d ≠ 4 | **accepted**; s_d = (d+2)x − 4 and c = (d−2)²/(4(d−1)) used throughout. Row M is used in the margin table only at d = 4 |
| 5 boundary terms | **accepted**; argument replaced (section 3a, proof of (c)) |
| 6 F′ as one density | **accepted**; the insertion is defined through row M plus the graph (section 6) |
| 7 (I′) at λ = 0 | **accepted**; order of limits stated, λ → 0 at fixed d < 4 is open (section 3a) |
| 8 (N) | **weakened** as proposed |
| 9 schemeB's citations of (I) and draft 2 | belongs to schemeB |

No item was refuted. Numbers that change: none of the constants at d = 4.

**Second audit** (`plans/softaudit/AUDIT.md`)

| item | answer |
|---|---|
| B1 E_f3c | confirmed there; no change |
| B2 "primes = sharp" not said | **accepted**; stated, with the telescoping written out |
| B2-g1 the D term | **closed by computation**: T_D G = 0 in the parent lift for every d, and M = 0 for every d. No D column in g♯; E_f3j unchanged |
| B2 old shape in the pilot at d ≠ 4 | no longer applies: `jpA2` on `he6` has the shape (d+2)x − 4, with factor 1/(2(d+2)(d−1)) |
| B3 value of E_f3j | **open as stated**: no independent computation of n♯ and b |
| C the DR path | **accepted**; the audit's wording adopted in sections 6 and 6b, E_f(d, 0, ∞) defined as ∫g_d |
| A-c1, A-c2 | conditions (H3), (H1) of SOFT.md, quoted in section 6a |
