<!-- Written 2026-12-24. The inequalities, the shift lemma and the integer certificate were rechecked by the orchestrator; Audited by the he6 session: AUDIT-A2.md, 01c3499 on he6-scheme-notes. The theorem holds; section 5 needs the three repairs written out there, and the text below is not yet changed. Programs: set-e-study-scripts, folder a2glue. -->
# The gluing of a₂ (obligation M3, third function)

2026-12-24. Offline, not refereed, no Lean, no commit. This file is self-contained except for the inputs marked [A].

Marks: **[P]** proved here. **[CA]** exact computer algebra (d symbolic, or integer arithmetic on a complete list). **[N]** numerical. **[L]** in Lean. **[A]** taken from another packet, not refereed by me. **[O]** open.

## 0. Result

    a₂ = F₂,₂ − m₁F′ − F₁,₁F,        A_d := g^a_d + φ·(g^b_d − 𝒥_d ⊗ 𝓕_d)

`A_d` is one explicit function on (0,∞)⁵. It has one integrable majorant for all complex d with |d−4| ≤ 1/5, and the majorant contains no regulator. Hence

    lim a₂(4,λ,Λ) = lim_{d→4} a₂(d,0,∞) = ∫A₄,        ∫A₄ = 1.4933376 + 2.0000000 − 9 = −5.5066624 [N]      (known: −5.5066622)

- **The bound is direct.** `A_d` is a finite sum of terms, and each term is absolutely integrable on its own. Theorem R of the m3 packet is not used.
- **Soft photons.** f2a has no soft divergence, not even in a single monomial. f2b has one logarithm, S₁F. The counterterm product F₁,₁F has the same one. The letter D removes it from f2b, and the −S₁ inside j₁ removes it from the product. The two removed parts are equal pointwise in the photon parameters. So **no cancellation across graphs is needed for the bound**. The common labelling only puts everything under one regulator factor.
- **The residual −9** is −j₁F = −(9/2)·2. It has its own density and is part of A_d.

## 1. Statement

**Parameters.** α = (a₀,a₁,e₃,e₄,e₅). The photons are a₀, a₁. For f2b and the product, (a₁,e₄) is the inner block and (a₀,e₃) the outer loop; I then write (a,e) = (a₁,e₄), (b,f) = (a₀,e₃). The variable e₅ is a dummy there, and φ(e₅) = (1+e₅)⁻² has integral 1.
Units: electron mass 1, α_em/4π per loop, p = d/2, N = 8(d−1)(d−2).
Regulator: R_u = ∏_{i=0,1}(e^{−λ²a_i} − e^{−Λ²a_i}), so 0 ≤ R_u ≤ 1. R_u = 1 at λ = 0, Λ = ∞.

**Theorem A2.** Let A_d be the density of section 2.
1. **(Bound)** There are C and G(α) = C∏ᵢ αᵢ⁻¹ min(αᵢ, 1/αᵢ)^{2/45} ∈ L¹((0,∞)⁵) with |R_u A_d| ≤ G for all complex |d−4| ≤ 1/5 and all 0 ≤ λ < Λ ≤ ∞. At d = 4 the exponent is 1/9. For almost every α, A_d is analytic in d near 4.
2. **(Model)** For 0 < λ < Λ < ∞: a₂(4,λ,Λ) = ∫R_u A₄, exactly.
3. **(DR)** For 0 < |d−4| ≤ 1/5: a₂(d,0,∞) = ∫A_d.
4. **(Limits)** Both functions tend to ∫A₄: as (λ,1/Λ) → (0,0) jointly, and as d → 4.

Part 4 follows from 1–3 by dominated convergence [P]; in Lean this is `SetEInterior.tendsto_regulated` and `tendsto_dim` [L].

*Meaning of the left sides.* F₂,₂ = f2a + f2b is the bare two-loop F₂ at internal mass 1, F the one-loop F₂, F₁,₁ the one-loop charge function, m₁ the one-loop on-shell mass, F′ the derivative of F in the internal mass. The formula is the x² coefficient of (1+δ)F̂₂(x; 1+h) with δ₁ = −F₁,₁, h₁ = −m₁ (ASSEMBLY 2; audited in SETE-TOTM-AUDIT).
In part 3 the value is the regional one (ASSEMBLY-GAP-v3 §4). It equals the ordinary DR value by B.6 there [A]; see the direct check in section 6.

## 2. The density

All polynomials are printed for general d in `a2_tables.txt`: G(r₀₀,r₀₁,r₁₁,y₀,y₁), P_nm(r,y), the numbers c_nm, and Ins(r,y).
They come from the exact trace tables. At d = 4 these agree with the Lean tables `f2aV0pTarget ++ ctF2aV0Rem` and `f2bV0pTarget ++ ctF2bV0Rem` as rational functions, at 50 of 50 random rational points each. Without the `Rem` lists they do not.

### 2.1 f2a

    s = a₀+e₃,  s′ = a₁+e₅,  t = a₁+e₄+e₅,  t′ = a₀+e₃+e₄,  U = ts + e₄s′ = t′s′ + e₄s
    r₀₀ = t/U,  r₁₁ = t′/U,  r₀₁ = −e₄/U,   y₀ = (e₃t+e₄a₁)/U,  y₁ = (e₅t′+e₄a₀)/U,   E₀ = (e₃+e₄)y₀ + (e₄+e₅)y₁
    X  = U^{−p} e^{−E₀} G
    A  = C_A (st)^{−p} t^{−3} h(e₃/s) e^{−a₁−e₃²/s},      B = mirror image (0↔1, 3↔5)
    h(y) = y − (d−2)y²/2,    C_A = 4(d−2)³(d−1)(d+2)(d+4)
    g^a = (e₃e₄e₅/N)(X − A − B)

The part of G with r₁₁³ is exactly C_A r₁₁³h(y₀), and that with r₀₀³ its mirror image [CA]. There is no soft letter.

### 2.2 f2b

    T = a+e,  w = 1/T,  x = ew,  δ = ax;   for a value F of the outer electron parameter: r = 1/(b+F), y = Fr
    Z_P(F) = r^p e^{−Fy} P(r,y);   𝒟₃ = (d/2)r + 2y − y²;   f_d w = 2w + (d²−4)wx/2,   ρ_d = x(2−x)(2+(d−2)x)
    X  = Σ_{n,m} wⁿx^m Z_{P_nm}(f+δ) e^{−e²w}                                      (n = 0, m ≤ 3;  n = 1, m ≤ 1)
    A  = Σ_m w x^m Z_{P_1m}(f) e^{−a} + Z_Ins(f)[ρ_d e^{−e²w} + f_d w(e^{−e²w} − e^{−a})]
    D  = Σ c_nm wⁿx^m Z_{𝒟₃}(f) e^{−e²w},      DA = Σ_m c_1m w x^m Z_{𝒟₃}(f) e^{−a}
    g^b = (e f²/2N) w^p (X − A − D + DA)

- A is the sharp letter of D-70 with the on-shell mass row and the true insertion Ins.
- c_nm is the coefficient of the soft label (1,2): c/N = −16x + 4(d−2)x³ + 8(d−2)w − 2(d−2)(d+2)wx.
- Put Q_nm := P_nm − c_nm𝒟₃. **Q has soft weight ≥ 2** (weight 2 for r, 1 for y), and so has Ins. P_1m, Q_1m and Ins have degree ≤ 1 in r [CA].

### 2.3 The product

    𝒥 = e w^p{[4x+(d−2)x²]e^{−e²w} + ½(d−2)²w(e^{−e²w} − e^{−a})},     𝓕 = f r^p e^{−fy}[4y − 2(d−2)y²]  (at F = f)

These are the one-loop densities of PROOF-SOFT-v4 §10: ∫𝒥 = 9/2 and ∫𝓕 = 2 at d = 4.

## 3. Part 2: the identity on the model side

**Step 1 (faces).** At fixed photon parameters, after the electron integrations:

| face | statement | proof |
|---|---|---|
| A of f2a | V♯(a₁)·F(a₀); B: V♯(a₀)·F(a₁) | ∬e₄e₅ t^{−p−3} = a₁^{1−p}Γ(p−1)/Γ(p+3), and C_A/N times this is 4·2(d−2)/d · a₁^{1−p} [P] |
| A of f2b, terms with e^{−a} | −V♯(a₁)·F(a₀) | the e-integral, then a total derivative ∂_f[f³r^p e^{−fy}K], K = −2(d−2)r((d−2)y−2)/d [CA] |
| A of f2b, terms with e^{−e²w} | m₁(a₁)·F′(a₀) | f_d w + ρ_d is the lift of the on-shell density: −e∂_e[w^p e^{−e²w}(2+(d−2)x)] = e w^p e^{−e²w}(f_d w+ρ_d) [P]; Ins is the F′ numerator |
| D | S₁(a₀)·F(a₁) | outer: ½f²r^p e^{−fy}𝒟₃ = f r^p e^{−fy} − ½∂_f(f²r^p e^{−fy}). Inner: c/N + 4(4x−2(d−2)x²) = 4(d−2)[2w−(p+1)xw−2x²+x³], and e w^p e^{−e²w}[…] = ∂_e(e²w^{p+1}e^{−e²w}) [P, CA] |
| DA | 0 | ∫e w^{p+1}(4−(d+2)x)de = 0 at fixed a [P, CA] |

Here V♯(a) = ½(d−2)²·a^{1−p}e^{−a}/(p(p−1)) and S₁(b) = −4∫f r^p e^{−fy}df are the densities of the one-loop functions. All boundary terms vanish at fixed a, b > 0.

**Step 2 (sum).** ∫R_u(A + B + A_b + D − DA) = V♯F + m₁F′ + S₁F. So

    ∫R_u(g^a + φg^b) = F₂,₂ − m₁F′ − V♯F − S₁F.

Subtract j₁F with j₁ = F₁,₁ − V♯ − S₁ (whose density is 𝒥). The result is F₂,₂ − m₁F′ − F₁,₁F = a₂. Here R_u is symmetric in a₀, a₁, so each product takes the same regulator factor in either labelling. ∎ [P]

**Step 3 (convergence).** Use R_u ≤ C∏ a_i(1+a_i)⁻¹e^{−λ²a_i} (C depends on λ, Λ). With this factor **every single forest term** of f2a, f2b and of the products F₁,₁F, V♯F, S₁F, m₁F′ is absolutely integrable at d = 4, monomial by monomial. This is the certificate of section 5 with smallest margins 1/3 (f2a) and 1/2 (f2b and products) [CA, `conv.py`, mode R]. So Fubini applies and no cutoff is needed: **(I′) is not an input for a₂.**

*Input.* The bare functions are the integrals of the bare densities ((F3) at two loops). The numerators agree with Lean (section 2) and the prefactors were audited (SETE-TOTM-AUDIT §3). A Lean proof is not done [O].

## 4. Part 1: the majorant

Write ρ = Re p ∈ [19/10, 21/10]. Then |P^{−p}| = P^{−ρ} for P > 0.

### 4.1 Elementary inequalities [P]

- **(I1)** For 0 < x ≤ 1 and Re p ≥ 1: |1−x^p| ≤ |p|(1−x). *Proof:* ∫ₓ¹|p|u^{Re p−1}du.
- **(I2)** Let u, v ≥ 0 with |u−v| ≤ T. Then |e^{−u}−e^{−v}| ≤ (2T/(1+T))(e^{−u}+e^{−v}). *Proof:* the left side is ≤ min(1,T)·max(e^{−u}, e^{−v}).
- **(I3)** Let θ = E₀ − e₃²/s and g = e₄+e₅. Then **g²/(2t) ≤ θ ≤ g.**
  *Proof.* E₀ = e₃+e₄+e₅ − R, where R = min over (k₀,k₁) of a₀k₀² + a₁k₁² + e₃(1−k₀)² + e₄(1−k₀−k₁)² + e₅(1−k₁)² (the same quadratic form with p² = +1). With e₄ = e₅ = a₁ = 0 the minimum is R₀ = e₃a₀/s, at k₀ = z = e₃/s, and e₃−R₀ = e₃²/s.
  Upper bound: R ≥ R₀. Lower bound: take k₀ = z and k₁ = κ ∈ [0,½]. Then (1−z−κ)² ≤ (1−κ)², so R ≤ R₀ + a₁κ² + g(1−κ)² and θ ≥ 2gκ − tκ². If g ≤ t/2 take κ = g/t, which gives g²/t. Otherwise κ = ½ gives g − t/4 ≥ g/2 ≥ g²/(2t). ∎
- **(I4)** By the mirror image, and averaging: E₀ ≥ ½[e₃²/s + g²/(2t)] + ½[e₅²/s′ + (e₃+e₄)²/(2t′)].
- **(I5)** For y = F/(b+F) and σ = b+F: y^l e^{−Fy/2} ≤ κ_l(1+σ)^{−l/2}, with κ₀ = κ₁ = 1 and κ_l = l^{l/2}e^{−(l−1)/2} for l ≥ 2. *Proof:* Fy = y²σ and y ≤ 1; maximize (1+z)^{l/2}e^{−z/2}.

### 4.2 f2a

    X − A − B = [monomials of G without r₁₁³, r₀₀³] + (X_A − A) + (X_B − B),        X_A = C_A U^{−p} r₁₁³ h(y₀) e^{−E₀}

**The first bracket needs no subtraction at all.** Each of its 212 monomials is bounded by its absolute value.

For X_A − A put U₀ = st. Exact identities: U − U₀ = e₄s′, r₁₁ − 1/t = e₄²/(Ut), y₀ − e₃/s = e₄(a₀a₁−e₃e₅)/(Us). With ĥ(y) = y + |d−2|y²/2, telescoping and (I1)–(I3) give |X_A − A| ≤ |C_A| × the sum of

    (a) |p| U₀^{−ρ} (e₄s′/U) r₁₁³ ĥ(y₀) e^{−E₀}
    (b) 3 U₀^{−ρ} r₁₁² (e₄²/(Ut)) ĥ(y₀) e^{−E₀}                                    (r₁₁ ≥ 1/t)
    (c) (1+|d−2|) U₀^{−ρ} t^{−3} e₄(a₀a₁+e₃e₅)/(Us) e^{−E₀}
    (d) U₀^{−ρ} t^{−3} ĥ(e₃/s) e^{−e₃²/s} (2t/(1+t)) (e^{−g²/(2t)} + e^{−a₁})

In (d), |θ−a₁| ≤ max(g,a₁) ≤ t. X_B − B is the mirror image.

### 4.3 f2b

    X − A − D + DA = Σ_m x^m e^{−e²w}{ c_0m[Z_{𝒟₃}(f+δ) − Z_{𝒟₃}(f)] + Z_{Q_0m}(f+δ) }
                   + Σ_m w x^m{ e^{−e²w}[Z_{P_1m}(f+δ) − Z_{P_1m}(f)] + Z_{Q_1m}(f)(e^{−e²w} − e^{−a}) }
                   − Z_Ins(f)[ρ_d e^{−e²w} + f_d w(e^{−e²w} − e^{−a})]          (exact; use P = Q + c𝒟₃)

**Shift lemma [P].** Let W(F) = r^{p+k}y^l e^{−Fy}, q = ρ+k, S = b+f. Then

    |W(f+δ) − W(f)| ≤ e^{−f²/(2S)} · δ/(S+δ) · S^{−q} × { (|p|+k)κ_l(1+S)^{−l/2} + l κ_{l−1}(1+S)^{−(l−1)/2} + 2κ_{l+1}(1+S)^{−(l+1)/2} S/min(1,q−1) }.

*Proof.* dr/dF = −r², dy/dF = (1−y)r, d(Fy)/dF = 2y−y². So |W′| ≤ e^{−Fy}[(|p|+k)r^{q+1}y^l + l r^{q+1}y^{l−1} + 2r^q y^{l+1}]. Apply (I5); F²/(b+F) and σ grow with F, so these factors may be taken at F = f. Then ∫_S^{S+δ}σ^{−q−1}dσ ≤ S^{−q}δ/(S+δ), and ∫σ^{−q}dσ ≤ S^{1−q}(δ/(S+δ))/min(1,q−1). ∎

The factor δ/(S+δ) improves the inner UV region (δ → 0) and the soft region (S → ∞) **at the same time**. This is how the mixed region a₁ → 0, a₀ → ∞ is controlled.

The remaining brackets: |e^{−e²w} − e^{−a}| ≤ (2T/(1+T))(e^{−e²w}+e^{−a}) by (I2), since e²w ≤ e. Everything else is bounded by its absolute value.

### 4.4 Every term is integrable, with exponents

After 4.2 and 4.3 each term, times ∏αᵢ, is a constant times

    M(α) = ∏αᵢ^{μᵢ} ∏_j P_j^{κ_j} ∏_q exp(−c_q A_q²/B_q),

where P_j, A_q, B_q are polynomials with positive coefficients (T, S, s, t, …, U, 1+T, 1+S, …).

**Lemma B (box certificate) [P].** Put αᵢ = e^{−xᵢ}, τ_P(x) = min⟨β,x⟩ over the monomials α^β of P, and

    m(x) = ⟨μ,x⟩ + Σκ_jτ_{P_j}(x) + n Σ_q max(0, τ_{B_q}(x) − 2τ_{A_q}(x)).

If m(x) ≥ κ|x|₁ for all x, then M ≤ C∏min(αᵢ,1/αᵢ)^κ. It is enough to test m(v) ≥ κ|v|₁ on the lines in which hyperplanes of the following arrangement meet: the coordinate hyperplanes; ⟨β−β′,x⟩ = 0 for pairs of monomials of each P_j, A_q, B_q; ⟨2β_A−β_B,x⟩ = 0.
*Proof.* P lies between constants times e^{−τ_P}, and e^{−cz} ≤ C_n min(1,z^{−n}) with z = A²/B. This gives M ≤ Ce^{−m(x)}. On each cone of the arrangement m and |x|₁ are linear. The cones are pointed, because the coordinate hyperplanes are included, so each is spanned by its extreme rays, and these lie on the listed lines. ∎

The list of lines is complete by construction: all (n−1)-subsets of the normals are used, in integers, with no hull program.

| | f2b and 𝒥⊗𝓕 (4 variables) | f2a (5 variables) |
|---|---|---|
| hyperplanes; rays | 32; 1124 | 33; 2972 |
| terms | 168 | 221 |
| **smallest κ at d = 4** | **1/9** | **1/7** |
| **smallest κ for \|Re d−4\| ≤ 1/5** | **2/45** | **3/35** |
| power n used | 3 | 2 |
| attained at (x-direction) | both soft: (a,e,b,f) = −(4,2,2,1), term c_01x[Z_{𝒟₃}] | both soft: −(2,2,1,1,1), monomials y₀y₁², y₀²y₁, r₁₁y₀, r₀₀y₁ |

[CA: `run2b.py`, `run2a.py`, rechecked in integers by `exact.py`.] m is linear in ρ at fixed x, so the two end points ρ = 19/10, 21/10 cover all d in the disc.
Coefficients are polynomials in d divided by N(d), and N ≠ 0 there. This proves part 1: C is a finite explicit sum, which I did not evaluate. For f2b and the product, φ(e₅) ≤ e₅⁻¹min(e₅,1/e₅). ∎

**Where each region is controlled**

| region | mechanism |
|---|---|
| UV, a₁,e₄,e₅ → 0 (or mirror) | (a)–(d): gain e₄/s, e₄²/(Ut), t/(1+t) |
| UV, inner block of f2b | gain δ/(S+δ) or T/(1+T); n = 0 terms converge by themselves |
| outer UV of f2b (b,f → 0) | Q_1m, Ins have degree ≤ 1 in r; converges |
| all parameters → 0 | margin 1 in every term: no overall logarithm for F₂ |
| one photon soft | weight ≥ 2 after D; in f2a every monomial has margin > 0 |
| both soft | margin ≥ 1 |
| mixed, a₁ → 0 and a₀ → ∞ | one inequality covers both faces, see 4.3 |
| electron parameters → ∞ | e^{−e²w}, e^{−fy}, (I4); in the sharp terms the block power t^{−ρ−3} |

## 5. Part 3: the DR side

1. *Convergence.* Split each photon at a_i = 1 and insert a_i^{δ_i} with δ_i = ±5, that is min(a_i,1/a_i)⁵. For |Re d−4| ≤ 2/5 every forest term and product is then absolutely integrable, monomial by monomial (smallest margins 2/5 and 4/5) [CA, `conv.py`, mode Q].
2. *Identity.* Step 1 of section 3 holds pointwise in (a₀,a₁) for general d. So the identity of section 3 holds on each region for these δ, and by continuation wherever both sides are defined.
3. *δ → 0.* The left side ∫A_d·∏a_i^{δ_i} converges for δ → 0 along the same sign pattern, by part 1. The products factorize region by region (GAP-v3 B.4), and their one-loop factors are Γ-functions, regular at δ = 0 for d ≠ 4 near 4.
4. *Bare graphs.* A pole through δ = 0 at d ≠ 4 needs a ray with bounded exponent, d-coefficient zero (τ_U = 0) and order ≤ 0. On the complete ray lists all rays with τ_U = 0 have order ≥ 1 (32 for f2b, 143 for f2a), and no ray of order ≤ 0 has photon entries of both signs [CA]. By the sector argument of `DR1.md` §1, §3 [A], Σ_Q I_Q is regular at δ = 0.
5. Set δ = 0: ∫A_d = F₂,₂ − m₁F′ − F₁,₁F, with regional DR values. ∎ [P, given DR1 §§1, 3]
6. *Link to ordinary DR:* GAP-v3 B.6 [A]. Checked directly in section 6.

## 6. Numerical checks [N]

**Values.**

| check | from the density | independent |
|---|---|---|
| ∫g^b₄, ∫g^a₄ | 2.00000005, 1.4933376 | 2, 1.4933378 |
| ∫A₄ | −5.5066624 | −31+20π²/3−8π²ln2+12ζ(3) = −5.5066622 |

Nothing was tuned. The f2a value was known to me beforehand.

**Regulated a₂(4,λ,Λ)** against the audit's own engine (`eng.py`: other traces, other parametrization, no subtraction):

| λ, Λ | ∫R_uA₄ | independent |
|---|---|---|
| 11/13, 40/13 | −1.086797 | −1.0867977 |
| 0.4, 6 | −3.446189 | −3.4461923 |
| 0.1, 100 | −5.830477 | −5.830474 |
| 0.05, 400 | −5.828599 | – |
| 0.02, 10³ | −5.693690 | – |
| 0.005, 10⁴ | −5.564193 | – |
| 0.001, 10⁵ | −5.518962 | – |

The approach to −5.50666 is not monotone.

**Dimension d ≠ 4** against IBP reduction plus master integrals (the reduction program and masters of the he6 session, my labels; no Schwinger subtraction). The bare graphs are of size 10² and cancel:

| d | ∫(g^a+g^b) from the density | a₂(d) + j₁F(d) from IBP | a₂(d) |
|---|---|---|---|
| 3.9 | 5.983112 | 5.983096 | −5.501032 |
| 4.1 | 2.165436 | 2.165437 | −5.014413 |

The lattice error is about 10⁻⁵. This tests parts 1 and 3 on both sides of d = 4, including B.6. (d = 3.998 by IBP: a₂ = −5.511709.)

**Pointwise majorant** (the explicit sum of 4.2 and 4.3, before Lemma B), 50 to 90 digits, complex d in the disc |d−4| ≤ 1/5, half of the points along soft, UV and mixed directions:

| range of each α | points | violations (f2a, f2b, product, A_d) | largest \|A_d\|/bound |
|---|---|---|---|
| 10^±3 | 25,000 | 0 | 0.990 |
| 10^±5 | 25,000 | 0 | 0.99991 |
| 10^±6 | 15,000 | 0 | 0.99998 |
| 10^±8 | 25,000 | 0 | 1.0000 |
| 10^±10 | 15,000 | 0 | 1.0000 |
| **total** | **105,000** | **0** | |

- Controls, same points: the largest ratio grows with the range (10^±3 to 10^±10) from 98 to 9·10⁸ without T_A in f2a, from 135 to 1·10⁹ without T_A in f2b, and from 14 to 2·10⁴ without D in f2b. Each control fails at more than 5,000 of the 105,000 points.
- The ratio comes close to 1 because one term dominates in some regions.
- Controls on the certificate: X_A alone gives κ = 0, a bare T_A gives κ = 0.
- Inequalities (I1), (I3), (I4) and the identities of 4.2: `lem.py`, 2·10⁵ points. Control: θ ≥ g²/t, without the 2, fails.

## 7. Attacks on this proof

| attack | outcome |
|---|---|
| A single graph might need the other graph in the soft region | No. All f2a monomials converge; f2b converges with its own D |
| Power divergence 1/λ from the mass insertion | Absent in a₂. The lifted numerators have soft order ≥ 0 in f2b, and Ins has weight ≥ 2. The 1/λ sits in ½∂_h²F, which enters only at three loops |
| F′ is said to be not absolutely integrable at λ = 0 | True for the form without the scaleless labels. Here Ins contains them (weight ≥ 2), and the row terms pass the certificate |
| DA vanishes after integration, so can it be dropped? | No. c_1m w e^{−e²w} is a UV logarithm pointwise; DA must stay in the density |
| Finitely many rays do not bound the interior of cones | They do for each **monomial-type** term, since m is linear there. The signed sum is never tested by rays |
| Missing rays | The list is all intersections of the arrangement, a superset of the fan rays. 20,000 random directions give larger minima (0.108, 0.179 for \|Re d−4\| ≤ 1/5) |
| Real powers and complex d | \|P^{−p}\| = P^{−ρ}; (I1) needs only Re p ≥ 1; q−1 ≥ 0.9 in the shift lemma |
| Radius in d | Fails for the f2b bounds at \|Re d−4\| = 1/2 (κ = −1/18) and still holds at 3/10. 1/5 is safe, not optimal |
| Labels: is the photon of 𝒥 the right one? | Irrelevant for the integral, R_u is symmetric. With 𝒥 on a₁ the product matches the inner block of f2b |
| Is A_d natural? | φ is an arbitrary choice. Without it: two densities on 5 and 4 variables, and ROUTE-B Lemma 3 for sums and products gives the same limits |
| Shared error in the labels | The regulated check uses other traces, and Lean's tables agree at d = 4. For d ≠ 4 the two sides of section 6 share my labels, so an error ∝ (d−4) in the trace would not show. It would not change the limits, but it would change "a₂(d)" |

## 8. Status

| step | status |
|---|---|
| Formula a₂ = F₂,₂ − m₁F′ − F₁,₁F | [P] in ASSEMBLY 2, audited; not in Lean as a statement |
| Bare functions = integrals of the densities (F3, two loops) | numerators at d = 4 checked against Lean tables [CA]; prefactors audited [A]; Lean [O] |
| Faces (section 3, step 1) | [P] + [CA], general d |
| Identity on the model side, no cutoff | [P] + [CA] |
| Inequalities, telescoping, shift lemma | [P] |
| Integrability of all 389 terms, \|Re d−4\| ≤ 1/5 | [CA], complete integer list |
| **Part 1 (majorant), Part 4 (limits)** | **[P + CA]** |
| Part 3 with regional DR values | [P + CA], given `DR1.md` §§1, 3 [A] |
| Regional value = ordinary DR value (B.6) | [A]; tested at d = 3.9, 4.1 [N] |
| Value ∫A₄ = −5.50666 | [N]; not needed for M3 |
| Constant C | explicit but not evaluated |
| Independent referee | [O]. One author for density, bound and certificate |

**So, given inputs (F3), DR1 and B.6, the row "glued a₂" of M3 is closed on paper.** j₂ and y₂ are not treated here.

## 9. What a Lean packet needs

*Already there:* `SetEInterior` (generic index type; take `Fin 5`, photons {0,1}) with both limits; `SepDom` and its sum rule; `pMaj`, `integrableOn_pMaj` for `Fin n` — **exactly the majorant of Lemma B**; numerator tables `f2aV0pTarget`, `f2bV0pTarget`, `ctF2aV0Rem`, `ctF2bV0Rem`; `tendsto_twoG`, `tendsto_twoF`, `total_ward` for the link.
The finite two-loop units (`QED/TwoLoop/Unit*`) are not needed for the bound. They would give an independent value of the model limit.

| part | lines (judgement) |
|---|---|
| Lemma B in Lean form: product of positive polynomials ≤ C·pMaj from an exact finite certificate | 400–700 |
| (I1)–(I5), shift lemma, telescoping | 350–550 |
| densities, measurability, continuity in d, the two exact splittings | 350–600 |
| certificates (generated) | 500–1,200 |
| assembly to `SetEInterior` | 100–200 |
| **bound and limits** | **1,700–3,250** |
| model link: ∫R_uA₄ = a₂(λ,Λ), faces, Fubini, two-loop (F3) | 900–1,800 |
| DR link | with that of j₂, y₂; not estimated |

- Basis: line counts on origin/he6 — SetEF3d* 2,280, SetEPC* 3,796, SetEF3jSharp* 2,855.
- Reduction: 0 ≤ y ≤ 1 lets one keep only the minimal powers of y. For f2a, 20 of the 212 monomials remain, and 12 up to the mirror symmetry.
- For Lean use dual certificates instead of rays: ν ± κ as a convex combination of monomials, split by the largest monomial where a polynomial has a net positive power.

## 10. Files

Folder ``. Run with `PYTHONPATH=src:.`.
`polys.py`, `polys_b.py` (polynomials), `a2_tables.txt`, `dens.py` (density and majorant), `faces.py`, `afan.py`, `run2a.py`, `run2b.py`, `exact.py` (certificates), `conv.py` (sections 3, 5), `t_maj.py` with `maj_*.out`, `val1.py`, `val_d.py`, `totm_run.py`, `dr_a2.py` (values), `lem.py`, `leantab.py`. `src/`, `eng/`, `dr_red.py` are copies of the earlier programs.
