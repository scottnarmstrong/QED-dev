# The cross statement `hcross`: deduction and inputs (version 6)

schemeB, 2026-12-24. Paper only: no Lean, no commit. **hcross is open.** This file reduces it to the inputs of §6.
It is self-contained as a deduction. The laptop session has read the deduction of version 5 and found that it holds; the changes since then are in §8.
Marks: [P] proved on paper; [CA] exact computer algebra; [X] exact modulo a prime or at points; [N] numerical; [L] in Lean; [O] open.
Notes cited by name: PS = `PROOF-SOFT-v6.md`; SOFT = `IPRIME-SOFT.md`; ROUTE and LOWER = `ROUTE.md`, `LOWER.md` of the scheme packet; MIRROR = `MIRROR.md`; INPUTS = `LAPTOP-TOTM-INPUTS.md`; A1, A5, AV = the audits `AUDIT.md`, `AUDIT-5A.md`, `AUDIT-V5.md` of the iprime packet; LLR = `LAPTOP-LOWER-REVIEW.md`; VU = `SETE-VALUE-UNIQUE.md` (laptop session: facet value = regional value); AU = `AUDIT-UNIQUE.md` (its independent reader, with the continuation in s and K).

## 0. Result

Let G := −j₁a₂ − j₂F + y₂F′ (lower-loop functions, §2). Then

    (M)  Σ_f rm_f(m_γ, Λ) + ctCoeff(m_γ, Λ) = G(4, λ, Λ)/64          exactly, for 0 < λ < Λ̂, λ < 2,
    (D)  Σ_f rd_f(d) = κ(d)·G(d, 0, ∞),  κ(d) = (4π)^{3(2−d/2)}/64    for real irrational d, |d − 4| < ρ,
    (L)  G(4, λ, Λ) → G* and G(d, 0, ∞) → G*, with the same G*.

Here ρ = 1/50, to match the bounds in Lean; the size does not matter, because the filter goes to d = 4. Since κ(4) = 1/64, hcross follows. On the model side there is **no cut-off, no (I′) and no (FAM)**, by Proposition C (SOFT). (FAM) is used on the D side. No value of c, G*, a₂, j₂ or y₂ is needed. Neither hdiag nor any master integral is used.

## 1. The statement and the filter

Lean: `isFormFactorPair_vertexSetE_pauli_limit_of_cross`, hypothesis

```lean
(hcross : Tendsto
    (fun z : (ℝ × ℝ) × ℂ =>
      (∑ f, rm f z.1.1 z.1.2 + ctCoeff P₀ z.1.1 z.1.2) - ∑ f, rd f (4 - 2 * z.2))
    ((𝓝[>] 0 ×ˢ atTop) ×ˢ l) (𝓝 0))
```

**The filter.** l is free in the theorem and does not occur in its conclusion. Take

    l := map (↑) (𝓝[{ε : ℝ | Irrational (4 − 2ε)}] 0).

- l is NeBot, because the irrational numbers are dense. l ≤ 𝓝[≠] 0, because ε = 0 gives the rational number 4.
- **The same l stands in hDR, hcross and hasm.**
- So every statement on the D side is needed for real irrational d only. No identity theorem in d is used in (D). Prop. I, whose proof uses a positive measure of dimension d, is available for real d.

The deduction of (HE₆) from hcross and the other hypotheses is a theorem in Lean (`SetECrossFinal.lean`). The newest form is `isFormFactorPair_vertexSetE_pauli_limit_of_remainders` (`SetEThreeLinks.lean`), with the same hcross. There a_f is the explicit value `aSetE P₀ f`, and **hdiag is proved, no longer a hypothesis**. Open are hmodel, hDR, hcross, hasm and h1, and the choice of fin, rm, rd, dr, N, l with their side conditions (hN, hN0, hl and the mirror equations).
Each of the two parts converges by itself along its own filter. So the difference tends to 0 on the product filter, and no limits are exchanged.

## 2. Definitions

**Units.** m = P₀.m > 0, e ≠ 0, λ = m_γ/m, Λ̂ = Λ/m, written Λ below. One factor x = e²/16π² per loop is left out; at (d, 0, ∞) each loop carries (4π)^{2−d/2} and the Kira measure, and no Γ(1+ε) is removed. (Removing it would multiply G by a factor that tends to 1, since every term of G has three loops.) The filter gives eventually 0 < λ < Λ and λ < 2.

**Densities.** For each family f, all in the packet's Schwinger parameters (α, a), a the three photons:
- b_f(d): the bare density, **including 1/∏Γ(ν_e)**, with trace normalization, that is P(d) := 8(d−1)(d−2) times F₂.
- J_f(d) := b_f − Σ(letters): the forest sum with the **sharp** letters of `H3-v4.md` (all ten families; not the pilots `cSub`, `jSub`).
- R(a) := ∏_i(e^{−λ²a_i} − e^{−Λ²a_i}), symmetric, 0 ≤ R ≤ 1.
- setEConst(d) = (4π)^{3(2−d/2)}/(512(d−1)(d−2)), so setEConst(d)·P(d) = κ(d).

**Match with the Lean densities.** The Lean densities leave out 1/∏Γ(ν_e). It belongs to the constant c_f(d) := setEConst(d)/∏Γ(ν_e):

| family | Lean density | ∏Γ(ν_e) | J_f | c_f(4) |
|---|---|---|---|---|
| a, c, d | `aSharp`, `cSharp`, `dSharp` | 1 | the density | 1/3072 |
| b, g, i | `bSharp`, `fgSharp`, `iSharp` | 2 | ½ × density | 1/6144 |
| j | `jSharp` | 4 | ¼ × density | 1/12288 |
| h | `fhSharp` | 6 | ⅙ × density | 1/18432 |
| e, f | – | as b, d | J_b, J_d with renamed parameters | as b, d |

That a Lean density is J_f of `H3-v4.md` is known by reading and by evaluation at points, not as a theorem (input 25).

**The functions of the theorem.**

| | definition |
|---|---|
| a_f | setEConst(4)·∫R b_f(4) (`aSetE P₀ f` in Lean; that this is the diagrams' value is the theorem `familyDiagLink_aSetE`; not used here) |
| rm_f | a_f − setEConst(4)·∫R J_f(4) |
| fin_f | setEConst(4)·∫J_f(4) |
| dr_f(d) | setEConst(d)·(V_f(d) + ct_f(d)) |
| rd_f(d) | dr_f(d) − setEConst(d)·∫J_f(d) |

- V_f(d) is the certificate target of the family in **line-continued integrals** (choice D of the hasm plan). It mentions no master, no letter and no J_f.
- ct_c = CT(d), the on-shell counterterm polynomial in line values of the lower-loop integrals, and ct_f = 0 for f ≠ c.
- hDR holds for every choice of dr. It does not test dr; hcross does.

*Mirror families.* The theorem demands dr₄ = dr₁, dr₅ = dr₃ (e = b, f = d), and the same for a, rm, rd, fin. By MIRROR (input 23), J_e and J_f are J_b and J_d after a renaming of all parameters that permutes the photons, and the same holds for b, for each UV letter and for each soft letter. So all integrals agree. CT stands in f3c, which has no mirror image.

**Lower functions.** F_{i,n}(h), Σ_n(h): n-loop bare form factors at zero transfer and self-energy, external mass 1, internal mass 1+h. F := F_{2,1}, F′ := ∂_hF_{2,1}(0). V♯, W♯, Q♯: the sharp UV constants (ROUTE §2). S₁, S₂: the soft charge letters (PS §1). With formal series in x:
- 1 + h(x) = (1+δm)/(1+δ) is the on-shell mass shift, and a(x) = F̂₂(x; h)/(1 + F̂₁(x; h));
- 1 + y = (1+h)(1+Q♯)/(1+W♯);
- R₂ = F̂₂/(1+V♯), 1 + R₁ = (1+F̂₁)/(1+V♯). K_{i,n} is the xⁿ coefficient of R_i at fixed y truncated to y₁x;
- S = 1 + S₁x + S₂x²; J = K₂/S, 1 + j = (1+K₁)/S.

So F, F′, j₁, a₂, j₂, y₂ are polynomials in lower-loop bare functions, UV constants and S₁, S₂. Explicitly j₂ = K_{1,2} − S₁j₁ − S₂ and y₂ = h₂ + h₁Q♯₁ + Q♯₂ − W♯₂ − y₁W♯₁. They make sense for (4, λ, Λ) and for the DR functional of §4.

**Ring identity [CA, A5 §1; P, ROUTE].** With J₃ := K_{2,3} − S₁J₂ − S₂F, J₂ := K_{2,2} − S₁F, and V♯ = W♯,

    (a₃ − F_{2,3}) + (F_{2,3} − J₃) = −j₁a₂ − j₂F + y₂F′ = G.                                 (R)

F_{2,3} is a formal symbol here and cancels: F_{2,3} − K_{2,3} and a₃ − F_{2,3} are polynomials in functions of at most two loops.

## 3. The model side: (M)

Fix d = 4 and 0 < λ < Λ, λ < 2.

**Step 1: everything converges [P].** Every term of every J_f (bare, UV, soft; for f3h the soft terms in the groups of SOFT §3), and every density of a lower function, is absolutely integrable against R in all its parameters jointly. This is Propositions A and B (INPUTS §3, with the repairs R1, R2, R6 of A1) and Proposition C (SOFT §2). So ∫R J_f is the sum of its terms, and products of lower functions are integrals of product densities, because R is a product over photons.

**Step 2: UV letters [P].** By Prop. I (a), (c) (ROUTE §3a) the electron integral of a UV letter is a product of block constants with the reduced graph, at fixed photon parameters. V♯ = W♯ holds there as densities (Lemma W1 below), so the forest sum over the ten families is that of R₂ (ROUTE Lemma 3):

    (1/48)·Σ_f ∫R·(UV letters of f) = F_{2,3} − K_{2,3}      as the polynomial in lower functions of (R).

The sum contains f3e and f3f themselves. Their letters are those of f3b and f3d renamed, by input 23.

**Step 3: soft letters [P, given (H1)–(H3)].** Theorem S (PS §0) is an identity of densities in the photon parameters after renaming the photons. Integrate it against R, which is symmetric; each term converges by step 1:

    (1/48)·Σ_f ∫R·(soft letters of f) = S₁J₂ + S₂F.

**Step 4: counterterms.** TOT-M: ctCoeff = (a₃ − F_{2,3})/64, where the right side is the polynomial in lower functions.

**Step 5.** setEConst(4)·48 = 1/64. By steps 2 and 3, Σ rm_f = (F_{2,3} − J₃)/64. Add step 4 and use (R). ∎

**Lemma W1 (V♯ = W♯ at fixed photon parameters) [P, A5 R1; LOWER §1].** Give photon i the factor e^{−a_ik_i²} and route p along the electron line. ∂S = −S(∂k̸)S on each line gives Γ♯^μ(0,0; a) = ∂^μΣ♯(0; a), up to the common sign, summed over the positions of the vertex. The derivative may be taken under the integral at p = 0: the worst factor is |ℓ|⁻³, for one massless line differentiated once more, and it is integrable for d > 3. So V♯_n(a) = W♯_n(a), and equality holds after every linear functional of densities, in particular ∫R and DR. ∎

## 4. The DR side: (D)

Fix a **real irrational** d with |d − 4| < ρ. (ρ = 1/50. In Lean the radius of (FAM) is 1/50 for a, d, j and 1/48 for c.)

**Terms.** A *term* is one numerator monomial over a power of the U-polynomials, times ∏α^{ν−1}/Γ(ν), ∏U^{−d/2} and the exponential. For the sharp two-loop block constants the numerator is first combined over a power of U, also when the block stands inside a three-loop letter; single monomials need not converge there. Every bare density, letter and lower function is a finite sum of terms.

**Lemma 1 (electron integrals) [P: PS §8 Step 0, Prop. I(b), LOWER §5].** For real 3 < d < 5 and every a ∈ (0, ∞)³ the electron integral of each term converges absolutely. It is bounded by C∏max(a_i, 1/a_i)^M.

**The functional.** For Q ⊂ {photons} let R_Q = {a_i < 1 on Q, a_i ≥ 1 off Q}, and let σ_Q ∈ {±1}³ be +1 on Q and −1 off Q. For a term g put

    I_Q[g](δ) := ∫_{R_Q} g·∏a_i^{δ_i},   convergent for δ = tσ_Q, t large, by Lemma 1; continued meromorphically in δ.
    DR[g] := Σ_Q I_Q[g](0).

**Lemma 2 ((D1): regularity) [P].** Let g be a term of a bare one-, two- or three-loop density, of a mass insertion, of a soft label or of a sharp block constant. Then each I_Q[g] is holomorphic at δ = 0.

*Bare densities:* this is VU, Theorem 4 with Theorem 5, part 1. The reason: a pole lies on L_r = o_r − (d−4)h_r/2 = −k, k = 0, 1, 2, …, for a ray r of the fan cut at a_i = 1 on which F/U stays bounded; o_r is an integer, h_r the order of the U-power (up to its exponent d/2). If h_r ≠ 0, L_r is irrational. If h_r = 0, then r ≥ 0 by VU, Lemma 1, and o_r ≥ 1.

*The factors of letters* are not covered by VU (its §10). The same proof applies, with these remarks:
1. A mass insertion, a soft label or a derivative in h is a one- or two-loop term with higher powers and a polynomial numerator. It has the form treated in VU, or is a product of such terms in separate parameters.
2. A sharp block constant has the exponent Σa_i over its photons instead of F/U. It is bounded along r exactly if r_i ≥ 0 on the photons; then the same holds for r⁺ = max(r, 0) and r⁻ = min(r, 0). U is the same matroid polynomial, so h_r = h_{r⁺} + h_{r⁻}, and one monomial of U is minimal for r, r⁺ and r⁻. So the three lie in one cone, and a ray has one sign. If r ≤ 0 and r ≠ 0, then h_r < 0. So h_r = 0 gives r ≥ 0 and o_r ≥ Σr_l ≥ 1. On the rays with photon entries 0 the regulators δ do not help; there the integral converges for d > 2 (Lemma 1 has d > 3), so the continuation in δ has a starting point.
3. In a nested block constant the inner block and the reduced graph have separate parameters. The term is a product, and (D2) applies.

In words: the order of the U-power is never 0 on a ray of order ≤ 0. ∎

*Checks.* Complete fans for the bare families and the lower functions, order ≥ 1 on every ray with h = 0 [CA: `DR1.md`, LOWER §5, VU §9].

**The letters of a single family are not needed here.** Lemma 2 is used only for the bare families and for the factors of the products in step 1 below.

**(D2) Products.** For g₁(a_X)g₂(a_Y) with X ∩ Y = ∅: R_Q is a product, so I_Q[g₁g₂] = I_{Q∩X}[g₁]·I_{Q∩Y}[g₂]. By Lemma 2 all factors are regular, so DR[g₁g₂] = DR[g₁]·DR[g₂].

**(D3) Renaming.** I_{πQ}[πg](πδ) = I_Q[g](δ). So DR[πg] = DR[g].

**Lemma 3 ((D4): integrable sums) [P].** Let g₁, …, g_n be terms, possibly in different electron variables, with electron integrals ρ_k(a), and let ρ := Σ_kρ_k ∈ L¹((0,∞)³). Then for each Q the function t ↦ Σ_kI_Q[g_k](tσ_Q), given for large t by convergent integrals, extends to t > 0, and its limit at t = 0 is ∫_{R_Q}ρ. If all I_Q[g_k] are holomorphic at δ = 0, then Σ_kDR[g_k] = ∫ρ.
*Proof.* On R_Q the weight ∏a_i^{tσ_{Q,i}} is at most 1 for t ≥ 0. So H(t) := ∫_{R_Q}ρ∏a_i^{tσ_{Q,i}} converges for Re t ≥ 0, is holomorphic for Re t > 0, and is continuous at 0. For large t it is the given sum. By the identity theorem it is the continuation of that sum. Let t → 0. For the last claim sum over Q. ∎
(For complex d, where single terms may have poles at δ = 0, see A5 §3.)

**Lemma 4 (line value = regional value) [P: VU, and AU §1].** Let n be a label of a bare one-, two- or three-loop family, with no positive power off the parent lines, and d real and irrational. Then the line value `jetVal n d` is DR of the Schwinger density of n, 1/∏Γ(ν_e) included, in Euclidean normalization. The family integral is (−1)^{Σn}·jetVal. Hence V_f = DR[b_f], given input 5.

*Why VU alone is not enough.* VU continues in the exponents s at fixed K = d/2. The Lean line is ν = n + λw, d = d₀ + 2hλ with h ≥ 1, so K moves too.

*Proof.* Let P = U + F have degree L_p = L + 1, let M(s, K) = ∫x^{s−1}P^{−K}, and for each facet r let l_r = r·s − g(r)K. Put

    Ω = {Re l_r > 0 for all r},   J(s, K) = Γ(K)/(Γ(L_pK − |s|)∏Γ(s_i))·M(s, K).

1. *Joint continuation.* Ω is convex, and M is holomorphic on it. For every K > 0 the slice of Ω at K is convex, and not empty by VU, Lemma 2. The facet relations continue M to all (s, K), with poles only on l_r = −k, k = 0, 1, 2, …. So the continuation at fixed K in VU is the restriction of the joint one.
2. *J is holomorphic near (n, d/2) for every n ∈ ℤᴺ.* If all n_i ≥ 1: l_r is irrational when g(r) ≠ 0, and ≥ 1 when g(r) = 0, by VU, Lemma 1. Γ(K) is regular at K = d/2 + j, and 1/Γ is entire. If some n_i ≤ 0, integration by parts in x_i gives, with P = Σc_γx^γ and poch(z, m) = z(z+1)…(z+m−1),

       J(s, K) = Σ_{γ_i≥1} c_γγ_i · poch(L_pK − |s|, L_p − |γ|) · (∏_l poch(s_l, γ_l)/s_i) · J(s+γ, K+1).

   The factors are polynomials, because γ_i ≥ 1 and |γ| ≤ L_p. Each step raises n_i and lowers no entry. So finitely many steps lead to entries ≥ 1.
3. *The line.* All l_r have slope ≥ 1 along the Lean line, so it lies in Ω for large Re λ, and the normalized integral is J there. By 2 its limit at λ = 0 is J(n, d/2), for every allowed direction.
4. *Powers ≤ 0 on parent lines.* The l_r are homogeneous in (s, K). So for each T the set {Re l_r > T for all r} is not empty, and finitely many shifted terms converge there together. There J(s − ke_i, K) is the integral of x^{s−1}(−∂_i)^kP^{−K}, normalized with Γ(s_i) and with |s| − k in place of |s|. At s_i = ν_i this is the lifted density; for s_i → 0 only the terms without x_i remain. Both are the value of the same J.
5. *The numerator, off the parent lines.* D_b^k in the momentum integral is (−∂_b)^k at x_b = 0 of U^{−K}e^{−F/U}, with U, F in all nine variables. Integrate over the common scale first: the factor between the two forms of the integral is Γ(K)/Γ(L_pK − Σn), which does not depend on x_b. In the derivatives F/U is bounded on the rays that matter, so 4 applies. Negative coefficients in x_b do no harm.
6. *Constants.* In front of J(n⁺+α, K+j) one finds (−1)^j·poch(L_pd/2 − Σn, L_pj − |α| − |n⁻|)·∏poch(n_i⁺, α_i), where n⁻ are the orders of the derivatives. With (−1)^{|n⁻|} this is the definition of `jetVal`, term by term. All monomials satisfy |α| ≤ L_pj − |n⁻|: each derivative either lowers |α| by 1, or raises j by 1 and |α| by at most L_p − 1. So the truncated subtraction in Lean does no harm.
7. *Regions.* By 4 and 5 the value is the sum of the lifted terms Z(s₀, d/2 + k) with all entries of s₀ ≥ 1. For each of these VU, Theorem 5, part 1 gives Z(s₀) = DR. The functional there is the one of this section: δ = tσ_Q, electrons first. ∎

Letters need no comparison: none occurs in V_f, and step 1 below computes their DR with (D2). CT contains line values of bare one- and two-loop integrals only. 

*The completion labels of input 5 have line value 0.* Let S be the set of lines with positive power in such a label. The label is scaleless: P restricted to S (all other variables 0) is homogeneous, P|_S(t^r·x) = t^gP|_S(x), for some integer vector r on S with g ≠ 0.
- In the formula of 6 only monomials x^α without a line outside S survive, since a line of power 0 gives poch(0, α_i) = 0. So it is enough to treat J at labels m with m_i ≥ 1 on S and m_i = 0 elsewhere, at K = d/2 + j.
- Integrate by parts along r. This is an identity of meromorphic functions, and at m it reads (r·m − gK)·J = 0: every monomial of P with a line of power 0 carries a vanishing Pochhammer factor, and on the others r·γ = g.
- r·m − gK is irrational, hence not 0. So J = 0. ∎

*Checks [N].* The formula of 6 against exact values: one loop, 432 labels (AU); two loops with a numerator that has negative coefficients, 375 labels at each of two irrational d, 135 of them not 0, to 57 digits (own program). The identity of 2 at 200 random points, to 58 digits.

**Step 1: the split.** b_f = J_f + Σ(letters of f) pointwise. Fix t large.
- By the renaming (D3), and then Prop. I(c), Lemma W1 and Theorem S at fixed photon parameters (as in §3, steps 2 and 3), the sum of all letters over f and Q becomes Σ_QΣ_k I_Q[p_k](tσ_Q). Here the p_k are the products of lower densities in the expansion of P(d)·(F_{2,3} − J₃), with (N) at d. The renaming moves Q together with σ_Q, so it is harmless in the sum over Q.
- So, for large t,

      Σ_QΣ_f I_Q[b_f](tσ_Q) = Σ_Q ∫_{R_Q}(Σ_fJ_f)∏a_i^{tσ_{Q,i}} + Σ_QΣ_k I_Q[p_k](tσ_Q).

**Step 2: t → 0.** The left side and the last sum continue to t = 0 by Lemma 2 and (D2). The middle term is treated as in Lemma 3, **once**, for the sum over the ten families, which is integrable by (FAM). Hence

    Σ_f DR[b_f] = Σ_f ∫J_f + P(d)·(F_{2,3} − J₃)(d, 0, ∞).

No regularity of a single letter of a family has been used.

**Step 3: counterterms.** CT(d) is by definition the on-shell counterterm sum: Γ_R = Z₂Γ_bare(m₀), so CT = P(d)·(Z₂F̂₂(x; h) − F_{2,3}x³)|_{x³}. By Lemma W2, Z₂(1 + F̂₁(x; h)) = 1 through two loops. So Z₂F̂₂ = a(x) and CT = P(d)·(a₃ − F_{2,3})(d, 0, ∞). By Lemma 4 it does not matter whether the lower-loop integrals are line values or DR values.

**Step 4.** By Lemma 4, Σ_f rd_f = setEConst(d)·(Σ_fDR[b_f] + CT − Σ_f∫J_f) = κ(d)·G(d, 0, ∞), by steps 1 to 3 and (R). ∎

**Lemma W2 (Z₁ = Z₂ at every d) [P, A5 R2; LOWER §1].** Let Π_n(p; a) be the n-loop self-energy at fixed photon parameters, internal mass 1+h.
1. Route p along the electron line. The electron integrals converge near the shell and may be differentiated in p (Lemma 1).
2. The sum over the positions of the external vertex at zero transfer is ∓∂^μΠ_n(p; a). No loop momentum is translated.
3. Between on-shell spinors ∂^μ[A(p²)p̸ + B(p²)] is γ^μ times the slope of A(z²)z + B(z²) at the shell. So F_{1,n}(a; h) = −Π′_n(a; h).
4. This survives DR. Insert h = h(x) in both series. ∎

*What belongs to hasm.* CT = `setEBridgeCt` (exact, `CTDR-v2.md`) and the reduction of V_f to masters. Lemma 4 is an input of **hcross**, because dr is defined with the line value.

## 5. The limits: (L)

For each q ∈ {F, F′, j₁, a₂, j₂, y₂} there is one density q_d on (0,∞)ⁿ with:
- **(L1)** |q_d| ≤ Q ∈ L¹ for real |d − 4| < ρ, and q_d continuous in d for almost every α;
- **(L2)** q(4, λ, Λ) = ∫R q₄;
- **(L3)** q(d, 0, ∞) = ∫q_d for d irrational.

Then q(4, λ, Λ) → ∫q₄, because 0 ≤ R ≤ 1 and R → 1, and q(d, 0, ∞) → ∫q₄. Hence (L), as G is a polynomial in these. ∎

- *(L2)* is step 1 of §3 at one and two loops, with Lemma W1 and the letters of f2a, f2b (O12 of `H3-v4.md`). S₂ must be the letter that the families use, and this uses the two-loop part of Theorem S.
- *(L3)* is the argument of steps 1 and 2 of §4 for the terms of q_d, with (L1) in place of (FAM). **Symmetrize in the photons first** (D3): the letter identities hold only after symmetrization. Then apply them region by region, and use (D2).

## 6. Inputs

Used in: M = §3, D = §4, L = §5. "Read by" names a reader who is not the author. "Exact" means exact arithmetic with d symbolic or a complete finite list; "mod p" means exact modulo a prime or at points.

| # | input | used | proof, read by | computer evidence | open |
|---|---|---|---|---|---|
| 1 | TOT-M: ctCoeff = (a₃ − F_{2,3})/64; m > 0, e ≠ 0, 0 < λ < Λ, λ < 2 | M | [P]; read by the laptop session | ring algebra exact | Lean; δ₁ = δ₂ (`total_ward`) and the split are [L] |
| 2 | values of `onePv`, `twoPv` = lower functions | M | [P] INPUTS §1; Lemma 0 and step 4 of §1.2 read (A1 §5) | integrands exact, own program of the author; [N] at 60 points by the audit of TOT-M | **unread: see below the table** |
| 3 | Propositions A, B | M, L | [P]; read, repairs R1, R2, R6 of A1 | – | – |
| 4 | Proposition C and the splitting lemma; given 3, 5–8 | M, L | [P]; both read (A1 §4, AV); repairs of AV in SOFT | rank and ray tests numerical | – |
| 5 | (N), three loops: labels + completion = full trace, for d near 4 | M (d = 4), D | – | two programs in exact arithmetic for ten families, traces in the integer dimensions 4 to 13; a third program with random d, mod p | in Lean at d = 4 only |
| 6 | (N), one and two loops: F₁, F₂, Σ with insertions | M, D, L | LOWER §2; read by the laptop session | exact | – |
| 7 | Prop. I (a), (b), (c) and ROUTE Lemma 3 (forest sum = R₂); given 5, 6 | M, D, L | [P]; read by the scheme audit | – | – |
| 8 | (H1)–(H3): sharp letters of ten families, and O12 for f2a, f2b | M, D, L | definitions and O2, O6 (in part) [P]; read by the laptop session | **O3 to O6 and O12: mod p** at two values of d. Row identities of O2: exact | an exact version of the mod-p items |
| 9 | Theorem S (Theorems 1, 2, nested terms, S₂); given 8 | M, D, L | [P] PS; read by the laptop session | labels exact | – |
| 10 | Lemma W1 | M, D, L | [P] by the reader of A5; read by the scheme worker | two loops numerical | – |
| 11 | Lemma W2 | D | [P] by the reader of A5; read by the scheme worker and the laptop session | h ≠ 0 tested at one loop [N]; two loops at h = 0 [N], and no more is needed: the x² coefficient contains F_{1,2} at h = 0 only | – |
| 12 | Lemma 2 for the bare families | D | [P] VU (laptop session); read by AU | fans and cut fans exact, complete, by two programs | – |
| 13 | Lemma 2 for the factors: lower functions, insertions, soft labels, sharp constants | D, L | LOWER §5; written argument of §4 for irrational d; both read by the laptop session | fans exact, complete; sharp two-loop constants again by the laptop session | – |
| 14 | Lemma 3 and steps 1, 2 of §4 | D, L | [P]; read by the laptop session. Version for complex d: A5, read by the scheme worker | – | – |
| 15 | (FAM): J_f(d) dominated for real d near 4 | D | **a, c, d, j: [L]** (f by 23) | complete fans of all ten families, margin ≥ 1: mod p | **b (e), g, h, i** |
| 16 | (L1) for F, F′, j₁ | L | [P] PS §10; read by the laptop session | – | – |
| 17 | (L1) for j₂, y₂ | L | [P] `M3.md`; read by the laptop session | exact certificates | – |
| 18 | (L1) for a₂ | L | [P] by the laptop session; read by the a₂ audit | exact: identities, and the certificate in integers on complete lists of 1,124 and 2,972 rays; linear programs in floating point as a separate check | – |
| 19 | (L2) | L | a₂: laptop session, read by the a₂ audit. F, F′, j₁, j₂, y₂: LOWER §4, read by the laptop session | exact | – |
| 20 | (L3) | L | a₂: as 19, with repairs R1–R3 of that audit. The others: LOWER §5, read by the laptop session, four repairs made | values at d = 3.9, 4.1 numerical | – |
| 21 | ring identity (R) | M, D | ROUTE; read in A5 | exact | – |
| 22 | Lemma 1: electron integrals at fixed a > 0, 3 < d < 5, and the bounds that start the continuation of I_Q | D, L | [P] PS §8 Step 0, Prop. I(b), LOWER §5; named as missing in AV | two loops: exact margins | a proof in one place |
| 23 | mirror identities f3e = f3b, f3f = f3d for bare densities, UV letters and soft letters: MIRROR §1 | M, D | [P] MIRROR §§2–4 (scheme worker); read by the laptop session | bare: traces mod p at random d, and separate traces at d = 4, 6; all letters, with soft letters and mass row, at one point for d = 4 and two random d; Lean numerator tables exact | – |
| 24 | Lemma 4 (line value = regional value) | D | [P] VU (laptop session), read by AU; the continuation in (s, K) and the constants of `jetVal`: AU §1, read by me; the whole lemma as printed here read by the laptop session | one and two loops against exact values [N]; ten labels of f2b at d = 3.9, 4.1 by the laptop session, to 10⁻⁸ [N] | no three-loop value tested; for the facet families `jetVal` is still to be set up in Lean |
| 25 | the Lean densities are the J_f of `H3-v4.md`, with the constants of §2 | D (through 15) | by reading, in the audits of the definitions | evaluation at points for b, g, h, i, j (AV §1) | no Lean theorem says it |

**The unread part of row 2.** The statement is Theorem (i) of INPUTS §1: m⁴`onePv`(1,0,0), (0,1,0), (0,0,1) = i e x·(F_{2,1}, ∂_hF_{2,1}, ½∂_h²F_{2,1}), and m⁸`twoPv`_s(1,0), (0,1) = i e x²·(F^s_{2,2}, ∂_hF^s_{2,2}). A reader has to check:
1. *INPUTS §1.1:* the five Lean statements are quoted correctly, with their graphs, level, V, and arbitrary D: `tendsto_twoG`, `tendsto_twoF` (`SetECtProjTwoPv.lean:459, 472`), `tendsto_levelOneG`, `tendsto_levelOneF`, `tendsto_oneFF` (`SetECtProjOnePv.lean:351, 338, 297`).
2. *INPUTS §1.2, step 1:* D arbitrary gives every value of δ₁, δ₂, δm, for e ≠ 0. *Step 2:* the choices δ₁ = 1/5 and 1/3 give the bare sums (`toGK_seTwoG`, `cv₂_toGK`, `seCtTwoG_eq`, `seCtOneG_eq`). *Step 3:* δ₂ = 0, δm = 1 gives the insertions on each line once, and the three words with two insertions.
3. *INPUTS §1.2, step 5:* the factor i e xⁿ, from `oneP`, `twoP`, the measure and the factor I^L of `integral_eq_pvL`.

Already read: Lemma 0 and step 4 (A1 §5); the factor e xⁿ was found independently in the audit of TOT-M, before INPUTS was written. INPUTS §1.3 (`exact.py`) is a second check; the proof does not depend on it. INPUTS §2 belongs to row 1.

**Not inputs of hcross:** the link of a_f to the diagrams (now a Lean theorem), the diagram meaning of F_{2,3}, hmodel, hasm, h1, CT = `setEBridgeCt`, (I′), Lemma R_η, any numerical value.

**No circularity.** §§3–5 use neither (HE₆) nor hresM, hresD, hasm or a1SixSetE. The numerical test of Σ fin_f is not used.

**The weakest points now:** 15 (five families, four proofs), 8 (evidence mod p), and the unread part of 2.

## 7. For the Lean plan

1. **Formal part:** (R) and the definitions of §2 as truncated polynomials. Independent of analysis.
2. **Abstract frame:** hcross from (M), (D), (L); (L) from (L1)–(L3) with `SetEInterior`.
3. **Fixed-regulator integrability:** Propositions A, B, C as one lemma on chains: line bound (E1), (E2), photon bound (E3), and the Hölder step (SOFT §2.1). Labels, hard factors and bare terms are all instances.
4. **UV letters:** Prop. I for blocks of one and two loops, Lemma W1.
5. **Soft letters:** per family, the splitting of each soft term and its coefficient; then Theorem S as a finite sum.
6. **DR side:** §4 as printed needs the continuation of integrals over cut regions. The appendix proposes a way without regions.
7. **TOT-M** and Lemma W2.

Units 1 and 2 can start as soon as the statements are approved.

## Appendix. Lemma E: route for Lean, second reader at work

**Nothing in §§0–6 depends on this appendix.** Proof and checks: `DRSIDE.md`; the audit is not finished.

*Lemma E.* Let g₁, …, g_n be terms whose slacks on their polar rays are never an integer ≤ 0. Let the electron integrals converge at fixed a. If Σ_kρ_k ∈ L¹(da), then the sum of the **line values** of the g_k is ∫Σ_kρ_k.

*Test of the hypothesis on single letters* [exact modulo a prime, on all fan rays and all vectors with entries ≤ 2; not a complete list of polar rays]: every forest word, UV and soft, of a, b, c, d, g, h, i, j was tested alone (e, f by reflection). Whenever the slack at d = 4 is ≤ 0, its coefficient of d − 4 is not 0. So for irrational d no tested slack is an integer ≤ 0. The least value at d = 4 is 0, for f3h −1.

*Idea.* The dilation fields of the polar rays act on the photon densities. Finitely many factors (s − E − |r|) make every term absolutely convergent, and each multiplies the line value and the integral by the same number s ≠ 0. The sum is only in L¹, so one averages over dilations first.

It would replace Lemmas 2, 3 and 4 by one lemma about the facet relations that already define the line value. The regions R_Q, and the comparison of two functionals, would disappear from the Lean proof.

## 8. Changes against version 5

| # | change | asked by |
|---|---|---|
| 1 | Filter: real ε with 4 − 2ε irrational, the same l in hDR, hcross, hasm; (D) stated for real irrational d and |d − 4| < ρ (now 1/50) | laptop session, coordinator |
| 2 | dr with the line value; comparison of values is Lemma 4, from VU and AU | coordinator; laptop session |
| 3 | (D1) is Lemma 2: VU for bare families, a written argument for the factors of letters. No common domain and no Farkas step is needed, because each region is regular by itself for irrational d | laptop session; LLR repair 1 |
| 4 | (D4) is Lemma 3. The split is done at large t for the sum over the ten families; regularity of single letters is not used | LLR repair 2 |
| 5 | (L3): symmetrize first | LLR repair 3 |
| 6 | Lemma W1: worst factor \|ℓ\|⁻³, integrable for d > 3 | laptop session |
| 7 | 1/∏Γ(ν_e) as part of the constant; table of Lean densities; input 25 | laptop session; AV G5 |
| 8 | Input 13 also used in D; 9 also in L; 4 depends on 8; new rows 22, 23, 24 | laptop session; AV G1–G4 |
| 9 | Mirror identities cited, also for the UV letters of f3f | laptop session; AV G3 |
| 10 | Input table by proof, reader, kind of evidence, open part; mod-p evidence marked in row 8; f3a proved | coordinator; laptop session |
| 11 | Input 5: the integer dimensions 11, 12, 13 were exact traces modulo a prime, not explicit matrices | LOWER §6 |
| 12 | Lemma E as an appendix | coordinator |

**Corrections after publication (same day).** Lemma 4: VU fixes K = d/2, but the Lean line moves d. The proof now continues in (s, K) jointly (AU §1); it also covers the labels with powers ≤ 0, the numerator and the constants of `jetVal`. Rows 12, 23, 24 updated. No other statement has changed.

**After the review of version 6 by the laptop session (same day).** Verdict there: the deduction holds, given its inputs; rows 13, 14, 23, 24 have their reader. Its eight findings, all low, are put in: proof that the completion labels have line value 0; ρ = 1/50; sharp two-loop blocks inside three-loop letters (§4, Terms); d > 2 on electron-only rays (Lemma 2); the degree bound in Lemma 4, item 6; row 11; hdiag is proved in the newest Lean form (§1); the version cited in MIRROR. Row 18 is exact. The unread part of row 2 is named.
