# The gap at (d, 0, ∞): what Lean needs, what hresM must prove, and a proposal

schemeB, 2026-12-24. Paper only, no Lean, no commit. I do not edit ASSEMBLY.md; this is input for its §5.
Sources:
- the Lean statements on he6: `SetECtTotalMain.isFormFactorPair_vertexSetE_pauli_limit_of_diagrams`, `SetEAssemblyLimit.tendsto_sum_a1SixSetE_of_families`, `SetEInterior` (`setERm`, `setERd`, `setEFin`);
- ASSEMBLY.md §§3–5;
- the laptop audit `SETE-SOFT-AUDIT.md` (finding 2, finding 6, "Use in ASSEMBLY").

## 0. Verdict

1. **Lean needs no hypothesis hresD.** It follows from hDR, hasm, h1, hN, hN0, with c := a1SixSetE − Σ fin f (§1). The theorem can be stated without it and with that c.
2. **This does not remove the gap.** Given hmodel, hresM with that c is equivalent to the conclusion Σ_f a_f + ctCoeff → a1SixSetE (§1). Its paper proof must still link the model scheme to the master values (the DR side). The gap moves from hresD into hresM.
3. **Option (b) of the audit (photon mass in DR, d < 4) does not close the gap by itself.**
   - It does give E = 0 at (d, λ, ∞), because every term converges there.
   - But the masters are DR values at λ = 0, so each family still needs a statement that links its DR value to its parametric density. On top of that, (b) needs λ → 0 at fixed d < 4, where every term diverges like λ^{k(d−4)} (§3).
4. **Proposal: option (a) in a precise form ("product DR").**
   - Give each photon line its own analytic regulator, (k²)^{−1−δ_i}, and split the photon parameters into regions (each a_i below or above 1).
   - On each region every term converges in an open set of (d, δ). Continue, add the regions, and set δ = 0.
   - This defines one linear functional on the bare, letter and lower-loop densities, at (d, 0, ∞) for every d ≠ 4 near 4.
   - E = 0 integrates under it, because E = 0 is an identity of sums of products with the same factor structure, and the functional is symmetric at δ = 0.
   - The family identity dr_f = c(d)[∫J_f + Σ letters] is a lemma (Lemma DR-split, §4). It has two checkable inputs.
   - With it, TOT-D and Σ rd f → c_D follow. **hresM then reduces to lower-loop statements only**: j₂, y₂, a₂ as single dominated densities near d = 4 (ASSEMBLY's route (A)).

## 1. hresD is free, and what that does to hresM

In `tendsto_sum_a1SixSetE_of_families` (he6) the proof first derives

    hv :  Σ_f dr f (4 − 2ε) → a1SixSetE  along l          (from hasm, hM or h1, hN, hN0).

By definition of setERd, dr f − rd f = setEConst(d)·∫J_f(d), and hDR says this tends to fin f. So

    Σ_f rd f(4 − 2ε) = Σ_f dr f − Σ_f (dr f − rd f)  →  a1SixSetE − Σ_f fin f.

**This is hresD with c := a1SixSetE − Σ_f fin f** (ROUTE-B Lemma 1, ASSEMBLY §5). Nothing else is used: no letters, no E = 0, no TOT-D.

**What hresM must prove for this c.** By setERm, a_f − rm f = setEConst(4)·∫reg·J_f(4), and hmodel says this tends to fin f. So

    hresM:  Σ_f rm f + ctCoeff → a1SixSetE − Σ_f fin f      ⟺      Σ_f a_f + ctCoeff → a1SixSetE   (model limit (m_γ, Λ) → (0+, ∞)).

hresM is therefore exactly the physical statement: **the three-loop Pauli coefficient of set (e), computed with photon mass and Pauli–Villars photon, equals the DR master value.**
Any paper proof of it crosses between the schemes. I propose to write the theorem without hresD and to state the obligation hresM in this form.

**Proof plan for hresM** (each item an obligation):

| step | statement | status |
|---|---|---|
| M1 | at each (4, λ, Λ): Σ_f rm f + ctCoeff = G_M(λ, Λ)/64 + o(1). G_M is the fixed polynomial in the lower functions (S₁, S₂, K, J₂, F, F′, j₁, a₂, j₂, y₂, e). Ingredients: TOT-M, E = 0 at that regulator (exact, symmetric photon factors, every term converges, no uniformity in λ needed), Prop. I with (I′) for the sum | E = 0 [P, v3]; TOT-M [P, not audited]; (I′) assumed |
| M2 | G_M(λ, Λ) → 64 c_M, c_M = (−j₁*a₂* − j₂*F* + y₂*F′* + e*)/64, written with **finite** lower functions only (F, F′, j₁, a₂, j₂, y₂, e) | F, F′, j₁ [P, v2 §9]; a₂ gluing open; j₂, y₂ majorants open |
| X | c_M = a1SixSetE − Σ fin f | needs §4 (TOT-D) and M3 |
| M3 | each finite lower function has one density, dominated for complex d near 4 and uniformly in (λ, Λ) near (0, ∞). Then its model limit and its DR value at d → 4 are both the integral of that density at d = 4 | j₂, y₂: open (ray scans margin 1 [S]); needs Lemma F2 for F₁ densities (v3 §8b) |

With §4: lim Σ rd f = c_D := lim_{d→4} G_DR(d)/64. By M3, G_DR and G_M have the same limit, so c_D = c_M. Lemma 1 gives c_D = a1SixSetE − Σ fin f. Hence X.
(Equivalently Σ fin f = a1SixSetE − c_D. With c_D = −1.897759228844 this is the prediction 2.802738 of FIN.md, now being tested.)

## 2. Why (d, 0, ∞) is a gap

At λ = 0, Λ = ∞ a UV letter integrated over its photon parameter converges only for Re d < 4: near a = 0 it behaves like a^{(4−d)/2−1}. A soft label converges at large a only for Re d > 4 (J(1,2) ~ a^{1−d/2}).
A family's letters contain both kinds, often in the same term (f3j AD: UV on photon 2, soft on photons 0, 1). **No d makes all terms converge**, so "integrate the identity of densities" has no domain there (audit finding 2).
The bare families have no domain of convergence either. Their DR values dr f are defined through IBP and the masters.

## 3. Option (b): photon mass in DR, d < 4

At (d, λ, ∞) with real d < 4 and λ > 0:
- every bare graph, every letter and every lower function converges (UV by d < 4, IR by e^{−λ²a});
- E = 0 integrates exactly, because the photon factor is the same for every name;
- TOT holds with Prop. I in this regulator.

So a₃(d, λ, ∞) = Σ_f c(d)∫J_f·e^{−λ²Σa} + G(d, λ)/64 holds exactly.

What is still missing:
- **(b1)** λ → 0 at fixed d < 4 of the left side, *and its identification with the master value*.
  - Each bare graph has soft-region pieces ~ λ^{k(d−4)}, which diverge for d < 4.
  - The masters are the "hard region" values at λ = 0.
  - Linking them needs either an asymptotic expansion by regions of each family in λ (a per-family theorem), or the per-family DR decomposition of §4 anyway.
- **(b2)** λ → 0 of G(d, λ) at fixed d < 4. Here the soft functions S₁ ~ λ^{d−4} and S₂ ~ λ^{2(d−4)} must cancel inside G. They do, by the lower-level E = 0, but proving convergence needs the same lower majorants as M3.

So (b) gives the identity for free but makes the limit harder. It does not replace §4. **Not recommended.**

## 4. Option (a), precisely: product DR

**Definition (regions and analytic regulators).**
- For one family, give photon i the propagator power 1 + δ_i, i.e. the factor a_i^{δ_i}/Γ(1+δ_i) in its Schwinger form.
- For Q ⊂ {photons}, let R_Q = {a_i < 1 for i ∈ Q, a_i ≥ 1 for i ∉ Q}.
- For a density g on photon parameters (electron parameters integrated) set I_Q[g](d, δ) = ∫_{R_Q} g ∏a_i^{δ_i}, continued meromorphically from its domain of convergence. Then set DR[g](d) := Σ_Q I_Q[g](d, 0).

**Domains.** On R_Q:
- a UV letter on photon i ∈ Q converges for Re((4−d)/2 + δ_i) > 0;
- a soft label on photon i ∉ Q converges for Re((d−4)/2 − δ_i) > 0;
- sharp factors decay at large a, and soft labels are bounded near a = 0 for Re d < 6.

Choose δ_i = +s on Q and −s off Q with s > |Re(d−4)|/2. **On each region all terms of a family (bare density, every letter, the subtracted J_f) converge at the same (d, δ)**, provided J_f is dominated with a little slack in the photon exponents (the margin-1 scans and the Lean separator exponents have such slack; to be stated in (FAM)).

**Lemma DR-split.** For d ≠ 4 near 4 and each family f:

    dr_f(d) / setEConst(d)  =  ∫J_f(d) + Σ_{letters ℓ of f} DR[ℓ](d),          (dr_f the family's DR value, from IBP and the masters)

and DR[ℓ] of a product letter (hard factor in some photons) ⊗ (soft or reduced factor in the others) is the product of the DR values of the factors.

*Proof.*
1. On each R_Q the bare density equals J_f + Σℓ pointwise, and all terms converge on a common open set of (d, δ). So the identity holds for I_Q, and by continuation everywhere.
2. Summing over Q gives the identity for the δ-regulated family value F_f(d, δ).
3. For a product letter, its own domain (δ_i large on its UV photons, small on its soft photons) makes all regions converge at once. There Σ_Q I_Q = (product of the factor integrals), so DR[ℓ] = product of DR values.
4. Set δ = 0. ∎

*Inputs to check.*
- **(DR1)** F_f(d, δ) is regular at δ = 0 for d ≠ 4 near 4, and F_f(d, 0) = dr_f(d) (IBP holds for any propagator powers; the masters are their DR values at δ = 0). Regularity holds if every pole hyperplane of F_f through (4, 0) has a nonzero d-coefficient. By power counting each UV or soft face has degree (d/2)·(loops of the face) + (linear in δ) + integer. Every face has at least one loop, and the electrons are massive, so there is no collinear face; hence the d-coefficient is never zero. **Proof: to be written, per face type.**
- **(DR2)** domination of J_f with slack in the photon exponents (part of (FAM)).

**Consequences.**
1. **E = 0 in DR.** The identity Σ_f (soft terms) = S₁J₂ + S₂F is, by Theorems 1 and 2 of v2/v3, label by label: (soft label in the soft photons) ⊗ (hard density in the hard photons), with the same factors on both sides after symmetrization. DR is linear and multiplicative on such products, and symmetric at δ = 0. So **E_DR(d) = 0 exactly**, for every d ≠ 4 near 4.
2. **TOT-D.** Prop. I in DR (each UV letter's DR value is the DR counterterm times the reduced graph with its letters) and E_DR = 0 give Σ_f DR[letters_f] + CT_DR(d) = G_DR(d), the same polynomial in lower functions, now taken in DR.
   Hence Σ_f rd f(d) = G_DR(d)/64 exactly. Its limit c_D is what ASSEMBLY §3.2 computes in DR (all poles cancel; c_D = −1.897759228844, partly by fit).
3. **The audit's formula** a₃ = Σ I_f − j₁a₂ − j₂F + y₂F′ at (d, 0, ∞) now has a meaning: DR is the one linear functional on bare, face and lower-loop terms.

**Lower functions.** In G write only finite combinations (j₂ = K_{1,2} − S₁j₁ − S₂ as one density, and so on). DR is linear, so DR[j₂ density] = DR[K_{1,2}] − DR[S₁]DR[j₁] − DR[S₂]. If that density is dominated near d = 4 (M3), its DR value tends to its d = 4 integral, which is also the model limit. This is c_D = c_M.

## 5. Obligations, in order

| # | obligation | kind | who |
|---|---|---|---|
| 1 | drop hresD from the Lean theorem, fix c := a1SixSetE − Σ fin f | Lean edit (ROUTE-B Lemma 1 is the proof) | Lean |
| 2 | (DR1): no pole hyperplane through (4, 0) with zero d-coefficient, per face type; F_f(d, 0) = dr_f | proof | paper |
| 3 | (DR2): domination with slack in the photon exponents | part of (FAM) | packets |
| 4 | Prop. I in DR and with PV (I′) | proof (ROUTE-A, given (N)) | paper |
| 5 | TOT-M, TOT-D as above | proof | paper |
| 6 | M3 for j₂, y₂ (Lemma F2 for F₁ densities, v3 §8b, plus UV) and the gluing of a₂ | proof + certificate | packets |
| 7 | H3 for each soft family (H3.md §3) | per family | packets |

E = 0 itself needs no uniformity in λ or d: it is used exactly at each (4, λ, Λ) on the model side, and at each d ≠ 4 in product DR.

**For the author of ASSEMBLY §5** (not edited by me):
- the row "E = 0 … under (H1), (H2), (H4) … PROOF-TWOSOFT" should cite PROOF-SOFT-v3 (H1)–(H3) and H3.md;
- the remark "Using hresD by Lemma 1 does not avoid this" is right, and §1 above makes it exact (hresM ⟺ conclusion, given hmodel).
