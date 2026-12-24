# The cross statement `hcross`: deduction and inputs (version 5)

schemeB, 2026-12-24. Paper only: no Lean, no commit. **hcross is open.** This file reduces it to the inputs of §6.
It is self-contained as a deduction. Versions 1–4 stay as they are; changes in §8.
Marks: [P] proved on paper; [CA] exact computer algebra; [X] exact modulo a prime or at points; [N] numerical; [L] in Lean; [O] open.
Short names: PS = `PROOF-SOFT-v6.md`; ROUTE = `plans/scheme/ROUTE.md`; SOFT = `IPRIME-SOFT.md`; INPUTS = `plans/iprime/LAPTOP-TOTM-INPUTS.md`; A1, A5 = `plans/iprime/AUDIT.md`, `AUDIT-5A.md`.

## 0. Result

Let G := −j₁a₂ − j₂F + y₂F′ (lower-loop functions, §2). Then

    (M)  Σ_f rm_f(m_γ, Λ) + ctCoeff(m_γ, Λ) = G(4, λ, Λ)/64          exactly, for 0 < λ < Λ̂, λ < 2,
    (D)  Σ_f rd_f(d) = κ(d)·G(d, 0, ∞),  κ(d) = (4π)^{3(2−d/2)}/64    for d ≠ 4 near 4,
    (L)  G(4, λ, Λ) → G* and G(d, 0, ∞) → G*, with the same G*.

Since κ(4) = 1/64, hcross follows. On the model side there is **no cut-off, no (I′) and no (FAM)**, by Proposition C (SOFT). (FAM) is used on the D side. No value of c, G*, a₂, j₂ or y₂ is needed. Neither hdiag nor any master integral is used.

## 1. The statement

Lean: `isFormFactorPair_vertexSetE_pauli_limit_of_cross`, hypothesis

```lean
(hcross : Tendsto
    (fun z : (ℝ × ℝ) × ℂ =>
      (∑ f, rm f z.1.1 z.1.2 + ctCoeff P₀ z.1.1 z.1.2) - ∑ f, rd f (4 - 2 * z.2))
    ((𝓝[>] 0 ×ˢ atTop) ×ˢ l) (𝓝 0))
```

The deduction of (HE₆) from hcross and the other hypotheses is a theorem in Lean (`QED/ChainProof/SetECrossFinal.lean`). The other hypotheses stay: hdiag, hmodel, hDR, hasm, h1, hN, hN0.
Each of the two parts converges by itself along its own filter. So the difference tends to 0 on the product filter, and no limits are exchanged.

## 2. Definitions

**Units.** m = P₀.m > 0, e ≠ 0, λ = m_γ/m, Λ̂ = Λ/m, written Λ below. One factor x = e²/16π² per loop is left out; at (d, 0, ∞) each loop carries (4π)^{2−d/2} and the Kira measure, and no Γ(1+ε) is removed. (Removing it would multiply G by a factor that tends to 1, since every term of G has three loops.) The filter gives eventually 0 < λ < Λ and λ < 2.

**Densities.** For each family f, all in the packet's Schwinger parameters (α, a), a the three photons:
- b_f(d): the bare density, **including 1/∏Γ(ν_e)**, with trace normalization, that is P(d) := 8(d−1)(d−2) times F₂. (The Lean densities leave out 1/∏Γ(ν_e).)
- J_f(d) := b_f − Σ(letters): the forest sum with the **sharp** letters of `H3-v4.md` (all ten families; not the pilots `cSub`, `jSub`).
- R(a) := ∏_i(e^{−λ²a_i} − e^{−Λ²a_i}), symmetric, 0 ≤ R ≤ 1.
- setEConst(d) = (4π)^{3(2−d/2)}/(512(d−1)(d−2)), so setEConst(d)·P(d) = κ(d).

**The functions of the theorem.**

| | definition |
|---|---|
| a_f | setEConst(4)·∫R b_f(4) (hdiag says that this is the diagrams' value; not used here) |
| rm_f | a_f − setEConst(4)·∫R J_f(4) |
| fin_f | setEConst(4)·∫J_f(4) |
| dr_f(d) | setEConst(d)·(DR[b_f](d) + ct_f(d)), with Σ_f ct_f = CT_DR |
| rd_f(d) | dr_f(d) − setEConst(d)·∫J_f(d) |

*Mirror families.* The theorem demands dr₄ = dr₁, dr₅ = dr₃ (e = b, f = d), and the same for a, rm, rd, fin. So b_e stands for b_b with renamed photons, and **all of CT_DR is put in one of a, c, g, h, i, j**.
*Constants.* ∏1/Γ(ν_e) is 1 for a, c, d; 1/2 for b, g, i; 1/4 for j; 1/6 for h.

**Lower functions.** F_{i,n}(h), Σ_n(h): n-loop bare form factors at zero transfer and self-energy, external mass 1, internal mass 1+h. F := F_{2,1}, F′ := ∂_hF_{2,1}(0). V♯, W♯, Q♯: the sharp UV constants (ROUTE §2). S₁, S₂: the soft charge letters (PS §1). With formal series in x:
- 1 + h(x) = (1+δm)/(1+δ) is the on-shell mass shift, and a(x) = F̂₂(x; h)/(1 + F̂₁(x; h));
- 1 + y = (1+h)(1+Q♯)/(1+W♯);
- R₂ = F̂₂/(1+V♯), 1 + R₁ = (1+F̂₁)/(1+V♯). K_{i,n} is the xⁿ coefficient of R_i at fixed y truncated to y₁x;
- S = 1 + S₁x + S₂x²; J = K₂/S, 1 + j = (1+K₁)/S.

So F, F′, j₁, a₂, j₂, y₂ are polynomials in lower-loop bare functions, UV constants and S₁, S₂. Explicitly j₂ = K_{1,2} − S₁j₁ − S₂ and y₂ = h₂ + h₁Q♯₁ + Q♯₂ − W♯₂ − y₁W♯₁. They make sense for (4, λ, Λ) and for the DR functional.

**Ring identity [CA, A5 §1; P, ROUTE].** With J₃ := K_{2,3} − S₁J₂ − S₂F, J₂ := K_{2,2} − S₁F, and V♯ = W♯,

    (a₃ − F_{2,3}) + (F_{2,3} − J₃) = −j₁a₂ − j₂F + y₂F′ = G.                                 (R)

F_{2,3} is a formal symbol here and cancels: F_{2,3} − K_{2,3} and a₃ − F_{2,3} are polynomials in functions of at most two loops.

## 3. The model side: (M)

Fix d = 4 and 0 < λ < Λ, λ < 2.

**Step 1: everything converges [P].** Every term of every J_f (bare, UV, soft), and every density of a lower function, is absolutely integrable against R in all its parameters jointly. This is Propositions A and B (INPUTS §3, with the repairs R1, R2, R6 of A1) and Proposition C (SOFT §2). So ∫R J_f is the sum of its terms, and products of lower functions are integrals of product densities, because R is a product over photons.

**Step 2: UV letters [P].** By Prop. I (a), (c) (ROUTE §3a) the electron integral of a UV letter is a product of block constants with the reduced graph, at fixed photon parameters. V♯ = W♯ holds there as densities (Lemma W1 below), so the forest sum over the ten families is that of R₂ (ROUTE Lemma 3):

    (1/48)·Σ_f ∫R·(UV letters of f) = F_{2,3} − K_{2,3}      as the polynomial in lower functions of (R).

**Step 3: soft letters [P, given (H1)–(H3)].** Theorem S (PS §0) is an identity of densities in the photon parameters after renaming the photons. Integrate it against R, which is symmetric; each term converges by step 1:

    (1/48)·Σ_f ∫R·(soft letters of f) = S₁J₂ + S₂F.

**Step 4: counterterms.** TOT-M: ctCoeff = (a₃ − F_{2,3})/64 (`plans/scheme/ASSEMBLY.md` §2), where the right side is the polynomial in lower functions.

**Step 5.** setEConst(4)·48 = 1/64. By steps 2 and 3, Σ rm_f = (F_{2,3} − J₃)/64. Add step 4 and use (R). ∎

**Lemma W1 (V♯ = W♯ at fixed photon parameters) [P, A5 R1].** Give photon i the factor e^{−a_ik_i²} and route p along the electron line. ∂S = −S(∂k̸)S on each line gives Γ♯^μ(0,0; a) = ∂^μΣ♯(0; a), up to the common sign, summed over the positions of the vertex; Prop. I(b) allows the differentiation. So V♯_n(a) = W♯_n(a), and equality holds after every linear functional of densities, in particular ∫R and DR. ∎

## 4. The DR side: (D)

Fix d with 0 < |d − 4| < 1/3 in the (FAM) disc.

**The functional.** For Q ⊂ {photons} let R_Q = {a_i < 1 on Q, a_i ≥ 1 off Q} and I_Q[g](d, δ) = ∫_{R_Q} g∏a_i^{δ_i}, continued meromorphically from the domain Re δ_i = s on Q, −s off Q, s large. **DR[g](d) := Σ_Q I_Q[g](d, δ) at δ = 0, taken after the sum over Q.** Single regions may have poles there. Electrons are integrated first; at fixed a > 0 every term converges for 3 < Re d < 5 (PS §8 Step 0, Prop. I(b)), and it grows at most like powers of max(a_i, 1/a_i).

**Properties.**
- **(D1) Regularity.** Σ_QI_Q[g] is holomorphic at δ = 0 for g = b_f, the bare lower-loop densities (with insertions), and the letters (`DR1.md`, `DR1-v2.md`).
- **(D2) Products.** For g₁(a_X)g₂(a_Y) with X ∩ Y = ∅: R_Q is a product, so I_Q[g₁g₂] = I_{Q∩X}[g₁]·I_{Q∩Y}[g₂], and DR[g₁g₂] = DR[g₁]·DR[g₂], given (D1) for each factor. For f3h apply this to the sum after the UV letters.
- **(D3) Renaming.** I_{πQ}[πg](d, πδ) = I_Q[g](d, δ), exponents permuted too. So DR[πg] = DR[g].
- **(D4) Integrable densities.** If g is a finite combination of terms as in (D1) and ∫|g(d)| < ∞, then DR[g](d) = ∫g(d).

*Proof of (D4) [P, A5 R3].*
1. I_Q[g] is meromorphic near δ = 0, and its polar hyperplanes are given by real linear forms.
2. On 𝒞_Q = {Re δ_i > 0 on Q, < 0 off Q} we have |∏a_i^{δ_i}| ≤ 1 on R_Q. So I_Q[g] is the convergent integral there, by the identity theorem from the domain with large s, and |I_Q[g]| ≤ ∫_{R_Q}|g|.
3. Suppose a polar hyperplane ℓ(δ) = 0 passes through 0. Take a generic iτ, τ real, ℓ(τ) = 0. The points iτ + tu, u ∈ 𝒞_Q real, ℓ(u) ≠ 0, t ↓ 0, lie in 𝒞_Q, and I_Q[g] is unbounded along them. This contradicts 2.
4. So I_Q[g] is holomorphic at 0, with value ∫_{R_Q}g by dominated convergence from 𝒞_Q. All regions may now be evaluated at one common δ → 0, although the cones 𝒞_Q are disjoint. Sum over Q. ∎

**Step 1: DR-split, three loops.** b_f = J_f + Σ(letters) pointwise. Apply DR; (D4) with (FAM) gives

    DR[b_f] = ∫J_f + Σ DR[letters of f].

**Step 2: UV and soft letters.** As in §3, steps 2 and 3, with DR in place of ∫R. This uses Prop. I(c), (D2), Lemma W1, and Theorem S with (D3), and (N) at complex d:

    Σ_f DR[letters of f] = P(d)·(F_{2,3} − J₃)(d, 0, ∞).

**Step 3: counterterms.** CT_DR is by definition the on-shell counterterm sum: Γ_R = Z₂Γ_bare(m₀), so CT_DR = P(d)·(Z₂F̂₂(x; h) − F_{2,3}x³)|_{x³}. By Lemma W2, Z₂(1 + F̂₁(x; h)) = 1 through two loops. So Z₂F̂₂ = a(x) and CT_DR = P(d)·(a₃ − F_{2,3})(d, 0, ∞).

**Step 4.** Σ_f rd_f = setEConst(d)·(Σ_f DR[letters of f] + CT_DR) = κ(d)·G(d, 0, ∞) by (R). ∎

**Lemma W2 (Z₁ = Z₂ at every d) [P, A5 R2].** Let Π_n(p; a) be the n-loop self-energy at fixed photon parameters, internal mass 1+h.
1. Route p along the electron line. The electron integrals converge near the shell for every complex d and may be differentiated in p (PS §8 Step 0).
2. The sum over the positions of the external vertex at zero transfer is ∓∂^μΠ_n(p; a). No loop momentum is translated.
3. Between on-shell spinors ∂^μ[A(p²)p̸ + B(p²)] is γ^μ times the slope of A(z²)z + B(z²) at the shell. So F_{1,n}(a; h) = −Π′_n(a; h).
4. This survives DR[·]. Insert h = h(x) in both series. ∎

*Where D2 and B.6 belong.* CT_DR = `setEBridgeCt` (`CTDR-v2.md`) and DR[b_f] = the IBP value (`ASSEMBLY-GAP-v4.md` B.6, also for the two-loop integrals inside CT_DR) are inputs of **hasm**, not of hcross.

## 5. The limits: (L)

For each q ∈ {F, F′, j₁, a₂, j₂, y₂} there is one density q_d on (0,∞)ⁿ with:
- **(L1)** |q_d| ≤ Q ∈ L¹ for |d − 4| ≤ r, d complex, and q_d continuous in d for almost every α;
- **(L2)** q(4, λ, Λ) = ∫R q₄;
- **(L3)** q(d, 0, ∞) = ∫q_d for d ≠ 4.

Then q(4, λ, Λ) → ∫q₄, because 0 ≤ R ≤ 1 and R → 1, and q(d, 0, ∞) → ∫q₄. Hence (L), as G is a polynomial in these. ∎

- *(L2)* is step 1 of §3 at one and two loops, with Lemma W1 and the letters of f2a, f2b (O12 of `H3-v4.md`). S₂ must be the letter that the families use.
- *(L3)* is steps 1 and 2 of §4 at one and two loops, with (L1) in place of (FAM). It needs (D1) for the two-loop F₁, F₂, Σ with their insertions.

## 6. Inputs

Used in: M = §3, D = §4, L = §5. Owners as in A5 §7 and the coordinator's log; "none" = nobody known to me.

| # | input | used | status | owner |
|---|---|---|---|---|
| 1 | TOT-M: ctCoeff = (a₃ − F_{2,3})/64; m > 0, e ≠ 0, 0 < λ < Λ, λ < 2 | M | [P], audited; δ₁ = δ₂ (`total_ward`) and existence of the split [L] | scheme; laptop |
| 2 | Values of `onePv`, `twoPv` = lower functions (input (i) of 1) | M | [P], INPUTS §§1–2; parts audited (A1 §§5, 6) | laptop |
| 3 | Propositions A, B | M, L | [P], audited with repairs | laptop |
| 4 | Proposition C and the splitting lemma | M, L | [P] given 5–7; proposed by the reader, refutation failed (SOFT). SOFT §3 has had no second reader | schemeB |
| 5 | (N), three loops: labels + completion = full trace, for d near 4 | M (d = 4), D | [CA], d symbolic, two programs; exact modular traces at d = 11, 12, 13 (see below). At d = 4 trace identities for the ten families are in `QED/ThreeLoopE` (names read, not built; not compared with (N) here) | family packets |
| 6 | (N), two loops: F₁, F₂, Σ of f2a, f2b, for d near 4 | M, D, L | a₂: [CA] in the a₂ note. F₁, Σ: no comparison on record for d ≠ 4 | none |
| 7 | Prop. I (a), (b), (c) and ROUTE Lemma 3 (forest sum = R₂) | M, D, L | [P], audited, given 5, 6 | scheme |
| 8 | (H1)–(H3), sharp letters, ten families, and O12 for f2a, f2b | M, D, L | lists and letters final (`H3-v4.md`); O2–O6 by [P] and finite [CA], [X] | schemeB; laptop reviewed |
| 9 | Theorem S (Theorems 1, 2, nested terms, S₂) | M, D | [P] given 8; laptop review: PS v5 holds | schemeB |
| 10 | Lemma W1 | M, D, L | [P], second reader at work | A5; scheme reads |
| 11 | Lemma W2 | D | [P], second reader at work; [N] one loop | A5; scheme reads |
| 12 | (D1), three loops, bare and letters | D | [P + CA] | schemeB, laptop |
| 13 | (D1), two loops, with insertions, and letters | L | the lemma covers it; a₂: rays run [CA]; j₂, y₂: open | laptop (a₂); scheme (`LOWER.md`) |
| 14 | (D4) | D, L | [P], second reader at work | A5; scheme reads |
| 15 | (FAM): J_f(d) integrable for complex d near 4 | D | c, d, j [L] (f mirror); others open. Complete fans of all ten families: every ray margin ≥ 1 [X, laptop] | family packets; m3 worker, laptop |
| 16 | (L1) for F, F′, j₁ | L | [P], PS §10 | schemeB |
| 17 | (L1) for j₂, y₂ | L | [P + CA], `plans/m3/M3.md`, under review | m3 worker |
| 18 | (L1) for a₂ | L | [P + CA], `plans/a2glue`, reader at work | laptop |
| 19 | (L2): a₂; F, F′, j₁; j₂, y₂ | L | a₂ [P + CA]; the others follow from 3, 4, 7, 8, 10, **not written** | laptop; none |
| 20 | (L3): a₂; j₂, y₂ | L | a₂ [P + CA]; j₂, y₂ being written; F, F′, j₁ need one line | laptop; scheme (`LOWER.md`) |
| 21 | ring identity (R) | M, D | [CA] and [P] | done |

**Input 5, a contradiction in the files settled.** `H3-v4.md` §2.1 says that the three-loop traces were compared at d = 4 only, and v4 repeated it. ROUTE §3a, `SETE-MARGINS-D.md` §1 and `plans/schemeaudit/AUDIT.md` record more: both completions were computed with d symbolic by separate programs and agree for all ten families, with exact modular traces at d = 11, 12, 13. The second statement is right. I read these records and did not rerun the programs.

**Not inputs of hcross:** hdiag, the diagram meaning of F_{2,3}, hmodel, hasm, h1, B.6, CT_DR = `setEBridgeCt`, (I′), Lemma R_η, (DR2), any numerical value.

**No circularity.** §§3–5 use neither (HE₆) nor hresM, hresD, hasm or a1SixSetE. The numerical test of Σ fin_f is not used.

**The weakest points now:** 15 (six families), 13 and 20 for j₂, y₂, 6, and the missing text for 19.

## 7. For the Lean plan

Suggested order of units; I give no line counts.
1. **Formal part:** (R) and the definitions of §2 as truncated polynomials. Independent of analysis.
2. **Abstract frame:** hcross from (M), (D), (L); (L) from (L1)–(L3) with `SetEInterior`.
3. **Fixed-regulator integrability:** Propositions A, B, C as one lemma on chains: line bound (E1), (E2), photon bound (E3), and the Hölder step (SOFT §2.1). Labels, hard factors and bare terms are all instances.
4. **UV letters:** Prop. I for blocks of one and two loops, Lemma W1.
5. **Soft letters:** per family, the splitting of each soft term and its coefficient; then Theorem S as a finite sum.
6. **DR side:** (D1)–(D4). (D1) is the only place that needs meromorphic continuation in several variables. This is the largest risk; a one-parameter regulator (all δ_i on one real line) would be simpler, but the regions need different signs, so it does not work directly.
7. **TOT-M** and Lemma W2.

Units 1 and 2 can start as soon as the statements are approved. 5 depends on the sharp definitions of all ten families.

## 8. Changes against version 4

| # | change | asked by |
|---|---|---|
| 1 | One deduction in three displayed statements; the obligations table is replaced by the list of inputs with status and owner | coordinator |
| 2 | Model side without η, (I′), Lemma R_η, (FAM): Proposition C | A1 §4, coordinator |
| 3 | Inputs added: Z₁ = Z₂ (W2), V♯ = W♯ at fixed photon parameters (W1), DR-split and (D1) for a₂, j₂, y₂, common δ in (D4) | A5: A1, A2, A4, R1–R3 |
| 4 | M2 and M3 merged into (L1)–(L3); (M) and the limit of G separated | A5 A3, §5 |
| 5 | hdiag removed from the inputs: F_{2,3} cancels | A5 A7 |
| 6 | Conventions: one normalization of J_f, 1/∏Γ(ν_e), CT_DR in a family without mirror image | A5 A5, A6 |
| 7 | Statuses brought up to date; (N) at complex d settled | A5 A8, §2 |
| 8 | Letters: "eikonal labels" and "explicit products of J-functions" (B.1) dropped; denominators are exact, and only finiteness at fixed a > 0 is used | A5 §3 |
| 9 | Renaming with exponents permuted | laptop review of PS v5 |
