# The gap at (d, 0, ∞), version 2: the cross statement, the counterterm share, product DR

schemeB, 2026-12-24. Paper only: no Lean file, no commit. I do not edit ASSEMBLY.md.
Version 2 takes in the laptop session's review of version 1 (`REVIEW-GAP-laptop.md`; findings 1–9; proofs A, B). Version 1 stays as it is. The change table is in §7.

## 0. Verdict

1. **The Lean change.** Replace hresM and hresD by one **cross statement**:
   - the model remainder minus the DR remainder tends to 0 along the product filter (§1);
   - hresD and hresM, with c := a1SixSetE − Σ fin f, then follow by a five-line deduction;
   - the masters stay in the theorem;
   - dropping hresD alone (version 1) would have left hDR, hasm, h1, hN, hN0 unused.
2. **The counterterm share.** dr_f must contain it: dr_f := setEConst(d)·(F_f(d, 0) + ct_f(d)) with Σct_f = CT_DR. New obligation: **CT_DR = setEBridgeCt** in the normalization of `setEBridge_assembly` (§3).
3. **Product DR** (§4) is repaired:
   - (DR1) is proved (`DR1.md`: the laptop's mixed-face lemma, checked, plus exact fans of all ten families);
   - each product is factorized region by region;
   - the regulator size s is large, and **(DR2) is not needed**;
   - the link to IBP goes through regulators on all lines, label by label.
4. **The cross statement on paper** is c_M = c_D. Its proof needs:
   - TOT-M and TOT-D;
   - E = 0 in both schemes;
   - the letter identities and (N) at complex d;
   - M3 (majorants of j₂, y₂ and the glued a₂);
   - CT_DR = setEBridgeCt.

   None of these uses the final theorem (§5).

## 1. The cross statement (exact Lean form) and the deduction

**Statement** (hypothesis of a wrapper theorem; replaces hresM, hresD). Variables as in `isFormFactorPair_vertexSetE_pauli_limit_of_diagrams` (`QED/ChainProof/SetECtTotalMain.lean`, he6):

```lean
(hcross : Tendsto
    (fun z : (ℝ × ℝ) × ℂ =>
      (∑ f, rm f z.1.1 z.1.2 + ctCoeff P₀ z.1.1 z.1.2) - ∑ f, rd f (4 - 2 * z.2))
    ((𝓝[>] 0 ×ˢ atTop) ×ˢ l) (𝓝 0))
```

All other hypotheses stay: hdiag, hmodel, hDR, hasm, h1, hN, hN0, he, hm, and `[l.NeBot]`, hl. The constant c is no longer a parameter. The conclusion is the same.

**Deduction (paper; each step is one Mathlib lemma).**
1. *Lemma 1.* From hasm, h1, hN, hN0, the proof of `tendsto_sum_a1SixSetE_of_families` (`QED/ThreeLoopE/SetEAssemblyLimit.lean`) gives Tendsto (Σ_f dr f (4 − 2ε)) l (𝓝 a1SixSetE). With hDR summed (`tendsto_finset_sum`) and `Tendsto.sub`:

       hD0 : Tendsto (fun ε => ∑ f, rd f (4 − 2ε)) l (𝓝 c₀),     c₀ := a1SixSetE − ∑ f, fin f.

2. *Model side.* `hcross.add (hD0.comp tendsto_snd)` gives Tendsto ((Σ rm + ctCoeff) ∘ Prod.fst) (M ×ˢ l) (𝓝 c₀), where M = 𝓝[>] 0 ×ˢ atTop.
   Since l is NeBot, `Filter.map_fst_prod` gives map Prod.fst (M ×ˢ l) = M. So `tendsto_map'_iff` yields hresM with c := c₀.
3. Apply the existing theorem with c := c₀, hresM from step 2 and hresD := hD0. ∎

**What hcross says.** Given hmodel and hDR, it says c_M = c_D, where:
- c_M is the model limit of the remainders plus the counterterm coefficient;
- c_D is the DR limit of the remainders.

Every hypothesis of the theorem stays in use: hDR, hasm, h1, hN, hN0 enter through Lemma 1.

## 2. Why (d, 0, ∞) is a gap (unchanged)

At λ = 0, Λ = ∞, a UV letter converges only for Re d < 4, and a soft label only for Re d > 4. Often both kinds occur in the same term. So no d makes all terms converge.

A correction to version 1 (laptop finding 9): soft labels are **integrable**, not bounded, near a = 0 for Re d < 6. At d = 4, J(1,2) ~ log(1/a).

## 3. The counterterm share (laptop finding 1)

In `QED/ThreeLoopE/SetEBridgeSum.lean`, theorem `setEBridge_assembly` has

    hdr : ∑ f, dr f (4 − 2ε) = N₀ ε · ((∑ f, setEFamilyValues … (4 − 2ε) f) + ct ε) / (512 (3 − 2ε)(2 − 2ε)),
    hct : ct ε = setEBridgeCt J (4 − 2ε).

So Σ dr_f contains the counterterm part. Version 1 took dr_f to be the bare family value. Then hasm is false, and Σ rd_f lacks CT_DR.

**Repair.**
- Set dr_f(d) := setEConst(d)·(F_f(d, 0) + ct_f(d)), with Σ_f ct_f = CT_DR, for example all of it in one family. Here setEConst carries 512(d−1)(d−2) = 512(3−2ε)(2−2ε) and N₀ carries the (4π) and Γ normalization.
- hDR is not affected, because rd_f = dr_f − setEConst·∫J_f is a difference.
- Then Σ_f rd_f = setEConst·(Σ DR[letters] + CT_DR) = (4π)^{3(2−d/2)}·G_DR/64. The (4π) factor was missing in version 1; it tends to 1.

**New obligation (CT).** CT_DR, the on-shell counterterm contribution at (d, 0, ∞) (lower-loop renormalization constants times lower-loop diagrams), equals `setEBridgeCt J d` in this normalization, for d near 4.

## 4. Product DR, repaired

**Definition.**
- Photon i carries the factor a_i^{δ_i}.
- R_Q = {a_i < 1 for i ∈ Q, a_i ≥ 1 for i ∉ Q}.
- I_Q[g](d, δ) = ∫_{R_Q} g·∏a_i^{δ_i}, continued meromorphically.
- DR[g](d) := Σ_Q I_Q[g](d, 0), taken where this is holomorphic.

**B.1 Electrons first.**
- At fixed a > 0, U ≥ ∏a_i.
- The bare density converges for every complex d by Step 0.
- The UV letters converge for 3 < Re d < 5 by Prop. I(b). The block electrons are not damped (D-70.1; PROOF-SOFT-v4 §16).
- No δ is involved.

**B.2 Domain.** On R_Q take δ = +s on Q and −s off Q, with **s larger than a fixed M**. The condition s > |Re(d−4)|/2 of version 1 is too weak for power soft orders: a label with n = 3, 4 eikonal poles needs δ < −½, −1 at d = 4 (f3h, mass rows).
The electron-integrated bare density and all letters are bounded by powers of max(a_i, 1/a_i) on R_Q, so everything converges there.

**B.3 J_f needs no slack, so (DR2) is dropped.**
- On R_Q, |∏a_i^{δ_i}| ≤ 1 for Re δ_i ≥ 0 on Q and Re δ_i ≤ 0 off Q.
- So (FAM) alone gives convergence there, holomorphy inside, and by dominated convergence the limit ∫J_f(d) as δ → 0.

**B.4 Products, region by region.** Let g = g₁(a_X)·g₂(a_Y) with X, Y disjoint.
- R_Q = R_{Q∩X} × R_{Q∩Y}, so I_Q[g] = I_{Q∩X}[g₁]·I_{Q∩Y}[g₂] for each Q. Sum over Q.
- This needs no common domain for all regions. In general there is none: T_C of f3i or f3j times a bare two-loop vertex is UV- and soft-divergent in the same photon.
- Sharp factors are products over photons. T_C of the exact D letter couples only the two soft photons of its label.

**B.5 Symmetry.** I_{πQ}[πg](d, πδ) = I_Q[g](d, δ). At δ = 0, where every term is holomorphic, the sum over Q is invariant under renaming the photons. So **E = 0 integrates under DR** after symmetrization.

**(DR1) [P, `DR1.md`].** For each bare family F_f(d, δ) = Σ_Q I_Q is holomorphic at δ = 0 for 0 < |d − 4| < 1/3.
- *Mixed-face lemma* (laptop §A, checked line by line in `DR1.md` §1): every polar ray has one sign. The hyperplanes with d-coefficient 0 are δ_i = −1, −2, …
- *Exact fans* (`DR1.md` §2): all ten families, no mixed rays; the h = 0 rays are the one-line contractions.
- *Cut rays* (`DR1.md` §3): they cancel in the sum over regions.
- *Letters*: the same argument applies, by laptop consequence 5.

**B.6 Link to IBP (laptop finding 6).**
1. Put regulators on **all** lines, label by label, so that ν ∈ ℂ⁹. The domain {Σv_iν_i < (d/2)h_U(v) for all polar rays v} is nonempty (laptop B.6: by convexity of h_U, and because (1, …, 1) ∉ C). On it the regions add up to the ordinary integral.
2. That domain grows with d, so IBP relations hold and continue in (d, ν).
3. Setting ν_e to its integer values is legitimate: no polar hyperplane contains that subspace. A hyperplane with only electron entries has h_U = 0 and is never satisfied at positive integers (`DR1.md` §1 item 6).
4. Hence F_f(d, δ), with photon regulators only, is the restriction. At δ = 0, d ≠ 4, it equals the master value from IBP.
5. Scaleless labels give 0 in the split sum.

**Lemma DR-split (repaired).** For d ≠ 4 near 4,

    dr_f(d)/setEConst(d) − ct_f(d)  =  F_f(d, 0)  =  ∫J_f(d) + Σ_{letters ℓ of f} DR[ℓ](d).

DR of a product letter is the product of the DR values of the factors (B.4).
*Proof.*
- On each R_Q, bare = J_f + Σℓ pointwise, and all terms converge on the open set of B.2.
- Continue, and sum over Q.
- At δ = 0, (DR1) and the letter version give holomorphy, and B.3 gives the J_f term.
- B.6 identifies F_f(d, 0) with the IBP value. ∎

**Consequences.**
- *E_DR = 0* for d ≠ 4 near 4, by B.4 and B.5 together with Theorems 1 and 2 of PROOF-SOFT-v4, label by label.
- *TOT-D.* Proposition I in DR plus E_DR = 0 give Σ_f DR[letters_f] + CT_DR = G_DR(d). Hence Σ rd_f = (4π)^{3(2−d/2)}·G_DR/64.
- TOT-D needs (H1)–(H3) and **input (N) at complex d** (laptop finding 7). The three-loop traces are compared at d = 4 only, which is O1 of `H3-v2.md`.

## 5. The cross statement on paper: obligations

| # | statement | kind | status |
|---|---|---|---|
| M1 | Σ rm_f + ctCoeff = G_M(λ, Λ)/64 + o(1) at each (4, λ, Λ): TOT-M, E = 0 exact (PROOF-SOFT-v4 Lemma R_η), Prop. I with (I′) | paper | E = 0 [P]; TOT-M [P, unaudited]; (I′) assumed |
| M2 | G_M → 64·c_M with finite lower functions only | paper + packets | F, F′, j₁ [P]; a₂ gluing, j₂, y₂ open |
| D1 | Σ rd_f = (4π)^{3(2−d/2)}G_DR/64: Lemma DR-split, E_DR = 0, TOT-D | paper | DR-split [P given (FAM)]; TOT-D needs (N) and O1 at complex d |
| D2 | CT_DR = setEBridgeCt (§3) | CA + Lean | **new, open** |
| M3 | j₂, y₂ and the glued a₂: one density each, dominated for complex d near 4, uniformly in (λ, Λ) near (0, ∞). Their model limit and DR value are then both the d = 4 integral (B.3) | packets | open; soft part: PROOF-SOFT-v4 Lemma F2 (c), (d); mixed region (e) open |
| X | c_M = c_D: from M1, M2, D1, M3 | paper | follows |

There is no circularity. Lemma 1 uses hDR, hasm, h1. X uses M1–M3 and D1–D2. None of them uses (HE₆) or the conclusion.

## 6. Note for the author of ASSEMBLY §5 (not edited by me)

- Cite PROOF-SOFT-v4 (H1)–(H3), `H3-v2.md` and `DR1.md`.
- Replace hresM and hresD by hcross (§1).
- Add D2 (CT) to the obligations.

## 7. Changes against version 1

| # | change | where | asked by |
|---|---|---|---|
| 1 | dr_f contains the counterterm share; new obligation CT_DR = setEBridgeCt; (4π) factor in Σ rd_f | §3, §4, §5 D2 | laptop finding 1 |
| 2 | hresD is not just dropped: hresM and hresD are replaced by the cross statement hcross, with the exact Lean form and the deduction | §0, §1 | laptop finding 2 |
| 3 | proof of (DR1): the mixed-face lemma (checked) and exact fans; "every face has a loop" withdrawn | §4, `DR1.md` | laptop finding 3 |
| 4 | products factorized region by region; no own domain needed | §4 B.4 | laptop finding 4 |
| 5 | s larger than a fixed M; (DR2) dropped; J_f by dominated convergence | §4 B.2, B.3 | laptop finding 5 |
| 6 | link to IBP by regulators on all lines, label by label | §4 B.6 | laptop finding 6 |
| 7 | TOT-D needs the letter identities and (N) at complex d | §4, §5 D1 | laptop finding 7 |
| 8 | block electrons not damped (D-70.1); UV letters by Prop. I(b) | §4 B.1 | laptop finding 8 |
| 9 | soft labels integrable, not bounded, near a = 0 | §2 | laptop finding 9 |
| 10 | Option (b) and its discussion (version 1 §3): unchanged, not repeated here | — | — |
