# The gap at (d, 0, ∞), version 4: the cross statement, the counterterm share, product DR

schemeB, 2026-12-24. Paper only: no Lean file, no commit. I do not edit ASSEMBLY.md.
**Version 4** = version 3 with the changes of §9: the laptop session's audit of TOT-M, the full list of hypotheses in row M1, one form of (I′) (§5a), a Lean source for input (i) of TOT-M, the symbolic-d check of CT_DR, and new references. The cross statement (§1) and product DR (§4) are unchanged. Versions 1–3 stay as they are.

Version 3 takes in the laptop session's review of version 2 (via the coordinator, 2026-12-24: cross statement, dr_f, B.1–B.5 and DR1 hold, no circularity; repairs 1–5) and the result of D2 (`CTDR.md`). Versions 1 and 2 stay as they are. The change table against version 2 is in §8; §7 (changes of version 2 against version 1) is kept.

## 0. Verdict

1. **The Lean change.** Replace hresM and hresD by one **cross statement**:
   - the model remainder minus the DR remainder tends to 0 along the product filter (§1);
   - hresD and hresM, with c := a1SixSetE − Σ fin f, then follow by a five-line deduction;
   - the masters stay in the theorem;
   - dropping hresD alone (version 1) would have left hDR, hasm, h1, hN, hN0 unused.
2. **The counterterm share.** dr_f must contain it: dr_f := setEConst(d)·(F_f(d, 0) + ct_f(d)) with Σct_f = CT_DR. Obligation D2, **CT_DR = setEBridgeCt** in the normalization of `setEBridge_assembly` (§3), has an independent offline derivation (`CTDR-v2.md`), and the laptop session has reduced it with d as a variable and its own IBP generator: the difference to `setEBridgeCt` is 0 as a rational function. D2 and the IBP link B.6 are inputs of **hasm**, not of hcross (§5).
3. **Product DR** (§4) is repaired:
   - (DR1) is proved (`DR1.md`: the laptop's mixed-face lemma, checked, plus exact fans of all ten families);
   - each product is factorized region by region;
   - the regulator size s is large, and **(DR2) is not needed**;
   - the link to IBP goes through regulators on all lines, label by label.
4. **The cross statement on paper** is c_M = c_D. Its proof needs:
   - TOT-M and TOT-D;
   - E = 0 in both schemes;
   - the letter identities and (N) at complex d;
   - M3 (majorants of j₂, y₂ and the glued a₂).

   CT_DR = setEBridgeCt and B.6 are needed for hasm, not for the cross statement. None of these uses the final theorem (§5).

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
1. *Lemma 1.* From hasm, h1, hN, hN0, the proof of `tendsto_sum_a1SixSetE_of_families` (`QED/ChainProof/SetEAssemblyLimit.lean`) gives Tendsto (Σ_f dr f (4 − 2ε)) l (𝓝 a1SixSetE). With hDR summed (`tendsto_finset_sum`) and `Tendsto.sub`:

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
- Set dr_f(d) := setEConst(d)·(F_f(d, 0) + ct_f(d)), with Σ_f ct_f = CT_DR, for example all of it in one family. Here setEConst(d) = (4π)^{3(2−d/2)}/(512(d−1)(d−2)): the factor 512(d−1)(d−2) = 512(3−2ε)(2−2ε) is in its **denominator**, and the (4π) factor is in setEConst as well. With this dr_f, hdr holds with **N₀ = (4π)^{3ε}**. The Γ normalization of the masters sits in g of `SetEMasterValues`, not in N₀.
- hDR is not affected, because rd_f = dr_f − setEConst·∫J_f is a difference.
- Then Σ_f rd_f = setEConst·(Σ DR[letters] + CT_DR). By TOT-D (§4), Σ DR[letters] + CT_DR = 8(d−1)(d−2)·G_DR, so Σ_f rd_f = (4π)^{3(2−d/2)}·G_DR/64. Check at d = 4: setEConst(4) = 1/3072 = 1/(64·48), and 8·3·2 = 48. The (4π) factor was missing in version 1; it tends to 1.

**Obligation D2 (CT).** CT_DR, the on-shell counterterm contribution at (d, 0, ∞) (lower-loop renormalization constants times lower-loop diagrams), equals `setEBridgeCt J d` in this normalization, for d near 4.
- *Offline: done* (`CTDR-v2.md`). The derivation is independent: Γ_R = Z₂Γ_bare(m₀), an own projector and an own IBP. CT_DR = 8(d−1)(d−2)·CT (the same factor as in TOT-D). The coefficients of J(I15) = T·S_mmm, J(I16) = T·S_m00 and J(I18) = T³ equal `setEBridgeCtNum_j/Den_j` as rational functions. My derivation reconstructs them from 48 exact points; the laptop session's `drsplit/ctsym.py` (branch `set-e-study-scripts`, 1bf9c1a) proves the identity over Q(d), starting from my projected integrands `ctdr/proj_all.out`. hct is needed only for d near 4, d ≠ 4. This agrees with the class-by-class check of `SETE-COUNTERTERMS.md`.
- *Open:* the DR facts on lower-loop integrals in Lean (CTDR §3, F1–F5), and the definition of `ct ε` as this counterterm sum.

## 4. Product DR, repaired

**Definition.**
- Photon i carries the factor a_i^{δ_i}.
- R_Q = {a_i < 1 for i ∈ Q, a_i ≥ 1 for i ∉ Q}.
- I_Q[g](d, δ) = ∫_{R_Q} g·∏a_i^{δ_i}, continued meromorphically.
- DR[g](d) := Σ_Q I_Q[g](d, 0), taken where this is holomorphic.

**B.1 Electrons first.**
- At fixed a > 0, U ≥ ∏a_i.
- The bare density converges for every complex d by Step 0.
- The UV letters converge for 3 < Re d < 5 by Prop. I(b). The block electrons are not damped (D-70.1; PROOF-SOFT-v5 §16). This includes the **on-shell row part** of the one-loop self-energy blocks, Ins·[u f_d + ρ_d]e^{−Vx²} (O6′ of `H3-v4.md`), which is not damped in the soft photon.
- The **soft letters** are the one-soft and two-soft labels and their nested T_C forms (letters C, D, DC, …). They are eikonal labels times sharp factors in the photon parameters. At fixed a > 0, their electron integrals are explicit products of J-functions of a, finite for every complex d. As functions of a they are integrable but not bounded near a = 0 (§2).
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
- **f3h:** the C₂ letter is a sum of products only after the UV letters are summed (`H3-v4.md` §1, scope of c_S·Λ_S). B.4 is applied to that sum, not to the single f3h terms.

**B.5 Symmetry.** I_{πQ}[πg](d, πδ) = I_Q[g](d, δ). At δ = 0, where every term is holomorphic, the sum over Q is invariant under renaming the photons. So **E = 0 integrates under DR** after symmetrization, or after renaming the photons in each family. This is needed in particular when f3e is replaced by f3b (PROOF-SOFT-v5 §5, "Renaming").

**(DR1) [P, `DR1.md`, `DR1-v2.md`].** For each bare family F_f(d, δ) = Σ_Q I_Q is holomorphic at δ = 0 for 0 < |d − 4| < 1/3.
- *Mixed-face lemma* (laptop §A, checked line by line in `DR1.md` §1): every polar ray has one sign. The hyperplanes with d-coefficient 0 are δ_i = −1, −2, …
- *Exact fans* (`DR1-v2.md` §2): all ten families, no mixed rays; the h = 0 rays are the one-line contractions; plus the overall UV ray, which the projective fan drops (d-coefficient −3/2, no pole for 0 < |d − 4| < 1/3).
- *Cut rays* (`DR1.md` §3): they cancel in the sum over regions.
- *Letters*: the same argument applies, by laptop consequence 5.

**B.6 Link to IBP (laptop finding 6).**
1. **Not every index can carry a regulator.** A parent has at most 8 lines, so one of the nine indices is a pure numerator. Also, labels have indices 0 and negative on parent lines. Therefore work with the **density lifted to the parent**, as Lean and the scans do: every label is written on the parent's lines with parent powers ν_e ≥ 1, the irreducible numerator stays polynomial, and regulators ν_e + η_e (η ∈ ℂ^{lines}) go on the parent lines only. In this density every one-line contraction has order ≥ 1 (`DR1-v2.md` §2). The alternative is to keep the factor 1/Γ(ν_e) on lines with ν_e ≤ 0, whose zero cancels the pole of that line's integral.
   On the domain {Σv_e(ν_e + η_e) < (d/2)h_U(v) for all polar rays v}, the regions add up to the ordinary integral. The domain is nonempty, by convexity of h_U and because (1, …, 1) ∉ C (laptop B.6).
2. That domain grows with d, so IBP relations hold and continue in (d, ν).
3. Setting η_e = 0 on the electron lines is legitimate: no polar hyperplane contains that subspace. A one-line contraction has hyperplane η_e = −o_e − k with o_e ≥ 1 in the lifted density, so it misses η_e = 0. A hyperplane with only electron entries has h_U = 0, and its degree at η = 0 is negative (`DR1.md` §1 item 6). The overall UV ray (all parameters to 0, d-coefficient −3/2) meets η = δ = 0 only at d − 4 = 2(o + n)/3 with o + n ∈ ℤ, so not for 0 < |d − 4| < 1/3 (`DR1-v2.md` §2).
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
- *E_DR = 0* for d ≠ 4 near 4, by B.4 and B.5 together with Theorems 1 and 2 of PROOF-SOFT-v5, label by label.
- *TOT-D.* Proposition I in DR plus E_DR = 0 give **Σ_f DR[letters_f] + CT_DR = 8(d−1)(d−2)·G_DR(d)**. The factor 8(d−1)(d−2) is the F₂ projector normalization of the certificate combination (`SETE-NORMALIZATION.md`, `CTDR-v2.md` §1). Hence Σ rd_f = setEConst·8(d−1)(d−2)·G_DR = (4π)^{3(2−d/2)}·G_DR/64.
- TOT-D needs (H1)–(H3) and **input (N) at complex d** (laptop finding 7). The three-loop traces are compared at d = 4 only, which is O1 of `H3-v4.md`.

## 5. The cross statement on paper: obligations

| # | statement | enters | kind | status |
|---|---|---|---|---|
| hdiag | the diagram links of the ten families (`FamilyDiagLink`) | theorem | Lean packets | open |
| (FAM) | per family: the density J_f measurable, dominated for d near 4 (`SetEInterior`), continuous at 4 | hmodel, hDR, B.3 | packets | open |
| hasm | Σ dr_f = N·setECombination: `setEBridge_assembly` with `SetEBridgeHyps` at d, `SetEMasterValues` (g), h1, hdr with N₀ = (4π)^{3ε}, hct (= D2), and B.6 (F_f(d, 0) = the IBP value of `setEFamilyValues`) | theorem | Lean + paper | D2 offline done; B.6 [P]; rest open |
| D2 | CT_DR = setEBridgeCt (§3) | hasm (hct) | CA + Lean | **offline: exact, d a variable** (`CTDR-v2.md`, laptop `ctsym.py`); Lean open |
| M1 | Σ rm_f + ctCoeff = G_M(λ, Λ)/64 at each (4, λ, Λ), **exactly**, for m > 0, e ≠ 0, 0 < λ < Λ, λ < 2 (λ, Λ in units of m). Uses: **hdiag** (Σ a_f = F_{2,3}(h = 0)/64), **TOT-M**, **(H1)–(H3)** and **(N)** at d = 4 for E_η = 0 (PROOF-SOFT-v5 Lemma R_η) and for the UV letters (Prop. I), **(FAM)** at fixed (λ, Λ), and **(I′)** in the form of §5a | hcross | paper | TOT-M [P], audited by the laptop session: it holds; its input (i) see §5b. E_η = 0 [P, given (H1)–(H3)]. hdiag, (FAM) open (packets); (N) checked at d = 4; (I′) [A], §5a |
| M2 | G_M → 64·c_M with finite lower functions only | hcross | paper + packets | F, F′, j₁ [P]; a₂ gluing, j₂, y₂ open |
| D1 | Σ rd_f = (4π)^{3(2−d/2)}G_DR/64: Lemma DR-split (with F_f(d, 0) the regional DR value, no IBP needed), E_DR = 0, TOT-D with the factor 8(d−1)(d−2) | hcross | paper | DR-split [P given (FAM)]; TOT-D needs (N) and O1 at complex d |
| M3 | j₂, y₂ and the glued a₂: one density each, dominated for complex d near 4, uniformly in (λ, Λ) near (0, ∞). Their model limit and DR value are then both the d = 4 integral (B.3) | hcross | packets | open; soft part: PROOF-SOFT-v5 Lemma F2 (c), (d); mixed region (e) open, separate packet |
| X | c_M = c_D (hcross): from M1, M2, D1, M3 | hcross | paper | follows |

**Where D2 and B.6 sit.** ct_f is defined through CT_DR, the physical on-shell counterterm sum. Then hcross uses only TOT-D (CT_DR as the physical counterterms) and Lemma DR-split, where F_f(d, 0) is the regional DR value. The identification of F_f(d, 0) with the IBP value (B.6) and of CT_DR with `setEBridgeCt` (D2) is needed only to show that this dr_f satisfies **hasm** (through hdr and hct of `setEBridge_assembly`).

There is no circularity:
- Lemma 1 uses hDR, hasm and h1;
- X uses M1–M3 and D1;
- hasm uses D2, B.6, `SetEBridgeHyps`, `SetEMasterValues` and h1.

None of them uses (HE₆) or the conclusion.

### 5a. (I′): one form

Two forms were in use. `plans/scheme/ROUTE.md` §3a discusses (I′) term by term, for each letter and for each regulator (and finds it false for the six soft families at λ = 0). PROOF-SOFT §9 uses it for the subtracted sum only. **From now on (I′) means the second form.** It is used only on the model path, in M1. The DR side uses product DR (§4), where no cutoff η occurs.

**(I′)** Fix d = 4 and 0 < λ < Λ < ∞, and let w_η be the weight of Lemma R_η. Then, as η → 0, electrons integrated first:
1. ∫w_η(bare f) → the value at η = 0, for the ten families;
2. the same for the bare lower functions that occur in ctCoeff and in the counterterms: F_{1,1}, F_{1,2}, m₁, m₂, F_{2,1}, F_{2,2}, and their derivatives in h.

*Nothing is assumed about a single UV letter, a soft letter, S₁, S₂ or a sharp constant.*

*How M1 follows [P, given (I′) and the inputs of row M1].*
- At η > 0 every term converges absolutely (Lemma R_η, 1), and w_η is a product over photons. So all identities between products hold with cutoff functions: Prop. I(c) for the UV letters, E_η = 0 for the soft ones, and the ring identity of TOT-M and ROUTE-B Lemma 4. Together, with ctCoeff_η the same polynomial in the cutoff functions,

      Σ_f ∫w_η(bare f − J_f) + 64·ctCoeff_η = (−j₁a₂ − j₂F + y₂F′)_η        (units of a₃).

- As η → 0 the left side has a limit: the bare terms and ctCoeff_η by (I′), and ∫w_ηJ_f by dominated convergence (FAM).
- Hence the right side has the same limit. This limit is G_M(λ, Λ). The letters are summed before the limit is taken, so no separate limit of a letter is needed.
- That G_M is the same polynomial in the λ, Λ-functions F, F′, j₁, a₂, j₂, y₂ is a statement about their single densities, which are dominated: PROOF-SOFT-v5 §10 for F, F′, j₁, and M3 for the others.

*Status.* 1 and 2 are absolute-convergence statements for Pauli–Villars integrals: every loop carries a regulated photon, so every subgraph has negative degree, and e^{−λ²a} controls large a. This is a power-counting argument [A], not a written proof with a majorant.

### 5b. TOT-M

- *Domain.* m > 0, e ≠ 0, 0 < λ < Λ, λ < 2, as in `plans/scheme/ASSEMBLY.md` §2. The laptop session audited it and finds that it holds (programs: `totm/` on `set-e-study-scripts`, 54bb8c5; the report is on their local branch, and I have not read it).
- *Input (i)*, the values of `onePv` and `twoPv` with their factors, has so far only the numerical table of ASSEMBLY §2. It can be proved from theorems that are in Lean on `he6`: `tendsto_twoG`, `tendsto_twoF` (`QED/ChainProof/SetECtProjTwoPv.lean`) and `tendsto_levelOneG`, `tendsto_levelOneF`, `tendsto_oneFF` (`SetECtProjOnePv.lean`). Each states that the canonical Pauli projection of a class of counterterm graphs tends to e⁻¹·m⁸·twoPv or e⁻¹·m⁴·onePv at explicit arguments. Since a vertex or line insertion of a counterterm is a multiple of the lower graph, or of its mass derivative, these limits identify the values of (i) with F_{2,1}, F_{2,2} and their h-derivatives. This derivation is not written yet; it was offered to the laptop session.

## 6. Note for the author of ASSEMBLY §5 (not edited by me)

- Cite PROOF-SOFT-v5 (H1)–(H3), `H3-v4.md`, `DR1.md`, `DR1-v2.md` and `CTDR-v2.md`.
- State (I′) in the form of §5a.
- TOT-M is audited; its domain is that of §5b.
- Replace hresM and hresD by hcross (§1).
- Add D2 (CT) and B.6 to the obligations of hasm.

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

## 8. Changes against version 2

| # | change | where | asked by |
|---|---|---|---|
| 1 | TOT-D: Σ DR[letters] + CT_DR = 8(d−1)(d−2)·G_DR (the factor was missing); Σ rd_f = (4π)^{3(2−d/2)}G_DR/64 unchanged, checked at d = 4 | §3, §4 | laptop repair 1 |
| 2 | B.6 items 1, 3: the density lifted to the parent (≤ 8 lines, one index numerator only; labels with indices ≤ 0), regulators on parent lines only, or 1/Γ(ν_e) | §4 B.6 | laptop repair 2 |
| 3 | B.6 item 3 also cites the overall UV ray (d-coefficient −3/2), added in `DR1-v2.md` | §4 B.6 | laptop repair 3 |
| 4 | §5: rows hdiag, (FAM), hasm (SetEBridgeHyps, SetEMasterValues, h1, hct, B.6); D2 and B.6 belong to hasm, not to hcross; X = M1, M2, D1, M3 in table and text alike; M1 an exact identity given (I′) | §0, §5 | laptop repair 4 |
| 5 | 512(d−1)(d−2) is in the denominator of setEConst; N₀ = (4π)^{3ε} with this dr_f, the Γ factor in g; B.1 names the on-shell row part and the soft letters | §3, §4 B.1 | laptop repair 5 |
| 6 | f3h: B.4 applied to the C₂ sum after the UV letters | §4 B.4 | laptop (B.4 for f3h) |
| 7 | D2 done offline (`CTDR.md`, exact match) | §0, §3, §5 | coordinator task |
| 8 | `SetEAssemblyLimit.lean` is in `QED/ChainProof` | §1 | laptop |

## 9. Changes against version 3

| # | change | where | asked by |
|---|---|---|---|
| 1 | row M1 lists all inputs: hdiag, TOT-M, (H1)–(H3), (N), (FAM), (I′); domain of TOT-M added | §5 | laptop |
| 2 | TOT-M: audited, holds | §5, §5b | laptop |
| 3 | (I′) in one form, for the subtracted sum; what it assumes and how M1 follows | §5a | laptop, coordinator |
| 4 | input (i) of TOT-M: the five Lean limit theorems it can be proved from | §5b | laptop |
| 5 | CT_DR = setEBridgeCt with d a variable; hct only for d near 4, d ≠ 4 | §0, §3, §5 | laptop |
| 6 | renaming of photons when f3e is replaced by f3b, also in DR | §4 B.5 | coordinator |
| 7 | references: PROOF-SOFT-v5, H3-v4, DR1-v2 | all | |

*A note on `DR1-v2.md`.* The reason given there for the drop of an order from 2 to 1 (a factor d − 4 in the numerator) is my inference and was not checked. The proof of (DR1) uses only that all orders are ≥ 1, which is the computed result.
