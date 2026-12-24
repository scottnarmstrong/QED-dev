# Audit of DRSIDE.md, §§1.3–1.6 and the table of §2 (second version)

Independent reader, 2026-12-24. Refute first. Offline; no Lean written or built.
Marks: [P] checked or proved here on paper; [X] exact or 40-digit computation, own code; [N] numerical; [R] taken from the source note cited.
Scripts here: `w2_h.py` (W2 at h ≠ 0), `short_checks.py`; outputs `*.out`.

## Verdict

**YES: Lean can be planned on §§1.3–1.6 and (2).** I found no false statement in §§1.3–1.6. Four details must be written out (§5). One row of the table needs "with Sym".
This says that the *route* is right. It does not prove (2): (2) still rests on the open inputs of GAP §6 (§6 below).

| claim | verdict |
|---|---|
| (1) every letter step is an identity at fixed a > 0 | **holds**, given the cited notes; the a₂ row needs Sym |
| (1) renaming covered | **holds** |
| (2) Theorem C, val = cont L | **holds** |
| (2) one list of rows also for the Schwinger form | **holds**; for f1 the degree row must be added |
| (3) Lemma S, constants | **holds** for d > 4 |
| (3) Lemma J, powers ≤ 0 | **holds**; the case of several entries ≤ 0 is not written |
| (4) membership, zero slack, d > 4 | **holds** |
| (4) the sum over the ten families is integrable where used | **holds, given (FAM) and (L1)** |
| W2 at h ≠ 0 | **confirmed** [N] |

## 1. Table of §2: fixed a, Sym, renaming

I looked in each source for an integration by parts in a photon parameter, or a cancellation that needs ∫da. I found none.

| step | what I checked | Sym? |
|---|---|---|
| Prop. I(c), UV letters | [R] ROUTE §3a: a fixed first, 3 < d < 5, so d > 4 is inside | no |
| W1, W2 | [P] ∂_μ(N e^{−αD}) = αNγ_μN e^{−αD} + ∂_α(αγ_μe^{−αD}); boundary terms vanish at fixed a. W2 also tested (§4) | no, each skeleton |
| forest sum | [R] products of constants and reduced graphs | yes |
| mass row, F′ | [R] PS §10: subtracts ∂_α[4α²V^{−h}e^{−Vx²}], α the *electron* parameter | no |
| Theorem S | [R] PS §§0, 5, 12. PS §5 itself says that 2b + h does not cancel without Sym | **yes** |
| j₂, y₂ | [R] LOWER §3, Corollary | **yes** |
| **a₂** | [R] gluing note §3. Step 1 is at fixed (a₀,a₁). Step 2 adds V♯(a₁)F(a₀) and V♯(a₀)F(a₁), "in either labelling", because R is symmetric | **yes; the table says only "yes"** |
| 1/S, truncated y, h = h(x) | [P] finite polynomials at order x³; h_n and ∂_h^kF have separate photons | in the ring |

- **a₂ does no harm in (2)**, because ρ_G stands there under Sym. Correct the row.
- *Sym is a ring.* For densities in separate photons, Sym(f⊗g) is commutative and associative [P].
- *Renaming.* val(ρ∘π) = val(ρ) on Reg(photons), so val(Sym ρ) = val(ρ). For e and f the electrons are renamed too; this is part 2 of Theorem E′ on all variables. Nothing is missing.
- "No letter is needed" for some soft terms holds only after the electron integration (PS, T5). (2) uses exactly that level.

**So val is applied to bare densities only.** On the left of (2) stand ρ_{b_f} and ρ_CT. All factors of ρ_CT are bare one- and two-loop functions with insertions.

## 2. Theorem C and the Schwinger rows

**Theorem C [P].** Recomputed: u^{−σ}T_{μ,u}g = x^{n−1}(u^{−m}G(u^μx))^{−d/2}. The derivative gives −(d/2)Σ(⟨μ,α⟩−m)c_αg_{n+α,d+2}, and this is `cont`. The hypothesis "slack + count > 0" passes to L′. Terms with coefficient 0 are absent on one side and are multiplied by 0 on the other.
No line and no identity theorem is used. The only link to the line is the *definition* of `val` at λ = 0, by fact 4.

**Formula (1) [P, X].** Signs and all three sums are right. In the last sum the gain on the row u is ⟨μ,α+β⟩ − 2m ≥ ⟨μ,β⟩ − m. No other row loses, because α and β are both exponents of P.
Checked with closed forms for f1, six rows, one of them not a facet: 2·10⁻⁴⁰.

**Base case: one detail.** The text uses "all slacks > 0, among them L_pK − |n|". **For f1 the degree row −(1,1;−2) is not a facet** (P = a + x + x² has three facets, none of them this one); `formE/data.out` shows it too. For the other twelve graphs it is a facet [X].
*Repair:* put the degree row into `F.U` for every family. The crossing certificate needs it there anyway (AUDIT.md §8). For f1 the slopes are ≥ 1 with w = (1,3), h = 3.

**Convergence at fixed a [P, X].** F/U ≥ Σx_e/c − Σa_i and U ≥ ∏a_i give it for every monomial. Own polynomials, all 13 graphs: no negative coefficient, with c = 1 or 2 already.

## 3. Lemmas S and J

**Lemma S [P].** T_uL_n = u^{Σn−LK}·(derivatives of U^{−K}e^{−uF/U}), since |ν| minus the number of derivatives is Σn. So the integrand is u^{K−1}e^{−u}·(…), and the u-integral gives Γ(K)P^{−K} before differentiation. The operator is bounded on L¹ exactly for s > 0.

*s > 0 for all labels in use.*
- Three loops: Σn ≤ 8 < 2d.
- CT, by its formula at order x³ (CTDR-v2 §1): F₂ at two loops with one insertion, Σn ≤ 6; F₁ and Σ′ at two loops without insertion, ≤ 6; one loop, ≤ 4. So d > 4 is enough.
- **F₁ at two loops with one insertion (7) and at one loop with two insertions (5) would violate it.** They do not occur at order x³. Lean must not state Lemma S for "all lower labels".

**Lemma J [P].** Step 1 is right: −∂_i(x_ih) has value 0 for h a finite sum of terms with labels ≥ 1. It uses the unit row as a *valid* row. That is allowed for every valid row, since all g are in Reg.

*Step 2 is written for one entry ≤ 0.* Most labels have several. **Completion:** let Z be the set of indices with entry 0 that are left after step 1, and

    A_Z := ∏_{i∈Z}(−∂_i)[∏_{j∉Z}x_j^{m_j−1}/Γ(m_j)·P^{−K}].

Induct on |Z|. Take i ∈ Z and carry out −∂_i. This gives KΣ_γc_γγ_i x^{γ−e_i}(…)P^{−K−1}.
- If γ_l ≥ 1 for another l ∈ Z, the term has the form −∂_l(x_l·…) and has value 0. In `val_eq_raised_sum` the same term carries poch(0,γ_l) = 0.
- Otherwise the set is Z∖{i}. The factor 1/Γ(γ_i) is supplied by poch(1,γ_i−1) in `rho'`. ∎

`val_eq_raised_sum` (`DimReg/ThreeLoopFace8Direction.lean:106`): I read the proof. It uses `R`, `raise_spec`, `tendsto_Iline` and the normalization, not the trees. So the statement that facts 1–5 suffice is right.

**[X]** `short_checks`: one loop, lifted with random ν, two extra lines off the face, 175 labels at each of d = 4.157 and 3.843: val(L_n) from (1)'s closed form equals the normalized value to 10⁻³⁴.

**Unit-ray lemma:** correct; not needed.

## 4. W2 at h ≠ 0 [N]

`w2_h.py`, own Wick code: F_{1,n}(a; h), summed over the vertex positions, against −(slope of A(z²)z + B(z²) at z = 1), external mass 1, internal mass 1 + h.
- Skeletons f1, f2a, f2b, each by itself; three choices of a each; h = 0, 0.3, −0.08, 1; d = 3.7, 4.2371, 5: 108 cases.
- **Largest relative difference 1.7·10⁻⁷**, at a value that nearly cancels (absolute 2·10⁻⁸); all others are below 10⁻⁷, the printed ones at most 3·10⁻⁸. This is the size of the quadrature cut-off.
- Example, f2a, a = (1,1), h = 0.3, d = 4.2371: 0.2690837047 and 0.2690837037.
- At h = 0, d = 3.7, a = (1,1) the slope for f2a agrees with LOWER (0.5476534357).
- Control with A + B in place of the slope: 0.269 against −0.489.

The step from here to Z₂(1 + F̂₁) = 1 is algebra in the ring.

## 5. (4): dilations, zero slacks, the integrable sum

- **Zero slack.** For irrational d a slack is irrational, or ≥ 1 (`zero_row`). The sign of d − 4 plays no role. All c = 2^σ ≠ 1. Rows with photon part 0 give the number 1 − c ≠ 0 on ρ.
- **Products.** For ρ₁⊗ρ₂ use A₁⊗A₂. Directions that mix the two factors never occur, so d-dependences cannot cancel.
- **The sum.** It is used once, for the right side of (2). There each J_f is in L¹ by (FAM), and ρ_G is a sum of products of the q_d, each in L¹ by (L1). ∫ρ_G = G(d) is then Fubini. Nothing is claimed about single letters.
- **Filter.** Real irrational d > 4 is finer than the filter of the hasm packet, not trivial, and still ≤ 𝓝[≠] 0. The three hypotheses must use the same l.

**To write out before Lean:**
1. the degree row in `F.U`, also for f1;
2. Lemma J for several entries ≤ 0 (§3);
3. Lemma S with the hypothesis s > 0 for each label, not for the family;
4. Sym in the a₂ row.

## 6. What this verdict does not cover

- (2) uses (H1)–(H3), checked modulo a prime in part, and (N) at real d. (FAM) is open for b, g, h, i (and e). These are inputs of hcross on any route.
- I read the passages of ROUTE, LOWER, PS, MIRROR and the gluing note that the table cites. I did not re-prove Prop. I, Theorem S, Theorem L or the a₂ faces.
- Lemma J is tested at one loop here and at two loops by the author, not at three.
- The line estimates of §5 and the order of the Lean packets.
