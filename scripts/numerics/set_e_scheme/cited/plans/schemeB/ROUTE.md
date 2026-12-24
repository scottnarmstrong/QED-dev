# hresM and hresD: infrared step and deduction (packet e6-scheme, worker schemeB)

2026-12-24. Written proof with gaps marked. No Lean. Not refereed. **`hresM` is NOT proved here; `hresD` is reduced to `hDR`, `hasm`, `hM`, `hN`.**

**Shape at d ≠ 4 (repair after the audit `plans/schemeaudit/AUDIT.md`).** The non-mass self-energy shape is now s_d(x) = (d+2)x − 4, with
M = ((d+2)c₀ + 4c₁)/((d+2)(d−1)) (`SETE-MARGINS-D.md` section 2). The old 3x − 2 agrees at d = 4. All finite-ε numbers below are
recomputed with the new shape, and the old values are given in brackets; no limit changed. Soft-sum identity: see `SOFT.md`.

Marks: **[P]** proved on paper here. **[A]** argued. **[N]** numerical. **[S]** taken from the study or another packet.
**[M]** missing. "ROUTE-A" is `plans/scheme/ROUTE.md`, **draft 2** (reread in full). Its lemmas are cited as A-1, A-2, A-3; "Lemma n" is always one of this file.

## 0. Result

1. `hresD` follows from `hDR`, `hasm`, `hM`, `hN`, `hN0`, with c = a1SixSetE − Σ fin f [P, section 1].
2. Given those inputs and `hmodel`, `hresM` with this c is *equivalent* to Σ a f → a1SixSetE [P]. So `hresM` cannot be
   obtained by soft logic; it needs a comparison of face sums (or of a₃ itself) that does not use (HE₆).
3. The error at fixed photon mass, O(C(λ)/Λ), is not enough for the filter `𝓝[>] 0 ×ˢ atTop`. That filter cannot be weakened: the frozen
   statement fixes δ and R before m_γ and Λ. The joint limit holds for quantities with **one density that is integrable at
   λ = 0** [P, section 2], and no separate infrared step is then needed.
4. `hresM` follows from the inputs of section 5: the family majorants, majorants for the lower-loop atoms, the identification
   of the totals, and **(DEF)**, the common limit of a defect E(u). (DEF) is new, is argued only, and is the main gap.
5. **A claim in `SETE-RESIDUAL.md` is false as stated.** Sections 5, 7a and 9b.2 pair the faces one by one, and conclude
   `a₃ = J₃ − j₁J₂ + (j₁² − j₂)F2_1` "before any limit" for the subtracted families. With the study's terms there is a defect:
   already −1 at two loops with sharp damping and the on-shell row, and 9.276·S₁ inside the f3j term C (section 4).

## 1. The two hypotheses in the Lean theorem

Notation of `tendsto_sum_a1SixSetE_of_families`. Write A = Σ a f, D = Σ dr f, F = Σ fin f, v = a1SixSetE.

**Lemma 1 [P].** Assume `hDR`, `hasm`, `hM`, `hN`, `hN0`, l ≤ 𝓝[≠] 0. Then Σ rd f → v − F along l.
*Proof.* D → v (this is `hv` in the Lean proof). Σ(dr f − rd f) → F is a finite sum. Subtract. ∎

**Lemma 2 [P].** Assume `hmodel`. Then Σ rm f → v − F if and only if A → v. *Proof.* Σ rm f = A − Σ(a f − rm f). ∎

- Existence of the limit in `hresD` is thus free. It uses `hM`, hence the value of I₁, but not (HE₆). It uses no face-by-face pairing.
- `hresM`, `hresD` together are equivalent to: `hresD`, and Σ rm f(r) − Σ rd f(ε) → 0 along p ×ˢ l.
  *Proof.* (⇐) Let c = lim Σ rd f. For given η take a neighbourhood in p ×ˢ l and fix one ε in its l-part (l is nontrivial). ∎
- So the Lean theorem could drop `hresD` and set c = v − F. That is a simplification, not a gain in content.
- **How rm f, rd f are fixed.** Take `rm f := a f − I_f(4,λ,Λ)/N₀` and `rd f := dr f − I_f(d,0,∞)/N₀`, where I_f is the interior integral
  of family f and N₀ the normalization (a₃/64, with the family constant c(d)). Then `hmodel`, `hDR` are dominated convergence and need no
  face identity. The face identities are needed only here, to evaluate Σ rm f, and only for the sum over f.

**A structural remark.** If somebody proves a₃(4,λ,Λ) → a₃(DR) jointly *without* the families, then (HE₆) follows from
`hfam`, `hasm`, `hM`; `hmodel`, `hDR` and all family majorants are superfluous. ROUTE-A's Theorem A needs three-loop majorants
itself, so this is not a shortcut at present. The form below uses the family majorants once and adds only lower-loop ones.

## 2. The infrared step: one density, integrable at λ = 0

u = (d, λ, Λ), 0 ≤ λ < Λ ≤ ∞. `R_u(a) = ∏_i (e^{−λ²a_i} − e^{−Λ²a_i})` over the photon parameters; 0 ≤ R_u ≤ 1.
Paths: **M**: (4, λ, Λ), (λ, 1/Λ) → 0 jointly. **D**: (d, 0, ∞), d → 4. **D_λ**: (d, λ, ∞).

**Definition.** A function q(u) is *admissible* if q(u) = ∫ R_u(α) q_d(α) dα, where q_d is measurable, continuous in d at 4 for a.e. α, and
|q_d| ≤ g for |d − 4| < r with ∫ g < ∞. (g does not contain λ.)

**Lemma 3 [P].** If q is admissible then q(u) → ∫ q₄ as (d, λ, 1/Λ) → (4, 0, 0), jointly, along every path. Sums and products of
admissible functions have the same property. If also ∫ g Σ_i(a_i^δ + a_i^{−δ}) < ∞ for some 0 < δ ≤ 1, then
|q(4,λ,Λ) − ∫q₄| ≤ C(λ^{2δ} + (Λ² − λ²)^{−δ}).
*Proof.* R_u → 1 pointwise in the joint limit, R_u ≤ 1, and dominated convergence applies along any sequence; the filters are countably
generated. For the rate, 1 − ∏ρ_i ≤ Σ(1 − ρ_i) and 1 − ρ_i ≤ min(1, λ²a_i) + e^{−(Λ²−λ²)a_i} ≤ (λ²a_i)^δ + C_δ((Λ²−λ²)a_i)^{−δ}. ∎
*Caveat on the D path (audit `plans/softaudit/AUDIT.md`, item C).* The lemma is applied to q(d,0,∞), so q(d,0,∞) must **be** ∫ q_d, the integral
itself. If the DR value is defined by continuation from d < 4, use the stronger form: q_d is analytic in d for complex |d − 4| ≤ r and |q_d| ≤ g there,
with g integrable. Then the integral is analytic in d, equals the continued value, and both paths give ∫q₄. This wording is the auditor's, adopted here.

- **Exchange of d → 4 and λ → 0**: for an admissible q both iterated limits and the joint one are ∫ q₄.
- This is stronger than Theorem A of ROUTE-A, whose majorant G_λ depends on λ. That theorem gives Λ → ∞ first, then λ → 0.
- If only (UV_λ) were known, the filter would have to be restricted to Λ ≥ Λ₀(λ) with C(λ)Λ₀(λ)^{−2δ} → 0. The Lean theorem and the
  frozen statement do not allow that.

**The fixed-λ error really is non-uniform for individual pieces [N]** (`joint_limit.py`, units α/4π per loop). In F1_1·F2_1 the cross
term S₁·(F2_1 − 2), S₁ ≈ 2 ln λ², is not uniformly small, while j₁F2_1 (soft part removed) is:

| Λ | λ | S₁·(F2_1 − 2) | −j₁F2_1 + 9 |
|---|---|---|---|
| 100 | 1e-8 | 0.0098 | 0.00657 |
| 100 | 1e-30 | 0.0368 | 0.00657 |
| 100 | 1e-300 | 0.2407 | 0.00657 |
| 1000 | 1e-300 | 0.00241 | 0.000103 |

**Which logarithms and poles occur.** One soft photon gives S₁ = −4J(1,2): 2/ε in DR, 2 ln λ² + o(1) in the model. Two soft photons
give S₁² and the labels (2,2), (3,1), (1,2,1), (1,1,2), (2,1,1). A mass insertion off shell gives a power of 1/λ; hence the on-shell
one-loop mass must sit inside the subtracted density. The sharp constants V♯, W♯, Q♯ (photon mass 1) have no infrared part.

## 3. The exact identity

From A-1 and A-2: a = R₂(x;y)/(1 + R₁(x;y)), exactly at every u, where R_i are the functions with the sharp UV constants
divided out and y(x) = y₁x + y₂x² + … is on shell. Put the one-loop shift inside: K_i(x) = R_i(x; y₁x). Let S = 1 + S₁x + S₂x² be **any**
series, and define J = K₂/S, 1 + j = (1 + K₁)/S. F = F2_1, F′ = ∂_yR_{2,1}.

**Lemma 4 [P; checked symbolically in `algebra.py`].**

    a₂ = J₂ − j₁F,     a₃ = J₃ − j₁a₂ − j₂F + y₂F′.

*Proof.* J/(1+j) = K₂/(1+K₁) gives the first three terms. y₂x² shifts R₂ by y₂F′x³ and 1 + R₁ only at order x³. ∎

For DR, V♯ = W♯ is used only for n ≤ 2, where ROUTE-A has it from closed forms; A-1 itself is proved for d = 4, Λ < ∞.

J₃ is here a *defined number*, not yet an integral. That R_i **is** an integral of one subtracted density is A-3, which holds only given
**(I)**: each sharp T_γ is absolutely integrable in the electron parameters at fixed photon parameters. Lemma 4 does not need A-3 or (I);
(LOW) and (DEF) below do. The choice of S only has to make j₁, j₂, J₂ admissible. We take S₁ = −4J(1,2) and
S₂ = the two-soft part of F₁ (labels above), with their UV subtractions.

**One loop, all explicit [P formulas, N limits].** With p(x) = x² + λ²(1−x), P the same with Λ, d = 4:

    F1_1 = 2∫(1−x)ln(P/p) − 4∫x(1−x²)(1/p − 1/P),   V♯₁ = ln((1+Λ²)/(1+λ²)),   S₁ = −4∫x(1/p − 1/P),
    j₁ = F1_1 − V♯₁ − S₁ → 2(−1/4 + 3/2) + 4·(1/2) = 9/2.

In massless DR, F1_1 = (3−2ε)/(ε(1−2ε)), V♯₁ = 1/ε − 1/2 + O(ε), S₁ = 2/ε (per Γ(1+ε)): the same 9/2. For DR(d, λ), j₁ − 9/2 is 8.3e-4 at
ε = 1e-4, −8.2e-4 at ε = −1e-4 (λ = 1e-20), and 8.2e-4 at (1e-4, 1e-6): jointly continuous, although F1_1 itself is about 10⁴ there.

## 4. The defect

Let I_f(u) be the interior integral of family f *as the family packet defines it*, and

    E(u) := J₃(u) − Σ_f I_f(u).

E contains only face values, that is products of integrals with at most two loops: all bare three-loop integrals cancel. **E is not zero**, for two reasons:
the study's damping e^{−Φ} differs from the sharp one, and its on-shell mass row (row M of the parent lift) is not the mass insertion but
2·(mass insertion) − (2/3)·(graph).

**Two loops, f2b, sharp damping, on-shell row M [N]** (`twoloop_defect.py`, `twoloop_defect_model.py`): a₂ = I₂ − j₁F + E₂ with

| DR, ε | E₂ | model, (λ, Λ) | E₂ |
|---|---|---|---|
| 1e-2 | −1.06729 [old −1.09141] | (1e-2, 1e3) | −0.93010 |
| 1e-3 | −1.00652 [old −1.00876] | (1e-3, 1e4) | −0.99271 |
| 1e-4 | −1.00065 [old −1.00087] | (1e-6, 1e4) | −0.99999 |

(New-shape DR values as recomputed by the audit; the model column is at d = 4 and does not depend on the shape.)

- E₂ = (one-loop constant → 3/2) × (a convergent combination → −2/3), so −1 in both schemes. The rational values are read off.
- The residual in this form is therefore −9 + E₂ = −10. ROUTE-A's −9 holds for the true mass insertion.
- The A face with sharp mass, −V♯F − (Q♯ − V♯)F2m, is reproduced with ratio 1.0 from my rows, which fixes signs and normalization
  (F2m = −∂_hF is the study's F2_1′, → −4).

**Three loops, f3j, letter C.** K = coefficient of C in f3j; N₂ = completed f2b density; W = K + 8N₂ (−8 is the raw constant of −4J·F2_2).
A, P act inside C. Scripts `f3j_B.py`, `f3j_rows.py`, `f3j_sharpA.py`, `f3j_Blim.py`.

| statement | result |
|---|---|
| ∫W = 0 (bare coefficient) | 3e-3 at ε = 0.1, against −8·A_f2b ~ 4e4 [N]; also `f3jcoef` item 4 |
| A♯(W) = 0 and P♯A♯(K) = 0, sharp mass | below 1e-22 at ε = 0.2, 0.1, 0.05, 0.0125 [N] |
| P♯(K) = 0 | ≤ 2e-5 (quadrature) [N] |
| study's terms: (1−A)(1−P)K minus (1−A)f2b, F2_2 units, DR | 9.2537 at ε = 0.01 [old shape 9.3061]; extrapolates to 9.27604 [old 9.27598] [N] |
| the same at d = 4 directly (`f3jcoef` item 5) | 23.83167 − 131/9 = 9.27611 |

So with the sharp constants, mass included, the soft term of f3j is exactly S₁ × (f2b with the same subtractions) at the d tested. With the study's
terms it is S₁ × (that + 9.276), and S₁ diverges. This confirms `f3jcoef/NOTE.md` by separate code (its polynomials K and f2b labels are
shared inputs). In DR the difference sits in A, P and PA together; the A part alone has a pole. **Only full sums may be used.**

**Why E should still have a common limit [A].** Pass from one system of subtraction operators T′ (sharp, true mass) to T (the family's).
Put Δ_γ = T_γ − T′_γ for UV letters γ. Expanding ∏(−T′_γ − Δ_γ) over forests, every term contains at least one Δ and is a product of
- (block density in the difference Δ_γ, with the T′-subtractions inside it), and
- (reduced density, with all remaining UV and soft subtractions outside it).

The leading UV parts of T_γ and T′_γ agree, so the first factor has no overall UV divergence. The second is a subtracted lower-loop density. T_C commutes with T_γ,
(checked exactly for f3j, see below; argued for the other families), so each Δ-row Y occurs as Y − T_C Y. That removes S₁ × 9.276: the same number
multiplies the infrared logarithm of the contact functions in the A, P, PA faces. For f3j T_C T_A = T_A T_C and T_C T_P = T_P T_C hold
exactly on the full numerator, as polynomials in d and the block variables (`f3j_commute.py`) [N: exact computer algebra]. Each factor is then one density times R_u, hence admissible *if it has a
majorant at λ = 0*, and Lemma 3 gives E the same limit on M and D.

**What is not covered.** (a) No factor has a majorant yet, and the step from T′ to true counterterm insertions is A-3, hence needs (I). (b) The start of the argument needs the soft sums for the sharp
system: Σ_f (terms with a soft letter) = S₁J₂ + S₂F at every u. For f3j's C this is the table above. For **f3h C₂, f3b E, f3e E** (the 12 terms
without D) it now holds exactly. Their sum is identically 0, pointwise in the hard photon parameters and for every soft structure, so they contribute
0 to E in both schemes [X, `SOFT.md`]. f3i C, the true-mass terms of f3j C and the D-nested terms are now done too: E = 0 in the scheme (H1)–(H4) (`PROOF-SOFT.md`; P-d1, P-d3 and fact (ii) by exact computation). (c) The full 11-term face sum of f3j was not evaluated in the two schemes.

**Heuristic for (b) [A].** On shell, (p̸+m)H^μ(p̸+m) sees only the two form factors of the hard part H, by Dirac algebra valid in every d. A soft
photon then gives −4J(1,2) times: 1PI hard vertex, plus 2B·F from self-energies on the inner legs, plus 2F1_1·F from the photon's end vertices.
The on-shell Ward identity B = −F1_1, valid for any photon propagator, cancels the last two. This is the pattern 8 − 4 − 4 = 0 of
SETE-RESIDUAL section 8. It is a statement about true hard parts, not about the lifted densities, so it does not close (b).

**Size of E by family.** f3a, f3c, f3d, f3f have only vertex blocks (rank 1): with e^{−Φ}, E_f is a sum of (finite block constant) × F and
(finite one-loop constant) × (subtracted f2a). The families b, e, g, h, i, j have contact rows.

**Design choice for the eight held families.** If the UV terms use e^{−(sum of photon parameters of the block)} instead of e^{−Φ}, and the mass row is the true
insertion, then E = 0 for families without soft letters and E reduces to (b) for the others. The f3j and f3c pilots use e^{−Φ}
(f3j: kernel e^{−Vx²−Wy²−Tz²}); they stay usable, at the price of their Δ-terms. Margin 1 with sharp damping, soft terms and
row M at λ = 0 is reported by ROUTE-A for all families except f3h (not tested; its C₂ must be recomputed), with small entry bounds, d = 4 only except
f3j, and no failing control yet. The true mass insertion was not tested; ROUTE-A argues that the margins carry over.

## 5. The deduction

**Theorem B [P, given the inputs].** Assume
- **(FAM)** each I_f is admissible;
- **(LOW)** j₁, J₂, j₂, y₂ are admissible (or admissible plus a defect with equal limits, as J₂ = I₂ + E₂ with row M), and F, F′ have equal limits on M and D;
- **(DEF)** E(u) has the same finite limit e* on M and D;
- **(TOT-M)** Σ a f(λ,Λ) = a₃(4,λ,Λ)/64 for 0 < λ < Λ, λ < 2m, in the unit m = 1;
- **(TOT-D)** Σ dr f(d) = a₃(d,0,∞)/64 up to a factor N(ε) → 1, for d ≠ 4 near 4, and Lemma 4 holds there.

Then, with rm f, rd f as in section 1, `hmodel`, `hDR`, `hresM`, `hresD` hold with

    c = (−j₁*a₂* − j₂*F* + y₂*F′* + e*)/64,    j₁* = 9/2, F* = 2, a₂* = −5.5066622….

*Proof.* `hmodel`, `hDR` are Lemma 3 for I_f and N(ε) → 1. By (TOT-M) and Lemma 4, 64Σ rm f = a₃ − Σ I_f = −j₁a₂ − j₂F + y₂F′ + E at (4,λ,Λ).
Lemma 3, with a₂ = J₂ − j₁F, gives the limit along `𝓝[>] 0 ×ˢ atTop`; λ < min(Λ, 2m) holds eventually. The same formula at (d,0,∞) by (TOT-D)
gives Σ rd f → the same c; N(ε) → 1 multiplies the convergent sum Σ dr f. ∎

Lemma 1 gives a check that uses no new input: c must equal a1SixSetE − Σ fin f.

**No circularity.** The inputs mention lower-loop functions, the family densities and the identification of totals. None uses (HE₆), the
limit of Σ a f, or `hM`. Two tempting steps *would* be circular: "a₃ is finite, so the coefficient of S₁ in E vanishes", and "both schemes give the
physical value, so E agrees".

## 6. Inputs and who supplies them

| input | supplied by | status |
|---|---|---|
| (FAM), with d-continuity and measurability | domination packets | f3j, f3c in progress; eight families held |
| face identity of each family, model and DR, summed over all letters | face packets | none exists; must not pair faces |
| one-soft sums for i, h, b, e | laptop session, schemeB | **done**: one-soft group proved by hand (Theorem O of `PROOF-SOFT.md`), two-soft and D-nested [X] |
| Δ-block majorants for (DEF) | nobody | **missing**: one-loop SE and vertex blocks; the 12 two-loop vertex and 2 two-loop SE blocks |
| J₂, j₁ | two-loop work in the repository in part; subtraction differs | form to be checked |
| j₂ (F₁ of f2a, f2b) and y₂ (two-loop mass shift) | **not in the plan** (`SETE-FAMILY-LIMITS.md` lists none) | margins 1 in SETE-RESIDUAL section 5 [S]; no majorant |
| F, F′ | explicit one-dimensional integrals | easy; the study's insertion −F′ tends to −4 in both schemes [N] |
| V♯ = W♯, A-2 | `scheme` | [P] at d = 4, exact algebra in DR for n ≤ 2; unrefereed |
| A-3 with **(I)** | `scheme` | A-3 is [P] only given (I); **(I) is a hypothesis**, nobody proves it |
| (TOT-M) | `FamilyFixedLink` ×10, counterterm polynomial (SETE-RESIDUAL section 2 [C]), mass scaling L13, factor 64 | open |
| (TOT-D) | `hasm` packet, DR integrals (P7), δ₁ = δ₂ in DR | open; the certificates agree with 71 counterterm graphs [C, SETE-COUNTERTERMS] |

**Massless DR.** No common domain of convergence exists for the bare integrals (UV needs Re d < 4, IR Re d > 4). (TOT-D) therefore
needs a DR functional that is linear, agrees with the convergent integral where the density is integrable, and factorizes on face terms; the
auxiliary line parameter of the ladder pilot does this. Going through λ > 0 instead is possible: by Lemma 3 the subtracted functions are continuous at λ = 0 for each d near 4.
On that path the numerators must be the **true d-dimensional traces**, since scaleless labels do not vanish at λ > 0 and V♯ = W♯ uses them. The completions of
`dcompB` are fitted to integer-dimension traces, which is the right kind.

## 7. Status of each step

| step | status |
|---|---|
| Lemmas 1, 2: `hresD` automatic, `hresM` equivalent to the conclusion | PROVED ON PAPER |
| Lemma 3: joint limit, exchange of limits, rate | PROVED ON PAPER |
| fixed-λ error insufficient; explicit non-uniform term | NUMERICAL (one-loop factors) |
| Lemma 4 | PROVED ON PAPER, from A-1, A-2 |
| j₁ → 9/2 on all paths; E₂ → −1 in both schemes | NUMERICAL |
| f3j term C: sharp exact, study's terms off by 9.276 | NUMERICAL |
| f3j: T_C commutes with T_A and T_P | exact computer algebra |
| (DEF): structure of E by change of subtraction | ARGUED |
| (b): one-soft sums of f3h, f3b, f3e | EXACT COMPUTATION (pointwise, mod p, two random d) |
| (b): f3i C, f3j C with true mass, D-nested terms | DONE: E = 0 given (H1)–(H4), fact (ii), P-d1, P-d3 (`PROOF-SOFT.md`) |
| (LOW) majorants for j₂, y₂ | MISSING (Δ-block majorants are not needed in the scheme of `PROOF-SOFT.md`, where E ≡ 0) |
| Theorem B | PROVED ON PAPER, conditional on its five inputs |

Not checked: j₂ in either scheme; y₂ at finite (λ, Λ) (ROUTE-A has the DR limit and a regulator-free d = 4 quadrature, −14.058533, which agree to 6 digits); any complete three-loop face sum.

## 8. Lemmas a Lean version would need

1. `hresD_of_hDR` (Lemma 1): a few lines from `tendsto_finsetSum`; lets the final theorem drop `hresD`.
2. `admissible_tendsto` (Lemma 3): extends `interior_limits` to a joint filter in (d, λ, Λ); plus closure under sums and products.
3. `photonReg_mem_Icc`, `photonReg_tendsto_one` for R_u with 0 ≤ λ < Λ.
4. `a3_eq_atoms` (Lemma 4): `ring`/`field_simp` on truncated series.
5. `sharp_ward` (V♯ = W♯) and `ratio_cancels` (A-1, A-2), at one and two loops.
6. One-loop atoms in closed form: j₁, S₁, V♯₁, F, F′, y₁, with joint limits.
7. Majorants for the densities of J₂, j₂, y₂ at λ = 0, d near 4.
8. For each family: total face sum = Σ (Δ-block) × (reduced subtracted density) + soft sum, as one identity per family.
9. Majorants of the Δ-blocks.
10. `soft_sum`: Σ_f soft terms = S₁J₂ + S₂F for the sharp system, d near 4 and d = 4 with regulators.
11. (TOT-M), (TOT-D), and Theorem B as the final glue.

Recommended order: 1–4 and 6 are independent of all open questions. Decide the damping of the eight held families before 8 and 9.

## 9. The one theorem needed, with its face values

### 9.1 Statement

For family f let 𝓕_f be its forest list and, for S ∈ 𝓕_f, S ≠ ∅, let `T̂_S(u) = ∫ R_u T_S(d; α) dα` be the integrated face term. On path D this is the massless DR
functional (auxiliary line parameter). T_S is built **from the family's own density**: UV letters take its leading part in the block, soft
letters take its own leading coefficient K_f along the soft direction. No lower-loop integrand is ever inserted. Put

    CT = m₁F2_2′ + m₁²F2_1″ + m₂F2_1′ − F1_1 a₂ − (F1_2 + m₁F1_1′)F2_1            (signs of the study; at most two loops)
    R(u) = Σ_f Σ_{S∈𝓕_f, S≠∅} (−1)^{|S|+1} T̂_S(u) + CT(u).

By the face identities, 64Σ rm f = R(4,λ,Λ) and 64Σ rd f = R(d,0,∞), up to the normalization N(ε) → 1.

> **Theorem R (NOT PROVED).** R(4,λ,Λ) → L along `𝓝[>] 0 ×ˢ atTop`, and R(d,0,∞) → L as d → 4, with the same
> L = −(9/2)a₂* − 2j₂* + y₂*F′* + e*.

- a₂* = −5.5066622, F′* = 4 and y₂* = −14.0585356 (last: ROUTE-A, DR limit and d = 4 quadrature). j₂* = ∫ j₂-density at d = 4. e* = lim E, a finite sum of
  products of convergent d = 4 integrals with at most two loops. **j₂* and e* have not been computed**, so L is explicit as a formula, not as a number.
- Theorem R speaks only of integrals with at most two loops. It does not mention a₃, a1SixSetE, fin f or (HE₆).
- In Lean: `hresM` with c = L/64. Then c = a1SixSetE − Σ fin f follows from the D half and Lemma 1.

### 9.2 The face values: 101 terms

| family | UV letters only | one-soft letter present | two-soft letter without a one-soft one |
|---|---|---|---|
| f3a | A B P Q AB PA QB (7) | – | – |
| f3b | A B P PA BA (5) | **E, DE** × {1,A,B,AB} (8) | D × {1,A,B,AB} (4) |
| f3c | P Q (2) | – | – |
| f3d, f3f | A P Q PA QA (5 each) | – | – |
| f3e | mirror of f3b (5) | mirror (8) | mirror (4) |
| f3g | A P Q PA QA (5) | – | D AD (2) |
| f3h | A B AB (3) | **C₂** × {1,A,B,AB}, DC₂ ADC₂ EC₂ BEC₂ (8) | D, E × {1,A,B,AB} (8) |
| f3i | A B P PA PB (5) | **C** AC BC PC PAC PBC (6) | – |
| f3j | A P PA (3) | C AC PC PAC CD ACD (6) | D AD (2) |

Totals 45 + 36 + 20 = 101; with the ten bare terms, the 111 of SETE-RESIDUAL section 9b.2.

**What is known.** (Updated: the one-soft faces of f3h, f3b, f3e are now computed; see `SOFT.md` and `SETE-MARGINS-D.md` section 3.)
- *Vertex blocks* (f3a, f3c, f3d, f3f, vertex letters elsewhere): factorized form (block constant) × (F or f2a, f2b) [S, d = 4].
- *Self-energy letters*: rank 2 or 3, with a contact function [S, d = 4]; only full sums over the letters inside are safe.
- *Two-soft*: bare coefficient 16 × label × F at random d [S].
- *f3j C group*: bare value S₁·F2_2[f2b]; nested values from K in DR exactly (`f3jcoef` item 2) and here.
- *One-soft terms:* the 12 terms of f3h, f3b, f3e without D sum to 0 exactly (`SOFT.md`). Since then f3i C, the true-mass terms of f3j C and the D-nested terms are done (`PROOF-SOFT.md`).

### 9.3 Use of K, and the difference 9.276 in both schemes

For f3j, with every operator applied to f3j's own density and T_C commuting with T_A, T_P, the 11 faces are exactly

    T_C + (T_A + T_P − T_AP)(1 − T_C) + T_D(1 − T_A)(1 − T_C).

- Only the **bare** T_C is replaced by S₁·F2_2[f2b]. The subtracted f2b value never appears.
- If one writes instead S₁ × (f2b subtracted), the error is S₁(u)·κ(u), κ → 9.276. Equality of lim κ in the two schemes is **not** enough, because S₁
  diverges: in DR κ(ε) − κ(0) ≈ −2.5ε and S₁ = 2/ε leave a finite extra ≈ −5 [old shape: +2.6ε, +5; the sign depends on the shape], with no reason for the same extra in the model. The formula above avoids this, since the
  logarithm cancels between T_γ and T_γT_C at fixed u.
- In section 4 the f2b value does occur, in the true subtraction S₁J₂. There the operators are the sharp ones, for which K and −8·f2b agree
  after integration (table of section 4: sharp mass). For the true on-shell mass insertion the same agreement is needed and was **not** checked.

### 9.4 What the large-Λ theorem gives, and whether the families are superfluous

- **It does not use finiteness of the model amplitude.** At Λ < ∞, λ > 0 everything is finite. Theorem A *proves* convergence as Λ → ∞ from
  majorants (UV_λ) and (I), by A-2, A-3 and dominated convergence. Assuming that a₃ has a limit would be circular.
- **As it stands it does not give Theorem R**: it compares totals at fixed λ, with a constant C(λ) that is not controlled as λ → 0. Theorem B does not use Theorem A.
- **If it were uniform in λ, the family *bookkeeping* would be superfluous. This should be said openly.** From a₃(4,λ,Λ) → lim a₃(d,0,∞), jointly, one gets
  Σ a f → a1SixSetE from (TOT-M), (TOT-D), `hasm`, `hM` alone. No fin f, `hmodel`, `hDR`, `hresM`, `hresD`, Theorem R or defect E is needed.
- **It is a different proof, but not yet a shorter one.** Uniformity in λ is what Lemma 3 gives from majorants at λ = 0:

| | family route (Theorem B) | direct route |
|---|---|---|
| three-loop majorants | ten, in the families' own subtraction | ten, for a J₃ with sharp damping and true mass |
| lower-loop majorants | J₂, j₂, y₂ | the same |
| soft sums, incl. the 30 open terms | needed | needed, to identify J₃ with ten densities |
| defect E and Δ-block majorants | needed | not needed |
| reuse of f3j, f3c pilots (e^{−Φ}) | direct | only after a change of damping |

- So the direct route is the family route with E = 0. It saves the Δ-block work and the per-family limits, and costs a change of damping. It would be much shorter only if somebody bounds
  a₃(4,λ,Λ) − a₃(4,λ′,Λ) uniformly in Λ without three-loop majorants; I know of no such argument.
- **Recommendation:** use the sharp damping for the eight held families if their margins stay 1 with the true mass row; test that first.

### 9.5 Proposal: drop `hresD`

Remove `hresD` and the variable c from `tendsto_sum_a1SixSetE_of_families`, and state
`hresM : Tendsto (fun r => ∑ f, rm f r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (a1SixSetE − ∑ f, fin f))`. Lemma 1 shows that nothing is lost. The disadvantage is that `hresM` then mentions the target constant,
which hides that it must be proved from Theorem R; the docstring should say so. A proposal only; no Lean was changed.

### 9.6 Independent confirmation of the f3jcoef finding

*Method.* In DR at d = 4 − 2ε, λ = 0. Common factor J(1,2) removed. A, AC and PAC are sums of Gamma-function products (30 digits). P on K is homogeneous of degree 3 in
(1/V, 1/W): the overall scale gives Γ(2ε), the subdivergence at V → 0 is subtracted and added back analytically, and the rest is a 3-dimensional Gauss–Legendre quadrature (90 points per axis).
The combination [−AC − PC + PAC](K) − [−A](f2b) equals the difference of the fully subtracted values, because the bare integrals agree and the D terms are identical.

| ε | 0.08 | 0.04 | 0.02 | 0.01 | Richardson (4 values) | `f3jcoef` at d = 4 |
|---|---|---|---|---|---|---|
| difference, F2_2 units, new shape | 9.266533 | 9.222260 | 9.237210 | 9.253679 | 9.27604 | 9.27611 |
| the same, old shape 3x − 2 | 9.757083 | 9.445320 | 9.344090 | 9.306050 | 9.27598 | |

*Agreement:* 1.3e-4, about 5 digits, the size of the extrapolation error. *Independent:* the operators, integration and extrapolation, and the route (DR sums against a d = 4 integral).
*Shared:* the f3j polynomial of `f3jdom` and the f2b labels. *Not confirmed here:* the separate mass-part numbers (−32/3, 128, 416/3) and the model statement (item 3).
