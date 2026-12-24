# Review: Lemma B (PS-v6 §8), OBLIGATIONS-EXACT v2 with obl-programs, DRSIDE / AUDIT-SHORT (round 10)

Read at a8f9a3c (git show and git archive only; no checkout, no fetch). The repo was not changed (`git status --short` is empty).
Tags: [C] verified by computation, [H] verified by hand, [S] suspected.

## Verdict

- **Lemma B holds.** Two passages need new wording. Neither changes the statement or the route.
  - (R1) Step 2 credits Step 0 with polynomial bounds in k. Step 0 does not give them. A three-line argument does.
  - (R2) Step 2 does not say in which order the integrals are taken, and the order matters.
- **Step 3 remainder: holds**, once R1 is in place. Step 2, which he6 asked about most, holds with R1 and R2.
- **OBLIGATIONS-EXACT v2, f3h: confirmed by rerun.**
  - The D letter of f3h has the same c as f3b, f3g and f3j.
  - K1 holds for D, BD, AD and ABD, on-shell and sharp parts.
  - O3 is a lower bound.
  - One wording fix: the group identities carry a factor 2 in the program that the text leaves out.
- **DRSIDE / AUDIT-SHORT: not refuted.**
  - The claim "val is needed for bare densities only, not for letters" holds.
  - So does the general statement "Σ val(ρ_k) = ∫Σρ_k when Σρ_k ∈ L¹" (Lemma E). It is a theorem about the dilation functional val on Reg.
  - At real irrational d > 4 every hypothesis it uses holds. I found no counterexample, and I explain below why the obvious attempts cannot work.

## 1. Lemma B

**Step 1 (the lift does not matter): holds [H].** ∂_α⟨P⟩ = −⟨D_eP⟩ holds at fixed parameters because ⟨·⟩ converges absolutely (Re D_e ≥ 0 at real Euclidean momenta, p = i·e). There are two boundary terms. At α = 0 the factor α^ν kills it. At α = ∞ the factor e^{−Φ} of Step 0 kills it. That second factor needs the ℓ-Gaussian to be done first; see R1.

**Step 2: holds with R1 and R2.**

- **R1 (bound for G at real k) [H].** The text says "Step 0 for the hard lines gives convergence, smoothness in k, and derivatives of at most polynomial growth". Step 0 gives only "the change of the exponent is O(|Δp|)·Y". At large |k| that kills the decay in α, so it does not give polynomial growth.
  - What is true and short: put s_e = k_e + i·e, with k real, and do the ℓ-Gaussian. Re(exponent) = J_R A⁻¹J_R − Σα_e k_e² − Φ, with J_R = −Σα_e v_e k_e. The first two terms together equal max_ℓ[−Σbℓ² − Σα_e(v_eℓ + k_e)²], which is ≤ 0.
  - Hence |integrand after ℓ| ≤ (polynomial in k, α and the entries of A⁻¹)·U^{−d/2}·e^{−Φ}. The entries of A⁻¹ are bounded because A ≥ diag(b) and b lies in a compact set.
  - The same bound holds for every k-derivative, since each one brings down a polynomial. Step 0's lower bound on Φ then makes the α-integral converge, uniformly for k in compacts and with polynomial growth in |k|.
  - On the one-loop example, Re(exponent) = −αbK/(b+α) − α²/(b+α) [H].
  - Proposed text: "For real Euclidean k the real part of the exponent after the ℓ-Gaussian is at most −Φ (the k-part is minus the minimum of a positive quadratic form), so G and its k-derivatives are bounded by polynomials in |k|, by Step 0."
- **R2 (order of integration) [H].** The formula g = ∫dβ β^{n₀−1}/Γ(n₀) ∫dk e^{−aK−βD}G(k) is **not** absolutely convergent in (β, k) jointly.
  - |e^{−βD}| = e^{−βK}, so the β-integral of the absolute value gives K^{−n₀}·Γ(n₀). With |G(0)| ≠ 0 this is ∫e^{−aK}K^{−n₀}dk, which diverges at k = 0 for 2n₀ ≥ d. That is the case n₀ = 2 at d ≈ 4.
  - The label 1/(KD²) itself is absolutely integrable at k → 0 only for d > 5, because |D|² = K² + 4(e·k)². This is the on-shell IR singularity, which the parametric density moves to a → ∞.
  - The formula therefore has to be read as an iterated integral: β outermost, then k (a Gaussian at fixed β), then α and ℓ inside. The (α, ℓ, k) Fubini at fixed β is fine by R1.
  - Proposed text: "the β-integral is taken last; at fixed β all other integrals converge absolutely (R1)".
- "G depends on K and p·k only" and "p·k = (K − D)/2": fine.

**Step 3, remainder: holds given R1 [H].**

- Split G = P_M + R_M at fixed β, inside the iterated integral. P_M is the Taylor polynomial, and R1 gives |R_M| ≤ C|k|^M(1+|k|)^{M′} globally.
- For the remainder, Tonelli applies: ∫dk e^{−aK}∫dβ β^{n₀−1}e^{−βK}|R_M|/Γ(n₀) = ∫e^{−aK}K^{−n₀}|R_M|dk < ∞ once M > 2n₀ − d.
- So the remainder term is absolutely convergent and equals its iterated form. It is O(τ^{Re d+M−2n₀}), as stated.
- The Taylor terms are label densities K^{j−1}D^{−m}, each computed as an iterated integral with β outermost. These are exactly the λ_{jm}. Polynomial labels (m ≤ 0) have no β and are higher order.
- The count is n₀ powers worse than the true one. That costs nothing, since M is free. M ≥ 2n₀ − 1 + (critical order) is enough.
- The claim that the terms with ω ≤ 0 add up to (density of h)·λ uses the second hypothesis and Step 1 (lift independence for the Taylor coefficients). Fine.

**Steps 4 and 5: hold [H].**

- Step 4 takes the leading coefficient under the integral, using Lemma F1's majorant (items 1–2).
- By (K1), lead ρ = c_C(α, b)·lead Λ_C(a, β), and c_C does not depend on (a, β). So the integral factorizes: (∫c_C dα)·(∫lead Λ_C dβ).
- Step 5 uses that the leading constant of λ is nonzero (F1, item 5: Γ(n/2)/(2Γ(n)) ≠ 0 at n = 2).
- The only implicit hypothesis is that ρ has pointwise lowest order ≥ 0 after the rows. That is the K1 hypothesis.
- For f3h the lemma applies only to the sum 1 + A + B + AB, as the text says. Single terms have more labels.

**The remark "label by label false": consistent** with my round-9 computations (fibp/cibp: equal only after the hard electron integration).

## 2. OBLIGATIONS-EXACT v2 and obl-programs

**Rerun [C].** I wrote a pure-Python stand-in for the part of python-flint the programs use (`fmpq_mpoly_ctx`: gens, constant, from_dict, to_dict, compose, derivative, arithmetic; exact Fractions). The Lean tables came from `git archive origin/he6 QED/ThreeLoopE`. Files:
- `flint.py`
- `run_cheap.sh`
- outputs in ``

| program | time, memory | result against `out/` |
|---|---|---|
| two.py (O12 f2a, f2b) | 1 s | identical |
| h.py (f3h D, BD, AD, ABD) | 18 s | identical up to printing (`x^1`, `+ -`) |
| b.py, g.py, j.py | < 1 min, ≤ 0.4 GB each | identical up to printing |
| delta.py | 0.5 GB | identical |
| soft_all.py h (O3 for f3h) | ~3 min, 0.2 GB | identical |

Not run:
- soft_all for a, b, c, d, g, j: with my shim they take more than 4 min each; I stopped them.
- i.py.
- f3h/ (sym2.cpp needs C++ headers, which this machine lacks).
- ccoef/ccoef3/ctest (nmod, mod p only; not part of the exact claims).

The README names no single program as the 12 GB one ("the largest process"). Nothing I ran exceeded 0.6 GB.

**Findings.**

1. **The D letter of f3h is exact, with the same c [C].** In the reruns, the c line of h.out is the same polynomial as in b.out, g.out and j.out (equal md5 after normalization). Its 16 terms: c = −128x³d³ + … + 2048u.
   - "c = 16F + total derivative": True; the control (−F) is False.
   - Formula (1) as a total α-derivative was checked independently in round 9 (`form1.py`).
2. **K1 for f3h: confirmed [C].**

   | letter | rerun result |
   |---|---|
   | D | weight 2 = critical; c has 16 terms (64 in the identity) |
   | BD on-shell | lowest weight 3, so c = 0 |
   | BD sharp | 9 terms, 36 in the identity |
   | AD | 8 terms |
   | ABD on-shell | 19 terms |
   | ABD sharp | 9 terms |

   - All are True, and the control "AD alone" is False.
   - Side note, not load-bearing [C]: c_BD,sharp = −64(d−2)²(d−1)(4a − (d−2)α)/(a+α)², with u = 1/(2V) and x = α/V as in h.py. Its integral with weight α·V^{−d/2} over α vanishes identically: (d+2)B(3, h−1) − 4B(2, h−1) = 0. Checked at d = 4.3, 4.5 and 4.7 (`lemmab/bds.py`). I did not check whether this is the weight of the sharp part in the density.
3. **Wording, factor 2 [C/H].**
   - The text says: "c(AD) − c(ABD, on-shell) = c(D), and c(ABD, sharp) = c(BD, sharp)".
   - The program checks 2(c[Ins_A] − c[H·Ins_AB]) = c_D − c_BD,on-shell, with c_BD,on-shell = 0, and 2·c[ABD sharp] = c[BD sharp].
   - The factor 2 comes from the soft row H₁, whose lead is 4y, against the label [3,1,0]. It is a normalization, not an error.
   - Repair: either define c(AD) := 2c[Ins_A] (and likewise for ABD) in the text, or write the factor 2.
4. **O3 [C].** soft_h agrees exactly:

   | soft face | f3h order ≥ |
   |---|---|
   | 0 | −1 (letter) |
   | 1, 2 | 2 |
   | 01, 02 | 0 (letter) |
   | 12 | 4 |
   | 012 | 1 |

   The table is stated with "≥". The program says the same: the lowest weight of N, so the leading part could still vanish.
5. **C letters are credited to the laptop session; Lemma B is marked [P] with "no second reader yet".** It now has one: this file. It holds with R1 and R2.

## 3. DRSIDE / AUDIT-SHORT at real irrational d

**Claim 1: "val is applied to bare densities only, letters are not needed": holds [H].**
- In (2), the letters cancel at fixed a, after the electron integration. That needs only that every letter's x-integral converges at fixed a (Prop. I(b), PS §8 Step 0); it does not need a val.
- val is applied once, to Σ_f Sym ρ_{b_f} + P·Sym ρ_CT. That sum is in L¹ because the right side of (2) is in L¹, by (FAM) and (L1).
- Each summand is in Reg: §1.4 gives bare labels; Theorem E′ parts 2 and 3 give the products and the projection; Lemma S gives the step to LP labels.
- No step uses an integration in a. I checked the table of §2 row by row against the sources quoted, at the level of "fixed a, after the electron integration". I found no row that integrates in a.

**Claim 2 (Lemma E): a theorem; my attempts to refute it fail, for structural reasons [H, C].**
- val is well defined and linear on Reg. If A and A′ are two lists for g, then ∫A′Ag = ∏(1−c′)∫Ag = ∏(1−c)∫A′g, because the T commute and (T − c) maps L¹ to L¹ with ∫(T−c)h = (1−c)∫h. On L¹, val is ∫.
- So Σρ_k ∈ L¹ with each ρ_k ∈ Reg gives Σ val ρ_k = val Σρ_k = ∫Σρ_k. A counterexample would need a ρ_k outside Reg, or a "continued value" different from val.
- **val = the continued value.** For label densities this is Theorem C and Lemma J. Both need only σ ≠ 0 on every row used.
  - Rows with m = 0: the `FacetFamily.zero_row` field forces μ ≥ 0 with an entry ≥ 1 (read in `QED/DimReg/FacetFamily.lean` on he6). So σ = ⟨μ, n⟩ ≥ 1 for n ≥ 1.
  - Rows with m ≠ 0: σ = ⟨μ, n⟩ − mK is irrational for irrational d, and it stays irrational under the shifts of the induction (integer shifts; d → d+2).
  - Hence c = 2^σ is real and ≠ 1 on every row.
  - The entries ≤ 0 of Lemma J never enter a dilation list directly. Lemma S first turns them into labels ≥ 1, via derivatives at x_b = 0, before §1.4 is used.
- **Lemma M** rechecked [H]:
  - (T_{μ,2} − 2^σ)g = ∫₁²(2/u)^σ T_{μ,u}g′ du/u, and ∫𝒦h = (2^σ − 1)/σ·∫h.
  - val g = −val g′/σ.
- **Lemma S** [H]: the operator ∫u^{s−1}e^{−u}T_u du has L¹ norm ≤ Γ(s) for s > 0, and it commutes with all T. s > 0 ⇔ d > 4 (Σn ≤ 8, L_pK = 2d).
- **Toy check [C]** (`lemmab/toyE.py`, d = 4 + √2/7, ε = (d−4)/2, one dilation t = 2, 30 digits):
  - val(x^{−1−ε}e^{−x}) = Γ(−ε).
  - val(x^{−1−ε}·1_{x<1}) = −1/ε.
  - The difference of the two vals equals ∫(difference) to 28 digits.
- **What would break it, and does not occur here:**
  - At rational d, σ = 0 can happen. Then c = 1 and Theorem C's step fails. The filter excludes rational d.
  - At complex d, 2^σ = 1 is possible for σ ∈ 2πiℤ/ln 2. Not used here.
  - A summand with an unregulated integer singularity (x^{−1}-type, every c forced to 1) is not in Reg. It would make Lemma E inapplicable rather than false. The `zero_row` field and coefficient positivity (`coeff_pos`, CA check of F + (Σa)U against Σx·U) exclude it for the bare densities.
- **Caveats (already in AUDIT-SHORT, confirmed):**
  - For f1 the degree row is not a facet, so the base case needs the facet rows only.
  - The filter is real irrational d in (4, 4 + r), with r from (FAM). It is nonempty and finer than 𝓝[≠] 4. (FAM) is stated in PS §8 for |d − 4| ≤ r, so it covers the filter.

## 4. Status of row 8 (ASSEMBLY-GAP-v6: (H1)–(H3), sharp letters, O12; open item "an exact version of the mod-p items")

- **Exact now, and rerun by me [C]:**
  - O2 mass rows for f3b, f3g, f3j and f3h.
  - O3 as a lower bound: f3h rerun; the other families' outputs read, not rerun.
  - O4/K1 for every listed letter of f3b, f3g, f3j and f3h. The f3i items are not rerun.
  - The D values for f3b, f3g, f3h and f3j (one c).
  - O6 for f3b. O12 for f2a and f2b.
- **Exact by my round-9 proof [C]:** the C values of f3i and f3j (bare), and the reduced graph of AC, BC of f3i.
- **Proof on paper [P], now read once [H]:**
  - These rest on Theorem 1 plus Lemma B: PC, PAC, PBC of f3i; AC, PC, PAC of f3j; E of f3b; the C sum of f3h.
  - Lemma B holds with R1 and R2. Theorem 1 itself was not re-read this round.
  - O2 rest (vertices, two-loop blocks) [P].
- **Not reproduced here:**
  - f3h/ programs (O5, O6 for f3h; C++).
  - i.py.
  - soft_all for the other six families, because my shim is too slow.
- **Row 8 therefore:** the mod-p items are replaced by exact checks. What remains is paper: Theorem 1 with Lemma B (with R1 and R2 written in), and the O2 rest. Optionally, a run of the f3h/ programs with python-flint and a C++ compiler on the laptop.
