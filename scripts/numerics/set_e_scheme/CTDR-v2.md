# CTDR, version 2 — obligation D2: CT_DR = setEBridgeCt (schemeB, 2026-12-24)

**Version 2** = version 1 with the changes of §5: the identity is now proved with d as a variable (laptop session), hct is needed only for d near 4, d ≠ 4, the remaining assumptions are listed, and the statement about what I had seen beforehand is corrected. `CTDR.md` stays as it is.

**Verdict: no mismatch, and the identity holds over Q(d).** I derived the on-shell counterterm part CT_DR(d) at (d, 0, ∞) independently. In the normalization of `hdr` it is

    CT_DR(d) = c15(d) J(I15) + c16(d) J(I16) + c18(d) J(I18),

and c15, c16 and c18 equal `setEBridgeCtNum_j / setEBridgeCtDen_j` identically as rational functions of d (sympy: difference 0, ratio 1). 

**What I had seen before the derivation (corrected).** Version 1 said that I had not read the body of `setEBridgeCt`. That was too strong. I had seen the first lines of its definition (that it is a sum over I15, I16 and I18, and a few coefficients of `Num15` and `Den15`), and a row of HE6-STATUS saying that the counterterm graphs account for the I15, I16, I18 difference with δ₁ = δ₂. The derivation used none of this. I read the full coefficient lists (`SetEBridgeSumData.lean`) and `docs/campaign/SETE-COUNTERTERMS.md` only after the symbolic result was on disk (`ctdr/ct_symbolic.out`).

No Lean, no commit. Scripts and outputs are in `plans/schemeB/ctdr/`.

## 1. Derivation

**Feynman rules.** Feynman gauge, Kira measure d^dk/(iπ^{d/2}) per loop, electron mass m = 1, massless photon. Each loop carries a = (e²/16π²)(4π)^{2−d/2}, with no further sign: an L-loop amputated vertex is a^L times the string with numerators (q̸+1)/(q²−1) and photons g/k². The same holds for Σ_L, with −iΣ the 1PI two-point function.

**Organizing identity (Z₁ = Z₂, quenched, no Z₃).** Γ_R = Z₂ · Γ_bare(m₀) with m₀ = 1 − δm. This is exact: each open-line graph has V vertices and V−1 internal electron propagators, so it carries Z₂^V · Z₂^{−(V−1)}. It contains every graph built from δ₁, δ₂ and δm insertions, so the 71 graphs need not be enumerated.

Let F_L(M) be the L-loop bare F₂(0), with internal mass M and external kinematics at m = 1, and write ′ = ∂_M at M = 1, i.e. unit insertions S → S·S. Then the a³ coefficient of Z₂F(m₀), minus F₃, is

    CT = −δ1 F2′ − δ2 F1′ + ½ δ1² F1″ + z1 (F2 − δ1 F1′) + z2 F1,

with the following on-shell conditions:
- the pole condition δm = Σ(p̸ = 1; m₀), which gives δ1 = Σ1 and δ2 = Σ2 − δ1 ∂_MΣ1;
- Z₂⁻¹ = 1 − Σ′(m₀), which gives z1 = Σ1′ and z2 = Σ2′ − δ1 ∂_MΣ1′ + Σ1′².

For Σ(p̸) = A(p²)p̸ + B(p²) this means Σ(1) = tr[(P̸+1)Σ]/4 and Σ′ = A + 2A′ + 2B′ = tr[(P̸+1) p·∂_pΣ]/4. Here p·∂_p acts as S → −S P̸ S on each electron line.

**F₂ projector (own derivation).** Take p = P − q/2 and p′ = P + q/2. Define:
- Φ[Γ] = Π^{αβ} ∂_{q^β} tr[(p̸+1)[γ_μ, γ_α](p̸′+1)Γ^μ] at q = 0, with Π = g − PP;
- Ψ[Γ] = tr[(P̸+1)γ_μ(P̸+1)Γ^μ] at q = 0.

On the on-shell structures γ^μ, P^μ and q^μ, computed by the script `proj.py`:
- Φ gives 8(d−1)², 8(d−1) and 0;
- Ψ gives 8, 8 and 0.

Hence F₂ = [Φ − (d−1)²Ψ] / (8(d−1)(d−2)) =: X/(8(d−1)(d−2)). The q-derivative is an insertion ±½ S γ_β S on the lines after or before the external vertex.

**Normalization.** a_e = (4π²/e²)³ F₂ = (4π)^{3(2−d/2)} · CT_X / (512(d−1)(d−2)), with CT_X := 8(d−1)(d−2) · CT. This is the form of `hdr` with:
- N₀ = (4π)^{3ε};
- dr_f = setEConst(d)(V_f + ct_f), where setEConst carries both the 1/(512(d−1)(d−2)) and the (4π)^{3(2−d/2)};
- Σ ct_f = CT_X.

The factor 8(d−1)(d−2) that the laptop found missing in TOT-D is present here: it is what turns CT into CT_X.

**Graphs.** I generated them from vertex positions:
- one-loop vertex and self-energy;
- the six quenched two-loop vertex graphs (1PI by the cut test; the seventh two-loop graph is the vacuum-polarization graph, which is not in this set);
- the rainbow and crossed self-energies.

The Dirac algebra is d-dimensional with tr 1 = 4 (`alg.py`). Everything lies in the family A1 = k1², A2 = k2², A3 = D₁, A4 = D₂, A5 = D₁₂ at P² = 1. The projections are symbolic in d (`proj_all.py` → `proj_all.out`).

**Reduction.** My own Laporta solver (`ibp.py`) runs in exact arithmetic at fixed rational d. Scaleless sectors are found by the Lee–Pomeransky polytope dimension. The masters are T = I(0,1), T², S_m00 = I(1,1,0,0,1) and S_mmm = I(0,0,1,1,1). The dotted S_mmm reduces at p² = 1. The results are stable when the seeds are enlarged (`ct_at_d_big.py`, checked at d = 37/10 only).

The f3c labels factorize after shifting loop momenta:
- I15 = [D5..D8] = T·S_mmm;
- I16 = [D2, D3, D6, D7] = T·S_m00;
- I18 = [D4, D7, D8] = T³.

**One-loop checks.**
- δ1 = (d−1)(d−2)/(2(d−3)) T. This is the on-shell DR value Γ(ε)(3−2ε)/(1−2ε).
- z1 = −δ1.
- F1 = (4−d)(5−d)(d−2)/(2(d−3)) T. This is the closed form of `OneLoopBridge` (limit 2 = α/2π in units of a).

## 2. Result and comparison

I ran 48 rational values d = 37/10 + k/13 (`run_many.py` → `ct_many.out`). Rational reconstruction (`recon.py` → `ct_symbolic.out`) needs 14, 16 and 23 parameters and is confirmed on all 48 points:

    c15 = −(d−2)²(d−1)(23d⁷ − 735d⁶ + 9414d⁵ − 63631d⁴ + 247223d³ − 555110d² + 669792d − 336256) / (2(d−4)²(d−3))
    c16 =  (d−2)²(d−1)(14d⁸ − 489d⁷ + … + 1093760) / ((d−5)(d−4)(d−3)²)
    c18 = −(d−2)³(d−1)(14d¹¹ − 601d¹⁰ + … − 58465632) / (4(d−5)²(d−4)²(d−3)³)

The full polynomials are in `ct_symbolic.out`. `compare.py` reads the coefficient lists of `setEBridgeCtNum15/16/18` and `Den15/16/18`. `Poly.eval` is Horner with the lowest coefficient first. Mine − Lean = 0 for all three.

**The identity over Q(d).** Version 1 had only a reconstruction from 48 exact points, without a degree bound. The laptop session has closed this. Their program `drsplit/ctsym.py` (branch `set-e-study-scripts`, 1bf9c1a) has its own IBP generator and its own solver, and it eliminates with d as a variable. It starts from my projected integrands `ctdr/proj_all.out` and uses the combination CT of §1. For I15, I16 and I18 the difference to `setEBridgeCtNum_j/Den_j` is 0 in Q(d), and a control with the factor 1.0001 fails. I read the program and reran it: same result (`ctdr/laptop_ctsym.out`, 959 equations, 11 s).
- *Exceptional d.* The factors in the denominators of all reduction rules are d, d ± 2, d − 3, …, d − 7 and 2d − 7. So near d = 4 the only exceptional value is d = 4 itself. The identity of the values therefore holds for 0 < |d − 4| < 1/2.
- *What Lean needs.* hct is an equality for d near 4, d ≠ 4 only (ε → 0, ε ≠ 0).

**Remaining assumptions.**
1. *The projected integrands* `proj_all.out` are input for both derivations. The laptop session tested them with explicit gamma matrices, random complex momenta and numerical derivatives at d = 4, 6, 8 (`drsplit/trace_check.py`; my rerun: `ctdr/laptop_trace_check.out`). All 11 objects agree at d = 4, relative differences at most 2·10⁻⁷. At d = 6 all but X2p, and at d = 8 all but X2 and X2p, were tested, with differences at most 2·10⁻⁵ (X1pp at d = 6, a second numerical derivative) [N].
2. *The rules of DR* for these integrals: F1–F5 of §3.
3. *Z₁ = Z₂*, used in Γ_R = Z₂·Γ_bare(m₀).

**Afterwards I read SETE-COUNTERTERMS.md.** It sums the 71 graphs class by class with on-shell δ's (six rational d). My route is different: the multiplicative Z₂F(m₀) identity, my own projector, my own IBP. It needs no class multiplicities and no V1x/V2x certificates. The two agree. Both use δ₁ = δ₂ as an input.

## 3. Facts on lower-loop integrals used

| # | fact (in d, DR, massless photon) | in Lean? |
|---|---|---|
| F1 | Scaleless integrals vanish (sectors by polytope dimension) | Only as hypotheses `ZeroSectors` of the families. No DR theorem for these families. |
| F2 | Loop-momentum shift and factorization: I15 = T·S_mmm, I16 = T·S_m00, I18 = T³, and {A3,A5}, {A4,A5} = T² | Not as DR identities. Parametric links for the physical values exist: `setDMasterI16/I18_eq_f3cNormalized` (`SetEMastersPhysicalShared.lean`, conditional on `F3cIsUnitValue`) and `val8_sdM18_eq_tadpole`, `val8_sdM16_eq_tadpole_bubble` (set d). |
| F3 | One-loop on-shell IBP: I(a,b) ∝ T, for example I(1,1) = (d−2)/(2(d−3)) T | One-loop reduction to the tadpole is proved for the projected vertex (`OneLoopBridge.pauliDRFamily_eq_tadpole`). For general (a,b), only the f1a certificates, conditional on `IBPHolds`. |
| F4 | Two-loop on-shell IBP at p² = 1, three masters (T², S_m00, S_mmm), dotted S_mmm reducible | Only the certificates `SetECertF2a*/F2b*`, conditional on IBP hypotheses. |
| F5 | Differentiation under the integral in p and M, and the covariant q-expansion (projector) | No. P10 has the d = 4 integrand identities (`SetECtNum*`) and the exchange of projection and integral at fixed photon mass, not in DR. |
| F6 | Values of T, S_m00 and S_mmm | Not used: the comparison is at the level of masters. |

What remains open for D2 in Lean is that `ct ε` must be shown to be this counterterm sum in DR, via F1–F5. The algebra itself (the coefficients) now has two independent offline derivations.

## 5. Changes against version 1

| # | change | where | asked by |
|---|---|---|---|
| 1 | identity over Q(d), by the laptop session's own reduction; the caveat on the reconstruction is removed | verdict, §2 | laptop, coordinator |
| 2 | hct only for d near 4, d ≠ 4; list of exceptional d | §2 | laptop |
| 3 | list of remaining assumptions | §2 | laptop |
| 4 | the statement on what I had seen before the derivation corrected | verdict | own correction |
| 5 | `compare.py` output saved in `ctdr/compare.out` | §2 | own correction |
