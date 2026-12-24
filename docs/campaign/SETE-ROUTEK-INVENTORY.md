# (HE6) track B: inventory for route K (decision D-67)

Written 2026-12-23 on branch `he6-trackb` (base `9238001`). This is a document packet. No Lean was
added and nothing was built. **(HE₆) is OPEN.** The Lean block in section 4 is a draft and has not
been elaborated.

Marks: **[F]** found in the repository (names checked by grep); **[C]** computed or checked for this
document, outside Lean; **[P]** proposal; **[Q]** open question. Unmarked statements in the tables of
section 3 are [F], except the UV subgraphs and counterterm graphs, which are [C].

Scripts for the [C] items are in `/home/darren/Scott/QED-he6/plans/trackb/` (not in the repository):
`routing_check.py`, `labels.py`, `trace_check.py`, `subgraphs.py`, `ctgraphs.py`, `parents.py`,
`gen_families.py`. The offline notes that the decisions cite (`SETE-OUTLOOK.md`, `sete-notes/`,
`setecert/`, `sete_coeffs.json`) are not on this machine, so nothing here rests on them.

## 1. Main findings

1. [F] The certificates of the ten families are not connected to `setECombination`. No theorem uses
   `f3a`, `f3g`, `f3h` or `f3i` reductions; `f3b` and `f3d` are used only by their mirrors; only
   `f3c` and `f3j` have a change of basis to the LR96 masters. The F1a, F2a, F2b pieces are unused.
2. [C] At d = 4 the trace sum of each family equals 1/48 of its certificate target plus its scaleless
   remainder (all ten, floating point). [F] No Lean theorem states this.
3. [F] There is no enumeration of the set (e) contractions (nothing like `repsC`, `exists_rep_setC`,
   `sum_setC`). [C] There are 122 classes: 50 diagrams, 71 counterterm graphs, 1 tree.
4. [F] There are no concrete dimensionally regularized integrals for the family topologies satisfying
   `IBPHolds`, `ZeroSectors` and the symmetry entries. Route K's "DR limit" needs them.
5. [F] `QED.ThreeLoopE.a1SixSetE` (assembly) and `QED.ThreeLoop.a1SixSetE` (frozen) are two
   definitions with no equality lemma.
6. [P] The family export (section 4) can have the same shape as the set (d) link input
   (`CovFamily` plus the canonical Pauli limit). It then does not mention how the merged integrand
   is subtracted, so it survives D-67's fallbacks.

## 2. Common material

### 2.1 Target and the set (d) model

[F] Frozen goal: `QED.ThreeLoop.isFormFactorPair_vertexSetE_pauli_limit`
(`QED/Frozen/ThreeLoop/VertexSetEPauliLimit.lean`, `DRAFT_SORRY`). The reduction is
`QED.ChainProof.SetERegLink.isFormFactorPair_vertexSetE_pauli_limit_of_links`
(`QED/ChainProof/SetERegLink.lean`). It takes `FixedLinkE P₀ a`, the limit
`a mγ Λ → QED.ThreeLoop.a1SixSetE` along `𝓝[>] 0 ×ˢ atTop`, `P₀.e ≠ 0` and `0 < P₀.m`.
`a` depends on `(mγ, Λ)` only, not on the flavour masses `M₁`, `M₂`.
The selection is `fun C _ => IsOnePI C ∧ IsOpenLineOnly C` at order 7 with data
`noLoopRemainder D s`.

[F] How set (d) does the same (the model to copy):

| Step | Declaration | File (under `QED/ChainProof/`) |
| --- | --- | --- |
| Fixed link from a covariant limit family and its Pauli limit | `SetDPauli.fixedLink_setD_of_tendsto` | `SetDPauliFixed.lean` |
| The limits form a `CovFamily` | `SetDCov.covFamily_setDVertexLimit` | `SetDCov.lean` |
| Soft-derivative form of the limit | `SetDWard.setDVertexLimit_eq_derivative` | `SetDWardVertexLimit.lean` |
| Pauli limit from that form | `tendsto_pauliAtCanonical_of_derivative` | `SetDPauliDerivative.lean` |
| Fixed-regulator value | `SetDPauli.sdPauliValue` | `SetDPauliValue.lean` |
| Photon-regulator limit (m_γ → 0, Λ → ∞) | `SetDPauli.tendsto_sdPauliFlavour` | `SetDPhotonLim.lean` |
| Regulator-fermion limit | `SetDPauli.regLimitPV_sdPauliValue` | `SetDDecay.lean` (not ours) |
| Model integral equals the merged DR integrand | `SetDModel.ainf_one_eq_merged` | `SetDModelFinal.lean` |

[F] Mirror symmetry is generic: `GradedMirror.chargeConj_familyVertex` needs only that the selection
is closed under `ccC` and implies `IsOnePI`. The Pauli conclusion is
`CovFamily.formFactor_pauli_of_tendsto` (`SetAPauliLinkGen.lean`). [F] Set (e) vertices also have a
zeroth-order term, so set (d)'s derivative lemma does not apply. The replacement is
`SetEJet.tendsto_pauliAtCanonical_of_jet_of_weight_zero` with value `SetEJet.jetPauliValue`
(`SetEJet.lean`, no consumers yet).

[F] Energy-first integrability at ε > 0 for every order-7 open-line graded contraction is proved:
`QED.ChainProof.SetELink.jointEnergyFirstIntegrable_openLine_graded` (`SetELinkIntegrable.lean`).

### 2.2 Ten families and fifty diagrams

[C] Six points on the electron line have 15 pairings; exactly 10 are one-particle irreducible, and
they are the ten rows of `seTracePhotonOrder` (`QED/ThreeLoopE/SetETraceKinematics.lean`). Each has
five electron segments, one for the external photon: 10 × 5 = **50**. Reversing the line maps
a↔a, b↔e, c↔c, d↔f, g↔g, h↔h, i↔i, j↔j (segment j to 6−j). [F] The pairs b/e and d/f are the ones
the certificates reuse (`f3eSigma`, `f3fSigma`).

| fam | pairing (vertices 1..6) | diagrams | mirror | masters | target labels | LR bridge |
| --- | --- | --- | --- | --- | --- | --- |
| a (0) | 13 25 46 | 5 | self | 10 | 2725 | none |
| b (1) | 13 26 45 | 5 | e | 7 | 788 | none |
| c (2) | 14 25 36 | 5 | self | 46 | 3710 | `f3c_bridge_of_den` |
| d (3) | 14 26 35 | 5 | f | 15 | 2657 | none |
| e (4) | 15 23 46 | 5 | b | 7 (= b) | 788 | none |
| f (5) | 15 24 36 | 5 | d | 15 (= d) | 2657 | none |
| g (6) | 15 26 34 | 5 | self | 7 | 882 | none |
| h (7) | 16 23 45 | 5 | self | 4 | 219 | none |
| i (8) | 16 24 35 | 5 | self | 9 | 1103 | none |
| j (9) | 16 25 34 | 5 | self | 4 | 348 | `f3j_bridge_of_den` |
| total | | **50** | | | | |

### 2.3 Routing and certificate conventions

[F] Trace side: momenta in the order (k1, k2, k3, p), mostly-plus metric, rest frame p = (1,0,0,0),
m = 1; `seTraceMomentumCoeffs`, `seTraceMassSq`, `seTraceDen fam k₁ k₂ k₃ i`. Certificate side:
`QED.Algebra.IBPCert.Family` with nine denominators, Kira Minkowski conventions, m = 1, p² = 1; the
index vector ν stands for ∫ ∏ D_a^(−ν_a). The map is D(model) = −D(Kira): `seTraceEvalKiraLabel`,
`seTraceEvalKiraLabel_eq` (`SetETraceLabels.lean`). [C] For all ten families the trace denominators
match the `quad` and `const` fields of the family file, and the segment momenta match
`p − (open photon momenta)`. [F] Reductions have the form
`Σ_t c_t(d) · I(label_t) d = Σ_m (n_m(d)/q(d)) · I(M_m) d` for values `I` satisfying the listed
hypotheses, at every d with q(d) ≠ 0. [F] The target is the projection `Y − (d−1)² T₁`.

### 2.4 Projected numerators (D-60)

[F] d = 4: `seCovNumerator`, `seCovDenominator`, `seCovPauliValue` = (Y − 9 T₁)/48
(`QED/ThreeLoopE/SetETraceNumerator.lean`, namespace `QED.ThreeLoopE.SetETrace`), with
`seCovDenominator_ne_zero`. There is one numerator per (family, insertion).
`seCovNumerator` has no consumer.

[C] `trace_check.py` evaluates, at two random complex momentum points per family,
`Σ_j seCovNumerator fam j / seCovDenominator fam j` against the Kira-label evaluation at d = 4 of
`f3xTarget` plus `f3xScalelessRemainder`: the ratio is 1/48 to about 1e-13 for all ten. This checks
the statement of packet P4; it is not a proof.

[F] Two links are missing, not one. No theorem connects `seCovNumerator` to the Wick model (the
contraction values of the diagrams), and none connects its trace sum to the certificate target. The
first is lemma L15, the second packet P4. For set (d) the model side is in
`QED/ChainProof/SetDWard*.lean` and `SetDWordTrace*.lean`.

[F] The d-dimensional projector exists: `QED.DimReg.TwoLoopBridgeTrace.pauliProjA`, `pauliProjB`,
`pauliMat_eq_pauliProj`, `pauliProj_annihilates_F₁`, `pauliProj_normalization`
(`QED/DimReg/TwoLoopBridgeTraceX.lean`). No named d-dimensional numerator exists for any family.

[F] Normalization: the docstring of `QED/ThreeLoopE/SetEBridge.lean` says the bridge coefficients
are the family's part before the factor `1/(512 (d−1)(d−2))` of F₂ and before the sum over families
and counterterms. [Q] No Lean statement fixes this factor, the loop measure or the sign; lemma L7 has to.

### 2.5 Counterterms, order-7 classes, UV structure

[F] `noLoopRemainder D s` (`QED/Frozen/ThreeLoop/NoLoopRemainder.lean`) is `D` with level-1 data
`(d₁ f 1 − s.1, d₂ f 1 − s.2.1, dm f 1 − s.2.2)`. Level k is the coefficient of e^(2(k+1)).

[C] The order-7 graphs selected by `IsOnePI ∧ IsOpenLineOnly` (G = `gaugeCt`, F = `fermionCt`,
digit = level):

| counterterm vertices | loops | classes | value used | certificate piece [P, inferred from names and targets] |
| --- | --- | --- | --- | --- |
| none | 3 | 50 | | f3a..f3j |
| G0 | 2 | 30 | `D.d₁ f 0` | `f2a`/`f2b` `V0` |
| F0 | 2 | 24 | `D.d₂ f 0`, `D.dm f 0` | `f2a`/`f2b` `V0` (δ2), `V1` (δm) |
| G0 G0, G0 F0, F0 F0 | 1 | 3 + 6 + 3 | level 0 | `f1a` `V0`, `V1`, `V2` |
| G1 | 1 | 3 | `D.d₁ f 1 − s.1` | `f1a` `V0` |
| F1 | 1 | 2 | `D.d₂ f 1 − s.2.1`, `D.dm f 1 − s.2.2` | `f1a` `V0`, `V1` |
| G2 (tree) | 0 | 1 | `D.d₁ f 2` | none: F₁ only |

Total 122 = 50 + 71 + 1. A two-loop skeleton is "crossed" (F2a) or "rainbow" (F2b).

[F] Existing pieces (`QED/ThreeLoopE/SetECertF1a*.lean`, `SetECertF2a*.lean`, `SetECertF2b*.lean`):
F1a has `S0 S1 V0p V0t V1p V1t V2p V2t`; F2a and F2b have `S0 V0p V0t V1p V1t`. `p` is
`Y − (d−1)² T₁`, `t` is `T₁ = 8 F₁`, `S` is twice the self-energy projection. [Q] No Lean declaration
says which counterterm graph or counterterm value each piece computes, or with which multiplier.

[F] Level data: level 0 `QED.GradedProof.existsUnique_withLevel_zero'`; level 1
`QED.Graded.existsUnique_withLevel_one` (`QED/Provider/Graded/ExistsUniqueWithLevelOne.lean`), with
affine conditions `QED.GradedProof.GEx2.isOnShellAt_two_iff` and, for a selected subset,
`QED.ChainProof.SetCLink.isOnShellSelAt_two_iff`, `isChargeNormalizedSelAt_two_iff`. These
characterize the values as limits; they are not explicit parametric integrals.

UV rule [C]: for a vertex diagram, the proper UV subgraphs are contiguous 1PI blocks of the
self-energy. A closed block is a self-energy subgraph, or a vertex subgraph when it holds the external
photon. A block with one open photon is a vertex subgraph when the external photon is outside it,
and is power-counting finite when it is inside.

### 2.6 One parent per graph, except G1 and F1

[C] `parents.py` replaces each counterterm vertex by all gauge subgraphs of the matching type. Each
graph with only level-0 vertices (66 classes) arises from exactly one of the 50 diagrams, so it has
a canonical family. Each G1 graph arises from 6 diagrams (the six quenched two-loop vertex graphs)
and each F1 graph from 2 (rainbow and crossed self-energy). [P] So the level-1 numbers must be split
by inner topology into family shares `δ f` with `Σ_f δ f` equal to the no-loop remainder, the inner
level-0 counterterms going with their parent topology. This split does not exist in Lean.

### 2.7 Generic layers that exist

[F] Wick rotation and L-loop parametrization: `QED/Integration/` (`LoopWick*`, `LoopParam*`,
`ThreeLoopRotation.lean`). Lee-Pomeransky: `QED/DimReg/LPCont.lean`, `LPAnnihilator.lean`,
`LPLiftOrthant.lean` (`orthant_gamma_step`), `LPLiftRadial.lean`. Two-loop pilot for the subtraction
pattern: `QED/DimReg/LadderBridge*.lean` (3572 lines): `ladderLabelCombination_eq_integral_ladderRemainder`,
`exists_ladderRemainder_dom`, `tendsto_ladderLabelCombination`, `delta1DR`; its model side is in
`QED/TwoLoop/` (`ladderUnit_value`).

## 3. Per family

Common to all: the certificate masses are m = 1; "labels" are index vectors with polynomial
coefficients in d; the master coefficients are too long to copy and are cited by name. Line counts are
from `wc -l`. G0, F0, G1, F1 mean the counterterm vertices of section 2.5: G0 = `D.d₁ f 0`;
F0 = `D.d₂ f 0`, `D.dm f 0`; G1 = `D.d₁ f 1 − s.1`; F1 = `D.d₂ f 1 − s.2.1`, `D.dm f 1 − s.2.2`.
Glue lemmas L1-L14 are in section 5 and packets P1-P10 in section 6.

### 3.1 f3a  (`fam = 0`)

**1. Topology.** Photons join the six line vertices as (1,3), (2,5), (4,6) (`seTracePhotonOrder 0` = 0,1,0,2,1,2). Five diagrams: external photon on electron segment j = 1..5. Self-mirror: insertion j and insertion 6-j are reflection partners (3 orbits).

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k2`, `p-k2-k3`, `p-k3`; in denominator indices D4, D5, D6, D7, D8. D1..D3 are the photons k1², k2², k3². No repeated line. Numerator-only denominators: D9 = `(k1+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3a` (`QED/ThreeLoopE/SetECertF3aFamily.lean`), 18 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 0 j` / `seCovDenominator 0 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3aScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderABC.lean`, 91 labels) with `f3aScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3aTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3aTarget`: 2725 labels, indices in [-3, 2], numerator rank at most 3. Theorem `f3a_reduction_of_den` (`QED/ThreeLoopE/SetECertF3a.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 14 symmetry entries `f3aSyms`, 6 numerator relations `f3aRels`. 10 masters `f3aMasters`; coefficients are their numerators over `f3aDen` (degree 28 in d).
Master index vectors: `[0,0,0,1,0,1,0,1,0]` `[1,1,0,0,1,0,0,1,0]` `[0,0,0,1,1,1,0,1,0]` `[1,0,1,0,1,0,1,0,0]` `[1,1,1,0,1,0,1,0,0]` `[0,0,1,1,1,0,1,0,0]` `[1,1,1,1,1,0,1,0,0]` `[0,0,0,1,1,0,1,1,0]` `[1,0,1,1,1,0,1,1,0]` `[0,0,0,1,1,1,1,1,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [1,3] 1-loop vertex for j in [3, 4, 5]; [1,5] 2-loop vertex for j in [5]; [2,6] 2-loop vertex for j in [1]; [4,6] 1-loop vertex for j in [1, 2, 3].
Counterterm graphs whose parent diagrams are in this family: G0 on crossed skeleton: 6; G0+G0 on 1loop skeleton: 1; G1 on 1loop skeleton: 2. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: no proper closed block; vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (34532 lines, 61 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 0 j` (L15).
- d = 4 trace identity for `fam = 0` against `f3aTarget` (2725 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3aTarget` (no size basis).
- DR integrals for family f3a satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3aMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 10).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 0` (size: unknown until the pilot, D-67).

### 3.2 f3b  (`fam = 1`)

**1. Topology.** Photons join the six line vertices as (1,3), (2,6), (4,5) (`seTracePhotonOrder 1` = 0,1,0,2,2,1). Five diagrams: external photon on electron segment j = 1..5. Mirror family f3e: its insertion 6-j is the reflection of insertion j here.

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k2`, `p-k2-k3`, `p-k2`; in denominator indices D4, D5, D6, D7, D6. D1..D3 are the photons k1², k2², k3². Repeated (squared) lines: D6. Numerator-only denominators: D8 = `(k1+k3)^2`, D9 = `(k2+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3b` (`QED/ThreeLoopE/SetECertF3bFamily.lean`), 20 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 1 j` / `seCovDenominator 1 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3bScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderABC.lean`, 115 labels) with `f3bScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3bTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3bTarget`: 788 labels, indices in [-2, 3], numerator rank at most 2. Theorem `f3b_reduction_of_den` (`QED/ThreeLoopE/SetECertF3b.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 5 symmetry entries `f3bSyms`. 7 masters `f3bMasters`; coefficients are their numerators over `f3bDen` (degree 19 in d).
Master index vectors: `[0,1,1,1,0,0,1,0,0]` `[0,0,0,1,0,1,1,0,0]` `[1,0,1,0,1,0,1,0,0]` `[1,1,1,0,1,0,1,0,0]` `[0,0,1,1,1,0,1,0,0]` `[1,1,1,1,1,0,1,0,0]` `[0,0,0,1,1,1,1,0,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [1,3] 1-loop vertex for j in [3, 4, 5]; [2,6] 2-loop vertex for j in [1]; [4,5] 1-loop: self-energy for j in [1, 2, 3, 5], vertex (holds the external photon) for j in [4].
Counterterm graphs whose parent diagrams are in this family: F0 on crossed skeleton: 4; F0+G0 on 1loop skeleton: 2; G0 on crossed skeleton: 1; G0 on rainbow skeleton: 3; G0+G0 on 1loop skeleton: 1; G1 on 1loop skeleton: 1. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: closed blocks [4,5]; has F0/F1 (on-shell mass and wave-function) and vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (12535 lines, 20 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 1 j` (L15).
- d = 4 trace identity for `fam = 1` against `f3bTarget` (788 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3bTarget` (no size basis).
- DR integrals for family f3b satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3bMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 7).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 1` (size: unknown until the pilot, D-67).

### 3.3 f3c  (`fam = 2`)

**1. Topology.** Photons join the six line vertices as (1,4), (2,5), (3,6) (`seTracePhotonOrder 2` = 0,1,2,0,1,2). Five diagrams: external photon on electron segment j = 1..5. Self-mirror: insertion j and insertion 6-j are reflection partners (3 orbits).

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1-k2-k3`, `p-k2-k3`, `p-k3`; in denominator indices D4, D5, D6, D7, D8. D1..D3 are the photons k1², k2², k3². No repeated line. Numerator-only denominators: D9 = `(k1+k2)^2`. Family `QED.ThreeLoopE.SetECert.f3c` (`QED/ThreeLoopE/SetECertF3cFamily.lean`), 16 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 2 j` / `seCovDenominator 2 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3cScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderABC.lean`, 79 labels) with `f3cScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3cTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3cTarget`: 3710 labels, indices in [-4, 2], numerator rank at most 4. Theorem `f3c_reduction_of_den` (`QED/ThreeLoopE/SetECertF3c.lean`), hypotheses `IBPHolds`, `ZeroSectors`. 46 masters `f3cMasters`; coefficients are their numerators over `f3cDen` (degree 42 in d).
The 46 index vectors are the first components of `f3cMasters`. LR basis: `f3c_bridge_of_den` (`QED/ThreeLoopE/SetEBridge.lean`), coefficients `f3cBridgeLR`, `f3cBridgeI1` over `f3cBridgeDen` on I1..I18 (I11 absent).

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [1,5] 2-loop vertex for j in [5]; [2,6] 2-loop vertex for j in [1].
Counterterm graphs whose parent diagrams are in this family: G1 on 1loop skeleton: 2. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: no proper closed block; vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (94874 lines, 107 files), numerator definitions, scaleless remainder, LR bridge (`SetEBridge*.lean` other than F3j, 18166 lines). Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 2 j` (L15).
- d = 4 trace identity for `fam = 2` against `f3cTarget` (3710 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3cTarget` (no size basis).
- DR integrals for family f3c satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- normalization of `f3cBridgeLR` against `setECoeffI*` in the assembly identity (part of L7).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 2` (size: unknown until the pilot, D-67).

### 3.4 f3d  (`fam = 3`)

**1. Topology.** Photons join the six line vertices as (1,4), (2,6), (3,5) (`seTracePhotonOrder 3` = 0,1,2,0,2,1). Five diagrams: external photon on electron segment j = 1..5. Mirror family f3f: its insertion 6-j is the reflection of insertion j here.

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1-k2-k3`, `p-k2-k3`, `p-k2`; in denominator indices D4, D5, D6, D7, D8. D1..D3 are the photons k1², k2², k3². No repeated line. Numerator-only denominators: D9 = `(k2+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3d` (`QED/ThreeLoopE/SetECertF3dFamily.lean`), 17 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 3 j` / `seCovDenominator 3 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3dScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`, 52 labels) with `f3dScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3dTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3dTarget`: 2657 labels, indices in [-3, 2], numerator rank at most 3. Theorem `f3d_reduction_of_den` (`QED/ThreeLoopE/SetECertF3d.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 21 symmetry entries `f3dSyms`. 15 masters `f3dMasters`; coefficients are their numerators over `f3dDen` (degree 36 in d).
Master index vectors: `[0,1,1,1,0,0,1,0,0]` `[0,0,0,1,0,0,1,1,0]` `[1,0,1,0,1,0,1,0,0]` `[1,1,1,0,1,0,1,0,0]` `[0,0,1,1,1,0,1,0,0]` `[1,1,1,1,1,0,1,0,0]` `[0,0,0,1,1,0,1,1,0]` `[1,1,1,0,0,1,0,0,0]` `[1,1,1,1,0,1,0,1,0]` `[0,1,1,1,0,1,1,0,0]` `[0,1,1,1,0,1,1,1,0]` `[1,1,1,0,1,1,1,0,0]` `[0,1,1,1,1,1,1,0,0]` `[0,0,0,0,1,1,1,1,0]` `[0,0,0,1,1,1,1,1,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [1,5] 2-loop vertex for j in [5]; [2,6] 2-loop vertex for j in [1]; [3,5] 1-loop vertex for j in [1, 2, 5].
Counterterm graphs whose parent diagrams are in this family: G0 on crossed skeleton: 3; G1 on 1loop skeleton: 2. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: no proper closed block; vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (77479 lines, 94 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 3 j` (L15).
- d = 4 trace identity for `fam = 3` against `f3dTarget` (2657 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3dTarget` (no size basis).
- DR integrals for family f3d satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3dMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 15).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 3` (size: unknown until the pilot, D-67).

### 3.5 f3e  (`fam = 4`)

**1. Topology.** Photons join the six line vertices as (1,5), (2,3), (4,6) (`seTracePhotonOrder 4` = 0,1,1,2,0,2). Five diagrams: external photon on electron segment j = 1..5. Mirror family f3b: its insertion 6-j is the reflection of insertion j here.

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1`, `p-k1-k3`, `p-k3`; in denominator indices D4, D5, D4, D6, D7. D1..D3 are the photons k1², k2², k3². Repeated (squared) lines: D4. Numerator-only denominators: D8 = `(k1+k2)^2`, D9 = `(k2+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3e` (`QED/ThreeLoopE/SetECertF3eFamily.lean`), 20 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 4 j` / `seCovDenominator 4 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3eScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`, 115 labels) with `f3eScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3eTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3eTarget`, `f3eMasters` are the relabelled `f3b` data (`f3eSigma`, `f3eTarget_map`, `f3eMasters_map`; `QED/ThreeLoopE/SetECertF3e.lean`): 788 labels, 7 masters. Theorem `f3e_reduction_of_den`: values J of the f3b integrals with IBP, zero sectors and `f3bSyms`, plus I(ν) = J(permLabel f3eSigma ν). Coefficients: `f3bMasters` numerators over `f3bDen`.
Master index vectors: `[1,1,0,0,1,0,1,0,0]` `[0,0,0,1,1,0,1,0,0]` `[0,1,1,0,1,1,0,0,0]` `[1,1,1,0,1,1,0,0,0]` `[0,1,0,0,1,1,1,0,0]` `[1,1,1,0,1,1,1,0,0]` `[0,0,0,1,1,1,1,0,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [1,5] 2-loop vertex for j in [5]; [2,3] 1-loop: self-energy for j in [1, 3, 4, 5], vertex (holds the external photon) for j in [2]; [4,6] 1-loop vertex for j in [1, 2, 3].
Counterterm graphs whose parent diagrams are in this family: F0 on crossed skeleton: 4; F0+G0 on 1loop skeleton: 2; G0 on crossed skeleton: 1; G0 on rainbow skeleton: 3; G0+G0 on 1loop skeleton: 1; G1 on 1loop skeleton: 1. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: closed blocks [2,3]; has F0/F1 (on-shell mass and wave-function) and vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (189 lines, 2 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 4 j` (L15).
- d = 4 trace identity for `fam = 4` against `f3eTarget` (788 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3eTarget` (no size basis).
- DR integrals for family f3e satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3eMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 7).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 4` (size: unknown until the pilot, D-67).

### 3.6 f3f  (`fam = 5`)

**1. Topology.** Photons join the six line vertices as (1,5), (2,4), (3,6) (`seTracePhotonOrder 5` = 0,1,2,1,0,2). Five diagrams: external photon on electron segment j = 1..5. Mirror family f3d: its insertion 6-j is the reflection of insertion j here.

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1-k2-k3`, `p-k1-k3`, `p-k3`; in denominator indices D4, D5, D6, D7, D8. D1..D3 are the photons k1², k2², k3². No repeated line. Numerator-only denominators: D9 = `(k1+k2)^2`. Family `QED.ThreeLoopE.SetECert.f3f` (`QED/ThreeLoopE/SetECertF3fFamily.lean`), 17 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 5 j` / `seCovDenominator 5 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3fScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`, 52 labels) with `f3fScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3fTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3fTarget`, `f3fMasters` are the relabelled `f3d` data (`f3fSigma`, `f3fTarget_map`, `f3fMasters_map`; `QED/ThreeLoopE/SetECertF3f.lean`): 2657 labels, 15 masters. Theorem `f3f_reduction_of_den`: values J of the f3d integrals with IBP, zero sectors and `f3dSyms`, plus I(ν) = J(permLabel f3fSigma ν). Coefficients: `f3dMasters` numerators over `f3dDen`.
Master index vectors: `[1,1,0,0,1,0,0,1,0]` `[0,0,0,1,1,0,0,1,0]` `[0,1,1,0,1,0,1,0,0]` `[1,1,1,0,1,0,1,0,0]` `[0,1,0,0,1,0,1,1,0]` `[1,1,1,0,1,0,1,1,0]` `[0,0,0,1,1,0,1,1,0]` `[1,1,1,0,0,1,0,0,0]` `[1,1,1,1,0,1,0,1,0]` `[1,1,0,0,1,1,0,1,0]` `[1,1,0,1,1,1,0,1,0]` `[1,1,1,0,1,1,1,0,0]` `[1,1,0,0,1,1,1,1,0]` `[0,0,0,1,1,1,1,0,0]` `[0,0,0,1,1,1,1,1,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [1,5] 2-loop vertex for j in [5]; [2,4] 1-loop vertex for j in [1, 4, 5]; [2,6] 2-loop vertex for j in [1].
Counterterm graphs whose parent diagrams are in this family: G0 on crossed skeleton: 3; G1 on 1loop skeleton: 2. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: no proper closed block; vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (189 lines, 2 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 5 j` (L15).
- d = 4 trace identity for `fam = 5` against `f3fTarget` (2657 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3fTarget` (no size basis).
- DR integrals for family f3f satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3fMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 15).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 5` (size: unknown until the pilot, D-67).

### 3.7 f3g  (`fam = 6`)

**1. Topology.** Photons join the six line vertices as (1,5), (2,6), (3,4) (`seTracePhotonOrder 6` = 0,1,2,2,0,1). Five diagrams: external photon on electron segment j = 1..5. Self-mirror: insertion j and insertion 6-j are reflection partners (3 orbits).

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1-k2-k3`, `p-k1-k2`, `p-k2`; in denominator indices D4, D5, D6, D5, D7. D1..D3 are the photons k1², k2², k3². Repeated (squared) lines: D5. Numerator-only denominators: D8 = `(k1+k3)^2`, D9 = `(k2+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3g` (`QED/ThreeLoopE/SetECertF3gFamily.lean`), 25 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 6 j` / `seCovDenominator 6 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3gScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`, 115 labels) with `f3gScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3gTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3gTarget`: 882 labels, indices in [-2, 3], numerator rank at most 2. Theorem `f3g_reduction_of_den` (`QED/ThreeLoopE/SetECertF3g.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 2 symmetry entries `f3gSyms`, 3 numerator relations `f3gRels`. 7 masters `f3gMasters`; coefficients are their numerators over `f3gDen` (degree 20 in d).
Master index vectors: `[1,1,1,0,0,1,0,0,0]` `[0,1,1,1,0,1,0,0,0]` `[0,0,0,1,0,1,1,0,0]` `[0,0,1,1,0,1,1,0,0]` `[1,1,1,1,0,1,1,0,0]` `[1,1,0,0,1,1,0,0,0]` `[0,0,0,1,1,1,1,0,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [1,5] 2-loop vertex for j in [5]; [2,6] 2-loop vertex for j in [1]; [3,4] 1-loop: self-energy for j in [1, 2, 4, 5], vertex (holds the external photon) for j in [3].
Counterterm graphs whose parent diagrams are in this family: F0 on crossed skeleton: 4; G0 on crossed skeleton: 1; G1 on 1loop skeleton: 2. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: closed blocks [3,4]; has F0/F1 (on-shell mass and wave-function) and vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (9357 lines, 17 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 6 j` (L15).
- d = 4 trace identity for `fam = 6` against `f3gTarget` (882 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3gTarget` (no size basis).
- DR integrals for family f3g satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3gMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 7).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 6` (size: unknown until the pilot, D-67).

### 3.8 f3h  (`fam = 7`)

**1. Topology.** Photons join the six line vertices as (1,6), (2,3), (4,5) (`seTracePhotonOrder 7` = 0,1,1,2,2,0). Five diagrams: external photon on electron segment j = 1..5. Self-mirror: insertion j and insertion 6-j are reflection partners (3 orbits).

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1`, `p-k1-k3`, `p-k1`; in denominator indices D4, D5, D4, D6, D4. D1..D3 are the photons k1², k2², k3². Repeated (squared) lines: D4. Numerator-only denominators: D7 = `(k1+k2)^2`, D8 = `(k1+k3)^2`, D9 = `(k2+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3h` (`QED/ThreeLoopE/SetECertF3hFamily.lean`), 16 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 7 j` / `seCovDenominator 7 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3hScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderHIJ.lean`, 62 labels) with `f3hScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3hTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3hTarget`: 219 labels, indices in [-2, 4], numerator rank at most 3. Theorem `f3h_reduction_of_den` (`QED/ThreeLoopE/SetECertF3h.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 1 symmetry entries `f3hSyms`. 4 masters `f3hMasters`; coefficients are their numerators over `f3hDen` (degree 11 in d).
Master index vectors: `[1,1,0,0,1,1,0,0,0]` `[0,1,1,0,1,1,0,0,0]` `[1,1,1,0,1,1,0,0,0]` `[0,0,0,1,1,1,0,0,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [2,3] 1-loop: self-energy for j in [1, 3, 4, 5], vertex (holds the external photon) for j in [2]; [4,5] 1-loop: self-energy for j in [1, 2, 3, 5], vertex (holds the external photon) for j in [4].
Counterterm graphs whose parent diagrams are in this family: F0 on rainbow skeleton: 8; F0+F0 on 1loop skeleton: 3; F0+G0 on 1loop skeleton: 2; G0 on rainbow skeleton: 2. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: closed blocks [2,3], [4,5]; has F0/F1 (on-shell mass and wave-function) and vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (3709 lines, 9 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 7 j` (L15).
- d = 4 trace identity for `fam = 7` against `f3hTarget` (219 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3hTarget` (no size basis).
- DR integrals for family f3h satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3hMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 4).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 7` (size: unknown until the pilot, D-67).

### 3.9 f3i  (`fam = 8`)

**1. Topology.** Photons join the six line vertices as (1,6), (2,4), (3,5) (`seTracePhotonOrder 8` = 0,1,2,1,2,0). Five diagrams: external photon on electron segment j = 1..5. Self-mirror: insertion j and insertion 6-j are reflection partners (3 orbits).

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1-k2-k3`, `p-k1-k3`, `p-k1`; in denominator indices D4, D5, D6, D7, D4. D1..D3 are the photons k1², k2², k3². Repeated (squared) lines: D4. Numerator-only denominators: D8 = `(k1+k2)^2`, D9 = `(k1+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3i` (`QED/ThreeLoopE/SetECertF3iFamily.lean`), 22 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 8 j` / `seCovDenominator 8 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3iScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderHIJ.lean`, 26 labels) with `f3iScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3iTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3iTarget`: 1103 labels, indices in [-2, 3], numerator rank at most 3. Theorem `f3i_reduction_of_den` (`QED/ThreeLoopE/SetECertF3i.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 7 symmetry entries `f3iSyms`. 9 masters `f3iMasters`; coefficients are their numerators over `f3iDen` (degree 28 in d).
Master index vectors: `[1,1,0,0,1,0,1,0,0]` `[0,1,1,0,1,0,1,0,0]` `[1,1,1,0,1,0,1,0,0]` `[0,0,0,1,1,0,1,0,0]` `[1,1,1,0,0,1,0,0,0]` `[1,0,0,0,1,1,1,0,0]` `[1,-1,0,0,1,1,1,0,0]` `[1,1,1,0,1,1,1,0,0]` `[0,0,0,1,1,1,1,0,0]`.

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [2,4] 1-loop vertex for j in [1, 4, 5]; [2,5] 2-loop: self-energy for j in [1, 5], vertex (holds the external photon) for j in [2, 3, 4]; [3,5] 1-loop vertex for j in [1, 2, 5].
Counterterm graphs whose parent diagrams are in this family: F1 on 1loop skeleton: 2; G0 on rainbow skeleton: 6; G1 on 1loop skeleton: 3. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: closed blocks [2,5]; has F0/F1 (on-shell mass and wave-function) and vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (29590 lines, 42 files), numerator definitions, scaleless remainder. Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 8 j` (L15).
- d = 4 trace identity for `fam = 8` against `f3iTarget` (1103 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3iTarget` (no size basis).
- DR integrals for family f3i satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- relabelling of `f3iMasters` to the LR basis I1..I18 (comparable `SetEBridge.lean` 224 lines plus generated data; size depends on the number of masters, 9).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 8` (size: unknown until the pilot, D-67).

### 3.10 f3j  (`fam = 9`)

**1. Topology.** Photons join the six line vertices as (1,6), (2,5), (3,4) (`seTracePhotonOrder 9` = 0,1,2,2,1,0). Five diagrams: external photon on electron segment j = 1..5. Self-mirror: insertion j and insertion 6-j are reflection partners (3 orbits).

**2. Routing and certificate family.** Segment momenta 1..5: `p-k1`, `p-k1-k2`, `p-k1-k2-k3`, `p-k1-k2`, `p-k1`; in denominator indices D4, D5, D6, D5, D4. D1..D3 are the photons k1², k2², k3². Repeated (squared) lines: D4, D5. Numerator-only denominators: D7 = `(k1+k2)^2`, D8 = `(k1+k3)^2`, D9 = `(k2+k3)^2`. Family `QED.ThreeLoopE.SetECert.f3j` (`QED/ThreeLoopE/SetECertF3jFamily.lean`), 26 zero sectors. Map: model denominator = minus the Kira denominator (`seTraceEvalKiraLabel`, m = 1).

**3. Projected numerator.** d = 4: `seCovNumerator 9 j` / `seCovDenominator 9 j`, j : Fin 5 (`QED/ThreeLoopE/SetETraceNumerator.lean`); scaleless terms `f3jScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderHIJ.lean`, 0 labels) with `f3jScalelessRemainder_zero`. No Lean theorem equates the trace sum with `f3jTarget` (checked here in floating point, not in Lean, section 2.4). No d-dimensional named numerator (D-60) exists.

**4. Labels and reduction.** `f3jTarget`: 348 labels, indices in [-2, 3], numerator rank at most 3. Theorems `f3j_reduction_of_chainHyp` and `f3j_reduction` (`QED/ThreeLoopE/SetECertF3j.lean`; the latter off a finite set of d), hypotheses `IBPHolds`, `ZeroSectors`. 4 masters `f3jMasters`; coefficients are their numerators over `f3jDen` (degree 13 in d).
Master index vectors: `[0,0,0,1,1,1,0,0,0]` `[0,1,1,1,0,1,0,0,0]` `[1,1,0,0,1,1,0,0,0]` `[1,1,1,0,0,1,0,0,0]`.
LR basis: `f3j_bridge_of_den` (`QED/ThreeLoopE/SetEBridgeF3j.lean`), coefficients `f3jBridgeLR` over `f3jDen` on I17, I14, I16, I18 (values of family f3c, hypothesis `f3jCrossHold`).

**5. UV subgraphs and counterterm graphs.** UV subgraphs (proper 1PI blocks [a,b] of line vertices): [2,5] 2-loop: self-energy for j in [1, 5], vertex (holds the external photon) for j in [2, 3, 4]; [3,4] 1-loop: self-energy for j in [1, 2, 4, 5], vertex (holds the external photon) for j in [3].
Counterterm graphs whose parent diagrams are in this family: F0 on rainbow skeleton: 4; F1 on 1loop skeleton: 2; G0 on rainbow skeleton: 1; G1 on 1loop skeleton: 3. (G1, F1 entries are shares of a graph split over several parents, section 2.6.)
Soft regions: not determined here (margin study). Structural facts only: closed blocks [2,5], [3,4]; has F0/F1 (on-shell mass and wave-function) and vertex counterterms whose on-shell values depend on m_gamma.

**6. Exists / missing.** Exists: certificate (21175 lines, 19 files), numerator definitions, scaleless remainder, LR bridge (`SetEBridgeF3j.lean`, 75 lines, on top of the f3c symmetries). Missing:
- the Wick-model side: the five contraction values expressed with `seCovNumerator 9 j` (L15).
- d = 4 trace identity for `fam = 9` against `f3jTarget` (348 labels; packet P4; no per-family size basis).
- d-dimensional named numerator and its identity with `f3jTarget` (no size basis).
- DR integrals for family f3j satisfying the hypotheses of the reduction theorem (packet P7; comparable `QED/DimReg/ThreeLoop*.lean`, 25210 lines for the set (d) family).
- proof of `f3jCrossHold` for the DR integrals (part of P7).
- diagram and counterterm representatives, enumeration (L1, L2), and the family link export A for `fam = 9` (size: unknown until the pilot, D-67).

## 4. The two statements

### 4.1 Lean draft [P]

Real declarations are used for everything that exists. Everything that does not exist is a field of
`Data`, so that the propositions are closed; the fields are to be replaced by definitions, never
assumed. The block has **not been elaborated** (the shared base build was not finished).

```lean
module

public import QED.ChainProof.SetERegLink
public import QED.ChainProof.SetEJet
public import QED.ChainProof.HCKinematics
public import QED.ThreeLoopE.SetEMasters

public section

open Complex Filter Topology
open QED QED.ThreeLoop
open QED.WickModel (Params IsOnePI Contraction fermionSign)
open QED.ChainProof.RegLink (regParams regFlavors)
open QED.ChainProof (CovFamily)

namespace QED.ChainProof.SetEFam

/-- Flavour index of the regulated theory (as in `SetERegLink.FixedLinkE`). -/
abbrev RegF : Type := Fin 3 ⊕ Fin 0 × Fin 3

/-- A piece of a vertex: parameters, flavours, counterterms, `p'`, `p` ↦ the four matrices. -/
abbrev Piece : Type :=
  Params → QED.Lepton.Flavors RegF → Graded.Counterterms RegF →
    (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ

/-- The objects that packets L1-L4 have to DEFINE (none exists). They are bundled here only so
that the statements below are closed propositions; they are not hypotheses to be assumed. -/
structure Data where
  /-- L1: the diagram of family `f` with the external photon on segment `j`. -/
  diag : Fin 10 → Fin 5 → Contraction 1 1 (fun _ : Fin 7 => Wick.VertexKind.gauge)
  /-- L2: `(1/i)` times the signed sum of the level-0 counterterm classes with parents in `f`. -/
  ct : Fin 10 → Piece
  /-- L2: `(1/i)` times the signed sum of the 5 classes with a level-1 vertex (G1, F1). -/
  shared : Piece
  /-- L2: `(1/i)` times the level-2 `gaugeCt` tree. -/
  tree : Piece
  /-- L3: `δ f` is the part of the no-loop level-1 values from the two-loop topologies of `f`. -/
  IsSplit : Params → QED.Lepton.Flavors RegF → Graded.Counterterms RegF → ℝ × ℝ × ℝ →
    (Fin 10 → ℝ × ℝ × ℝ) → Prop
  /-- L4: the divergent one-loop quantities, at fixed regulators `(m, m_γ, Λ)` ... -/
  nUnit : ℕ
  unit : ℝ → ℝ → ℝ → Fin nUnit → ℂ
  /-- ... and in dimensional regularization. -/
  unitDR : ℂ → Fin nUnit → ℂ
  /-- L4: the residual of family `f` as a function of the units. -/
  res : Fin 10 → (Fin nUnit → ℂ) → ℂ
  /-- L4: the dimensionally regularized value of family `f` with its counterterm pieces. -/
  dr : Fin 10 → ℂ → ℂ

variable (X : Data)

/-- The vertex of family `f` at fixed `ε`. -/
noncomputable def famVertex (f : Fin 10) (δ : Fin 10 → ℝ × ℝ × ℝ) : Piece :=
  fun P Φ D p' p μ =>
    (Matrix.of fun α β => (1 / I) * ∑ j : Fin 5, ((fermionSign (X.diag f j) : ℤ) : ℂ) *
        Graded.contractionValue P Φ D (X.diag f j) 0 (fun _ => p') (fun _ => p)
          (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)) +
      X.ct f P Φ D p' p μ + X.shared P Φ (D.withLevel 1 (fun _ => δ f) (D.d₃ 1)) p' p μ

/-- The `ε → 0⁺` limits of the family vertex at fixed regulators. -/
def FamLimit (P : Params) (Φ : QED.Lepton.Flavors RegF) (D : Graded.Counterterms RegF)
    (f : Fin 10) (δ : Fin 10 → ℝ × ℝ × ℝ) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ μ i j, Tendsto (fun ε => famVertex X f δ { P with ε := ε } Φ D p' p μ i j) (𝓝[>] 0)
    (𝓝 (V μ i j))

/-- **(A), fixed regulators.** -/
def FamilyFixedLink (P₀ : Params) (f : Fin 10) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms RegF,
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
    ∀ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D s →
    ∀ δ, X.IsSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D s δ →
      let Lim := FamLimit X (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D f δ
      CovFamily P₀.m Lim ∧
        Tendsto (CovFamily.pauliAtCanonical Lim P₀.e P₀.m) (𝓝[>] 0)
          (𝓝 (((P₀.e : ℂ) ^ 6 * (a mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)))

/-- **(A), regulator limit and dimensional regularization.** `l` is a nontrivial filter of
regular dimensions `d = 4 - 2ε`. -/
def FamilyRegLimit (m : ℝ) (l : Filter ℂ) (f : Fin 10) (a : ℝ → ℝ → ℝ) (fin : ℝ) : Prop :=
  Tendsto (fun r : ℝ × ℝ => (a r.1 r.2 : ℂ) - X.res f (X.unit m r.1 r.2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin : ℂ)) ∧
    Tendsto (fun ε : ℂ => X.dr f (4 - 2 * ε) - X.res f (X.unitDR (4 - 2 * ε))) l (𝓝 (fin : ℂ))

/-- **(A)**: what one finished family exports. -/
def FamilyExport (P₀ : Params) (l : Filter ℂ) (f : Fin 10) : Prop :=
  ∃ (a : ℝ → ℝ → ℝ) (fin : ℝ), FamilyFixedLink X P₀ f a ∧ FamilyRegLimit X P₀.m l f a fin

/-- **(B0)** existence of the split (L3). -/
def SplitExists : Prop :=
  ∀ (P : Params) (Φ : QED.Lepton.Flavors RegF) (D : Graded.Counterterms RegF) (s : ℝ × ℝ × ℝ),
    Graded.IsRenormalizedThrough P Φ D Graded.leptonRep 2 → ThreeLoop.IsVPShareOnShell P Φ D s →
      ∃ δ, X.IsSplit P Φ D s δ

/-- **(B1)** the set (e) vertex is the sum of the family vertices and the tree (L2, L6). -/
def VertexSplit : Prop :=
  ∀ (P : Params) (Φ : QED.Lepton.Flavors RegF) (D : Graded.Counterterms RegF) (s : ℝ × ℝ × ℝ) δ,
    X.IsSplit P Φ D s δ → ∀ p' p μ,
      Graded.familyVertex P Φ (ThreeLoop.noLoopRemainder D s)
          (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7 p' p μ =
        (∑ f : Fin 10, famVertex X f δ P Φ D p' p μ) + X.tree P Φ D p' p μ

/-- The tree is a momentum- and `ε`-independent multiple of `γ^μ` (L11). -/
def TreeIsGamma : Prop :=
  ∀ (P : Params) (Φ : QED.Lepton.Flavors RegF) (D : Graded.Counterterms RegF),
    ∃ c : ℂ, ∀ (ε : ℝ) p' p μ, X.tree { P with ε := ε } Φ D p' p μ = c • QED.Dirac.gamma μ

/-- **(B2)** the fixed link from ten fixed links. -/
def FixedLinkOfFamilies : Prop :=
  ∀ (P₀ : Params), P₀.e ≠ 0 → 0 < P₀.m → SplitExists X → VertexSplit X → TreeIsGamma X →
    ∀ a : Fin 10 → ℝ → ℝ → ℝ, (∀ f, FamilyFixedLink X P₀ f (a f)) →
      SetERegLink.FixedLinkE P₀ (fun mγ Λ => ∑ f, a f mγ Λ)

/-- **(B3)** the regulator limit: ring identity, assembly identity and the masters. -/
def LimitOfFamilies : Prop :=
  ∀ (m : ℝ) (l : Filter ℂ) [l.NeBot], l ≤ 𝓝[≠] (0 : ℂ) →
    ∀ (a : Fin 10 → ℝ → ℝ → ℝ) (fin : Fin 10 → ℝ), (∀ f, FamilyRegLimit X m l f (a f) (fin f)) →
    (∀ u : Fin X.nUnit → ℂ, ∑ f, X.res f u = 0) →
    ∀ (M : QED.ThreeLoopE.SetEMasters), M.Expansions →
    ∀ N : ℂ → ℂ, ContinuousAt N 0 → N 0 = 1 →
    (∀ᶠ ε in l, ∑ f, X.dr f (4 - 2 * ε) = N ε * QED.ThreeLoopE.setECombination M ε) →
      Tendsto (fun r : ℝ × ℝ => ∑ f, a f r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 QED.ThreeLoop.a1SixSetE)

end QED.ChainProof.SetEFam
```

### 4.2 Reading (A)

- `FamilyFixedLink` has the shape of the input of `SetDPauli.fixedLink_setD_of_tendsto`:
  `CovFamily` (limits exist, are unique and covariant) and the canonical Pauli limit. The jet
  representation (`SetEJet.tendsto_pauliAtCanonical_of_jet_of_weight_zero`, or the merged integrand)
  is internal to its proof. Mirror symmetry is not asked of one family (b/e and d/f are only
  mirror-closed in pairs); it is used once, on the total.
- The form-factor statement is obtained once, for the total, by
  `CovFamily.formFactor_pauli_of_tendsto`, as in `fixedLink_setD_of_tendsto`.
- [C, paper argument] Each family's Pauli limit is finite separately: at t = 0 `jetWeight m 0 A` is
  linear in the spatial direction, so it vanishes for a rotation-covariant `A`. No Ward identity
  between families is needed for finiteness. It still has to be proved in Lean (the theorem in
  `SetEJet.lean` asks for `hcancel`).
- `a` cannot depend on `M₁`, `M₂`, `D` or `s`: the fixed clause forces this, and the proof must show
  that the open-line level values do not depend on them.
- **Where the ring identity enters.** Single families need not have a regulator limit. `res f` is the
  divergent residual written as a function of shared units; the same function is evaluated on the
  regulator units `unit m m_γ Λ` and on the DR units `unitDR d`. (A) proves
  `a_f − res f(unit) → fin_f` and `dr f − res f(unitDR) → fin_f` with the **same** `fin_f` (D-67:
  one majorant gives both). (B3) uses `∑_f res f u = 0` for every `u`, once on each side. No other
  step uses cancellation between families.
- The uniform majorant in (d, m_γ, Λ⁻¹) is how (A) is to be proved; it is not exported.

### 4.3 Reading (B): from ten exports to (HE₆)

1. (B0), (B1): `D`, `s` give a split `δ`; the family vertex of the total is the sum of the ten
   family vertices and the tree.
2. (B2): sum the ten `CovFamily` statements and the tree; `ε → 0⁺` limits add; `pauliAtCanonical` is
   linear in the unique limit; the tree term is proportional to γ^μ (`TreeIsGamma`) and has zero
   Pauli projection;
   mirror symmetry of the total; `CovFamily.formFactor_pauli_of_tendsto`. Result:
   `FixedLinkE P₀ (fun mγ Λ => ∑ f, a f mγ Λ)`.
3. (B3): `∑ a_f = ∑ (a_f − res f) → ∑ fin_f`. Along `l`, `∑ dr f = ∑ (dr f − res f) → ∑ fin_f`, and
   by the assembly identity and `SetEMasters.Expansions.tendsto_mul` it tends to `a1SixSetE`. So
   `∑ fin_f = a1SixSetE`.
4. `SetERegLink.isFormFactorPair_vertexSetE_pauli_limit_of_links` concludes.

(B3) is elementary. The content is in its hypothesis `∑ dr = N · setECombination`.

### 4.4 Correction (packet P8, 2026-12-23)

The draft above uses one level-1 triple `δ f` per family at all five level-1 graphs. That is the wrong
shape: the share depends on the family and on the graph. The proved form is
`QED.ChainProof.SetESplit.InnerSplit.share x f k` with `sum_share` and `exists_split`
(`QED/ChainProof/SetESplit.lean`, `SetESplitMain.lean`). Family h has no level-1 graph. The two-loop
inner classes do have separate `ε → 0⁺` limits (`existsUnique_isInnerSplit`), which answers the
corresponding question of section 7.

## 5. Glue lemmas

None of L1-L13 or L15 exists; L14 is proved.

| id | content | existing pieces / comparable |
| --- | --- | --- |
| L1 | diagram representatives of each (family, j): `IsOnePI`, `IsOpenLineOnly`, pairwise inequivalent | set (d): `repSD`, `repSD_isOnePI`, `repSD_isSetD` |
| L2 | counterterm representatives; the 122 classes partition the selection (`exists_rep_setE`, `sum_setE`, `familyVertex_setE_eq_classes`; the names are proposals) | `SetCLink.sum_setC`, `familyVertex_setC_eq_classes`; set (c) files `SetCLink{Reps,Class*,Sum,Vertex}.lean`: 2029 lines for 56 classes |
| L3 | the no-loop remainder satisfies the on-shell conditions of the selection without closed loops, and splits by inner topology into `δ` | `isOnShellAt_two_iff`, `isOnShellSelAt_two_iff`, `isChargeNormalizedSelAt_two_iff` |
| L4 | units, residuals and DR family values (`Data.unit`, `unitDR`, `res`, `dr`) | depends on the pilot's subtraction design |
| L5 | `jetPauliValue` of rotation-covariant data in terms of `seCovPauliValue` at m = 1, and `jetWeight m 0 (V₀) = 0` | `SetEJet.jetPauliValue_eq_transverse` (400-line file) |
| L6 | (B1): class sum to family sum; `contractionValue` is linear in the value of a single level-1 vertex | `GEx2.contractionValue_params_congr` (parameters only); `selectedPart_split` (`GradedProof/VP2Weights.lean`) splits off the zero grading |
| L7 | assembly identity `∑ dr f = N · setECombination`: LR bridges, cross-family relabellings, lower-loop pieces times counterterm values, products of lower-loop integrals as factorized LR masters, overall factor | `f3c_bridge_of_den`, `f3j_bridge_of_den`; docstrings record offline checks only |
| L8 | `∑ f, res f u = 0` for all `u` | none |
| L9 | sums of `CovFamily`; additivity of `pauliAtCanonical`; limits and covariance of counterterm classes | `SetCCovClasses.lean` (264 lines) |
| L10 | `IsOpenLineOnly` is closed under `ccC`; mirror identity of the set (e) family vertex | `GradedMirror.chargeConj_familyVertex`, `isOnePI_ccC`; `SetCMirror.lean` (107 lines) |
| L11 | the level-2 `gaugeCt` tree is `c γ^μ` and has zero Pauli projection | `pauliProj_annihilates_F₁` (d-dim.), `QED.ChainProof.CtLoB.pauliNum_gamma` (d = 4) |
| L12 | `QED.ThreeLoopE.a1SixSetE = QED.ThreeLoop.a1SixSetE` | the set (d) analogue `a1SixSetD_eq_JN` (`SetDLinkBounds.lean`, 63-line file) |
| L13 | mass scaling: certificates at m = 1, model at `P₀.m` | set (d) handles general m in `tendsto_sdPauliFlavour` |
| L14 | (exists) integrability at ε > 0 | `jointEnergyFirstIntegrable_openLine_graded` |
| L15 | model side of (A): the `ε → 0⁺` limit of a family's contraction values as a loop or parameter integral, soft-derivative plus zeroth-order form, with numerator `seCovNumerator` (signs, routing, Wick rotation) | set (d): `SetDWard*.lean` (8446 lines), `SetDWordTrace*.lean` (1043 lines) |

## 6. Packets that can start now

None of these depends on the margin study. Declaration names here that do not occur in the
repository are proposed names for new declarations. Order is by dependency; packets without a "needs" entry
can run in parallel. Sizes are given only where a comparable file exists.

| packet | needs | exact target | size basis |
| --- | --- | --- | --- |
| P1 assembly-limit | | L12 as `theorem a1SixSetE_eq : QED.ThreeLoopE.a1SixSetE = QED.ThreeLoop.a1SixSetE`; then (B3) with `a`, `fin`, `res`, `unit`, `unitDR`, `dr` as variables | `SetDLinkBounds.lean` 63 lines; (B3) is short |
| P2 mirror | | L10: `isOpenLineOnly_ccC`, `chargeConj_familyVertex_setE` | `SetCMirror.lean` 107 lines |
| P3 enumeration | | L1, L2 with the 10 × 5 diagrams of section 2.2 and the class counts of section 2.5 | set (c) 2029 lines for 56 classes; 122 here, so of order 4000 lines |
| P4 traces-d4 | | for fam = 0..9: `∑ j, seCovNumerator fam j k₁ k₂ k₃ / seCovDenominator fam j k₁ k₂ k₃ = (1/48) * (LinComb.eval (seTraceEvalKiraLabel (seTraceDen fam k₁ k₂ k₃)) 4 f3xTarget + LinComb.eval (…) 4 f3xScalelessRemainder)` for nonzero denominators. Pilot f3h (219 labels) | do not copy set (d): `SetDTraceCov*.lean` is about 16400 lines for 699 labels, and the eight independent targets here have 12432. A checker run by `decide +kernel` is needed; no size basis for it |
| P5 bridges | | `f3x_bridge_of_den` for x = a, b, d, g, h, i (e, f by relabelling), in the form of `f3c_bridge_of_den`; pilot h (4 masters) | `SetEBridge.lean` 224 lines and `SetEBridgeF3j.lean` 75 lines, plus generated data (f3c: about 18000 lines) |
| P6 jet-trace | | L5 | `SetEJet.lean` 400 lines |
| P7 dr-integrals pilot | | for f3h or f3j: integrals `I` with `IBPHolds`, `ZeroSectors` and the symmetry entries at d near 4, identified with the loop integrals. Check the uncommitted `SetEMastersPhysicalSector.lean` in `wt/a0` first | `QED/DimReg/ThreeLoop*.lean` 25210 lines for set (d); generic reuse not measured |
| P8 level-1 split | P3 | L3 with `Data.IsSplit` and (B0) | none |
| P9 fixed-link glue | P3 | L6, L9, L11, then (B1) and (B2) | `SetCCovClasses.lean` 264, `SetCLinkVertex.lean` 124 lines |
| P10 counterterm numerators | P3 | named numerator of every counterterm class and its d = 4 identity with the F1a, F2a, F2b targets, fixing the multipliers | none |
| P11 model-numerator pilot | P3 | L15 for `fam = 7` (f3h): the contraction values of the five L1 representatives of f3h in the form of the hypothesis of `SetEJet.tendsto_pauliAtCanonical_of_jet_of_weight_zero`, without subtractions | set (d) files named at L15, about 9500 lines for its two-diagram-orbit set; per family unknown |

Gated (do not start before the margin study and pilot): merged integrands and majorants, L4, L8, the
per-family exports. L7 needs P5, P7, P10 and L4. P11 is
also useful to the pilot, but the orchestrator should check that the pilot packet does not already
own it.

## 7. Open questions

- [Q] The overall factor between `Y − (d−1)² T₁` and F₂ (section 2.4).
- [Q] Which multiplier each F1a, F2a, F2b piece carries in the set (e) sum. The survey data that
  would say so is not on this machine.
- [Q] Soft regions per family. Section 3 lists only closed blocks and counterterm types.
- [Q] Whether the two-loop self-energy classes have separate ε → 0⁺ limits at fixed regulators, which
  the split `δ` needs.
- [Q] Whether the residual functions `res f` can be chosen independently of the subtraction fallback
  D-67 allows (two dominations, nested forests). The statements above do not depend on it.
- [Q] D-60 requires named d-dimensional numerators with a proved d = 4 check. None exists for set (e)
  and no size basis was found; it is part of each family packet unless split off after P4.
