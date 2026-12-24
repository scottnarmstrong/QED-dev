# (HE6) track B: inventory for route K (decision D-67)

Updated 2026-12-23 by packet `inventory2`, against `he6` at `9cb2687`; the master status was updated
to `f834811` (the only change between the two in `QED/ChainProof/`, the certificates, traces,
bridges and these notes is in `HE6-STATUS.md`). This replaces the first version (branch
`he6-trackb`, base `9238001`). It is a document packet: no Lean was added and nothing was built.
**(HE₆) is OPEN.**

**All per-family packets are on hold** (Scott) until `docs/campaign/SETE-RESIDUAL.md` exists and
Scott releases them. That file is not on this branch. Nothing below is a proposal to start one.

Marks:

- **[L]** proved in Lean on `he6` at `9cb2687` (statement read; not rebuilt for this document).
- **[F]** definition, data or file found in the repository (names checked by grep).
- **[C]** computed offline, outside Lean: by the margin study or an earlier note, or for this
  update.
- **[A]** argued on paper.
- **[O]** open.
- **[U]** on an unmerged worker branch; not reviewed or verified here.

A conditional Lean theorem is [L] with its hypotheses named. The checks made for this update are in
`/home/darren/Scott/QED-he6/plans/inventory2/` (`check.py`, `forest.py`; not in the repository).

## 1. Where things stand

1. [L] The contract of a family packet is `QED.ChainProof.SetEFixed.FamilyFixedLink P₀ f (a f)`
   (`QED/ChainProof/SetEFixedLink.lean`). `fixedLinkE_of_families` turns the ten into
   `SetERegLink.FixedLinkE`, given also `SplitLink P₀`. No family statement is proved.
2. [L] The set (e) graphs are enumerated (122 classes) and the vertex is regrouped into ten family
   vertices plus the level-2 tree (`familyVertex_setE_eq_families`).
3. [L] The regulator limit and (HE₆) follow from further inputs `hmodel`, `hDR`, `hres`, `hasm`,
   `hM` (`QED/ChainProof/SetEAssemblyLimit.lean`). The families, residuals and units in them are
   variables. `FamilyFixedLink` does not contain `hmodel` or `hDR`.
4. [C] The margin study (`SETE-E6P0.md`) finds margin at least 1 for all ten families after nested
   subtractions, with two extra repairs in f3h. The residual cancellation is not settled [O].
5. [F] There is no d-dimensional named numerator, no scaleless completion over ℤ[d] (except that f3j
   needs none), no concrete dimensionally regularized integrals for the full family topologies (only
   f3c values on six lines, for the masters), and on `he6` no Lean identity between the d = 4 trace
   and a certificate target.
6. [F] Certificates are connected to the LR96 masters for f3c, f3h and f3j only, for abstract
   integral values.

## 2. Common material

### 2.1 Target

[F] Frozen goal: `QED.ThreeLoop.isFormFactorPair_vertexSetE_pauli_limit`
(`QED/Frozen/ThreeLoop/VertexSetEPauliLimit.lean`, `DRAFT_SORRY`). [L] The reduction is
`QED.ChainProof.SetERegLink.isFormFactorPair_vertexSetE_pauli_limit_of_links`
(`QED/ChainProof/SetERegLink.lean`). It takes `FixedLinkE P₀ a`, the limit
`a mγ Λ → QED.ThreeLoop.a1SixSetE` along `𝓝[>] 0 ×ˢ atTop`, `P₀.e ≠ 0` and `0 < P₀.m`.
The selection is `fun C _ => IsOnePI C ∧ IsOpenLineOnly C` at graded order 7 with data
`noLoopRemainder D s`.

[F] The set (d) link is the model to copy: `SetDPauli.fixedLink_setD_of_tendsto`
(`SetDPauliFixed.lean`), `SetDCov.covFamily_setDVertexLimit` (`SetDCov.lean`),
`SetDWard.setDVertexLimit_eq_derivative` (`SetDWardVertexLimit.lean`),
`tendsto_pauliAtCanonical_of_derivative` (`SetDPauliDerivative.lean`),
`SetDPauli.tendsto_sdPauliFlavour` (`SetDPhotonLim.lean`), `SetDModel.ainf_one_eq_merged`
(`SetDModelFinal.lean`), all under `QED/ChainProof/`. The generic ends are
`GradedMirror.chargeConj_familyVertex` and `CovFamily.formFactor_pauli_of_tendsto`. Set (e) vertices
also have a zeroth-order term, so the derivative lemma of set (d) does not apply (section 4.2
replaces it).

### 2.2 Ten families and fifty diagrams

[C] Six points on the electron line have 15 pairings; exactly 10 are one-particle irreducible. They
are the ten values of `seChord` [F]. Each has five electron segments for the external photon:
10 × 5 = 50 diagrams [L: `seDiag`, `seDiag_props`, `relabelK_repE_inj`].

| family | f | chords (vertices 0..5) | mirror | certificate masters | target labels | LR bridge on `he6` |
| --- | --- | --- | --- | --- | --- | --- |
| a | 0 | 02 14 35 | self | 10 | 2725 | none |
| b | 1 | 02 15 34 | e | 7 | 788 | none |
| c | 2 | 03 14 25 | self | 46 | 3710 | `f3c_bridge_of_den` |
| d | 3 | 03 15 24 | f | 15 | 2657 | none |
| e | 4 | 04 12 35 | b | 7 (= b) | 788 | none |
| f | 5 | 04 13 25 | d | 15 (= d) | 2657 | none |
| g | 6 | 04 15 23 | self | 7 | 882 | none |
| h | 7 | 05 12 34 | self | 4 | 219 | `f3h_bridge_of_den` |
| i | 8 | 05 13 24 | self | 9 | 1103 | none |
| j | 9 | 05 14 23 | self | 4 | 348 | `f3j_bridge_of_den` |

### 2.3 The numbering dictionary

Five numberings meet in a family packet. All were compared for this update and **they agree**.

| object | numbering | source |
| --- | --- | --- |
| family | `f : Fin 10` = f3a..f3j in order | all files |
| line vertices | 0..5, incoming to outgoing | `seChord`, `seTracePhotonOrder` |
| segment of the external photon | `j : Fin 5`, between vertices j and j+1; position `seExt j` = j+1 of the seven | `seDiag f j`, `seCovNumerator f j` |
| photon / chord | `c : Fin 3` = momentum k_(c+1) = line c | `seChord f c`, `seTracePhotonOrder` |
| lines | `i : Fin 9` of `seTraceDen`; 0, 1, 2 photons; 3.. electron; the rest numerator-only | `SetETraceKinematics.lean`, `SETE-E6P0.md` |
| certificate denominators | Kira D1..D9 = position 0..8 of the label vector: **line i = D_(i+1)** | `SetECertF3?Family.lean` |

- [L] `seTracePhotonOrder_seChord` (`QED/ChainProof/SetEEnumTrace.lean`): photon c of `seDiag f j`
  joins the two vertices tagged c in `seTracePhotonOrder f`.
- [C] For all ten families: the momentum of segment s in `seTraceSegmentOrder` and
  `seTraceMomentumCoeffs` is p minus the momenta of the photons open over s; the `quad` and `const`
  fields of the family file are the square of that momentum and minus `seTraceMassSq`, for all nine
  lines. No Lean theorem states this link with the certificate files.
- [F] Signs: `seTraceDen` is mostly-plus (v·v + m²), the certificates are Kira mostly-minus,
  m = 1, p² = 1, so D(model) = −D(Kira): `seTraceEvalKiraLabel`, `seTraceEvalKiraLabel_eq`.
- [C] The study's ν is (1,1,1) on the photons and (number of segments carrying the line) + 1 on each
  electron line. This equals the componentwise maximum over the Lean target and scaleless tables at
  d = 4, and the merged label counts and orders of the study are reproduced from them.

Traps:

- The first version of this file wrote D4..D9 (1-based) and segments 1..5. Its D(i+1) is line i, its
  segment j is Lean j−1, its vertex block [a,b] is vertices a−1..b−1.
- [F] The five level-1 representatives `SetCLink.repS0`..`repS4` are numbered from Ψ(x), the
  **outgoing** end. All other set (e) representatives are numbered from the incoming end. `repS2` is
  the outgoing vertex, `repS4` the incoming one, `repS3` the middle one; `repS0` has its
  `fermionCt` on the outgoing side line, `repS1` on the incoming side line.
- [F] `seLine C` reads the open line from Ψ(x), so it lists the vertices outgoing first.
- Numbering from the wrong end exchanges families b and e, and d and f.

### 2.4 Projected numerators (D-60) and normalization

[F] d = 4: `seCovNumerator`, `seCovDenominator`, `seCovPauliValue` = (Y − 9 T₁)/48
(`QED/ThreeLoopE/SetETraceNumerator.lean`, namespace `QED.ThreeLoopE.SetETrace`), with
`seCovDenominator_ne_zero` [L]. One numerator per (family, segment). `seCovNumerator` has no
consumer.

[C] `plans/trackb/trace_check.py` (first version of this inventory) found
`Σ_j seCovNumerator f j / seCovDenominator f j` = (1/48)(`f3xTarget` + `f3xScalelessRemainder`) at
d = 4, at random momenta, for all ten; the study repeated this with an independent trace. [O] in
Lean on `he6` (packet P4).

[F] The d-dimensional projector exists: `QED.DimReg.TwoLoopBridgeTrace.pauliProjA`, `pauliProjB`,
`pauliMat_eq_pauliProj`, `pauliProj_annihilates_F₁`, `pauliProj_normalization`
(`QED/DimReg/TwoLoopBridgeTraceX.lean`). No named d-dimensional numerator exists for any family.

[C] Normalization (`SETE-NORMALIZATION.md`): a = (4π)^(3(2−d/2)) X₃(d) / (512 (d−1)(d−2)), where X₃
is the three-loop target combination in certificate convention. The one- and two-loop factors are
checked numerically; the three-loop factor is inferred. No Lean theorem states it.

### 2.5 Counterterms and order-7 classes

[F] `noLoopRemainder D s` (`QED/Frozen/ThreeLoop/NoLoopRemainder.lean`) is `D` with level-1 data
reduced by the vacuum-polarization share s.

[L] The 122 classes (`QED/ChainProof/SetEEnum*.lean`): `exists_rep_setE`, `existsUnique_rep_setE`,
`sum_setE`, `familyVertex_setE_eq_classes` (each class with coefficient one).

| representatives | counterterms | classes |
| --- | --- | --- |
| `seDiag f j` | none | 50 |
| `seTwoG s j v` | one level-0 `gaugeCt` | 30 |
| `seTwoF s j l` | one level-0 `fermionCt` | 24 |
| `seOneGG v`, `seOneGF v l`, `seOneFF m` | two level-0 | 3 + 6 + 3 |
| `repS2`, `repS3`, `repS4` | level-1 `gaugeCt` | 3 |
| `repS0`, `repS1` | level-1 `fermionCt` | 2 |
| `seTree` | level-2 `gaugeCt` | 1 |

s = 0 crossed, s = 1 rainbow two-loop skeleton; j its external segment; v a position 0..4; l a line
between positions l and l+1.

### 2.6 Parents and level-1 shares

[L] Each of the 66 level-0 graphs has one parent diagram: `parTwoF`, `parTwoG`, `parOneFF`,
`parOneGF`, `parOneGG` with `parTwoF_spec`, …, `parOneGG_spec` and `graphThree_injective`
(`QED/ChainProof/SetEFixedFamily.lean`).

[L] The level-1 graphs are shared by inner topology: `SetESplit.InnerSplit` (one δ₂, δ_m per
two-loop self-energy class, one δ₁ per vertex class), `IsInnerSplit`, `InnerSplit.share x f k`,
`InnerSplit.sum_share` (`QED/ChainProof/SetESplit.lean`). Family h has no share.

| inner vertex class (s, j) | (0,0) | (0,1) | (0,2) | (1,0) | (1,1) | (1,2) |
| --- | --- | --- | --- | --- | --- | --- |
| level-0 insertion (`innerCt`) | δ₁ at v₃ | none | δ₁ at v₁ | F outgoing | δ₁ at v₂ | F incoming |
| family at the outgoing vertex (`outFam`) | a | c | f | b | d | g |
| family at the incoming vertex (`inFam`) | d | c | a | g | f | e |
| middle vertex and lines (`midFam`) | i | i | i | j | j | j |

[L] Family vertex: `SetEFixed.famVertex P Φ D x f` = (1/i)(`famDiag` + `famCt` + `famLevelOne`);
tree: `treeVertex`, `treeVertex_eq`; regrouping: `familyVertex_setE_eq_families`.

[C] Offline (`SETE-COUNTERTERMS.md`, dimensional regularization, on-shell counterterms, Ward
identity δ₁ = δ₂ assumed): the ten certificates give the `setECombination` coefficients of I₁..I₁₄,
I₁₇, and the I₁₅, I₁₆, I₁₈ differences equal the sum of the 71 counterterm graphs. Its multipliers,
with `V1x`, `V2x` the one- and two-loop pieces (F1a; F2a + F2b) with x unit insertions and
μ = δm − δ₂:

| classes | contribution |
| --- | --- |
| `seTwoG` (30) | 5 δ₁₀ V20 |
| `seTwoF` (24) | −4 δ₂₀ V20 + μ₀ V21 |
| `seOneGG` (3) | 3 δ₁₀² V10 |
| `seOneGF` (6) | −6 δ₁₀ δ₂₀ V10 + 3 δ₁₀ μ₀ V11 |
| `seOneFF` (3) | 3 δ₂₀² V10 − 3 δ₂₀ μ₀ V11 + μ₀² V12 |
| `repS2`, `repS3`, `repS4` | 3 δ₁₁ V10 |
| `repS0`, `repS1` | −2 δ₂₁ V10 + μ₁ V11 |

These are totals over all families, not a per-family table.

### 2.7 Generic layers that exist

[F] Wick rotation and L-loop parametrization: `QED/Integration/` (`LoopWick*`, `LoopParam*`,
`ThreeLoopRotation.lean`). Lee-Pomeransky: `QED/DimReg/LPCont.lean`, `LPAnnihilator.lean`,
`LPLiftOrthant.lean` (`orthant_gamma_step`), `LPLiftRadial.lean`. Two-loop pilot for the subtraction
pattern: `QED/DimReg/LadderBridge*.lean`: `ladderLabelCombination_eq_integral_ladderRemainder`,
`exists_ladderRemainder_dom`, `tendsto_ladderLabelCombination`, `delta1DR`; model side
`ladderUnit_value` in `QED/TwoLoop/`. [L] Integrability at ε > 0 of every order-7 open-line graded
contraction: `jointEnergyFirstIntegrable_openLine_graded` (`SetELinkIntegrable.lean`).

## 3. Per family

How to read each block.

- Regions, letters, term counts and margins are those of `SETE-E6P0.md` [C]. The letters were
  matched to vertex blocks for this update; in every family the soft-free terms are exactly all
  forests (nested or disjoint sets) of the UV blocks.
- The study subtracts **leading coefficients**, not on-shell counterterms. "Counterpart" below means
  only that contracting the maximal UV letters of a term in diagram j gives that graph. It is not an
  equality of values [O].
- A block that holds the external photon and also has an open photon is power-counting finite: no
  graph for that j.
- A self-energy letter gives a `fermionCt` graph when the external photon is outside it, and a
  `gaugeCt` graph at the external vertex when it is inside: one subtraction term, two counterterm
  types.
- Vertices, lines and segments are counted from 0 (section 2.3).
- Labels and master coefficients: index vectors with polynomial coefficients in d; coefficients are
  cited by name.

Missing for **every** family, so not repeated below [O]: the model side (the five contraction values
and their ε → 0 limits, L15); the d = 4 trace identity in Lean (P4); the named d-dimensional
numerator (D-60); DR integrals satisfying the hypotheses of the reduction theorem (P7); the family's
majorant; `hmodel` and `hDR` (section 4.3).

### 3.1 f3a  (`f = 0`)

**Topology [F].** `seChord 0` = (0,2), (1,4), (3,5) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Self-mirror: diagrams j and 4−j are reflection partners (3 orbits).

**Lines [F].** Line i is `seTraceDen 0 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3a line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 2 |
| 1 | D2 | k2 | 0 | 1 | photon | 1 |
| 2 | D3 | k3 | 0 | 1 | photon | 0 |
| 3 | D4 | p-k1 | 1 | 2 | 0 | 7 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 6 |
| 5 | D6 | p-k2 | 1 | 2 | 2 | 5 |
| 6 | D7 | p-k2-k3 | 1 | 2 | 3 | 4 |
| 7 | D8 | p-k3 | 1 | 2 | 4 | 3 |

Numerator-only denominators (ν = 0): line 8 = D9 = (k1+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {2,6,7}: vertices 3–5, vertex subgraph (one open photon).
- B = {0,3,4}: vertices 0–2, vertex subgraph (one open photon).
- P = {1,2,4,5,6,7}: vertices 1–5, vertex subgraph (one open photon).
- Q = {0,1,3,4,5,6}: vertices 0–4, vertex subgraph (one open photon).

**Soft regions [C].** None.

**Forest [C].** `{1, P, Q, A, B, AB, PA, QB}`: **8 terms**, 0 of them with a soft letter. Minimum
margin after subtraction 1 at d = 4 (82 rays, entry bound 5 plus sampling (completeness strongly
supported, not proved)).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 0 j` |
| P | j0: `repS2` |
| Q | j4: `repS4` |
| A | j0: `seTwoG 0 0 4`; j1: `seTwoG 0 1 4`; j2: `seTwoG 0 2 4` |
| B | j2: `seTwoG 0 0 0`; j3: `seTwoG 0 1 0`; j4: `seTwoG 0 2 0` |
| AB | j2: `seOneGG 1` |
| PA | j0: `repS2` |
| QB | j4: `repS4` |

Level-0 graphs: 7. Level-1: `repS2` at `x.share 0 2` = (`x.d₁ 0 0`, 0, 0); `repS4` at `x.share 0 4`
= (`x.d₁ 0 2`, 0, 0).
No soft letter, so every non-trivial term has a graph. Nested terms (PA, QB) share the level-1 graph
of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3aScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderABC.lean`): 91
labels, with
`f3aScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 2694. Largest order
of the merged numerator: 8. 34532 lines of certificate Lean in 61 files.

`f3aTarget`: 2725 labels, indices in [-3, 2], numerator rank at most 3. Theorem
`f3a_reduction_of_den` (`QED/ThreeLoopE/SetECertF3a.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 14
symmetry entries `f3aSyms`, 6 numerator relations `f3aRels`. 10 masters `f3aMasters`; coefficients
are their numerators over `f3aDen` (degree 28 in d).
Master index vectors: `[0,0,0,1,0,1,0,1,0]` `[1,1,0,0,1,0,0,1,0]` `[0,0,0,1,1,1,0,1,0]`
`[1,0,1,0,1,0,1,0,0]` `[1,1,1,0,1,0,1,0,0]` `[0,0,1,1,1,0,1,0,0]` `[1,1,1,1,1,0,1,0,0]`
`[0,0,0,1,1,0,1,1,0]` `[1,0,1,1,1,0,1,1,0]` `[0,0,0,1,1,1,1,1,0]`.

LR96 bridge: not on he6; `he6-p5` has an unmerged `SetEBridgeF3a.lean` [U].

**Still open for `FamilyFixedLink P₀ 0 (a 0)`:** covariant limits of the five diagrams; the
canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** completion exists at two random d [C]; fit to the exact trace at d = 6
succeeded [C]; subtracted margins at d ≠ 4 not computed [O].

### 3.2 f3b  (`f = 1`)

**Topology [F].** `seChord 1` = (0,2), (1,5), (3,4) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Mirror family f3e: its diagram 4−j is the reflection of diagram j here.

**Lines [F].** Line i is `seTraceDen 1 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3e line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 2 |
| 1 | D2 | k2 | 0 | 1 | photon | 0 |
| 2 | D3 | k3 | 0 | 1 | photon | 1 |
| 3 | D4 | p-k1 | 1 | 2 | 0 | 6 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 5 |
| 5 | D6 | p-k2 | 1 | 3 | 2, 4 | 3 |
| 6 | D7 | p-k2-k3 | 1 | 2 | 3 | 4 |

Numerator-only denominators (ν = 0): line 7 = D8 = (k1+k3)², line 8 = D9 = (k2+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {2,6}: vertices 3–4, self-energy subgraph (no open photon).
- B = {0,3,4}: vertices 0–2, vertex subgraph (one open photon).
- P = {1,2,4,5,6}: vertices 1–5, vertex subgraph (one open photon).

**Soft regions [C].** (soft photons ; electron lines near shell)

- D = (0,1 ; 3,4,5); the other lines are {2,6}.
- E = (1 ; 5); the other lines are {0,2,3,4,6}.

**Forest [C].** `{1, P, B, A, PA, BA} ∪ {1, A, B, AB}·{D, E, DE}`: **18 terms**, 12 of them with a
soft letter. Minimum margin after subtraction 1 at d = 4 (58 rays, entry bound 8).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 1 j` |
| P | j0: `repS2` |
| B | j2: `seTwoG 1 0 0`; j3: `seTwoG 1 1 0`; j4: `seTwoG 1 2 0` |
| A | j0: `seTwoF 0 0 3`; j1: `seTwoF 0 1 3`; j2: `seTwoF 0 2 3`; j3: `seTwoG 0 2 3`; j4: `seTwoF 0 2 2` |
| PA | j0: `repS2` |
| AB | j2: `seOneGF 0 1`; j3: `seOneGG 2`; j4: `seOneGF 0 0` |

Level-0 graphs: 11. Level-1: `repS2` at `x.share 1 2` = (`x.d₁ 1 0`, 0, 0).
**The 12 terms with a soft letter have no counterterm graph.** Nested terms (PA) share the level-1
graph of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3bScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderABC.lean`): 115
labels, with
`f3bScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 820. Largest order of
the merged numerator: 7. 12535 lines of certificate Lean in 20 files.

`f3bTarget`: 788 labels, indices in [-2, 3], numerator rank at most 2. Theorem
`f3b_reduction_of_den` (`QED/ThreeLoopE/SetECertF3b.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 5
symmetry entries `f3bSyms`. 7 masters `f3bMasters`; coefficients are their numerators over `f3bDen`
(degree 19 in d).
Master index vectors: `[0,1,1,1,0,0,1,0,0]` `[0,0,0,1,0,1,1,0,0]` `[1,0,1,0,1,0,1,0,0]`
`[1,1,1,0,1,0,1,0,0]` `[0,0,1,1,1,0,1,0,0]` `[1,1,1,1,1,0,1,0,0]` `[0,0,0,1,1,1,1,0,0]`.

LR96 bridge: not on he6; `he6-p5` has an unmerged `SetEBridgeF3b.lean` [U].

**Still open for `FamilyFixedLink P₀ 1 (a 1)`:** covariant limits of the five diagrams and of the
four `seTwoF` graphs listed above; the canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** completion exists at two random d [C]; fit at d = 6 succeeded, at d = 5 failed
with 773 labels; subtracted margin 1 at d = 6 [C].

### 3.3 f3c  (`f = 2`)

**Topology [F].** `seChord 2` = (0,3), (1,4), (2,5) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Self-mirror: diagrams j and 4−j are reflection partners (3 orbits).

**Lines [F].** Line i is `seTraceDen 2 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3c line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 2 |
| 1 | D2 | k2 | 0 | 1 | photon | 1 |
| 2 | D3 | k3 | 0 | 1 | photon | 0 |
| 3 | D4 | p-k1 | 1 | 2 | 0 | 7 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 6 |
| 5 | D6 | p-k1-k2-k3 | 1 | 2 | 2 | 5 |
| 6 | D7 | p-k2-k3 | 1 | 2 | 3 | 4 |
| 7 | D8 | p-k3 | 1 | 2 | 4 | 3 |

Numerator-only denominators (ν = 0): line 8 = D9 = (k1+k2)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- P = {1,2,4,5,6,7}: vertices 1–5, vertex subgraph (one open photon).
- Q = {0,1,3,4,5,6}: vertices 0–4, vertex subgraph (one open photon).

**Soft regions [C].** None.

**Forest [C].** `{1, P, Q}`: **3 terms**, 0 of them with a soft letter. Minimum margin after
subtraction 1 at d = 4 (39 rays, entry bound 6).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 2 j` |
| P | j0: `repS2` |
| Q | j4: `repS4` |

Level-0 graphs: 0. Level-1: `repS2` at `x.share 2 2` = (`x.d₁ 0 1`, 0, 0); `repS4` at `x.share 2 4`
= (`x.d₁ 0 1`, 0, 0).
No soft letter, so every non-trivial term has a graph.

**Certificate data [F].** `f3cScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderABC.lean`): 79
labels, with
`f3cScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 2658. Largest order
of the merged numerator: 8. 94874 lines of certificate Lean in 107 files.

`f3cTarget`: 3710 labels, indices in [-4, 2], numerator rank at most 4. Theorem
`f3c_reduction_of_den` (`QED/ThreeLoopE/SetECertF3c.lean`), hypotheses `IBPHolds`, `ZeroSectors`. 46
masters `f3cMasters`; coefficients are their numerators over `f3cDen` (degree 42 in d).
The 46 index vectors are the first components of `f3cMasters`.

LR96 bridge: `f3c_bridge_of_den` (`QED/ThreeLoopE/SetEBridge.lean`), coefficients `f3cBridgeLR`,
`f3cBridgeI1` over `f3cBridgeDen` on I1..I18, I11 absent [L, abstract values].

**Still open for `FamilyFixedLink P₀ 2 (a 2)`:** covariant limits of the five diagrams; the
canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** completion exists at two random d [C]; fit at d = 6 succeeded [C]; subtracted
margins at d ≠ 4 not computed [O].

### 3.4 f3d  (`f = 3`)

**Topology [F].** `seChord 3` = (0,3), (1,5), (2,4) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Mirror family f3f: its diagram 4−j is the reflection of diagram j here.

**Lines [F].** Line i is `seTraceDen 3 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3f line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 2 |
| 1 | D2 | k2 | 0 | 1 | photon | 0 |
| 2 | D3 | k3 | 0 | 1 | photon | 1 |
| 3 | D4 | p-k1 | 1 | 2 | 0 | 7 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 6 |
| 5 | D6 | p-k1-k2-k3 | 1 | 2 | 2 | 5 |
| 6 | D7 | p-k2-k3 | 1 | 2 | 3 | 4 |
| 7 | D8 | p-k2 | 1 | 2 | 4 | 3 |

Numerator-only denominators (ν = 0): line 8 = D9 = (k2+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {2,5,6}: vertices 2–4, vertex subgraph (one open photon).
- P = {1,2,4,5,6,7}: vertices 1–5, vertex subgraph (one open photon).
- Q = {0,2,3,4,5,6}: vertices 0–4, vertex subgraph (one open photon).

**Soft regions [C].** None.

**Forest [C].** `{1, P, Q, A, PA, QA}`: **6 terms**, 0 of them with a soft letter. Minimum margin
after subtraction 1 at d = 4 (94 rays, entry bound 5 plus sampling (completeness strongly supported,
not proved)).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 3 j` |
| P | j0: `repS2` |
| Q | j4: `repS4` |
| A | j0: `seTwoG 0 0 3`; j1: `seTwoG 0 1 3`; j4: `seTwoG 0 2 2` |
| PA | j0: `repS2` |
| QA | j4: `repS4` |

Level-0 graphs: 3. Level-1: `repS4` at `x.share 3 4` = (`x.d₁ 0 0`, 0, 0); `repS2` at `x.share 3 2`
= (`x.d₁ 1 1`, 0, 0).
No soft letter, so every non-trivial term has a graph. Nested terms (PA, QA) share the level-1 graph
of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3dScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`): 52
labels, with
`f3dScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 2260. Largest order
of the merged numerator: 8. 77479 lines of certificate Lean in 94 files.

`f3dTarget`: 2657 labels, indices in [-3, 2], numerator rank at most 3. Theorem
`f3d_reduction_of_den` (`QED/ThreeLoopE/SetECertF3d.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 21
symmetry entries `f3dSyms`. 15 masters `f3dMasters`; coefficients are their numerators over `f3dDen`
(degree 36 in d).
Master index vectors: `[0,1,1,1,0,0,1,0,0]` `[0,0,0,1,0,0,1,1,0]` `[1,0,1,0,1,0,1,0,0]`
`[1,1,1,0,1,0,1,0,0]` `[0,0,1,1,1,0,1,0,0]` `[1,1,1,1,1,0,1,0,0]` `[0,0,0,1,1,0,1,1,0]`
`[1,1,1,0,0,1,0,0,0]` `[1,1,1,1,0,1,0,1,0]` `[0,1,1,1,0,1,1,0,0]` `[0,1,1,1,0,1,1,1,0]`
`[1,1,1,0,1,1,1,0,0]` `[0,1,1,1,1,1,1,0,0]` `[0,0,0,0,1,1,1,1,0]` `[0,0,0,1,1,1,1,1,0]`.

LR96 bridge: not on he6; `he6-p5` has an unmerged `SetEBridgeF3d.lean` [U].

**Still open for `FamilyFixedLink P₀ 3 (a 3)`:** covariant limits of the five diagrams; the
canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** completion exists at two random d [C]; fit at d = 6 succeeded, subtracted
margin 1 there [C].

### 3.5 f3e  (`f = 4`)

**Topology [F].** `seChord 4` = (0,4), (1,2), (3,5) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Mirror family f3b: its diagram 4−j is the reflection of diagram j here.

**Lines [F].** Line i is `seTraceDen 4 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3b line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 1 |
| 1 | D2 | k2 | 0 | 1 | photon | 2 |
| 2 | D3 | k3 | 0 | 1 | photon | 0 |
| 3 | D4 | p-k1 | 1 | 3 | 0, 2 | 5 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 6 |
| 5 | D6 | p-k1-k3 | 1 | 2 | 3 | 4 |
| 6 | D7 | p-k3 | 1 | 2 | 4 | 3 |

Numerator-only denominators (ν = 0): line 7 = D8 = (k1+k2)², line 8 = D9 = (k2+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {1,4}: vertices 1–2, self-energy subgraph (no open photon).
- B = {2,5,6}: vertices 3–5, vertex subgraph (one open photon).
- P = {0,1,3,4,5}: vertices 0–4, vertex subgraph (one open photon).

**Soft regions [C].** (soft photons ; electron lines near shell)

- D = (0,2 ; 3,5,6); the other lines are {1,4}.
- E = (0 ; 3); the other lines are {1,2,4,5,6}.

**Forest [C].** `{1, P, B, A, PA, BA} ∪ {1, A, B, AB}·{D, E, DE}`: **18 terms**, 12 of them with a
soft letter. Minimum margin after subtraction 1 at d = 4 (by mirror from f3b).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 4 j` |
| P | j4: `repS4` |
| B | j0: `seTwoG 1 0 4`; j1: `seTwoG 1 1 4`; j2: `seTwoG 1 2 4` |
| A | j0: `seTwoF 0 0 1`; j1: `seTwoG 0 0 1`; j2: `seTwoF 0 0 0`; j3: `seTwoF 0 1 0`; j4: `seTwoF 0 2 0` |
| PA | j4: `repS4` |
| AB | j0: `seOneGF 2 1`; j1: `seOneGG 0`; j2: `seOneGF 2 0` |

Level-0 graphs: 11. Level-1: `repS4` at `x.share 4 4` = (`x.d₁ 1 2`, 0, 0).
**The 12 terms with a soft letter have no counterterm graph.** Nested terms (PA) share the level-1
graph of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3eScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`):
115 labels, with
`f3eScalelessRemainder_zero`. Largest order of the merged numerator: 7. 189 lines of certificate
Lean in 2 files.

`f3eTarget`, `f3eMasters` are the relabelled `f3b` data (`f3eSigma`, `f3eTarget_map`,
`f3eMasters_map`; `QED/ThreeLoopE/SetECertF3e.lean`): 788 labels, 7 masters. Theorem
`f3e_reduction_of_den`: values J of the f3b integrals with IBP, zero sectors and `f3bSyms`, plus
I(ν) = J(permLabel f3eSigma ν). Coefficients: `f3bMasters` numerators over `f3bDen`.
Master index vectors: `[1,1,0,0,1,0,1,0,0]` `[0,0,0,1,1,0,1,0,0]` `[0,1,1,0,1,1,0,0,0]`
`[1,1,1,0,1,1,0,0,0]` `[0,1,0,0,1,1,1,0,0]` `[1,1,1,0,1,1,1,0,0]` `[0,0,0,1,1,1,1,0,0]`.

LR96 bridge: none on he6; to be transported from f3b by `f3eSigma`.

**Still open for `FamilyFixedLink P₀ 4 (a 4)`:** covariant limits of the five diagrams and of the
four `seTwoF` graphs listed above; the canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** by mirror from f3b [A]; subtracted margins at d ≠ 4 not computed [O].

f3e has no certificate of its own: `f3e_reduction_of_den` takes the values J of the f3b integrals.
`f3eSigma` = [2,0,1,6,5,3,4,8,7] is the mirror line map of the table above (read from f3b: f3b line
i ↔ f3e line σ[i]), and `f3eScalelessRemainder` relabelled by it is `f3bScalelessRemainder` [C].

### 3.6 f3f  (`f = 5`)

**Topology [F].** `seChord 5` = (0,4), (1,3), (2,5) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Mirror family f3d: its diagram 4−j is the reflection of diagram j here.

**Lines [F].** Line i is `seTraceDen 5 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3d line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 1 |
| 1 | D2 | k2 | 0 | 1 | photon | 2 |
| 2 | D3 | k3 | 0 | 1 | photon | 0 |
| 3 | D4 | p-k1 | 1 | 2 | 0 | 7 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 6 |
| 5 | D6 | p-k1-k2-k3 | 1 | 2 | 2 | 5 |
| 6 | D7 | p-k1-k3 | 1 | 2 | 3 | 4 |
| 7 | D8 | p-k3 | 1 | 2 | 4 | 3 |

Numerator-only denominators (ν = 0): line 8 = D9 = (k1+k2)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {1,4,5}: vertices 1–3, vertex subgraph (one open photon).
- P = {1,2,4,5,6,7}: vertices 1–5, vertex subgraph (one open photon).
- Q = {0,1,3,4,5,6}: vertices 0–4, vertex subgraph (one open photon).

**Soft regions [C].** None.

**Forest [C].** `{1, P, Q, A, PA, QA}`: **6 terms**, 0 of them with a soft letter. Minimum margin
after subtraction 1 at d = 4 (by mirror from f3d).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 5 j` |
| P | j0: `repS2` |
| Q | j4: `repS4` |
| A | j0: `seTwoG 0 0 2`; j3: `seTwoG 0 1 1`; j4: `seTwoG 0 2 1` |
| PA | j0: `repS2` |
| QA | j4: `repS4` |

Level-0 graphs: 3. Level-1: `repS2` at `x.share 5 2` = (`x.d₁ 0 2`, 0, 0); `repS4` at `x.share 5 4`
= (`x.d₁ 1 1`, 0, 0).
No soft letter, so every non-trivial term has a graph. Nested terms (PA, QA) share the level-1 graph
of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3fScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`): 52
labels, with
`f3fScalelessRemainder_zero`. Largest order of the merged numerator: 8. 189 lines of certificate
Lean in 2 files.

`f3fTarget`, `f3fMasters` are the relabelled `f3d` data (`f3fSigma`, `f3fTarget_map`,
`f3fMasters_map`; `QED/ThreeLoopE/SetECertF3f.lean`): 2657 labels, 15 masters. Theorem
`f3f_reduction_of_den`: values J of the f3d integrals with IBP, zero sectors and `f3dSyms`, plus
I(ν) = J(permLabel f3fSigma ν). Coefficients: `f3dMasters` numerators over `f3dDen`.
Master index vectors: `[1,1,0,0,1,0,0,1,0]` `[0,0,0,1,1,0,0,1,0]` `[0,1,1,0,1,0,1,0,0]`
`[1,1,1,0,1,0,1,0,0]` `[0,1,0,0,1,0,1,1,0]` `[1,1,1,0,1,0,1,1,0]` `[0,0,0,1,1,0,1,1,0]`
`[1,1,1,0,0,1,0,0,0]` `[1,1,1,1,0,1,0,1,0]` `[1,1,0,0,1,1,0,1,0]` `[1,1,0,1,1,1,0,1,0]`
`[1,1,1,0,1,1,1,0,0]` `[1,1,0,0,1,1,1,1,0]` `[0,0,0,1,1,1,1,0,0]` `[0,0,0,1,1,1,1,1,0]`.

LR96 bridge: none on he6; to be transported from f3d by `f3fSigma`.

**Still open for `FamilyFixedLink P₀ 5 (a 5)`:** covariant limits of the five diagrams; the
canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** by mirror from f3d [A]; subtracted margins at d ≠ 4 not computed [O].

f3f has no certificate of its own: `f3f_reduction_of_den` takes the values J of the f3d integrals.
`f3fSigma` = [2,0,1,7,6,5,4,3,8] is the mirror line map (f3d line i ↔ f3f line σ[i]), and
`f3fScalelessRemainder` relabelled by it is `f3dScalelessRemainder` [C]. Letters P, Q name the
blocks on vertices 1–5 and 0–4 as elsewhere, so the mirror exchanges P and Q of f3d.

### 3.7 f3g  (`f = 6`)

**Topology [F].** `seChord 6` = (0,4), (1,5), (2,3) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Self-mirror: diagrams j and 4−j are reflection partners (3 orbits).

**Lines [F].** Line i is `seTraceDen 6 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3g line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 1 |
| 1 | D2 | k2 | 0 | 1 | photon | 0 |
| 2 | D3 | k3 | 0 | 1 | photon | 2 |
| 3 | D4 | p-k1 | 1 | 2 | 0 | 6 |
| 4 | D5 | p-k1-k2 | 1 | 3 | 1, 3 | 4 |
| 5 | D6 | p-k1-k2-k3 | 1 | 2 | 2 | 5 |
| 6 | D7 | p-k2 | 1 | 2 | 4 | 3 |

Numerator-only denominators (ν = 0): line 7 = D8 = (k1+k3)², line 8 = D9 = (k2+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {2,5}: vertices 2–3, self-energy subgraph (no open photon).
- P = {1,2,4,5,6}: vertices 1–5, vertex subgraph (one open photon).
- Q = {0,2,3,4,5}: vertices 0–4, vertex subgraph (one open photon).

**Soft regions [C].** (soft photons ; electron lines near shell)

- D = (0,1 ; 3,4,6); the other lines are {2,5}.

**Forest [C].** `{1, P, Q, A, PA, QA} ∪ {1, A}·D`: **8 terms**, 2 of them with a soft letter.
Minimum margin after subtraction 1 at d = 4 (68 rays, entry bound 8).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 6 j` |
| P | j0: `repS2` |
| Q | j4: `repS4` |
| A | j0: `seTwoF 0 0 2`; j1: `seTwoF 0 1 2`; j2: `seTwoG 0 1 2`; j3: `seTwoF 0 1 1`; j4: `seTwoF 0 2 1` |
| PA | j0: `repS2` |
| QA | j4: `repS4` |

Level-0 graphs: 5. Level-1: `repS4` at `x.share 6 4` = (`x.d₁ 1 0`, 0, 0); `repS2` at `x.share 6 2`
= (`x.d₁ 1 2`, 0, 0).
**The 2 terms with a soft letter have no counterterm graph.** Nested terms (PA, QA) share the
level-1 graph of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3gScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderDEFG.lean`):
115 labels, with
`f3gScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 928. Largest order of
the merged numerator: 7. 9357 lines of certificate Lean in 17 files.

`f3gTarget`: 882 labels, indices in [-2, 3], numerator rank at most 2. Theorem
`f3g_reduction_of_den` (`QED/ThreeLoopE/SetECertF3g.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 2
symmetry entries `f3gSyms`, 3 numerator relations `f3gRels`. 7 masters `f3gMasters`; coefficients
are their numerators over `f3gDen` (degree 20 in d).
Master index vectors: `[1,1,1,0,0,1,0,0,0]` `[0,1,1,1,0,1,0,0,0]` `[0,0,0,1,0,1,1,0,0]`
`[0,0,1,1,0,1,1,0,0]` `[1,1,1,1,0,1,1,0,0]` `[1,1,0,0,1,1,0,0,0]` `[0,0,0,1,1,1,1,0,0]`.

LR96 bridge: not on he6; `he6-p5` has an unmerged `SetEBridgeF3g.lean` [U].

**Still open for `FamilyFixedLink P₀ 6 (a 6)`:** covariant limits of the five diagrams and of the
four `seTwoF` graphs listed above; the canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** completion exists at two random d [C]; fit at d = 6 succeeded, subtracted
margin 1 there [C].

### 3.8 f3h  (`f = 7`)

**Topology [F].** `seChord 7` = (0,5), (1,2), (3,4) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Self-mirror: diagrams j and 4−j are reflection partners (3 orbits).

**Lines [F].** Line i is `seTraceDen 7 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3h line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 0 |
| 1 | D2 | k2 | 0 | 1 | photon | 2 |
| 2 | D3 | k3 | 0 | 1 | photon | 1 |
| 3 | D4 | p-k1 | 1 | 4 | 0, 2, 4 | 3 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 5 |
| 5 | D6 | p-k1-k3 | 1 | 2 | 3 | 4 |

Numerator-only denominators (ν = 0): line 6 = D7 = (k1+k2)², line 7 = D8 = (k1+k3)², line 8 = D9 =
(k2+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {1,4}: vertices 1–2, self-energy subgraph (no open photon).
- B = {2,5}: vertices 3–4, self-energy subgraph (no open photon).

**Soft regions [C].** (soft photons ; electron lines near shell)

- C = (0 ; 3); the other lines are {1,2,4,5}.
- D = (0,1 ; 3,4); the other lines are {2,5}.
- E = (0,2 ; 3,5); the other lines are {1,4}.
- C2 is the two-order soft term along C. A and B carry the on-shell mass term (study, "f3h").

**Forest [C].** `{1, A, B, AB}·{1, D, E}·{1, C2}`: **24 terms**, 20 of them with a soft letter.
Minimum margin after subtraction 1 at d = 4 (36 rays, entry bound 8).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 7 j` |
| A | j0: `seTwoF 1 0 1`; j1: `seTwoG 1 0 1`; j2: `seTwoF 1 0 0`; j3: `seTwoF 1 1 0`; j4: `seTwoF 1 2 0` |
| B | j0: `seTwoF 1 0 3`; j1: `seTwoF 1 1 3`; j2: `seTwoF 1 2 3`; j3: `seTwoG 1 2 3`; j4: `seTwoF 1 2 2` |
| AB | j0: `seOneFF 2`; j1: `seOneGF 1 1`; j2: `seOneFF 1`; j3: `seOneGF 1 0`; j4: `seOneFF 0` |

Level-0 graphs: 15. Level-1: none (all five shares vanish).
**The 20 terms with a soft letter have no counterterm graph.**

**Certificate data [F].** `f3hScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderHIJ.lean`): 62
labels, with
`f3hScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 248. Largest order of
the merged numerator: 6. 3709 lines of certificate Lean in 9 files.

`f3hTarget`: 219 labels, indices in [-2, 4], numerator rank at most 3. Theorem
`f3h_reduction_of_den` (`QED/ThreeLoopE/SetECertF3h.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 1
symmetry entry `f3hSyms`. 4 masters `f3hMasters`; coefficients are their numerators over `f3hDen`
(degree 11 in d).
Master index vectors: `[1,1,0,0,1,1,0,0,0]` `[0,1,1,0,1,1,0,0,0]` `[1,1,1,0,1,1,0,0,0]`
`[0,0,0,1,1,1,0,0,0]`.

LR96 bridge: `f3h_bridge_of_den` (`QED/ThreeLoopE/SetEBridgeF3h.lean`), hypotheses include
`f3hCrossHold`; I16, I14, I10, I18 [L, abstract values].

**Still open for `FamilyFixedLink P₀ 7 (a 7)`:** covariant limits of the five diagrams and of the
eight `seTwoF` and three `seOneFF` graphs listed above; the canonical Pauli limit and its value
(section 4.2).

**Dimension near 4:** completion exists at two random d [C]; fit at d = 6 succeeded [C]; subtracted
margins at d ≠ 4 not computed [O].

The study does not take f3h as a measure of per-family cost.

### 3.9 f3i  (`f = 8`)

**Topology [F].** `seChord 8` = (0,5), (1,3), (2,4) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Self-mirror: diagrams j and 4−j are reflection partners (3 orbits).

**Lines [F].** Line i is `seTraceDen 8 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3i line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 0 |
| 1 | D2 | k2 | 0 | 1 | photon | 2 |
| 2 | D3 | k3 | 0 | 1 | photon | 1 |
| 3 | D4 | p-k1 | 1 | 3 | 0, 4 | 3 |
| 4 | D5 | p-k1-k2 | 1 | 2 | 1 | 6 |
| 5 | D6 | p-k1-k2-k3 | 1 | 2 | 2 | 5 |
| 6 | D7 | p-k1-k3 | 1 | 2 | 3 | 4 |

Numerator-only denominators (ν = 0): line 7 = D8 = (k1+k2)², line 8 = D9 = (k1+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {2,5,6}: vertices 2–4, vertex subgraph (one open photon).
- B = {1,4,5}: vertices 1–3, vertex subgraph (one open photon).
- P = {1,2,4,5,6}: vertices 1–4, self-energy subgraph (no open photon).

**Soft regions [C].** (soft photons ; electron lines near shell)

- C = (0 ; 3); the other lines are {1,2,4,5,6}.

**Forest [C].** `{1, P, A, B, PA, PB}·{1, C}`: **12 terms**, 6 of them with a soft letter. Minimum
margin after subtraction 1 at d = 4 (116 rays, entry bound 8).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 8 j` |
| P | j0: `repS0`; j1: `repS3`; j2: `repS3`; j3: `repS3`; j4: `repS1` |
| A | j0: `seTwoG 1 0 3`; j1: `seTwoG 1 1 3`; j4: `seTwoG 1 2 2` |
| B | j0: `seTwoG 1 0 2`; j3: `seTwoG 1 1 1`; j4: `seTwoG 1 2 1` |
| PA | j0: `repS0`; j1: `repS3`; j2: `repS3`; j3: `repS3`; j4: `repS1` |
| PB | j0: `repS0`; j1: `repS3`; j2: `repS3`; j3: `repS3`; j4: `repS1` |

Level-0 graphs: 6. Level-1: `repS3` at `x.share 8 3` = (∑_j `x.d₁ 0 j`, 0, 0); `repS0`, `repS1` at
`x.share 8 0`, `x.share 8 1` = (0, `x.d₂ 0`, `x.dm 0`).
**The 6 terms with a soft letter have no counterterm graph.** Nested terms (PA, PB) share the
level-1 graph of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3iScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderHIJ.lean`): 26
labels, with
`f3iScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 695. Largest order of
the merged numerator: 7. 29590 lines of certificate Lean in 42 files.

`f3iTarget`: 1103 labels, indices in [-2, 3], numerator rank at most 3. Theorem
`f3i_reduction_of_den` (`QED/ThreeLoopE/SetECertF3i.lean`), hypotheses `IBPHolds`, `ZeroSectors`, 7
symmetry entries `f3iSyms`. 9 masters `f3iMasters`; coefficients are their numerators over `f3iDen`
(degree 28 in d).
Master index vectors: `[1,1,0,0,1,0,1,0,0]` `[0,1,1,0,1,0,1,0,0]` `[1,1,1,0,1,0,1,0,0]`
`[0,0,0,1,1,0,1,0,0]` `[1,1,1,0,0,1,0,0,0]` `[1,0,0,0,1,1,1,0,0]` `[1,-1,0,0,1,1,1,0,0]`
`[1,1,1,0,1,1,1,0,0]` `[0,0,0,1,1,1,1,0,0]`.

LR96 bridge: not on he6; `he6-p5` has an unmerged, never built draft [U]; needs the numerator-master
relation of `SETE-BRIDGE-COSTS.md`.

**Still open for `FamilyFixedLink P₀ 8 (a 8)`:** covariant limits of the five diagrams; the
canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** completion exists at two random d [C]; no fit found at d = 6 (147 and 284
trial labels) or d = 5 (284 labels) [O]; subtracted margins at d ≠ 4 not computed [O].

By the study the soft factor of the C terms multiplies an on-shell two-loop self-energy block: a
product, not an elementary closed form like the ladder Beta integrals [A].

### 3.10 f3j  (`f = 9`)

**Topology [F].** `seChord 9` = (0,5), (1,4), (2,3) (vertices 0..5, incoming to outgoing); photon
k_(c+1) is chord c. Self-mirror: diagrams j and 4−j are reflection partners (3 orbits).

**Lines [F].** Line i is `seTraceDen 9 … i` = Kira D_(i+1) = position i of a certificate label.

| line | Kira | momentum | mass² | ν | on segments j | mirror: f3j line |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | D1 | k1 | 0 | 1 | photon | 0 |
| 1 | D2 | k2 | 0 | 1 | photon | 1 |
| 2 | D3 | k3 | 0 | 1 | photon | 2 |
| 3 | D4 | p-k1 | 1 | 3 | 0, 4 | 3 |
| 4 | D5 | p-k1-k2 | 1 | 3 | 1, 3 | 4 |
| 5 | D6 | p-k1-k2-k3 | 1 | 2 | 2 | 5 |

Numerator-only denominators (ν = 0): line 6 = D7 = (k1+k2)², line 7 = D8 = (k1+k3)², line 8 = D9 =
(k2+k3)².

**UV regions [C].** (margin 0 before subtraction; letters as in `SETE-E6P0.md`, lines as above)

- A = {2,5}: vertices 2–3, self-energy subgraph (no open photon).
- P = {1,2,4,5}: vertices 1–4, self-energy subgraph (no open photon).

**Soft regions [C].** (soft photons ; electron lines near shell)

- C = (0 ; 3); the other lines are {1,2,4,5}.
- D = (0,1 ; 3,4); the other lines are {2,5}.

**Forest [C].** `{1, P, A, PA}·{1, C} ∪ {1, A}·{D, CD}`: **12 terms**, 8 of them with a soft letter.
Minimum margin after subtraction 1 at d = 4 (36 rays, entry bound 10).

**Counterterm graphs.** Level-0 graphs with parent in this family [L: `parTwoF_spec`,
`parTwoG_spec`, `parOne*_spec`]; level-1 graphs with the share of this family [L:
`InnerSplit.share`]. The match with forest terms is [C] (graph combinatorics only).

| forest term | contracted graph, by segment j of the external photon |
| --- | --- |
| 1 | the five diagrams `seDiag 9 j` |
| P | j0: `repS0`; j1: `repS3`; j2: `repS3`; j3: `repS3`; j4: `repS1` |
| A | j0: `seTwoF 1 0 2`; j1: `seTwoF 1 1 2`; j2: `seTwoG 1 1 2`; j3: `seTwoF 1 1 1`; j4: `seTwoF 1 2 1` |
| PA | j0: `repS0`; j1: `repS3`; j2: `repS3`; j3: `repS3`; j4: `repS1` |

Level-0 graphs: 5. Level-1: `repS3` at `x.share 9 3` = (∑_j `x.d₁ 1 j`, 0, 0); `repS0`, `repS1` at
`x.share 9 0`, `x.share 9 1` = (0, `x.d₂ 1`, `x.dm 1`).
**The 8 terms with a soft letter have no counterterm graph.** Nested terms (PA) share the level-1
graph of their outer letter; the inner letter is part of the inner class value.

**Certificate data [F].** `f3jScalelessRemainder` (`QED/ThreeLoopE/SetETraceRemainderHIJ.lean`): 0
labels, with
`f3jScalelessRemainder_zero`. Merged labels with nonzero coefficient at d = 4: 306. Largest order of
the merged numerator: 6. 21175 lines of certificate Lean in 19 files.

`f3jTarget`: 348 labels, indices in [-2, 3], numerator rank at most 3. Theorems
`f3j_reduction_of_chainHyp` and `f3j_reduction` (`QED/ThreeLoopE/SetECertF3j.lean`; the latter off a
finite set of d), hypotheses `IBPHolds`, `ZeroSectors`. 4 masters `f3jMasters`; coefficients are
their numerators over `f3jDen` (degree 13 in d).
Master index vectors: `[0,0,0,1,1,1,0,0,0]` `[0,1,1,1,0,1,0,0,0]` `[1,1,0,0,1,1,0,0,0]`
`[1,1,1,0,0,1,0,0,0]`.

LR96 bridge: `f3j_bridge_of_den` (`QED/ThreeLoopE/SetEBridgeF3j.lean`), coefficients `f3jBridgeLR`
over `f3jDen` on I17, I14, I16, I18, hypothesis `f3jCrossHold` [L, abstract values].

**Still open for `FamilyFixedLink P₀ 9 (a 9)`:** covariant limits of the five diagrams and of the
four `seTwoF` graphs listed above; the canonical Pauli limit and its value (section 4.2).

**Dimension near 4:** no completion needed; subtracted margin 1 at d = 4, 5 and a random generic d
[C].

By the study the C terms multiply a soft factor by an on-shell two-loop self-energy block [A]. The
study recommends f3j as pilot and proposes names (`jU`, `jF`, `jSub`, …) and packets e6j-data to
e6j-residual (its section 7). None of these exists, and the pilot is **on hold**.

## 4. What a family packet proves, and what consumes it

This section replaces the unelaborated draft of the first version.

### 4.1 The contract [L as a definition]

`QED/ChainProof/SetEFixedLink.lean`, namespace `QED.ChainProof.SetEFixed`, with
`open QED.ChainProof.RegLink (regParams regFlavors)` and
`open QED.ChainProof.SetESplit (InnerSplit IsInnerSplit)`:

```lean
def FamLimit (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (x : InnerSplit) (f : Fin 10) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  EntryLim (fun ε => famVertex { P with ε := ε } Φ D x f) p' p V

def FamilyFixedLink (P₀ : Params) (f : Fin 10) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
    ∀ x : InnerSplit, IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x →
      let Lim := FamLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x f
      CovFamily P₀.m Lim ∧
        Tendsto (CovFamily.pauliAtCanonical Lim P₀.e P₀.m) (𝓝[>] 0)
          (𝓝 (((P₀.e : ℂ) ^ 6 * (a mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)))
```

A family packet proves `FamilyFixedLink P₀ f (a f)` and nothing else. Points that follow from the
binders:

- `a f` depends on (m_γ, Λ) only. It is chosen before D and x, so the packet must show that the
  value does not depend on them. The split x is unique [L: `existsUnique_isInnerSplit`].
- No covariance under mirroring is asked: it is used once, on the total.
- The vertex contains the counterterm graphs with the on-shell values in D, not the study's
  leading-coefficient terms.

### 4.2 Generic reductions available to the packet [L]

**Covariant family.** `QED/ChainProof/SetEFixedCt.lean` reduces the first conclusion to the
diagrams, and for b, e, g, h, j also to their graphs with only `fermionCt` counterterms:

```lean
theorem covFamily_famVertex_of_parts (x : InnerSplit) (f : Fin 10)
    (hD : ∀ j, CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seDiag f j) 0))
    (hF : ∀ s j l, (parTwoF s j l).1 = f → CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => clsVal { P with ε := ε } Φ D (seTwoF s j l) 0))
    (hFF : ∀ m, (parOneFF m).1 = f → CovFamily (Φ.mass Φ.openLine)
      (EntryLim fun ε => clsVal { P with ε := ε } Φ D (seOneFF m) 0)) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => famVertex { P with ε := ε } Φ D x f)

theorem covFamily_famVertex_of_diag (x : InnerSplit) (f : Fin 10)
    (hf : f = 0 ∨ f = 2 ∨ f = 3 ∨ f = 5 ∨ f = 8)
    (hD : ∀ j, CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => clsVal { P with ε := ε } Φ D
      (seDiag f j) 0)) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim fun ε => famVertex { P with ε := ε } Φ D x f)
```

Here `P Φ D` are section variables with `0 < Φ.mass Φ.openLine`, `0 < P.mγ`, `0 < P.Λ`. Already
covered: `covFamily_seTwoG`, `covFamily_seOneGF`, `covFamily_seOneGG`, `covFamily_sVal` (level 1).
Not covered on `he6`: the diagrams, and the 27 graphs `seTwoF`, `seOneFF` (a worker is on them,
`HE6-STATUS.md`).

**Pauli limit.** `QED/ChainProof/SetEJetTraceCov.lean`, namespace `QED.ChainProof.SetEJet`:

```lean
theorem tendsto_pauliAtCanonical_of_covariant_jet {e m : ℝ}
    {Lim : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex → Prop} (H : CovFamily m Lim)
    {V₀ : ℝ → Vertex} {V₀' : Vertex} {W : ℝ → Tensor}
    (hV₀ : HasDerivAt V₀ V₀' 0) (hW : ContinuousAt W 0)
    (hcov : IsLittleGroupCovariant (restMomentum m) (restMomentum m) (V₀ 0))
    (hrot : rotTensor cycC spinC spinCInv (W 0) = W 0)
    (hV : ∀ᶠ Q in 𝓝[>] (0 : ℝ), ∀ V, Lim (boostMomentum m Q) (restMomentum m) V →
      ∀ ρ, V ρ = V₀ Q ρ + ∑ μ,
        (-(Minkowski.lower (boostMomentum m Q - restMomentum m) μ : ℂ)) • W Q μ ρ) :
    Tendsto (CovFamily.pauliAtCanonical Lim e m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ *
        seCovPauliValue (V₀ 0) ((m : ℂ) • symmetricJet m (V₀ 0) (W 0))))
```

The family supplies the jet `V₀`, `W` with `hV`, the little-group covariance `hcov` of the vertex at
rest (`isLittleGroupCovariant_of_tendsto`: needs a limit independent of the direction), the cyclic
covariance `hrot`, and, to identify `symmetricJet` with a derivative, the boost covariance of the
diagonal vertex (`symmetricJet_eq`, `hasDerivAt_boost_vertex`). The finiteness of each family's
Pauli limit, argued on paper in the first version, is now `jetWeight_zero_of_isLittleGroupCovariant`
[L]. The general variants are `tendsto_pauliAtCanonical_of_jet_of_weight_zero` and
`jetPauliValue_eq_transverse` (`SetEJet.lean`). `seCovPauliValue` is the unit-mass projector; a
general `P₀.m` needs a mass scaling [O, lemma L13].

### 4.3 From ten statements to (HE₆)

[L, conditional] `fixedLinkE_of_families`:

```lean
theorem fixedLinkE_of_families (P₀ : Params) (he : P₀.e ≠ 0) (hsplit : SplitLink P₀)
    {a : Fin 10 → ℝ → ℝ → ℝ} (h : ∀ f, FamilyFixedLink P₀ f (a f)) :
    FixedLinkE P₀ fun mγ Λ => ∑ f, a f mγ Λ
```

with

```lean
def SplitLink (P₀ : Params) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
    ∀ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D s →
      ∃ x : InnerSplit, IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x ∧
        x.total = (D.d₁ (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ).openLine 1 - s.1,
          D.d₂ (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ).openLine 1 - s.2.1,
          D.dm (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ).openLine 1 - s.2.2)
```

[L] The content of `SplitLink` is `SetESplit.splitExists_reg`; on `he6` no theorem of type
`SplitLink P₀` exists. [U] `he6-p9` has `SetEFixed.splitLink` and `fixedLinkE_of_familyLinks`
(`QED/ChainProof/SetEFixedMain.lean`).

[L, conditional] The regulator limit, `QED/ChainProof/SetEAssemblyLimit.lean`, namespace
`QED.ChainProof.SetEFam`:

```lean
theorem tendsto_sum_a1SixSetE_of_families [l.NeBot] (hl : l ≤ 𝓝[≠] (0 : ℂ))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - res f (unit r.1 r.2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - res f (unitDR (4 - 2 * ε))) l
      (𝓝 (fin f : ℂ)))
    (hres : ∀ u : Fin n → ℂ, ∑ f, res f u = 0)
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) = N ε * QED.ThreeLoopE.setECombination M ε)
    (hM : M.Expansions) (hN : ContinuousAt N 0) (hN0 : N 0 = 1) :
    Tendsto (fun r : ℝ × ℝ => ∑ f, a f r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 QED.ThreeLoop.a1SixSetE)
```

`isFormFactorPair_vertexSetE_pauli_limit_of_families` adds `FixedLinkE P₀ (fun mγ Λ => ∑ f, a f mγ
Λ)`, `P₀.e ≠ 0`, `0 < P₀.m` and concludes (HE₆). `a1SixSetE_eq` identifies the two constants. The
implicit `a`, `fin : Fin 10 → …`, `res : Fin 10 → (Fin n → ℂ) → ℂ`, `unit : ℝ → ℝ → Fin n → ℂ`,
`unitDR`, `dr : Fin 10 → ℂ → ℂ`, `M : SetEMasters`, `N : ℂ → ℂ` are variables.

So besides the ten `FamilyFixedLink`, (HE₆) needs [O]:

| input | content | depends on |
| --- | --- | --- |
| `hmodel` | a f − res f(unit) → fin f, with the same a f as in the family statement | res, units (L4), family majorant |
| `hDR` | dr f − res f(unitDR) → the same fin f | DR integrals (P7), L4 |
| `hres` | ∑ res f = 0 identically | `SETE-RESIDUAL` |
| `hasm` | ∑ dr f = N · `setECombination` | L7 |
| `hM` | the master expansions | at `f834811` [L, not on this branch]: `tendsto_setECombination_physical_of_three` (`SetEMastersPhysicalRemaining.lean`), three open inputs: `i1PInt 0 = setELaurentI1 0`, the second coefficient of `i4PInt`, `deriv setEI7F 0 = setEI7F1` |

No packet is recorded as owning `hmodel` and `hDR` (section 8).

### 4.4 The superseded draft

| draft name | now | status |
| --- | --- | --- |
| `Data.diag` | `SetEEnum.seDiag` | superseded [L] |
| `Data.ct` | `SetEFixed.famCt` | superseded [L] |
| `Data.shared` with one triple δ f | `famLevelOne` with `InnerSplit.share x f k` | superseded; the draft shape was wrong (the share depends on the graph) |
| `Data.tree` | `treeVertex` | superseded [L] |
| `Data.IsSplit`, `SplitExists` | `IsInnerSplit`, `splitExists_reg`, `SplitLink` | superseded [L] |
| `famVertex`, `FamLimit` | `SetEFixed.famVertex`, `FamLimit` | superseded [L] |
| `FamilyFixedLink` | `SetEFixed.FamilyFixedLink` (no `X`, no `s`) | superseded [F] |
| `VertexSplit` | `familyVertex_setE_eq_families` | superseded [L] |
| `TreeIsGamma` | `treeVertex_eq`, `pauliAtCanonical_treeVertex` | superseded [L] |
| `FixedLinkOfFamilies` | `fixedLinkE_of_families` | superseded [L, conditional] |
| `LimitOfFamilies` | `tendsto_sum_a1SixSetE_of_families` | superseded [L, conditional] |
| `FamilyRegLimit`, `FamilyExport` | no definition; the limits are the hypotheses `hmodel`, `hDR` | superseded in form; proofs [O] |
| `Data.nUnit`, `unit`, `unitDR`, `res`, `dr` | variables of `SetEFam` | still undefined [O] |

## 5. Scaleless completions over ℤ[d]

A certificate target drops integrals in scaleless sectors. Away from d = 4 the d = 4 tables are not
enough: combined with `f3xTarget` at d ≠ 4 they bring back power divergences with coefficient
O(d − 4) [C, study section 5]. A completion over ℤ[d] is then needed.

| family | needed | in Lean [F] | missing [O] | offline evidence |
| --- | --- | --- | --- | --- |
| a | yes | `f3aScalelessRemainder` (91 labels, d = 4), `_zero` | completion over ℤ[d] | exists at two random d; d = 6 trace fit |
| b | yes | `f3bScalelessRemainder` (115), `_zero` | completion | exists; d = 6 fit; d = 5 fit failed |
| c | yes | `f3cScalelessRemainder` (79), `_zero` | completion | exists; d = 6 fit |
| d | yes | `f3dScalelessRemainder` (52), `_zero` | completion | exists; d = 6 fit |
| e | yes | `f3eScalelessRemainder` (115), `_zero` | completion | mirror of b [A] |
| f | yes | `f3fScalelessRemainder` (52), `_zero` | completion | mirror of d [A] |
| g | yes | `f3gScalelessRemainder` (115), `_zero` | completion | exists; d = 6 fit |
| h | yes | `f3hScalelessRemainder` (62), `_zero` | completion | exists; d = 6 fit |
| i | yes | `f3iScalelessRemainder` (26), `_zero` | completion | exists; no d = 5 or d = 6 fit |
| j | **no** | `f3jScalelessRemainder` = [] and `f3jTarget` over ℤ[d] | nothing for the completion | margin 1 at generic d |

"Exists" means: a combination of zero-sector labels restores the d = 4 margins (up to margin 1) on
the bare fan rays at two random d, and the linear system has the same rank there as at d = 4. The
study argues from this that the completion can be chosen S(4) + O(d − 4) [A], and says that it does
not show that this completion equals the true trace numerator.

To be produced for each family that needs one [O]: the coefficients over ℤ[d]; the zero-sector check
(the existing `_zero` theorems use `decide +kernel` on `zeroPred`); the named d-dimensional
numerator
of D-60 with its d = 4 check; and the identity numerator(d) = target(d) + completion(d). The last
two
are needed for f3j too.

## 6. Glue lemmas and packets

### 6.1 Glue lemmas

| id | content | status |
| --- | --- | --- |
| L1 | diagram representatives | **done** [L]: `seDiag`, `seDiag_props`, `nodup_seSig`, `relabelK_repE_inj` |
| L2 | counterterm representatives, partition | **done** [L]: `seTwoF`…`seTree`, `exists_rep_setE`, `existsUnique_rep_setE`, `sum_setE`, `familyVertex_setE_eq_classes` |
| L3 | no-loop remainder on shell, split by inner topology | **done** [L]: `noLoop_onShell`, `existsUnique_isInnerSplit`, `total_eq_noLoopRemainder`, `exists_split`, `splitExists_reg` |
| L4 | units, residuals, DR family values | **open** [O]; variables in `SetEFam` |
| L5 | jet value as averaged projected trace | **done** [L]: `jetPauliValue_eq_seCovPauliValue`, `jetWeight_zero_of_isLittleGroupCovariant`, `tendsto_pauliAtCanonical_of_covariant_jet` |
| L6 | class sum to family sum | **done** [L]: `levelOneHom`, `sum_sVal_share`, `sum_famCt`, `familyVertex_setE_eq_families` |
| L7 | assembly identity | **open** [O]. Pieces: three bridges [L]; normalization and counterterm totals [C] |
| L8 | ∑ res = 0 | **open** [O]; the residual question, not this packet |
| L9 | sums of covariant families; counterterm class limits | **partly** [L]: `covFamily_sum`, `covFamily_add`, `covFamily_smul`, `tendsto_pauliAtCanonical_sum`, `covFamily_seTwoG`, `covFamily_seOneGF`, `covFamily_seOneGG`, `covFamily_sVal`. **Open**: `seTwoF`, `seOneFF` graphs; diagrams |
| L10 | mirror symmetry | **done** [L]: `isOpenLineOnly_ccC`, `chargeConj_familyVertex_setE`, `isMirrorRel_setE` |
| L11 | the tree has zero Pauli projection | **done** [L]: `treeVertex_eq`, `covFamily_treeVertex`, `pauliAtCanonical_treeVertex` |
| L12 | the two constants `a1SixSetE` | **done** [L]: `a1SixSetE_eq` |
| L13 | mass scaling, certificates at m = 1 against `P₀.m` | **open** [O] |
| L14 | integrability at ε > 0 | **done** [L]: `jointEnergyFirstIntegrable_openLine_graded` |
| L15 | model side of a family: ε → 0 limit as loop or parameter integrals, with numerator `seCovNumerator` | **open** [O]. [U] `he6-p9` has `SetECtLineAmp.lean`, `SetECtLineRoute.lean` (open-line amplitude, routed value) |

### 6.2 Packets

| packet | status on `he6` |
| --- | --- |
| P1 assembly limit | **done** [L]: `a1SixSetE_eq`, `tendsto_sum_a1SixSetE_of_families`, `isFormFactorPair_vertexSetE_pauli_limit_of_families` (both conditional) |
| P2 mirror | **done** [L]: `SetEMirror.lean` |
| P3 enumeration | **done** [L]: `SetEEnum*.lean` |
| P4 d = 4 traces | **on hold**; nothing on `he6`. [U] `he6-p4`, partial (f3h) |
| P5 bridges | f3h **done** [L]: `f3h_bridge_of_den` (abstract values). Others **on hold**. [U] `he6-p5`: a, b, d, g, and a never built i |
| P6 jet trace | **done** [L]: `SetEJetTrace*.lean` |
| P7 DR integrals | per-family; **not started** for the family topologies, as far as the repository shows. At `f834811` [L] there are f3c values for the masters only, `f3cI6` and `f3cI7`, with `IBPHoldsAt` at labels nonpositive off six lines (`SetEF3cValDef.lean`) |
| P8 level-1 split | **done** [L]: `SetESplit*.lean` |
| P9 fixed-link glue | **merged part done** [L]: `SetEFixed{Family,Split,Cov,Tree,Ct,Link}.lean`; conditional on the ten statements and `SplitLink`. [U] `he6-p9`: `SetEFixedMain.lean`, `SetEFixedPhysical.lean` |
| P10 counterterm numerators | offline part **done** [C]; Lean [U] `he6-p10` (`SetECtNum*.lean`) |
| P11 model-numerator pilot (f3h) | per-family; **on hold** |

## 7. Questions

### 7.1 Answered

| question of the first version | answer |
| --- | --- |
| factor between Y − (d−1)² T₁ and F₂ | [C] `SETE-NORMALIZATION.md`; three-loop factor inferred; no Lean |
| multipliers of the F1a, F2a, F2b pieces | [C] `SETE-COUNTERTERMS.md` (section 2.6), for the total; Ward identity assumed |
| soft regions per family | [C] `SETE-E6P0.md` section 3 (section 3 here) |
| separate ε → 0 limits of the two-loop self-energy classes | [L] `existsUnique_isInnerSplit` (with `exists_se`, `exists_vtx` in `SetESplitLimit.lean`) |
| is each family's Pauli limit finite separately | [L] for covariant jets: `jetWeight_zero_of_isLittleGroupCovariant` |
| enumeration, mirror, regrouping | [L] sections 2.5, 2.6 |
| do the margins hold | [C] yes at d = 4 for all ten, with the subtractions of the study |

### 7.2 Open

- **A choice for Scott (D-67.3).** The study does not pass in the plain form of D-67.1. It uses the
  **nested-forest subtraction**, the first fallback D-67.3 lists, in every family except f3c.
  Choosing a
  route K fallback is Scott's decision (`HE6-LAUNCH.md`); no decision on it is recorded.
- In addition f3h needs an on-shell mass term and a two-order soft term, which D-67 does not list.
- [O] Does the divergent residual (face values plus counterterm graphs) cancel as one ring identity
  in
  both schemes (`SETE-RESIDUAL`, owned by the laptop session)?
- [O] Does the choice of subtraction fallback affect the residual functions `res f`?
- [O] Named d-dimensional numerators and completions over ℤ[d] (section 5).
- [O] Concrete DR integrals for the family topologies satisfying `IBPHolds`, `ZeroSectors` and the
  symmetry entries, and `f3hCrossHold`, `f3jCrossHold` for them.
- [O] The explicit uniform majorant; margins give integrability only by a toric argument [A].
- [O] Who proves `hmodel` and `hDR`, and where the split between a family packet and a later one
  lies.
- [A] f3b, f3e, f3g, f3h, f3i, f3j need the auxiliary line parameter of the ladder pilot (UV face
  values converge for Re d < 4, soft ones for Re d > 4); f3a, f3c, f3d, f3f do not.

## 8. Inconsistencies found

Reported, not resolved.

1. **Numbering: none between the study, the trace kinematics, the certificate families and
   `seChord`** (section 2.3). The hazards are the 1-based D and segment numbers of the first version
   and the reversed numbering of the level-1 representatives.
2. **Forest terms without a counterterm graph.** Every term with a soft letter: b 12, e 12, g 2,
   h 20, i 6, j 8, in all 60. There is no counterterm vertex for a soft region. All soft-free terms
   have graphs, and all 66 level-0 graphs and every level-1 share are reached.
3. **The correspondence is not one to one.** {P} and {PA} (and the like) share one level-1 graph; a
   term has different graphs for different j, and none for some j; a self-energy letter covers both
   `fermionCt` graphs and an external-vertex `gaugeCt` graph.
4. **Counts in the first version.** Its "G1, F1 on 1loop skeleton: n" counted (graph, parent
   diagram)
   pairs, not graphs. For i and j, "G1: 3" is the single graph `repS3` met in three diagrams.
5. **Contract against assembly.** `HE6-STATUS.md` and `SetEFixedLink.lean` give a family packet
   exactly `FamilyFixedLink`. The assembly also needs `hmodel` and `hDR` for the same `a f`; D-67.1
   asks one majorant to give both limits. No recorded packet states them.
6. **Plan against study.** D-67.1 says soft regions are subtracted by closed-form terms as in the
   ladder pilot. The study says the C terms of f3i and f3j contain on-shell two-loop blocks and are
   not elementary closed forms.
7. **Mass counterterm names.** `SETE-NORMALIZATION.md` writes the mass term as −dm·V1 with bare mass
   1 − dm. `SETE-COUNTERTERMS.md` writes +μ·V1 with μ = δm − δ₂, δm apparently being the Lean entry
   of `Wick.vertexFactor` (δ₂ p̸ + δm m). Neither note states the relation between its dm and
   the other's δm. Signs not checked here.
