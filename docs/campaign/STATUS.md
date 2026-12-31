# Campaign status

[Campaign HQ](../../README.md) · [Decisions](DECISIONS.md) · [Findings](FINDINGS.md) ·
[Progress ledger](progress.json)

**As of 2026-12-31.** One, two and three loops are complete, including the muon and tau terms at two and three loops. Four loops: the coefficient from all 891 diagrams is proved and merged; every diagram belongs to a group or set with a proved number. All files behind this coefficient have been compiled again from an empty folder, starting from the archives (D-105). Since 2026-12-31 the muon and tau terms of four groups are proved and frozen as well (D-107, [audit](FOUR-MUON-TAU-AUDIT.md)). The numbers are the 478 diagrams of group V outside set 3 as one sum to 50 decimals (D-100, [record](FOUR-V-478.md)) and, as before, the first 413 diagrams: 55 with one frozen theorem for each of their four groups (D-75 to D-77, [audit](FOUR55-AUDIT.md)), the 6 of group II(b) to 44 decimals (D-78, [audit](FOUR-IIB-AUDIT.md)), the 3 of group I(c) to 51 decimals (D-79, [audit](FOUR-GROUPS-AUDIT.md)), the 15 of group I(d) to 59 decimals (D-80, [audit](FOUR-ID-DECIMALS-AUDIT.md)), the 18 of group IV(a) to 50 decimals (D-81, D-96, [audit](FOUR-IVA-DECIMALS-AUDIT.md)), the 150 of group III to 50 decimals (D-82, [audit](FOUR-III-DECIMALS-AUDIT.md)), the 60 of group IV(b) to 50 decimals (D-86, [audit](FOUR-IVB-DECIMALS-AUDIT.md)), the 48 of group IV(c) to 50 decimals (D-89, [audit](FOUR-IVC-DECIMALS-AUDIT.md)) and the 18 of group IV(d) to 50 decimals (D-90, [audit](FOUR-IVD-DECIMALS-AUDIT.md)); these later statements are not frozen. The exact formulas are D-83 for IV(d) ([audit](FOUR-IVD-AUDIT.md)) and D-84 for IV(b) and IV(c) ([audit](FOUR-IVBC-AUDIT.md)); for these three groups the contribution is also proved to be the limit of dimensionally regularized integrals (D-85, D-90) ([progress by group](../../README.md#the-891-diagrams-by-group)).

- **One loop: complete.** The headline (H) proves F₂ → α/2π and g → 2(1 + α/2π) from the general Wick model with its own LSZ amplitude (D-21). The one-loop numerical pilot (Phase 3) is complete (D-34, D-35).
- **Two loops: complete** in its stated scope (D-44): the headline (HV₃), 16π⁴F₂/e⁴ → A₁⁽⁴⁾ = 197/144 + π²/12 − (π²/2) ln 2 + (3/4)ζ(3) (D-46 to D-48), and with heavy leptons (HM₂) (D-51). The electron $g$ through two loops, from the LSZ amplitude and with heavy leptons, is proved and frozen: `landeFactor_through_two_loops` (D-88, [audit](LANDE2-AUDIT.md)).
- **Three loops: complete** in its stated scope (mass-independent, electron block): the total (H₆), 64π⁶F₂/e⁶ → A₁⁽⁶⁾ of Laporta and Remiddi, and the five sets (a) to (e) are proved and sealed (D-61, D-65, D-69, D-71). With heavy leptons: the limit theorem (HM₆) is sealed (D-73); the numerical total with muon and tau (HMμτ) is sealed (D-74). No draft anchor remains. The electron $g$ through three loops, from the LSZ amplitude and without heavy leptons, is proved and frozen: `landeFactor_through_three_loops` (D-91, [audit](LANDE3-AUDIT.md)). The LSZ amplitude and the 1PI vertex have the same magnetic moment through every L ≤ 4 loops: `isLSZResponseMomentThrough_iff_vertex`. With the muon and the tau, $g$ through three loops is `exists_landeFactor_muon_tau`; with any number of heavier leptons, `exists_landeFactor_lepton`; the equivalence with any number of other leptons and at every number of loops, `isLSZResponseMomentThrough_iff_vertex_lepton` (D-93, [audit](LANDE4-AUDIT.md)).
  - **Set (d).** (Sd₃), (MD₁), (MD₂), (HD₀) are sealed (D-61). The masters are proved, including I₂, I₃, I₅, I₁₂ (`hasTruncLaurent_setDMasterI2/I3/I5/I12`), and so is the master identification D8 (`d8MasterSum_eq_physicalCombination`). Of the model link, proved: the fixed-regulator link (`fixedLink_setD`), the photon limit (`tendsto_sdPauliFlavour`), the dimension-4 merged integral at unit mass (`ainf_one_eq_merged`, route β, D-66) and the limit of the regulated reduction (`tendsto_sdTargetSum_nonreal`). Also proved: heavy-loop decay (`regLimitPV_sdPauliValue`), domination (`sdMerged_dominated`) and identification (`ainf_eq_a1SixSetD`) of the merged integral (D9), and the headline with the frozen statement (`QED.ChainProof.SetDHeadline.isFormFactorPair_vertexSetD_pauli_limit`, standard axioms). (HD₆) is **sealed** (2026-12-24, D-69), after an [independent audit](HD6-AUDIT.md) of the proof and an independent seal audit. The full `lake build`, the guard and `frozen_abi.py --check` pass. Not run: the Comparator, external checkers.
  - **Set (e).** The five companions are sealed (D-65), and the headline (HE₆) is **sealed** (D-71) after an [independent audit](HE6-AUDIT.md). All masters are proved, `I₁` last (`i1PInt_zero`). The model link goes by route K (D-67, D-68, D-70); dimensional regularization is only a tool: Lean compares the regulated four-dimensional model with explicit densities in d dimensions and proves that both have the same limit at d = 4 (`tendsto_cross`, `letterAlg`). It is not claimed that for d ≠ 4 these densities are the dimensionally regularized diagrams, and the theorem does not need it. Packets and their history: [HE6-STATUS.md](HE6-STATUS.md).
  - **Total.** (H₆) is **sealed** (D-71): `QED/TotalProof/Assembly.lean` combines the five sets (`isFormFactorPair_vertexOrderSeven_pauli_limit_of_sets`).

Details of the earlier stages are in [DECISIONS.md](DECISIONS.md), the [ledger](progress.json), [TWO-LOOP-UNITS.md](../TWO-LOOP-UNITS.md) and [TWO-LOOP-DERIVATION.md](../TWO-LOOP-DERIVATION.md) (wording corrections: D-42).

Milestones (see the [ledger](progress.json)):

| Milestone | Status |
| --- | --- |
| SPEC.SOURCE, SPEC.ROUTE, SPEC.ENV | done, on the evidence below |
| SPEC.STATEMENTS | done for the one-loop result: every source-facing declaration of packets 1–6c and the headline packet reviewed, approved and frozen (D-11, D-12, D-14, D-15, D-16, D-18, D-20, D-24, D-26, D-27, D-28, D-30, D-31, D-33) |
| L1.MODEL | done: the regulated order-e³ Wick model with Pauli–Villars regulator fermions (packets 5, 6a), sealed and audited |
| L1.PROJECTION | done: the decomposition (63.18) of the one-loop vertex exists and is unique (packet 2, (G)) |
| L1.INTEGRAL | done: the closed form of the one-loop vertex, and its well-definedness (E) |
| L1.LIMITS, L1.COEFFICIENT | done for the (62.40) diagram under D-5: F₂ → e²/8π² = α/2π, so C₁ = 1/2, jointly as q², m_γ → 0⁺ and Λ → ∞ (packet 2, (I)) |
| L1.OBSERVABLE | done: both magnetic-moment definitions of D-9, their equivalence O-24, and g → 2(1 + α/2π) for each (packets 4a and 4b) |
| L1.VERTEX | done: the order-e³ 1PI part of the Wick expansion with all counterterms is iZ₁eγ^μ plus the regulated (62.40) diagram (O-1, O-2), and its ε → 0⁺ limit is the vertex function (packet 5) |
| L1.ASSEMBLY | done: the headline theorem (H) is proved and audited (D-33); fresh-checkout rebuild clean; Comparator challenge passes (con-ron, NanoDa, Lean kernel); independent end-to-end audit: proved as advertised; errata record updated (D-21) |
| NUM.ARITHMETIC, NUM.INTEGRATION, NUM.CERTIFICATE, NUM.VALIDATION | done (Phase 3, one-loop pilot): integer interval arithmetic and the box-partition checker with soundness theorems; certified enclosures (Q₁)–(Q₃) of the regulated Pauli form factor and the CODATA contribution bound (Q₄); invalid certificates rejected (D-34, D-35) |
| L2.ENUMERATION | done: the order-e⁵ 1PI vertex is the signed sum of the nine classes of five gauge vertices, each with coefficient one under momentum conservation, plus the counterterm contractions (O2-2); the Furry pair cancels (O2-3); every term is a genuine integral ((HV₀), D-45) |
| L2.RENORMALIZATION | done: the one-loop Ward identity δ₁ = δ₂ ((WI₁), D-40), the counterterm halves of the units in closed form, and the infrared cancellation in S + C (V_k + V_m + F₂⁽²⁾ = 0 at every photon mass) |
| L2.COEFFICIENT | done: the five unit links proved and summed to A₁⁽⁴⁾ exactly; the enclosure −0.3285 < A₁⁽⁴⁾ < −0.3284 ((U₂), D-39) |
| L2.ASSEMBLY | done: the headline (HV₃) proved, sealed and audited (D-46); the two-loop Comparator challenge passes con-ron, NanoDa and Lean's kernel (D-47); fresh-checkout rebuild clean, ABI 144/144, 51 axiom reports all standard (D-48) |
| L3.LEPTONS, L3.MODEL, L3.SETA, L3.SETB, L3.SETC, L3.SETD, L3.SETE, L3.ASSEMBLY | done, on the evidence in the [ledger](progress.json) |
| MASS3.STATEMENT, MASS3.VACUUM | done (D-73): muon and tau terms at three loops, 50 diagrams. Sealed: the limit theorem (HM₆) for any number of heavy leptons, (Mu₇), (Mu₈); proved: numerical bounds of all vacuum-polarization terms at the muon and tau mass ratios. [Independent audit](MASS3-AUDIT.md) |
| MASS3.LIGHT, MASS3.TOTAL | done (D-74). Sealed: the numerical total with muon and tau (HMμτ), 1.181233 < C < 1.181235. Proved for it: the exact formula of the light-by-light term (`lblLepton_eq_lblMaster`), its leading constant 3/2 ζ(3) − 19/16 (`lblLead_eq`) and the bound of the remainder (`targetRem`). The interval sees the muon, not the tau. [Independent audit](MASS3-TOTAL-AUDIT.md) |
| HIGH.QUAD (before D-71: L3.QUAD) | planned; moved to the track for four and five loops, not needed for the exact three-loop value |

## Reporting fields

```text
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0 (scripts/check_frozen_anchors.py: FROZEN-ANCHOR GUARD OK)
DRAFT_IMPORT_VIOLATIONS: 0 (same guard run)
SEALED_THIS_TURN: 1 — (HMμτ) exists_isOrderSevenPauliLimit_muon_tau (D-74); see MASS3-TOTAL-AUDIT.md
```

| Field | Value |
| --- | --- |
| Model / prescription | Perturbative QED in Feynman gauge with the on-shell scheme, starting from a momentum-space Wick expansion at order $e^3$ (D-8). The one-loop pilot uses a Pauli–Villars photon (mass $\Lambda$) and a photon mass $m_\gamma$, with Minkowski loop integrals defined by the energy-first prescription M1 ([REGULARIZATION.md](../REGULARIZATION.md); D-5). The magnetic moment has two definitions, the source's wave-packet definition and the vertex response, proved equivalent (D-9). |
| Base commit for this work | `67a0e50`. The landing commits follow it on `main`. |
| Retained external inputs | none. No conditional results exist. |
| Proved source-facing results | (E) `QED.OneLoop.vertexLimit_existsUnique`: the regulated one-loop vertex is well defined. (F′) the characterization of the one-loop vertex `QED.OneLoop.vertexOneLoop`. (G) `existsUnique_isFormFactorPair_vertexOneLoop`: for e ≠ 0 and q² > 0 the decomposition (63.18) exists and is unique. (I) `isFormFactorPair_vertexOneLoop_pauli_limit`: near q², m_γ → 0⁺ and Λ → ∞, every form-factor pair has F₂ within η of e²/8π² = α/2π, uniformly over the momenta. Packet 3: (K) the charge condition (63.1) fixes a unique counterterm Z₁; (N) the counterterm shifts only F₁ (O-8); (M) F₁(0) = 1 (64.2) at fixed regulators. Packet 4a: (R) the response magnetic moment exists and is unique; (R′) with the charge-normalized counterterm, g = 4mμ/e → 2(1 + α/2π) (64.17) jointly as m_γ → 0⁺ and Λ → ∞. Packet 4b: (W₄) for the source's wave-packet definition (64.4)–(64.9), the undamped position integral converges absolutely and, as the packet narrows, the source μ tends to the response μ (O-24); (W₅) g → 2(1 + α/2π) for the source definition. Scope: the (62.39) vertex function under D-5, with current matrix elements read from the amputated vertex (O-3). Packet 5: (W₁) the order-e³ 1PI part of the Wick expansion with all counterterms is iZ₁eγ^μ plus the regulated (62.40) diagram, with coefficient one and no closed-loop sign (O-1, O-2); (W₂) its ε → 0⁺ limit is the vertex function. Packet 6a: (Y₁) packet 5 is a special case of the general Wick model with Pauli–Villars regulator fermions. Packet 6b: (Z₁), (Z₂) the one-loop self-energy and vacuum polarization exist in covariant form; (Z₆), (Z₉) the on-shell conditions (62.27) and (62.11) fix δ₂, δ_m and δ₃ uniquely. Packet 6c-1: (L₁) the LSZ amplitude of the electron current exists and is unique. Packet 6c-2: (L₃) it equals ū′V^μu plus a photon-leg term e·q²D(q²)Π(q²)ū′γ^μu; (L₄′), (L₅′), (L₇′) the charge condition and both magnetic-moment definitions restated with the LSZ amplitude are equivalent to packets 3, 4a and 4b. Packet T1: (T₁₂) the joint energy-first integral is (D) at one loop; (T₁₃) a contraction with at most one loop has its packet 6a value; (T₁₄) through order 2nf + nA + 1 the two-loop 1PI function is packet 6a's. Packets T2 and T4 (D-39, D-40, approved D-43): (U₂) `QED.TwoLoop.a1Four_bounds`, −0.3285 < A₁⁽⁴⁾ < −0.3284; (WI₁) `QED.WickModel.δ₁_eq_δ₂`, the one-loop Ward identity δ₁ = δ₂ at fixed regulators, for e ≠ 0 and m, m_γ, Λ > 0, on shell (Z₅) and with (K₀). Headline (H): from the general Wick model with on-shell counterterms and the LSZ amplitude, F₂ within η of α/2π and both Landé factors within η of 2(1 + α/2π) near the regulator limit, for every δ₃; (H₀′) the LSZ form factors are well defined. The Comparator challenge and the fresh-checkout audit (D-21) remain. |
| Pending author decisions | None (D-71: (HE₆) and (H₆) sealed; D-68: route K amended; D-69: (HD₆) sealed). (D-66, 2026-12-10: D9 route β approved.) D-64 (2026-12-02): the set (e) and total statement packet approved and frozen; D-65: the five set (e) companions sealed. Rulings so far: D-1, D-8, D-9, D-10, D-11, D-12, D-14, D-15, D-16, D-17, D-18, D-19, D-20, D-21, D-22, D-23, D-24, D-25, D-26, D-27, D-28, D-29, D-30, D-31, D-32, D-33, D-34, D-35, D-36, D-37, and D-38 (packet T1, 2026-11-17), and D-43 (2026-11-18: packets T2, T4 and T3 of D-39–D-41 approved as written, including D-41's two quantifier readings), D-44 (2026-11-18: rulings on an independent strategy review), D-45 (2026-11-18: the integrability companion (HV₀) approved, frozen and sealed), D-46 (the seal of (HV₃), a record), D-47 (the Comparator runs, a record), and D-48 (fresh-checkout audit; L2.ASSEMBLY closed). D-49 (2026-11-18: Phase 5 targets, order of limits, value form and model extension), D-50 (2026-11-18: the Phase 5 Stage 0 packet approved and frozen), D-51 (the seal of (HM₂), a record: Stage 0 complete), D-52 (three-loop scope for the vacuum-polarization chains) and D-53 (2026-11-19: the Stage 1a packet, sixth-order set (b), approved and frozen). D-63 (2026-12-02: the D-58 packet approved with its default answers; set (e) level-1 data Q-e1; Laporta 2001 pinned; model-link wave-2 route). |

## Work completed

This section is the record of the one-loop stage, in the words of that time ("in progress" and "remain" refer to
November 2026). The two- and three-loop stages are recorded in [DECISIONS.md](DECISIONS.md) and in the audits.

- **Sources** ([SOURCES.md](../SOURCES.md), D-6).
  - Primary source: the Srednicki draft, chapters 58 and 62–64. Secondary
    source: the Kaplunovsky vertex notes. Three background sources.
  - All are pinned by SHA-256 in
    [`sources/manifest.json`](../../sources/manifest.json), with the bytes in an
    untracked cache (D-2).
  - Every chain item from the Lagrangian to $g=2(1+\alpha/2\pi)$ is mapped to
    pages and equations.
- **Conventions** ([CONVENTIONS.md](../CONVENTIONS.md), D-7). The source's
  conventions, with a dictionary to the mostly-minus convention.
- **Route** ([REGULARIZATION.md](../REGULARIZATION.md), D-5).
  - Three regulator routes compared, with a reasoned choice for the pilot.
  - A definition of the Minkowski loop integral, needed because Feynman $i\epsilon$
    integrals are not Lebesgue integrals (F-1).
  - Renormalization conditions, gauge, order of limits, positivity bounds, and
    the explicit regulator dependence of the target.
- **Derivation** ([ONE-LOOP-DERIVATION.md](../ONE-LOOP-DERIVATION.md)).
  - Stages 0–5, from model data to the magnetic interpretation, with
    obligations O-1 to O-23.
  - The carriers needed for the exact declarations, and why the form factors
    need an existence-and-uniqueness theorem first.
- **Findings** ([FINDINGS.md](FINDINGS.md)).
  - F-1: the Minkowski integral is not absolutely convergent.
  - F-2: the regulator deviates from the source's.
  - F-3 to F-6: four source misprints, verified against the pinned bytes and
    the author's errata.
  - F-7 and F-8: source gaps.
  - F-9: secondary-source misprints.
  - F-10: a units convention in a background source (not an erratum).
  - F-11: a source erratum (the wave-packet width on p. 383), verified twice.
- **Mathlib inventory** ([MATHLIB-INVENTORY.md](../MATHLIB-INVENTORY.md)).
  61 topics: 44 available, 8 partial, 9 missing. The worker verified the names
  by grep; 26 sampled names were then elaborated in Lean.
- **Lean environment** (D-3, D-4). Lean `v4.35.0` and Mathlib `v4.35.0`
  (`56a00585…`), package `qed`, library `QED` built with `.andSubmodules`.
- **First proved infrastructure** (milestone L1.MODEL is in progress; this is
  not a source-facing result):
  - `QED/Algebra/Minkowski.lean`: the mostly-plus metric, `dot`, `lower`, and
    `metric_mul_metric`.
  - `QED/Algebra/Dirac.lean`: the Weyl gamma matrices of (36.7), the Clifford
    relation `gamma_anticomm` (36.9), `β` (38.8) with
    `beta_mul_conjTranspose_gamma_mul_beta`, `slash` with `slash_mul_slash`,
    and `lorentzGen` (40.3).
  - `QED/Algebra/Gordon.lean` (milestone L1.PROJECTION, in progress):
    `gamma_mul_gamma` ($\gamma^\mu\gamma^\nu=-g^{\mu\nu}-2iS^{\mu\nu}$),
    `gamma_mul_slash` (38.19), `slash_mul_gamma` (38.20), and the Gordon
    identity `gordon` (38.18). The identity is stated for any column vector $u$
    with $(\not p+m)u=0$ and any row vector $w$ with $w(\not p'+m)=0$ (obligation
    O-14).
  - `QED/Algebra/Contraction.lean`: `gammaLower`, the anticommutators
    $\lbrace \gamma_\mu,\not a\rbrace =-2a_\mu$ and $\lbrace \not a,\not b\rbrace =-2(a\cdot b)$, the
    recursion `contract_mul_slash`, and the contraction identities (47.18)–(47.21)
    at $d=4$. These are the identities obligation O-4 uses.
  - `QED/Algebra/Spinor.lean`: the Dirac adjoint `bar` (38.7), the rest spinors
    (38.6), the closed-form spinors $u_s(p)=(m-\not p)u_s(0)/\sqrt{2m(m+p^0)}$, the
    Dirac equations (38.1) and (38.16), the normalization
    $\bar u_{s'}(p)u_s(p)=2m\delta_{s's}$ (38.17), and `gordon_spinor`.
  - `QED/Integration/EnergyIntegral.lean` (milestone L1.INTEGRAL, in progress):
    obligation O-7, the loop-energy integrals with Wick rotation replaced by
    analytic continuation.
    - Real integrals: $\int(1+t^2)^{-2}=\pi/2$ and $\int(1+t^2)^{-3}=3\pi/8$.
    - A locally uniform lower bound near the slit plane.
    - The continuation principle `integral_sq_add_zpow_of_real`.
    - On the slit plane: $\int(t^2+z)^{-2}=\frac{\pi}{2}z^{-3/2}$,
      $\int(t^2+z)^{-3}=\frac{3\pi}{8}z^{-5/2}$, and
      $\int t^2(t^2+z)^{-3}=\frac{\pi}{8}z^{-3/2}$.
    - The mostly-plus forms $\int(-t^2+w)^{-3}=-\frac{3\pi}{8}(-w)^{-5/2}$ and
      $\int t^2(-t^2+w)^{-3}=-\frac{\pi}{8}(-w)^{-3/2}$.
- **Administration** (D-1, D-10). The repository was made public at the
  author's instruction, and `jaumededios` was invited with write access. It is
  now licensed under Apache-2.0: `LICENSE`, plus the header line in every Lean
  file.
- **More infrastructure** (2026-11-08):
  - `QED/Algebra/SpinorBoost.lean`: the closed-form spinors equal the source's
    boosted rest spinors exp(iη p̂·K)u_s(0) (38.12), for p⃗ ≠ 0.
  - `QED/OneLoop/ChargeRenormalization.lean`:
    - on shell, the loop's γ^μ coefficient depends only on q²;
    - at p′ = p the loop sandwich is e·A(0)·ū′γ^μu;
    - A(q²) is continuous at q² = 0⁺ at fixed regulators.

    These are the analytic facts behind packet 3 (charge renormalization),
    which is drafted and independently reviewed.
- **Packet 1's theorem (E) proved** (2026-11-08). The proof is in
  [`QED/Provider/OneLoop/VertexLimitExists.lean`](../../QED/Provider/OneLoop/VertexLimitExists.lean),
  and the frozen anchor is sealed by it (D-13 records the provider's binder
  convention). Route, for each fixed $\epsilon>0$:
  - the four denominators are combined with Feynman parameters over the unit
    square (O-5, `QED/Integration/FeynmanParameter.lean`);
  - Fubini is applied on $\mathbb R\times[0,1]^2$, and the energy integral is
    evaluated in closed form (O-6, `QED/Integration/ShiftedEnergyIntegral.lean`);
  - the Pauli–Villars difference is bounded by $C(1+\Vert \vec\ell\Vert )^{-5}$,
    uniformly in $\epsilon$.

  The bound holds because the Feynman mass term satisfies
  $D\ge\frac34\min(M^2,m^2)$, using $m_\gamma>0$ and $q^2\ge0$ on shell
  (`QED/OneLoop/VertexAlgebra.lean`, `QED/Algebra/OnShell.lean`). Dominated
  convergence, applied twice, gives the limit (O-10).

  The supporting modules were written by three parallel workers with exact
  target statements; the uniform bounds (`QED/Integration/LoopBounds.lean`) and
  the assembly were written by the orchestrator. An independent refute-first
  audit found no defect. It confirmed:
  - the frozen bytes and the ABI hash;
  - that the statement elaborates identically with only the frozen
    definitions imported;
  - that the provider's type is `Expr.eqv` to the frozen type after erasing
    `autoParam`;
  - that only the standard axioms are used, including a `leanchecker` replay;
  - that every helper premise is discharged;
  - that the mathematics holds when checked by hand.
- **Infrastructure toward packet 2** (2026-11-08). This is proved infrastructure,
  not source-facing results.
  - `QED/OneLoop/VertexEnergyFirst.lean`: the analysis of (E), moved out of
    the provider (which is now a short assembly), together with:
    - the limit representation `∫ v, spatialG 0 v`;
    - the boundary values $(-W)^{-3/2}=iW^{-3/2}$ and $(-W)^{-5/2}=-iW^{-5/2}$;
    - the uniform bound at $\epsilon=0$.
  - `QED/OneLoop/VertexClosedForm.lean`: the Fubini swap at $\epsilon=0$, and the
    $x\leftrightarrow1-x$ symmetry of the Feynman measure.
  - `QED/Integration/SpatialIntegral.lean`:
    $\int d^3v\thinspace (v^2+D)^{-5/2}=4\pi/(3D)$; the Pauli–Villars log integral
    $2\pi\ln(D_2/D_1)$; vanishing odd moments; isotropy of second moments.
  - `QED/OneLoop/NumeratorReduction.lean`: the $d=4$ contraction of the
    numerator, and its on-shell reduction (63.14)–(63.17). The $(p'-p)^\mu$
    coefficient is odd under $x\leftrightarrow1-x$.
  - `QED/OneLoop/VertexSpatial.lean`, `VertexFormFactors.lean`, and
    `PauliLimit.lean`:
    - the closed form
      $(1/i)\lim=\frac{e^3}{16\pi^2}\int dF_3\thinspace [\ln(D_\Lambda/D_{m_\gamma})\gamma^\mu+\tilde N^\mu/(2D_{m_\gamma})-\tilde N^\mu/(2D_\Lambda)]$;
    - its sandwich between on-shell Dirac solutions, which equals
      $e\thinspace \bar u'[A\gamma^\mu-\frac im BS^{\mu\nu}q_\nu]u$ with explicit $A$ and
      $B=\frac{e^2}{8\pi^2}\int dF_3\thinspace (x_3-x_3^2)m^2(1/D_{m_\gamma}-1/D_\Lambda)$
      (`sandwich_vertexLimit`);
    - the joint limit of the normalized $B$, which is $1$ as $m_\gamma\to0^+$,
      $\Lambda\to\infty$, $q^2\to0^+$ (`tendsto_integral_pauliIntegrand`),
      also in $\epsilon$ and $\delta$ form.

    These are the analytic contents of packet 2's goals (G) (existence) and
    (I). The proofs of (G) and (I) remain to be assembled once packet 2 is
    approved and frozen.
  - `QED/Algebra/FormFactorIndependence.lean`: gamma traces, and the
    independence of $\bar u'\gamma^\mu u$ and $\bar u'S^{\mu\nu}q_\nu u$ for
    $q^2>0$ (the uniqueness half of O-15).
- **Frozen declarations** (D-11, D-12; [`QED/Frozen/manifest.json`](../../QED/Frozen/manifest.json)).
  - Packet 1: the regulated propagators, the (62.40) integrand, the
    energy-first integral, and the theorem (E), now sealed and proved.
  - Packet 1b: `metric`, `dot`, `lower`, `gamma`, and `slash`, moved into
    frozen files with unchanged names and unchanged elaborated meaning.
  - Every definition closure is transitive over frozen files. The guard
    therefore protects packet 1's meaning down to Mathlib.
  - Correction to a project document found while pinning packet 1b:
    CONVENTIONS.md cited (36.9) for the slash. The definition is (37.24),
    p. 238; (36.9) only gives $\not p\not p=-p^2$.
- **Author rulings recorded** (D-8, D-9). The model starts from a
  momentum-space Wick expansion. Both magnetic-moment definitions will be
  formalized and proved equivalent. The derivation's stages 0 and 5 and its
  carrier table are updated, and obligation O-24 (equivalence) is added.

## Validation

| Check | Command | Result |
| --- | --- | --- |
| **Current state (with the four-loop groups I(a), I(b), II(a), II(c); 2026-12-26)** | the same checks as in the next row | build without errors or warnings (11774 jobs); guard OK (317 anchors, none draft); ABI 317/317; module check PASS; only `propext`, `Classical.choice`, `Quot.sound` |
| **Electron g through three loops with the muon and the tau, from the LSZ amplitude (D-93; 2026-12-28)** | full `lake build`; frozen-anchor guard on the whole tree; ABI hashes of the four new anchors; axiom reports; `leanchecker` on the 37 new modules; [statement audit](LANDE4-AUDIT.md) | passed: 18,289 jobs, no warnings; 326 anchors |
| **Electron g through three loops from the LSZ amplitude (D-91; 2026-12-28)** | full `lake build`; frozen-anchor guard on the whole tree; ABI hashes of the three new anchors; axiom reports; `leanchecker` on the new modules; [statement audit](LANDE3-AUDIT.md) | build without errors or warnings (18242 jobs); guard OK (322 anchors, none draft; run with 8 processes by a parallel driver of `scripts/check_frozen_anchors.py`); ABI equal to the manifest; only `propext`, `Classical.choice`, `Quot.sound`; replay accepted; audit pass. No existing Lean file is changed |
| **Electron g through two loops from the LSZ amplitude (D-88; 2026-12-28)** | `lake build` of the 12 new modules with everything they import; frozen-anchor guard on the whole tree; ABI hashes of the two new anchors; axiom reports; `leanchecker` on the new modules; [statement audit](LANDE2-AUDIT.md) | build without errors or warnings (4357 jobs); guard OK (319 anchors, none draft; run with 8 processes by a parallel driver of `scripts/check_frozen_anchors.py`); ABI equal to the manifest; only `propext`, `Classical.choice`, `Quot.sound`; replay accepted; audit pass with notes, which are repaired. No existing Lean file is changed and none imports the new ones, so the rest of the library was not built again before the merge. The full build of the merged tree ended afterwards without errors or warnings (17191 jobs) |
| **Three loops with muon and tau (`7bdc1711`, 2026-12-25)** | full build; frozen-anchor guard; ABI hashes; module check; axiom reports | build without errors and without `sorry` warnings (10088 jobs); guard OK; ABI 289/289; module check PASS; only `propext`, `Classical.choice`, `Quot.sound` |
| **Independent checker, four loops** | nanoda on the closure of the frozen group theorems at `95ddea1a` and their companions | all accepted: 258,798 declarations, 213,632 of them theorems ([FOUR55-AUDIT.md](FOUR55-AUDIT.md)) |
| **Independent checker, three loops** | nanoda 0.4.19 on the closure of the headlines | all theorems accepted: 157,309 for the electron ([HE6-AUDIT.md](HE6-AUDIT.md)), 162,572 with muon and tau ([MASS3-TOTAL-AUDIT.md](MASS3-TOTAL-AUDIT.md)) |
| **Replay by Lean's kernel, three loops (electron)** | `leanchecker` | none of the 5865 modules rejected; three of them passed only with imports loaded at the exported level ([HE6-AUDIT.md](HE6-AUDIT.md)) |
| *Below: one-loop stage, November 2026* | | |
| Baseline environment | `lake build --no-build` after copying the dependency tree | Mathlib and its dependencies up to date; no rebuild |
| Transient import probe | `lake env lean` on an untracked module importing the focused sets (file deleted) | 26/26 sampled inventory names elaborate; all loaded from cache in under 5 s |
| Project build | `nice -n 10 lake build` in a fresh clone of `82c5dfd` from GitHub, Mathlib from the cache (2026-11-15) | success; 3169 jobs; no warnings |
| Module system | `check_lean_modules.py --root .` (lean-project-architecture skill) | PASS (263 Lean files, 1 comparator configuration; the Challenge is above the 300-line review threshold) |
| Axioms | `#print axioms` on all 58 theorems and lemmas in `QED/` at the earlier landing; on 2026-11-08 on `QED.OneLoop.vertexLimit_existsUnique`, its provider, and every exported theorem of the five new modules (transient files, deleted) | only `propext`, `Classical.choice`, `Quot.sound` |
| Axiom report (fresh clone) | `#print axioms` on every theorem anchor of the manifest (28) and the five Comparator theorems of `QEDSolution` | 33 reports, all `[propext, Classical.choice, Quot.sound]` |
| Comparator challenge | `lake comparator` with NanoDa and con-ron registered as external kernels, as Palomar does; rerun at `fdfb568` (clean tree; Challenge SHA-256 `1c6bdc45…`, Solution `34a8c4d6…`) | "Your solution is okay!": con-ron (56061 declarations), NanoDa and Lean's kernel accept; about 2 minutes, under 1 GB |
| Editorial review of the Challenge | refute-first reviewer, not the writer | No blocker: all 64 definitions and the five statements match the frozen originals; the headline is faithful and non-vacuous. Docstring findings applied (self-contained headline docstring, the photon-counterterm factor, process language removed) |
| Independent end-to-end audit (D-21) | refute-first auditor, not a prover, on the fresh clone of `82c5dfd` | HEADLINE PROVED AS ADVERTISED. No FAIL or CONCERN. Read all 87 frozen definitions in the closure; every chosen object comes from a sealed ∃!; no junk value can satisfy the conclusions; the full 57,225-constant closure uses only the standard axioms; independent numerics reproduce F₂/(e²/8π²) to about 1e-6 against (63.20) with regulators, and g = 2(1 + F₂); non-vacuity in Lean. WEAK: the documented scope limits |
| Independent audit of packet Q (Phase 3) | refute-first auditor, not the prover | (Q₁)–(Q₄) PROVED. Frozen bytes and ABI unchanged; the guard rejects eleven deliberate mutations; interval operations sound (rounding direction, negatives, reciprocals near 0); the checker tiles (0,1]² exactly; the kernel rejects eight tampered certificates; the generator's `--check` reproduces the data; independent recomputation of the three integrals; standard axioms |
| Forbidden tokens | grep for `sorry`, `admit`, `axiom`, `maxHeartbeats`, `native_decide` over `QED/` and `QED.lean` | none |
| Source bytes | `python3 scripts/fetch_sources.py` | 5/5 OK |
| Numerical sanity (not proofs) | `python3 scripts/numerics/one_loop_sanity.py` | all eight checks pass |
| HQ consistency (not a proof check) | `python3 scripts/update_hq.py --check` | run at each landing |
| Frozen-anchor guard | `python3 scripts/check_frozen_anchors.py --root . --manifest QED/Frozen/manifest.json` | `FROZEN-ANCHOR GUARD OK` (118 anchors, none draft) in the fresh clone; each seal audit also ran deliberate mutations, all rejected |
| Frozen ABI hashes | `python3 scripts/frozen_abi.py --check` | 118/118 OK in the fresh clone |
| Independent audit of packet 4a | refute-first auditor, not the prover | (R), (R′) PROVED. Frozen bytes and moved definitions match; statements are equal; standard axioms; μ and Z₁ derived; e = 0 and non-vacuity checked by Lean witnesses; Breit identities checked numerically |
| Independent audit of packet 3 | refute-first auditor, not the prover | (K), (N), (M) PROVED. Frozen bytes match the approved text; statements are equal; standard axioms; Z₁ = 1 − A(0) derived; (M) shown non-vacuous by a Lean witness |
| Independent audit of packet 2 | refute-first auditor, not the prover | (F′), (G), (I) PROVED. Frozen bytes match the approved text; `pp.all` statements are equal with only the frozen definitions imported; provider types are equal up to `autoParam`; standard axioms only; no smuggled premise. B at m_γ = 0, Λ = ∞ matches (63.20) to 8 digits. Only documentation-lag nits, addressed before landing |
| Independent audit of (E) | refute-first auditor, not the prover | PROVED: frozen bytes and ABI hash unchanged; the statement elaborates identically with only the frozen definitions imported; standard axioms (also replayed with `leanchecker`); no smuggled premise; the mathematics checked by hand. Its nits were addressed before landing (docstring, line length, lemma placement) |
| Independent document review | refute-first reviewer (not the writer). It checked SOURCES, CONVENTIONS, REGULARIZATION, and ONE-LOOP-DERIVATION against the pinned PDFs: about 45 Srednicki citations, the dictionary and conventions numerically, and the integrals, bounds, and limits | No wrong source citation and no sign or normalization error in the load-bearing chain. 16 findings, all addressed before landing: 3 errors (an asymptotic stated for $n=1$; the remainder term of the photon-mass deficit; leg corrections listed as parts of the 1PI $V^\mu$), 5 weak claims, 8 nits |

A documentation check is not a Lean build. A floating-point check is not a
proof.

## Remaining obligations and next tasks

No obligation of the one-, two- and three-loop results is open in their stated scope. The earlier list of
two-loop obligations is in the history of this file.

1. **Four loops.** The coefficient from all 891 diagrams is proved for the electron alone ([record of the groups](FOUR-LOOP-GROUPS.md)). All files behind it have been compiled a
   second time, from an empty folder, and the three final theorems (the 478 diagrams, group V, the sum of all 891 diagrams) are frozen (D-106). The step from $F_2(0)$ to $g$
   is proved (decision D-104). The muon and tau terms are proved and frozen for the groups I(a), I(b), II(a) and II(c) ([D-107](DECISIONS.md#d-107-muon-and-tau-loops-in-four-groups-at-four-loops-merged-and-frozen)). Open: the muon and tau terms of the other eight groups. See [HQ](../../README.md#the-891-diagrams-by-group).
2. **Optional extensions of finished results.**
   - Muon and tau: a sharper interval that also sees the tau.
3. **Experimental comparison.** Planned. The published
   [comparison](../THE-COMPUTATION.md#theory-against-75-years-of-experiments) is ordinary arithmetic, not a Lean theorem.
4. **Open question on a source.** The PDF that arXiv now serves for `kaptari-lashkevich-solovtsova-2025` does not have the pinned
   checksum (D-72). No proof depends on it.
