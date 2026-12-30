# The definitions behind the four-loop theorem

[Repository overview](../../README.md) · [What is proved](../WHAT-IS-PROVED.md) · [Conventions](../CONVENTIONS.md)

This guide lets a physicist or mathematician compare the QED model behind the proved four-loop mass-independent coefficient with the textbooks, definition by definition. Each entry gives the Lean declaration with comments omitted, its mathematical meaning, printed book pages, the change of conventions, a short hand calculation and the comparison result.

Lean's kernel checks that proofs follow from the definitions. It cannot check whether a definition means what physicists mean by it. A changed sign, prescription or factor could describe a different physical quantity even in a valid mathematical proof. The comparison was made by AI agents, each definition read by two, with the second asked to refute the first. The readings were not fully independent. The author has also compared the definitions with the textbooks by hand and found them correct. No error affecting the theorems was found. At three points our form differs from the usual one: the loop integrals (D57), the electron conditions (D67) and the photon condition (D68). There Lean proves that the two forms agree, as [explained below](#points-to-look-at-and-scheme-choices).

## Where to start

- [Space-time and Dirac matrices](01-spacetime.md), D1–D10.
- [Fields, vertices and propagators](02-fields.md), D11–D27.
- [Wick contractions, signs and irreducibility](03-wick.md), D28–D46.
- [Momentum routing and integrals](04-integrals.md), D47–D57.
- [Counterterms and renormalization](05-renormalization.md), D58–D71.
- [Form factors and the four-loop statement](06-form-factors.md), D72–D79 and S1.
- [From scattering to the magnetic moment](07-magnetic-response.md), D80–D83 and S2–S3.
- [Convergence, contour deformation and empty cases](08-convergence.md).
- [Hand calculations of multiplicities and one- and two-loop quantities](09-checks.md).

For a first textbook comparison, read the matrices and line factors, then the form-factor and renormalization pages, and return to the details of the Wick expansion and momentum sums.

## From the theorem to the definitions

The [four-loop theorem](06-form-factors.md#s1) establishes existence and uniqueness of the fourth mass-independent coefficient $A$ and proves its error bound. For $x=\alpha/\pi=e^2/(4\pi^2)$ the Pauli form factor at zero transfer through four loops is

$$
F_2(0)=\frac x2+x^2 A_1^{(4)}+x^3 A_1^{(6)}+x^4 A,
$$

in the specified regulator-removal sense, with $\lvert A+1.9122457649264455741526471674398300088200\rvert\le9.87060001\times10^{-32}$. The [three-loop response statements](07-magnetic-response.md#s2) also identify the Landé factor, including [muon and tau terms](07-magnetic-response.md#s3).

Read back from the four-loop conclusion:

1. D75 defines the order-nine coefficient via the Pauli term of the one-particle-irreducible vertex, using D72 for the form factors and D74 for the prescription limit.
2. D73 and D62 sum the labelled Wick contractions at each power of the charge, with grading, $1/N!$ and fermion signs (D28–D42, D58–D63).
3. Each contraction gives the product of Feynman factors D55, including D25–D27, momentum routes D47–D53 and the staged loop integral D54, D57.
4. Each closed fermion loop is summed over physical and auxiliary species (D12–D17, D43–D46, D56).
5. D64–D71 impose the electron mass, field residue and physical charge conditions and photon normalization. The extra definitions for the three-loop magnetic response specify electron spinors, heavier species, and the reduction and regulator limit of the connected amplitude.

## Books and conventions

Here are the abbreviations used throughout. Equation numbers and page numbers refer to the **printed pagination** of the indicated texts. S uses the author's draft pagination.

| Key | Reference | Main conventions |
| --- | --- | --- |
| S | Mark Srednicki, *Quantum Field Theory*, author's prepublication draft (2006); published edition, Cambridge University Press, 2007. | Mostly plus, Weyl matrices, signed electron charge, rationalized units |
| W | Steven Weinberg, *The Quantum Theory of Fields*, Volume I: *Foundations*, Cambridge University Press, 1995. | Mostly plus, gamma matrices $\gamma_W^\mu=-i\gamma^\mu$, positive charge parameter for the electron's negative charge |
| PS | Michael E. Peskin and Daniel V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley, 1995. | Mostly minus, same upper gamma matrices, signed charge in chapter 4 |
| LL | V. B. Berestetskii, E. M. Lifshitz and L. P. Pitaevskii, *Quantum Electrodynamics*, 2nd ed., Course of Theoretical Physics, Vol. 4, Pergamon Press, 1982. | Mostly minus, Gaussian electromagnetic units, spinor and standard matrix bases |
| BS | N. N. Bogoliubov and D. V. Shirkov, *Introduction to the Theory of Quantized Fields*, 3rd ed., Wiley-Interscience, 1980. | Mostly minus, standard matrix basis, whole-loop regulation with auxiliary fermions |

Other editions may have different page numbers. For later exact coefficient formulas the entries also cite Passera (hep-ph/0606174v2) and the four-loop comparison by Laporta (arXiv:1704.06996v2). The cited textbooks give the earlier results and their normalization.

Our metric is $g=\operatorname{diag}(-1,1,1,1)$, the Clifford relation is $\{\gamma^\mu,\gamma^\nu\}=-2g^{\mu\nu}1_4$, the slash is $X_p=\gamma^\mu p_\mu$, the shell is $p^2=-m^2$, and the electron equation is $(X_p+m)u=0$. In mostly-minus notation $h=-g$, upper momentum components stay the same and $p_{h,\mu}=-p_\mu$, so $p_h^2=-p^2$, $X_{h,p}=-X_p$ in the same spinor basis. State and field normalization changes are written out in the relevant entries. In LL, $e_{LL}^2=\alpha=e^2/(4\pi)$.

## How to read the Lean text

| Lean | Meaning |
| --- | --- |
| `def f (x : X) : Y := ...` | Function with input $x\in X$, output in $Y$, formula after `:=` |
| `f x y` | Function evaluation $f(x,y)$ |
| `Fin n`, `Fin 4 → ℝ` | Indices 0 through $n-1$, and real four-component vectors |
| `Matrix (Fin 4) (Fin 4) ℂ` | Space of complex four-by-four matrices |
| `Prop`, `∀`, `∃`, `→`, `∧` | Predicate, for all, exists, implies, and |
| `fun x => ...`, `x ↦ ...` | Function of $x$ |
| `A * B`, `M *ᵥ u`, `w ᵥ* M`, `w ⬝ᵥ u` | Product, matrix-column, row-matrix, bilinear row-column product |
| `c • M`, `(x : ℂ)` | Scalar multiplication, real scalar viewed as complex |
| `X ⊕ Y`, `.inl`, `.inr`, `{x // p x}` | Disjoint union, left and right tags, subset satisfying $p$ |
| `structure`, `{ P with ε := ε }` | Record of named fields, copy with one field replaced |
| `∑`, `∏`, `Finset.range n`, `∑'` | Finite sum, finite product, integers 0 through $n-1$, infinite sum |
| `Tendsto f (𝓝[>] 0) (𝓝 a)` | $\lim_{x\to0^+} f(x)=a$ |
| `I`, `Real.pi`, `‖z‖` | $i$, $\pi$, norm or absolute value |

Lean gives the inverse of zero and the integral of a nonintegrable function the value zero. Universal conditions over an empty set hold vacuously. These defaults, including the empty loop-momentum tuple, are checked against the theorem domains in the [convergence page](08-convergence.md).

## Points to look at and scheme choices

- **Photon normalization (D68).** The condition is imposed on the light cone only. It equals the textbook condition $\Pi(0)=0$ because the polarization has the form $(k^2g^{\mu\nu}-k^\mu k^\nu)\Pi(k^2)$. Lean proves this through order $e^6$, the orders used in the four-loop theorem: [`photon_pole_bridge`](../../QED/Textbook/PhotonBridge.lean#L109).
- **Electron normalization (D67).** The two conditions on the self-energy are equivalent to a pole at $m$ with residue one, order by order through $e^6$: [`electron_unit_residue_iff`](../../QED/Textbook/ElectronBridge.lean#L83).
- **Counterterms (D58, D70).** In the electron theory they exist and are unique at every finite order, and $Z_1=Z_2$: [`counterterms_exist_unique`](../../QED/Textbook/AllOrders.lean#L101) and [`d₁_eq_d₂_through`](../../QED/Textbook/AllOrders.lean#L48).
- **Empty diagram (D40).** It has no vertices or external fields and passes the graph test vacuously. It never occurs in the theorem correlators. See [D40](03-wick.md#d40).
- **Energies first (D54, D57).** The limit of the prescription equals the textbook integral over imaginary energies: [`wick_rotation_bridge`](../../QED/Textbook/EnergyMain.lean#L55). At positive prescription the choice is justified by [`regularity`](../../QED/FourLoop/PowerCounting/FlowRotation.lean#L76), [`rotation`](../../QED/FourLoop/PowerCounting/FlowRotation.lean#L65), [`normalized`](../../QED/FourLoop/PowerCounting/FlowPhysical.lean#L71) and, for the other lepton blocks, [`integrable_below`](../../QED/GradedProof/LeptonFamilies/Recursion.lean#L91). The passage to the shifted and rotated contour and the prescription limit use [`Passage.limit`](../../QED/FourLoop/PowerCounting/BendPassage.lean#L46) and [`limitValue_tendsto`](../../QED/GradedProof/LeptonFamilies/Disk.lean#L80). [Convergence](08-convergence.md) states the hypotheses and their application to the theorem orders.
- **Regulator fermions (D43, D70).** Each block contains a physical lepton and two auxiliary fermions. They share fractional counterterm coefficients, using their own masses. Equality to other regulator-subtraction schemes requires additional comparison. Uniqueness within this scheme is established at the required levels.
- **Order of limits (D74, D75, D83).** Take the positive-prescription boundary value, then the electron-shell approach for the scattering amplitude, then small positive transfer. The photon mass tends to zero and photon cutoff tends to infinity jointly, and lastly the auxiliary fermion masses tend to infinity. The theorem controls this nested order under its explicit bounds. The fourth-order coefficient agrees with the published dimensional-regularization value to more than 30 decimal places.

The source comments at D14, D72 and D81 need qualifications about flavour-dependent mass insertions, positive-energy physical spinors and unit residue, respectively. The declarations shown here are the ones used by the proofs.

## All definitions

The entries marked † supply ingredients used only for the statements about the $g$-factor and heavy leptons. D15's type appears with an empty index set in S1. The other 72 entries concern the four-loop vertex result. Of 83 entries, 41 agree (16 literally and 25 after convention changes), 25 are bookkeeping, and 15 are choices. D40 and D68 have the qualifications above. The result column uses the comparison categories: same, same after change of conventions, choice, bookkeeping, or a special qualification.

| Number | Name | Lean | Entry | Result |
| --- | --- | --- | --- | --- |
| D1 | Metric | [Metric.lean](../../QED/Frozen/Algebra/Metric.lean#L15) | [Entry](01-spacetime.md#d1) | Same |
| D2 | Minkowski product | [Dot.lean](../../QED/Frozen/Algebra/Dot.lean#L16) | [Entry](01-spacetime.md#d2) | Same after change of conventions |
| D3 | Lowering an index | [Lower.lean](../../QED/Frozen/Algebra/Lower.lean#L16) | [Entry](01-spacetime.md#d3) | Same after change of conventions |
| D4 | Gamma matrices | [Gamma.lean](../../QED/Frozen/Algebra/Gamma.lean#L19) | [Entry](01-spacetime.md#d4) | Same after change of conventions |
| D5 | Feynman slash | [Slash.lean](../../QED/Frozen/Algebra/Slash.lean#L19) | [Entry](01-spacetime.md#d5) | Same after change of conventions |
| D6 † | Beta matrix | [Beta.lean](../../QED/Frozen/Algebra/Beta.lean#L18) | [Entry](01-spacetime.md#d6) | Same |
| D7 † | Dirac adjoint | [Bar.lean](../../QED/Frozen/Algebra/Bar.lean#L18) | [Entry](01-spacetime.md#d7) | Same |
| D8 | Spin generators of Lorentz transformations | [LorentzGen.lean](../../QED/Frozen/Algebra/LorentzGen.lean#L19) | [Entry](01-spacetime.md#d8) | Same after change of conventions |
| D9 † | Electron spinors at rest | [RestSpinor.lean](../../QED/Frozen/Algebra/RestSpinor.lean#L20) | [Entry](01-spacetime.md#d9) | Same after change of conventions |
| D10 † | Electron spinors at finite momentum | [Spinor.lean](../../QED/Frozen/Algebra/Spinor.lean#L21) | [Entry](01-spacetime.md#d10) | Same after change of conventions |
| D11 | Parameters of the regulated model | [Params.lean](../../QED/Frozen/WickModel/Params.lean#L28) | [Entry](02-fields.md#d11) | Bookkeeping |
| D12 | Mass of a flavour | [ParamsMass.lean](../../QED/Frozen/WickModel/ParamsMass.lean#L28) | [Entry](02-fields.md#d12) | Bookkeeping |
| D13 | Weights of closed fermion loops | [ParamsLoopCoeff.lean](../../QED/Frozen/WickModel/ParamsLoopCoeff.lean#L29) | [Entry](02-fields.md#d13) | Same |
| D14 | General flavour data | [Flavors.lean](../../QED/Frozen/Lepton/Flavors.lean#L22) | [Entry](02-fields.md#d14) | Bookkeeping |
| D15 † | Data for a heavier lepton | [HeavyLepton.lean](../../QED/Frozen/Lepton/HeavyLepton.lean#L20) | [Entry](02-fields.md#d15) | Choice |
| D16 | The set of all flavours | [LeptonFlavors.lean](../../QED/Frozen/Lepton/LeptonFlavors.lean#L25) | [Entry](02-fields.md#d16) | Bookkeeping |
| D17 | Electron-only flavour set | [ElectronFlavors.lean](../../QED/Frozen/FourLoop/ElectronFlavors.lean#L18) | [Entry](02-fields.md#d17) | Bookkeeping |
| D18 | Four kinds of vertex | [VertexKind.lean](../../QED/Frozen/Wick/VertexKind.lean#L15) | [Entry](02-fields.md#d18) | Bookkeeping |
| D19 | Enumeration of vertex kinds | [VertexKindFintype.lean](../../QED/Frozen/Wick/VertexKindFintype.lean#L16) | [Entry](02-fields.md#d19) | Bookkeeping |
| D20 | Lowest powers of the charge | [VertexKindOrder.lean](../../QED/Frozen/Wick/VertexKindOrder.lean#L17) | [Entry](02-fields.md#d20) | Same after change of conventions |
| D21 | Number of photon fields at each vertex | [VertexKindPhotonSlots.lean](../../QED/Frozen/Wick/VertexKindPhotonSlots.lean#L17) | [Entry](02-fields.md#d21) | Bookkeeping |
| D22 | Vertices carrying a fermion pair | [FermionVertex.lean](../../QED/Frozen/Wick/FermionVertex.lean#L16) | [Entry](02-fields.md#d22) | Bookkeeping |
| D23 | Individual photon fields | [PhotonSlot.lean](../../QED/Frozen/Wick/PhotonSlot.lean#L16) | [Entry](02-fields.md#d23) | Bookkeeping |
| D24 | Numbering the photon fields | [PhotonKey.lean](../../QED/Frozen/Wick/PhotonKey.lean#L21) | [Entry](02-fields.md#d24) | Bookkeeping |
| D25 | Factors for vertices in momentum space | [VertexFactor.lean](../../QED/Frozen/Wick/VertexFactor.lean#L33) | [Entry](02-fields.md#d25) | Same after change of conventions |
| D26 | Electron line factor | [ElectronPropagator.lean](../../QED/Frozen/OneLoop/ElectronPropagator.lean#L20) | [Entry](02-fields.md#d26) | Same after change of conventions |
| D27 | Regulated photon line factor | [PhotonPropagator.lean](../../QED/Frozen/OneLoop/PhotonPropagator.lean#L20) | [Entry](02-fields.md#d27) | Choice |
| D28 | All full pairings | [Contraction.lean](../../QED/Frozen/WickModel/Contraction.lean#L35) | [Entry](03-wick.md#d28) | Choice |
| D29 | Internal fermion lines | [FermionLine.lean](../../QED/Frozen/WickModel/FermionLine.lean#L28) | [Entry](03-wick.md#d29) | Bookkeeping |
| D30 | The barred end of a fermion line | [FermionLineTail.lean](../../QED/Frozen/WickModel/FermionLineTail.lean#L27) | [Entry](03-wick.md#d30) | Bookkeeping |
| D31 | Internal photon lines | [PhotonLine.lean](../../QED/Frozen/WickModel/PhotonLine.lean#L29) | [Entry](03-wick.md#d31) | Bookkeeping |
| D32 | The other photon slot | [PhotonLineHead.lean](../../QED/Frozen/WickModel/PhotonLineHead.lean#L27) | [Entry](03-wick.md#d32) | Bookkeeping |
| D33 | Internal lines of both kinds | [Line.lean](../../QED/Frozen/WickModel/Line.lean#L28) | [Entry](03-wick.md#d33) | Bookkeeping |
| D34 | Orientation of internal lines | [LineEnds.lean](../../QED/Frozen/WickModel/LineEnds.lean#L32) | [Entry](03-wick.md#d34) | Same after change of conventions |
| D35 | Labels for lines | [LineLabel.lean](../../QED/Frozen/WickModel/LineLabel.lean#L29) | [Entry](03-wick.md#d35) | Bookkeeping |
| D36 | Adjacency after line deletion | [Joined.lean](../../QED/Frozen/WickModel/Joined.lean#L27) | [Entry](03-wick.md#d36) | Bookkeeping |
| D37 | Connected vertices | [VerticesConnected.lean](../../QED/Frozen/WickModel/VerticesConnected.lean#L27) | [Entry](03-wick.md#d37) | Bookkeeping |
| D38 | External fields attached | [ExternalsAttached.lean](../../QED/Frozen/WickModel/ExternalsAttached.lean#L28) | [Entry](03-wick.md#d38) | Same |
| D39 | A bridge | [IsBridge.lean](../../QED/Frozen/WickModel/IsBridge.lean#L28) | [Entry](03-wick.md#d39) | Bookkeeping |
| D40 | One-particle irreducibility | [IsOnePI.lean](../../QED/Frozen/WickModel/IsOnePI.lean#L31) | [Entry](03-wick.md#d40) | Empty diagram; same on stated graphs |
| D41 | Fermionic Wick sign | [FermionSign.lean](../../QED/Frozen/WickModel/FermionSign.lean#L32) | [Entry](03-wick.md#d41) | Same |
| D42 | Closed fermion loops | [ClosedLoop.lean](../../QED/Frozen/WickModel/ClosedLoop.lean#L30) | [Entry](03-wick.md#d42) | Same |
| D43 | Flavours at vertices | [Flavoring.lean](../../QED/Frozen/Graded/Flavoring.lean#L20) | [Entry](03-wick.md#d43) | Choice |
| D44 | External and internal field flavours | [FermionFlavor.lean](../../QED/Frozen/Graded/FermionFlavor.lean#L18) | [Entry](03-wick.md#d44) | Same |
| D45 | Flavour-conserving pairings | [Preserves.lean](../../QED/Frozen/Graded/Preserves.lean#L19) | [Entry](03-wick.md#d45) | Same |
| D46 | Weight of closed fermion loops | [LoopWeight.lean](../../QED/Frozen/Graded/LoopWeight.lean#L22) | [Entry](03-wick.md#d46) | Same after change of conventions |
| D47 | External momentum at a vertex | [ExternalMomentum.lean](../../QED/Frozen/WickModel/ExternalMomentum.lean#L32) | [Entry](04-integrals.md#d47) | Same |
| D48 | Choice of independent lines | [IsChord.lean](../../QED/Frozen/TwoLoop/IsChord.lean#L35) | [Entry](04-integrals.md#d48) | Bookkeeping |
| D49 | Number of independent momenta | [LoopCount.lean](../../QED/Frozen/TwoLoop/LoopCount.lean#L33) | [Entry](04-integrals.md#d49) | Same |
| D50 | Numbering independent momenta | [ChordMomentum.lean](../../QED/Frozen/TwoLoop/ChordMomentum.lean#L31) | [Entry](04-integrals.md#d50) | Bookkeeping |
| D51 | Routing all internal momenta | [LineMomentum.lean](../../QED/Frozen/TwoLoop/LineMomentum.lean#L37) | [Entry](04-integrals.md#d51) | Choice |
| D52 | Incoming fermion momentum at a vertex | [PsiMomentum.lean](../../QED/Frozen/TwoLoop/PsiMomentum.lean#L29) | [Entry](04-integrals.md#d52) | Same |
| D53 | Momentum through a photon slot | [PhotonMomentum.lean](../../QED/Frozen/TwoLoop/PhotonMomentum.lean#L32) | [Entry](04-integrals.md#d53) | Same |
| D54 | All loop energies integrated first | [JointEnergyFirstIntegral.lean](../../QED/Frozen/TwoLoop/JointEnergyFirstIntegral.lean#L38) | [Entry](04-integrals.md#d54) | Choice |
| D55 | Matrix integrand of a fixed pairing | [ContractionAmplitude.lean](../../QED/Frozen/Graded/ContractionAmplitude.lean#L38) | [Entry](04-integrals.md#d55) | Same after change of conventions |
| D56 | Sum over regulator flavours | [RegulatedAmplitude.lean](../../QED/Frozen/Graded/RegulatedAmplitude.lean#L23) | [Entry](04-integrals.md#d56) | Choice |
| D57 | Integrated value of one pairing | [ContractionValue.lean](../../QED/Frozen/Graded/ContractionValue.lean#L25) | [Entry](04-integrals.md#d57) | Choice |
| D58 | Coefficients of the counterterms | [Counterterms.lean](../../QED/Frozen/Graded/Counterterms.lean#L26) | [Entry](05-renormalization.md#d58) | Same after change of conventions |
| D59 | The counterterm vertex set | [CtVertex.lean](../../QED/Frozen/Graded/CtVertex.lean#L17) | [Entry](05-renormalization.md#d59) | Bookkeeping |
| D60 | Assigning levels | [Grading.lean](../../QED/Frozen/Graded/Grading.lean#L19) | [Entry](05-renormalization.md#d60) | Bookkeeping |
| D61 | The total power of the charge | [GradedOrder.lean](../../QED/Frozen/Graded/GradedOrder.lean#L21) | [Entry](05-renormalization.md#d61) | Same after change of conventions |
| D62 | The selected perturbation series | [SelectedPart.lean](../../QED/Frozen/Graded/SelectedPart.lean#L29) | [Entry](05-renormalization.md#d62) | Same after change of conventions |
| D63 | The one-particle-irreducible part | [OnePIPart.lean](../../QED/Frozen/Graded/OnePIPart.lean#L20) | [Entry](05-renormalization.md#d63) | Same |
| D64 | The fermion self-energy at one order | [SelfEnergyPart.lean](../../QED/Frozen/Graded/SelfEnergyPart.lean#L23) | [Entry](05-renormalization.md#d64) | Same after change of conventions |
| D65 | The photon self-energy at one order | [VacuumPolarizationPart.lean](../../QED/Frozen/Graded/VacuumPolarizationPart.lean#L23) | [Entry](05-renormalization.md#d65) | Same after change of conventions |
| D66 | The fermion-photon vertex at one order | [VertexPart.lean](../../QED/Frozen/Graded/VertexPart.lean#L23) | [Entry](05-renormalization.md#d66) | Same after change of conventions |
| D67 | Mass and fermion residue conditions | [IsOnShellAt.lean](../../QED/Frozen/Graded/IsOnShellAt.lean#L29) | [Entry](05-renormalization.md#d67) | Same after change of conventions |
| D68 | Photon normalization on the light cone | [IsPhotonOnShellAt.lean](../../QED/Frozen/Graded/IsPhotonOnShellAt.lean#L24) | [Entry](05-renormalization.md#d68) | Same after change of conventions |
| D69 | Charge normalization at zero transfer | [IsChargeNormalizedAt.lean](../../QED/Frozen/Graded/IsChargeNormalizedAt.lean#L27) | [Entry](05-renormalization.md#d69) | Same after change of conventions |
| D70 | Sharing counterterms with auxiliary fermions | [LeptonRep.lean](../../QED/Frozen/Graded/LeptonRep.lean#L21) | [Entry](05-renormalization.md#d70) | Choice |
| D71 | Renormalization through a given order | [IsRenormalizedThrough.lean](../../QED/Frozen/Graded/IsRenormalizedThrough.lean#L30) | [Entry](05-renormalization.md#d71) | Choice |
| D72 | The pair of form factors | [IsFormFactorPair.lean](../../QED/Frozen/OneLoop/IsFormFactorPair.lean#L26) | [Entry](06-form-factors.md#d72) | Same after change of conventions |
| D73 | Vertex of selected diagrams at fixed prescription | [FamilyVertex.lean](../../QED/Frozen/Graded/FamilyVertex.lean#L29) | [Entry](06-form-factors.md#d73) | Bookkeeping |
| D74 | Limit of the selected vertex | [IsFamilyVertexLimit.lean](../../QED/Frozen/Graded/IsFamilyVertexLimit.lean#L21) | [Entry](06-form-factors.md#d74) | Choice |
| D75 | The mass-independent coefficient of vertex order nine | [IsOrderNineCoefficient.lean](../../QED/Frozen/FourLoop/IsOrderNineCoefficient.lean#L39) | [Entry](06-form-factors.md#d75) | Choice |
| D76 † | The three-loop Pauli coefficient with heavy leptons | [IsOrderSevenPauliLimit.lean](../../QED/Frozen/ThreeLoop/IsOrderSevenPauliLimit.lean#L27) | [Entry](06-form-factors.md#d76) | Choice |
| D77 | Fourth-order mass-independent number | [A1Four.lean](../../QED/Frozen/TwoLoop/A1Four.lean#L24) | [Entry](06-form-factors.md#d77) | Same |
| D78 | Sixth-order mass-independent number | [A1SixLR.lean](../../QED/Frozen/ThreeLoop/A1SixLR.lean#L26) | [Entry](06-form-factors.md#d78) | Same |
| D79 † | Mass-dependent fourth-order number | [A2Four.lean](../../QED/Frozen/Lepton/A2Four.lean#L40) | [Entry](06-form-factors.md#d79) | Same after change of conventions |
| D80 † | Connected diagrams with free external propagators removed | [ConnectedPart.lean](../../QED/Frozen/Graded/ConnectedPart.lean#L22) | [Entry](07-magnetic-response.md#d80) | Same after change of conventions |
| D81 † | Reduction to electron states at fixed regulators | [IsLSZAmplitudePart.lean](../../QED/Frozen/Graded/IsLSZAmplitudePart.lean#L31) | [Entry](07-magnetic-response.md#d81) | Choice |
| D82 † | The magnetic response | [IsLSZResponseMomentThrough.lean](../../QED/Frozen/Graded/IsLSZResponseMomentThrough.lean#L25) | [Entry](07-magnetic-response.md#d82) | Same after change of conventions |
| D83 † | The Landé factor after removing the regulators | [IsLandeFactorThrough.lean](../../QED/Frozen/Graded/IsLandeFactorThrough.lean#L31) | [Entry](07-magnetic-response.md#d83) | Choice |
