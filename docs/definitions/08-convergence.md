# Convergence, contour deformation and empty cases

[All definitions](README.md) · [The integrals](04-integrals.md) · [Hand calculations](09-checks.md)

## Genuine integrals at positive prescription

D54 assigns zero to a nonintegrable energy fiber, and zero to a nonintegrable outer integral. A limit of these numbers alone could include spurious zeros. Define $f(t,v)$ to be D56's flavour-summed integrand with the measure factor in D57. The condition called `jointEnergyFirstIntegrable` requires

$$
\begin{aligned}
&\text{for every }v,\quad f(\cdot,v)\in L^1(\mathbb R^L),\\
&\left(v\mapsto\int_{\mathbb R^L} f(t,v)\,dt\right)\in L^1(\mathbb R^{3L}).
\end{aligned}
$$

This is weaker than absolute integrability of $f$ over real $\mathbb R^{4L}$. A divergent inner fiber need not zero the whole value. The hypotheses for the relevant theorems are connectivity and external attachment with at least one external field, positive $\varepsilon$, the two Pauli–Villars mass moments, and the required sharing of the three fermion counterterm coefficients. The flavour sum must be inside the integral.

- [`regularity`](../../QED/FourLoop/PowerCounting/FlowRotation.lean#L76) and [`rotation`](../../QED/FourLoop/PowerCounting/FlowRotation.lean#L65) prove both integration stages and a small common contour tilt of all energies $t_s\mapsto(1+i\eta)t_s$ for admissible $\eta>0$, with an absolutely integrable tilted density. The Jacobian is $(1+i\eta)^L$.
- [`ninth`](../../QED/FourLoop/PowerCounting/FlowPhysical.lean#L60) supplies sharing for the electron-only 1PI vertex with an external fermion pair through charge order 9 when the first two levels are renormalized. [`normalized`](../../QED/FourLoop/PowerCounting/FlowPhysical.lean#L71) includes the measure factor of D57 in the contour formula. This covers S1's proper vertices.
- [`integrable_of_uniform`](../../QED/GradedProof/Lande/DysonRecursion.lean#L40) covers attached connected contractions in the electron theory of charge order $K\le2b+1$ with sharing below level $b$. Use $b=3$ for the two-point, charge and connected three-point functions in S1–S2.
- [`integrable_below`](../../QED/GradedProof/LeptonFamilies/Recursion.lean#L91) gives the corresponding multilepton result with moment and sharing conditions per physical-species block. Use $b=3$ for S3's response. [`LeptonFamilies.regularity`](../../QED/GradedProof/LeptonFamilies/Recursion.lean#L68) covers contractions satisfying sharing at the actual vertices, including the order-seven proper vertex with only two levels fixed in D76.

Why two shared levels suffice for the proper vertex: a counterterm at level $k$ costs at least $2(k+1)$ powers of $e$ in addition to photon slots. A vertex of different flavour from the external electron must be connected to the rest by at least two internal photons in an irreducible diagram. Their four slots require $K\ge4+2(k+1)$. Thus a level $k\ge2$ on such a vertex requires $K\ge10$. (See [`slot_bound`](../../QED/FourLoop/PowerCounting/FlowOrder.lean#L25) and [`four_ports`](../../QED/FourLoop/PowerCounting/FlowCut.lean#L82).) S1 and the order-seven 1PI vertex of S3 exclude that case. The higher coefficients on the physical electron need no sharing condition with themselves. The highest pure charge tree has no loop integration (D75–76).

The relevant two-point functions have charge orders 2, 4, 6 and the charge vertex orders 3, 5, 7. Connected three-point amplitudes through three loops have orders 1, 3, 5, 7. The bounds above cover all these terms at positive prescription.

## Boundary values on deformed contours

At fixed regulators one can shift and tilt the energies to stay away from the poles on the physical kinematic domain. [`Passage.limit`](../../QED/FourLoop/PowerCounting/BendPassage.lean#L46) proves the passage to $\varepsilon\downarrow0$ from a uniformly dominated deformed density $G_\varepsilon$, including the complex Jacobian. [`family`](../../QED/FourLoop/PowerCounting/CutFamily.lean#L36) and [`spacelike_limit`](../../QED/FourLoop/PowerCounting/CutFamily.lean#L57) give the electron proper-vertex limits under the stated kinematic bounds. [`all_prescriptions`](../../QED/FourLoop/PowerCounting/BendFamily.lean#L93) covers all future on-shell pairs with sufficiently small spacelike transfer for the order-nine vertex. For several leptons, [`full_passage`](../../QED/GradedProof/LeptonFamilies/Contour.lean#L79) constructs the dominated contour passage and [`prescription`](../../QED/GradedProof/LeptonFamilies/Contour.lean#L102) proves the limit. [`limitValue_tendsto`](../../QED/GradedProof/LeptonFamilies/Disk.lean#L80) gives the individual graph limit with a pole-free shifted contour and block sharing. [`vertexLimit_tendsto`](../../QED/GradedProof/LeptonFamilies/ChargeShell.lean#L47) applies this to the corresponding physical vertex. The existence of a limit of default zeros could not establish these facts.

The result has a direct statement. [`wick_rotation_bridge`](../../QED/Textbook/EnergyMain.lean#L55) states the limit for each diagram of S1 as an absolutely convergent integral over imaginary energies. [`vertexPart_wick`](../../QED/Textbook/EnergySums.lean#L119), [`selfEnergyPart_wick`](../../QED/Textbook/EnergySums.lean#L137) and [`vacuumPolarizationPart_wick`](../../QED/Textbook/EnergySums.lean#L154) state it for the full sums, the vertex through four loops and the two self-energies through three.

A change of independent loop momenta via an integer invertible affine transformation with integer inverse acts separately on the energies and spatial components. Both Jacobians have modulus one. [`jointEnergyFirstIntegral_comp_matrix_add`](../../QED/TwoLoop/JointIntegralInvariance.lean#L205) establishes invariance of D54 under such changes, including the totalized values.

## Nonempty domains and other defaults

The mass-weight formulas in D13 give a solution with arbitrarily large distinct heavy masses for each species. Positive photon mass and cutoff meeting the simultaneous bounds always exist. At any admissible fixed regulator point, [`exists_through`](../../QED/FourLoop/PowerCounting/OriginProof.lean#L62) gives electron counterterms through $e^6$ and [`Regulated.agree_three`](../../QED/FourLoop/Statement/LevelDomain.lean#L68) proves agreement of any two solutions at levels 0, 1, 2. For several leptons, [`exists_renormalized`](../../QED/GradedProof/RPi4Reduce.lean#L82) gives existence through $e^4$, [`agreeBelow_two`](../../QED/ChainProof/SetANestedAtValUniq.lean#L123) fixes those levels, and [`existsUnique_level_two`](../../QED/GradedProof/LeptonFamilies/Counterterms.lean#L41) extends through $e^6$ under the block hypotheses.

The unconstrained level-three tree in S1 can change only $F_1$ by $e^8\Delta d_1$, by [`total_change`](../../QED/FourLoop/Statement/LevelPauli.lean#L33) and [`isFormFactorPair_add_gamma`](../../QED/GradedProof/X2Bridge.lean#L131). For D76 the corresponding tree changes $F_1$ by $e^6\Delta d_1$ by [`vertex_add`](../../QED/FourLoop/Statement/LevelTrees.lean#L65). At nonzero spacelike transfer and nonzero charge, mass, [`eq_formFactorProj_of_isFormFactorPair`](../../QED/Algebra/FormFactorProjector.lean#L333) proves uniqueness of the form factors. D75's Breit momenta give such a pair for every small positive transfer bound. For D81, scaling the momenta by $1+a$ for small $a>0$ gives arbitrarily nearby off-shell pairs. S1–S3 explicitly require the necessary limits and witnesses.

Other total operations are safe on these domains:

- D9–10 have positive square roots on the future mass shell. D26–27 have nonzero complex denominators for positive $\varepsilon$. Nonzero mass and charge exclude degenerate divisors in D72, D75–76 and D83.
- D77–79 have absolutely convergent power series on the stated domain, by comparison with $\sum_{n\ge1}n^{-s}$, $s\ge2$. D79's logarithm arguments are positive and denominators nonzero at $0<y<1$.
- D45 makes the representative choice in D46 immaterial. D50 uses the correct number of chords at D57. At zero loops one empty tuple has volume one. The empty diagram satisfies D40, but the statements' correlators have external fields and positive interaction orders.
- S3's positive mass ratios less than one force physical muon and tau masses to be positive and greater than the electron mass. All three blocks have admissible regulators.

## Why the hypotheses matter

For an example with no sharing, take D65's one-loop polarization at external momentum zero and both external indices zero. Apart from common nonzero constants, for a single flavour of mass $M$, with $r=\lvert v\rvert$ and $a=r^2+M^2-i\varepsilon$, the trace is

$$
\frac{4(M^2+t^2+r^2)}{(a-t^2)^2}.
$$

The part $4(a+t^2)/(a-t^2)^2$ integrates to zero as the derivative of $4t/(a-t^2)$. Closing the upper energy contour gives $\int dt/(a-t^2)^2=\pi i/(2a^{3/2})$ with the positive-real-part square root. Therefore the energy integral is $-2\pi\varepsilon/a^{3/2}$, which falls as $r^{-3}$ and has divergent absolute spatial integral. Summing the flavours first cancels this term by $\sum_f c_f=0$. A gauge counterterm on one vertex with coefficient 1 on the electron and 0 on both auxiliaries preserves the divergent term. Such unrestricted data in D58 would yield a default zero in D57; sharing in D71 excludes them.

Arbitrary selections in D73 can include disconnected terms, so the convergence and cancellation results above apply to the stated physical selections. The results concern the prescribed regulator order. Equality to every other renormalization scheme requires additional comparison of renormalized amplitudes.
