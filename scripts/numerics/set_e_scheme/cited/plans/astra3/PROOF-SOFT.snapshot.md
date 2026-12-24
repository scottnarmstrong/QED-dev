# The soft-sum identity E = 0: written proof (for the independent audit)

schemeB, 2026-12-24. Offline, **no Lean**, no commit. It supersedes the proof parts of `SOFT.md`, which keeps the record of the computations.
References: "ROUTE" = `plans/schemeB/ROUTE.md`; "ROUTE-A" = `plans/scheme/ROUTE.md` (Lemma 1, Proposition I); "AUDIT" = `plans/softaudit/AUDIT.md`
(the addendum of the second round, sections 3 and 4).

**Marks.** Every input carries one of these marks.
- **[P]**: proved here.
- **[X]**: exact computation. It is an identity of rational functions of (d, M₁², M₂²), tested mod p = 2⁶¹ − 1 at random points. A false identity passes
  one point with probability ≤ deg/p (Schwartz–Zippel), so the error probability is below 10⁻¹⁵ per run. It is not a proof by hand.
- **[N]**: numerical. **[A]**: argued, not proved. **[I]**: proved in another file, cited with its status there. **[S]**: confirmed by the auditor's own code or argument.

## 0. Statement, hypotheses, inputs

**Setting.** QED vertex at q → 0, electron mass 1, on-shell p² = p′² = 1, p′ = p + q. Chain conventions: S(q) = (q̸+1)/D_q with D_q = q² − 1. The regulator is
u = (d, λ, Λ), with photon factor R_u(a) = ∏_i (e^{−λ²a_i} − e^{−Λ²a_i}) over the photon parameters a_i. Families f ∈ {a,…,j} as in ROUTE; vertex orders as in `SOFT.md`.
The defect is (ROUTE-A, Prop. E)

    E(u) = Σ_{f ∈ b,e,g,h,i,j} (soft terms of f) − S₁J₂ − S₂F,       F = F_{2,1},   J₂ = K_{2,2} − S₁F,

where S₁ = −4J(1,2) and S₂ is fixed on the F₁ side (§5). The soft terms of f are its one-soft letters (C), its two-soft letters (D), minus the D-nested one-soft
terms, each with the UV letters of the forests inside.

**Hypotheses.**
- **(H1) Soft letters are undamped**, or damped by a factor that depends only on the soft photon and the soft lines. Then a soft term is (soft structure) ⊗ (hard coefficient),
  and the hard coefficients can be added across families. With the study's damping, which depends on the whole graph, this fails (audit A-c2).
- **(H2) Mass row.** For each one-loop self-energy block, T_AΣ = W♯(q̸−1) + Σ_os·1, where Σ_os is the **true** on-shell value at the block's photon parameter.
  For a one-loop vertex block, T Λ_ν = −W♯γ_ν in chain conventions (V♯ = W♯, ROUTE-A Lemma 1 [I]). These are draft 4 (D1, D2) of ROUTE-A §6a.
- **(H3) Projector.** P₂, the F₂ projector of `f3jcoef/trace2b.py` and of the certificates, is linear in the amplitude, annihilates γ^μ·s(q) for every scalar s with
  transverse derivative zero at q = 0, and annihilates q^μ structures. (Checked for the integrands in `soft/t_norm.py`; the q^μ part is confirmed on the tested terms [S, AUDIT 3].)
- **(H4) Laplace masses.** A hard photon of parameter b has the Euclidean factor e^{−b l²}. An identity, for all M² > 0, between Laplace transforms ∫₀^∞ db e^{−bM²}(·)
  is an identity of densities at every fixed b (Lerch's theorem, §1).

**Theorem S.** Assume (H1)–(H4) and the inputs below. Then for every u, and pointwise in the photon parameters, E(u) = 0 as an identity of densities.
The same holds on the model path M and on the DR path D. Both paths use the same R_u on both sides.

| input | used in | mark |
|---|---|---|
| Lemma L (Laplace uniqueness) | §1 | [P] |
| Lemma F (face = leading coefficient of the electron-integrated density), one soft photon | §2; needed for (FAM), not for E = 0 | [P] given Prop. I(b) [I] |
| Lemma F for two soft photons | (FAM) of b, e, g, h, j | [A] |
| Lemma H (hard IBP at fixed photon parameters) | the computations of §§4–5 | [P] given Prop. I(b) [I] |
| Lemma E (eikonal), Lemma R (self-energy on a soft line), Lemma W (soft vertex), Lemma C (counting) | §4 | [P] |
| Lemma T (no F₂ face for a scalar times the tree) | §4 | [P] |
| no-face fact (ii): soft photon over one unit insertion | P, PA, PB terms (§6) | [X] + [S] |
| V♯ = W♯ at each photon parameter | (H2), §4 | [I] ROUTE-A Lemma 1, [P] there |
| Proposition I(c): T_X f = (block constant) × (reduced graph) | §6 | [I] ROUTE-A, [P] given input (N) |
| one-soft group identity (h + b + e, i/j), as integrands | §4 | **[P]** (Theorem O); also [X] |
| P-d1: two-soft faces, F₂ = (F₁ ⊗ F_{2,1})/8 | §5 | [X] (two seeds) |
| P-d3: D-nested terms, the same relation | §5 | [X] (two seeds, three negative controls) |

## 1. Laplace masses

**Lemma L [P].** Let f₁, f₂ be measurable on (0, ∞) with |f_i(b)| ≤ C(1 + b)^N e^{cb}. If ∫₀^∞ e^{−bM²} f₁(b) db = ∫₀^∞ e^{−bM²} f₂(b) db for all M² > c, then f₁ = f₂ a.e.

*Proof.* This is Lerch's theorem. It suffices to have equality on an arithmetic progression M² = c + 1 + n; by the Müntz–Szász theorem, or by the Weierstrass theorem
applied after the change of variable t = e^{−b}, the functions t^n are dense in C[0,1]. ∎

*Use.* In the computations each hard photon has the propagator 1/(l² + M²) (Euclidean) = ∫₀^∞ db e^{−b(l²+M²)}. The family integrand at fixed b is the coefficient of e^{−bM²}.
The engine produces Σ_i c_i(d, M²) m_i(M²), where the m_i are master integrals and the c_i are rational. If every c_i vanishes identically, the two sides have the
same Laplace transform for all M², so by Lemma L the same density in b. The bounds hold because at fixed b everything is bounded by a polynomial in b
(Proposition I(b) [I]). Several hard photons: apply Lemma L in each variable. A rational factor M² is not a fixed-b operation, so the identity has to be read through Lemma L,
and not term by term.

## 2. Faces and the electron-integrated density

Fix all hard photon parameters b. Let a be the parameter of one soft photon k, and g(a) the density in a after the integration over all electron
parameters and momenta (the *electron-integrated density*). Soft lines are the electron lines inside the span of the soft photon and outside every
hard span; their momentum is p − k or p′ − k. At q = 0 their denominators are D = k² − 2p·k. A *soft structure* is s = (ω, a_s, n_s) ↔ ∫ d^dk e^{−ak²} (k²)^{a_s} D^{−n_s},
with ω = d − 2 + 2a_s − n_s. The *face* of order ω of a graph is the formal sum Σ_s c_s·s over the structures of order ω produced by the soft expansion. Here the soft lines are
kept exactly, the hard lines are expanded in k, and tensors in k are reduced by covariance (transverse average). The c_s are hard integrals at fixed b.

**Lemma F [P, given Prop. I(b)].** Let d ∈ (3, 5). Then, as a → ∞,

    g(a) = Σ_{ω ≤ 0} Σ_{s of order ω} c_s g_s(a) + O(a^{−3/2}),      g_s(a) = a^{−1−ω/2}(C_s + O(a^{−1/2})),

with explicit C_s, and the c_s are the face coefficients. In particular the leading coefficient of g at the power a^{−1−ω/2} is Σ_s c_s C_s, and an identity of faces structure by structure
implies the same identity for these leading coefficients.

*Proof.* (1) *Structures.* Write D^{−n} = Γ(n)^{−1}∫₀^∞ dβ β^{n−1} e^{−βD}. The k-integral is Gaussian (Euclidean, p = i e₀, so −2βp·k is imaginary):
∫d^dk (k²)^{a_s} e^{−(a+β)k² + 2βp·k} = Q(β, a) (a+β)^{−d/2−a_s} e^{−β²/(a+β)}, with Q polynomial. Put β = √a·t. Then e^{−β²/(a+β)} = e^{−t²/(1+t/√a)}, and g_s(a) = a^{n_s/2 − d/2 − a_s}·∫dt t^{n−1}(…).
The integrand has an expansion in a^{−1/2} at fixed t, dominated by C(1+t)^K e^{−min(t², t√a)/2}. So g_s(a) = a^{−1−ω/2}(C_s + O(a^{−1/2})) with C_s = Γ(n)^{−1}∫t^{n−1}e^{−t²}(…) dt.
(2) *The full density.* Represent every electron line parametrically: β_j on the soft lines, α_e on the hard lines. Integrate all momenta. The exponent is Φ(α, β; a, b) and the
prefactor P/U^{d/2}. By Proposition I(b) of ROUTE-A [I],

    Φ ≥ min( (Σα + Σβ)² / (4(a + Σb)),  (Σα + Σβ)/(2n) ).

Scale β_j = √a·t_j at fixed α, b. Then U = a·U₁(α, b) + U₀ and Φ = Φ₀(α, b) + Φ₁(t) + O(a^{−1/2}(1 + |t|² + Σα)). Both are polynomial or rational in a^{−1/2} with denominators bounded
below (U₁ ≥ ∏b > 0). The bound gives the majorant e^{−c(Σα + min(|t|², |t|√a))} (1 + |t| + Σα)^K, uniformly in a ≥ 1. Taylor's theorem in a^{−1/2} with this majorant gives
g(a) = Σ_{j<J} a^{−1−ω_min/2 − j/2} G_j + O(a^{−1−ω_min/2−J/2}). The region t ≥ √a is exponentially small and contributes to the remainder only.
(3) *Identification.* The coefficients G_j are obtained from the same Gaussian integrals as the soft expansion in momentum space. Expanding a hard line
(p − l − k)² + 1 in k at fixed α is expanding e^{−α_e(…)} in the shift, which is the expansion of Φ, P, U in a^{−1/2} at fixed t, because k = O(a^{−1/2}) under the Gaussian.
Keeping D exact on the soft lines is keeping the β_j-dependence exact. So G_j = Σ_s c_s·(coefficient of g_s at that order). The hard integrals c_s are the parametric integrals I(…, E^{−n})
of Lemma H, which converge for every n by the same bound (the on-shell term). ∎

*Remarks.* (a) In momentum space the hard integrals with E^{−n}, n ≥ 3, diverge at l → 0. The parametric value is the one used everywhere (the IBP reduction, Lemma H).
The divergence is the overlap with the two-soft region, which the nested terms handle. (b) For two soft photons the same proof applies sector by sector
(a₁ ~ a₂, and a₁ ≫ a₂ with the nested scaling). That version is **[A]**: I have not written out the sector bounds. (c) Lemma F is needed for (FAM), that is for
"density minus soft terms = O(a^{−3/2})", and to identify the scheme's soft letters, defined as leading coefficients, with the momentum-space faces. **E = 0 itself
(Theorem S) does not use it**, because all its identities are identities of faces, structure by structure.

## 3. Lemma H: hard IBP at fixed photon parameters

**Lemma H [P, given Prop. I(b)].** Fix hard photon parameters b_i > 0 and d ∈ (3, 5). Let f = P(l, p) ∏_j E_j(l)^{−n_j} e^{−Σ_i b_i Q_i(l)}, where P is a polynomial, E_j = (l_{(j)} − p)² + 1
(Euclidean, p = i e₀, l_{(j)} a sum of loop momenta), and Q_i the photon momenta squared. Every loop momentum flows through some photon. Define

    I[f] := ∫ ∏_j dα_j (α_j^{n_j−1}/Γ(n_j)) ∫ d^dl P e^{−Σα_jE_j − Σb_iQ_i}     (n_j ≥ 1; factors with n_j ≤ 0 are moved into P).

Then (i) the integral converges absolutely; (ii) for v ∈ {l₁, l₂, p}, I[∂_l·(v f)] = 0, where the derivative is taken in momentum space and both sides are read through the definition;
(iii) raising a photon power is multiplication of the density by b, so IBP identities between Laplace-mass integrals are identities at fixed b (with Lemma L).

*Proof.* (i) At fixed α the l-integral is Gaussian, because Σb_iQ_i is positive definite in all loop momenta. Its value is a polynomial over U^{d/2+m} times e^{−Φ}, with
U ≥ ∏b_i > 0. The d-dimensional Gaussian is *defined* by (π/A)^{d/2}e^{B²/A} and its derivatives; this is analytic in d. For α → ∞, Φ ≥ min((Σα)²/(4Σb), Σα/(2n)) [I],
which is exponential decay. For α → 0 the weight α^{n−1} is integrable for n ≥ 1. A factor with n_j ≤ 0 is a polynomial: its parameter integral is absent, and the boundary
value α = 0 is the contracted integral, which is what a label with power 0 means (schemeaudit item 5).
(ii) At fixed α, ∫d^dl ∂_l·(v F) = 0 for F = P e^{−Σα E − Σ bQ}. This holds for the Gaussian definition in every d, because it is an algebraic identity between Gaussian moments
(translation invariance of the defining formula). Now ∂_l E^{−n} = −nE^{−n−1}∂_lE, and in parametric form ∂_l e^{−αE} = −α(∂_lE)e^{−αE}. Since
α^{n−1}/Γ(n)·α = n·α^n/Γ(n+1), the parametric form of ∂_l(vf) is exactly the sum of the parametric forms of the terms of the momentum-space derivative. All terms converge
absolutely by (i), so we may integrate over α. No α-boundary terms occur, because no derivative in α is taken.
(iii) ∂/∂M² of ∫db e^{−b(l²+M²)} is −∫db b e^{−b(l²+M²)}. ∎

*What it is used for.* The reductions to masters in the computations: one loop `core.One` (masters (1,1), (1,0), (0,1)); two loops `lap2.Lap` (27 masters, confirmed by an independent
solver, 272/272 targets [S, AUDIT 4(1)]). In the paper proof of §4 it is **not needed** for the i/j group: there the auditor's eikonal argument [S, AUDIT 4(2)], extended in §4, gives the
identity pointwise in the hard loop momenta. IBP is then needed only to show that two different routings of the same hard integrand agree (`rawint2.out`).

## 4. The one-soft group (C letters): eikonal factorization and Z₁ = Z₂

One soft photon k, the other photons hard (fixed parameters). **Nodes** on the soft span are: a hard self-energy block lying between two soft lines; the external vertex μ, either bare
on the soft span or inside a hard block between two soft lines (a **μ-block** V); and at each end of the soft photon either a **bare end** (the soft vertex sits next to the external
projector) or an **end block** X (the soft vertex lies inside a hard block that also contains the external leg).

**Lemma C (counting) [P].** Under k ~ ρ (k² ~ ρ², D ~ ρ, p·k ~ ρ), the order of a term is ω = 2 − (number of soft poles) + (number of k's in numerators and Taylor terms).
(a) The soft lines are #(nodes between the ends) + 1. (b) After Lemma R, each self-energy node removes one pole at leading order. So at most 1 + #(μ-nodes) ≤ 2 poles remain,
and **ω ≥ 0 for every subtracted density: no power face** (ω < 0) once the rows (H2) are in. (c) ω = 0 needs μ on the soft span (bare or in a μ-block), all blocks at k = 0,
no k in a numerator, and both soft poles at q = 0 equal to D. So the only ω = 0 structure is σ := (0, 0, 2) ↔ J(1,2). With D′ = D + 2q·k, the soft factor is s(q, k) = 1/(k²DD′).
(d) Without the rows, the term Σ_os·1 of a self-energy node keeps its pole, ω = −1 or −2. These power faces are the 1/m_γ terms of §8.

*Proof.* Measure ρ⁴, soft photon ρ^{−2}, each soft line ρ^{−1}. A soft line is a segment of the span outside all hard spans, so its momentum is p − k or p′ − k exactly.
Between two consecutive soft lines sits a node. A hard block evaluated at k = 0 + O(k) is analytic in k at fixed photon parameters (proof of Lemma F, step (2)). (b) is Lemma R. ∎

**Lemma E (eikonal) [P].** (p̸+1)γ^ν(p̸+1) = 2p^ν(p̸+1) whenever p² = 1, and likewise for p′.
*Proof.* γ^ν(p̸+1) = 2p^ν − (p̸−1)γ^ν, and (p̸+1)(p̸−1) = p² − 1 = 0. ∎

**Lemma R (self-energy on a soft line) [P].** Let Σ(q) = A(q²)q̸ + B(q²), the block after its hard integration at fixed photon parameter; it is analytic near q² = 1.
Put Σ_os = A(1) + B(1) and Σ′_os = A(1) + 2A′(1) + 2B′(1). Then with T_AΣ = W♯(q̸−1) + Σ_os·1,

    S(q)[Σ(q) − T_AΣ(q)]S(q) = (Σ′_os − W♯)·S(q) + (terms without a pole at D_q = 0).

*Proof.* Use (q̸+1)q̸ = (q̸+1) + D_q and (q̸+1)² = 2(q̸+1) + D_q. Then (q̸+1)Σ(q̸+1)/D_q² = 2(A+B)(q̸+1)/D_q² + [A(q̸+2) + B]/D_q + O(1). Expanding A + B = Σ_os + D_q(A′+B′) + …
and subtracting S·Σ_os·S = Σ_os[2(q̸+1) + D_q]/D_q² and S·W♯(q̸−1)·S = W♯S leaves [2(A′+B′) + A](q̸+1)/D_q + O(1) − W♯S. ∎

**Lemma W (soft vertex at zero momentum) [P].** Let X_ν = Λ_ν(p, p) − TΛ_ν be a one-loop end block, at fixed photon parameter. Then Λ_ν(p,p) = −∂Σ/∂p^ν, and

    (p̸+1)X_ν(p̸+1) = 2(a+b+c)p_ν(p̸+1)   with   a + b + c = −(Σ′_os − W♯),

where X_ν = aγ_ν + bp_ν + c p_ν p̸ is its general form after hard integration.
*Proof.* S(l)γ_νS(l) = −∂S(l)/∂l^ν, pointwise in the loop momentum and for every photon propagator. Route p through the electron line. (p̸+1)γ_ν(p̸+1) = 2p_ν(p̸+1) by Lemma E, and
(p̸+1)p̸(p̸+1) = 2(p̸+1); this gives the first form. Contract with p^ν: p^ν(p̸+1)∂_νΣ(p̸+1) = (p̸+1)[Ap̸ + 2(A′p̸ + B′)](p̸+1) = 2Σ′_os(p̸+1). With TΛ_ν = −W♯γ_ν
(H2, V♯ = W♯ [I]) this gives 2(a+b+c) = −2(Σ′_os − W♯). ∎

**Lemma T [P].** For a scalar c, the ω ≤ 0 face of c·s(q,k)·(p̸′+1)γ^μ(p̸+1) has no F₂ component. The same holds after p·p′ factors and after any end-block or self-energy
constants. So the soft photon over the tree (no-face fact (i)) and over an f2a-type end block (no-face fact (iii)) give no F₂ face.
*Proof.* By (H3), P₂[s γ^μ] = s(0)·P₂[γ^μ] + (transverse derivative of s)·(…). P₂[γ^μ] = 0, because the tree has F₂ = 0. ∂_{q^a}s = −2k_a s/D′ averages to a multiple of p_a,
and p·p′ = 1 − q²/2. Both have transverse derivative 0 at q = 0. For an end block, Lemma W turns X_ν into a multiple of p_ν, and Lemma E then gives c′·s·(p·p′)·(p̸′+1)γ^μ(p̸+1). ∎
(Fact (iii) is also confirmed by the auditor's own power counting and code [S, AUDIT 3, 3b]; fact (i) by `tree_run.py` [S].)

**Theorem O (one-soft faces) [P].** Pointwise in all hard photon parameters, at the level of soft structures:

    Σ_{f, choices of the soft photon, μ positions} T_C f |_{F₂} = 4σ ⊗ F2_2^hard,

where F2_2^hard is the two-loop F₂ density (f2a + f2b with the rows (H2), all μ positions). Equivalently, the C groups total S₁K_{2,2} with one density (S₁ ↔ 4σ, `sign_ref.out`).
The same proof at two loops on F₁ gives the S₁K_{1,1} of §5.

*Proof.* By Lemma C only ω = 0 occurs, with structure σ. Read the chain from the outgoing end at k = 0. The outgoing soft line gives (p̸′+1) and the incoming one (p̸+1);
a self-energy node gives (Σ′_os − W♯) (Lemma R); an end block at the incoming end gives 2(a+b+c)p_ν (Lemma W); a bare end gives 2p^ν or 2p′^ν (Lemma E).
So every configuration gives

    s(q,k)·4(p·p′)·κ·(p̸′+1)V^μ(p̸+1),        κ = product of the node constants,

where V^μ is the μ-block on shell, or γ^μ if μ is bare. By Lemma T and (H3), P₂ of this equals 4σ·κ·F₂(V), plus F₁(V)·0. If μ is bare, F₂(γ^μ) = 0.
There are two hard photons, so the configurations with a μ-block are as follows.
- *V one-loop (photon M_v), the other photon M_o a node.* M_o can be a self-energy on the incoming soft line (family h), on the outgoing soft line (h, the other order),
  an end block at the incoming end (b: order [o, s, o, v, v, s]), or an end block at the outgoing end (e: [s, v, v, o, s, o]). These have κ = (Σ′_os − W♯)(M_o),
  (Σ′_os − W♯)(M_o), −(Σ′_os − W♯)(M_o), −(Σ′_os − W♯)(M_o). Each occurs exactly once for each labelling of the hard photons, and all four have the same s, the same p·p′ and the same F₂(V).
  **The sum is 0 for each photon propagator M_o separately: Z₁ = Z₂.** This is the cancellation of the 12 terms of f3h C₂, f3b E, f3e E.
- *V two-loop (both hard photons inside V).* With the soft photon outermost, V is the crossed vertex (i) or a vertex of rainbow type (j, including the inner self-energy with its row,
  which is f3j A with Σ_os). Then κ = 1, and the sum over μ positions inside V is F2_2^hard, including its UV letters (Proposition I(c), §6).
- *Any other placement* either puts μ inside an end block, or covers the soft lines by a hard span. Then fewer than two soft poles remain, and there is no face (Lemma C).
The W♯ terms are inside Lemma R and Lemma W, so V♯ = W♯ is used once, in Lemma W. ∎

*Checks [X] that agree with Theorem O:* h + b + e is 0 structure by structure, before any soft reduction, at ω = 0, −1, −2 (seeds 1, 2, 11, 12). Each family alone has 9 nonzero master products.
The computed factorization h = (1/8)[F_{2,1}(M₂)·C₂F1[f2b](M₁) + (1↔2)], b = e = (1/8)F_{2,1}(M₂)·C F1[f2a](M₁) is the per-configuration statement above. The i/j class-α identity holds after
two-loop IBP (seeds 21, 22), and the full 12-term groups hold (seeds 31, 32). Negative controls are nonzero (`hbe_test_neg3.out`, `ij_full_neg33.out`). The auditor derived the class-α
identity and "only J(1,2)" independently [S, AUDIT 4(2)]. **Theorem O generalizes his argument to configurations with nodes.** μ on the soft line with a two-loop self-energy (class β)
is the case "μ bare" (κ = (Σ₂′ − T), F₂(γ^μ) = 0); the auditor gives the same argument.

*About the C₂ of f3h for sharp damping (laptop session, 2026-12-24).* The laptop reports that for sharp damping "still a plain label (1,2) times the matching inner object; the old C₂ fails".
This agrees with Theorem O: the face is σ = label (1,2) times κ·F₂(V). For f3h with the soft photon outermost, the inner object is
F_{2,1}(M_v)·(Σ′_os − W♯)(M_o), symmetrized. My C₂ is not a formula taken from the study. It is the face of the integrand, computed with undamped soft letters (H1) and the true mass row (H2).
So it is the sharp-damping C₂ in the laptop's sense, if their damping of the soft letter is of type (H1); the UV damping does not enter the face. The cancellation uses this matching inner object.
A comparison with the laptop's exact formula is still open (it has been requested).

## 5. The two-soft group and the D-nested terms

Two soft photons s₁, s₂, one hard photon h. **T_D** is the joint face (k₁, k₂ ~ ρ). **T_D T_C** is the nested term: first the face in k₁ (s₂, h hard), then the joint face of the
result. **X** := Σ(T_D − T_D T_C). The rows (H2) are taken for every self-energy block, including those of s₁ and s₂, and products of rows.

**Lemma N (rows of soft photons) [P].** (a) A row W♯(s)·(…) or a sharp vertex constant of a soft photon s has no face in s: the sharp constants are computed with an extra photon
mass 1 (ROUTE-A), so their density decays like e^{−a_s}. (b) A row Σ_os(s)·G_red has a factorized integrand f(k_s)·g(rest). The soft structures of Σ_os(k) are
2·(0,0,1) + (d−2)/2·(1,1) − (d−2)/2·(0,0), of orders 1, 3, 2, so all ≥ 1. Hence its joint face is Σ_{ω₁+ω₂≤0} f_{ω₂} ⊗ g_{ω₁} with ω₁ ≤ −1, and its nested term is the same sum.
**The rows of soft self-energies drop out of X.** They still matter separately: in T_D T_C they cancel the power structures of order (−1, 0) (below).
*Proof.* (a) is the definition. (b) No letter couples k_s to the rest, so the joint face of a product is the product of the faces; the condition ω₂ ≥ 1 forces ω₁ ≤ −1 ≤ 0, so the nested
truncation (ω_C ≤ 0, then ω_D ≤ 0) keeps exactly the same terms. ∎

**Prediction (stated before the runs).** On the F₁ side the one-soft group gives S₁K_{1,1} (Theorem O at two loops). Define S₂ by S₂ − S₁² := X_{F₁}/8 (8 = F₁ of the tree).
E = 0 requires X_{F₂} = (S₂ − S₁²)·F_{2,1}, that is

    P-d1:  Σ T_D f |_{F₂} = F_{2,1} ⊗ (1/8)·Σ T_D f |_{F₁},     P-d3:  Σ T_D T_C f |_{F₂} = F_{2,1} ⊗ (1/8)·Σ T_D T_C f |_{F₁},

summed over the families, the three choices of hard photon and both orders of the soft photons. Each is required structure by structure and pointwise in the hard photon parameter.

**Results [X].**
- P-d0: soft face of the tree on F₁ = 8·4σ (`ss_test_41.out`).
- **P-d1 holds**: 32 structures, 0 mismatches, raw, seeds 41 and 42. Two-soft faces occur in b, e, g, h, j only. P-d2: the F₂ two-soft faces of f2a, f2b vanish, so the sharp UV terms inside
  the two-soft faces (constant × two soft photons over the tree) vanish.
- **P-d3 holds** (`soft/nest_test.py`, engine `soft/face_nest.py`; lexicographic weights: C weight (k₁², D₁, k₁·p, k₁·k₂) = (2,1,1,1), D weight (k², D, k·p, k₁·k₂) = (2,1,1,2);
  the mixed line D₁₂ = D₂ + D₁ + 2k₁·k₂ is expanded around D₂). Rows: Σ_os of h, Σ_os(k₂) of s₂ as soft structures (Lemma N), and the product of both.
  - Seed 51 and seed 52 (random d, M): **1 structure (order (0,0)), 3 masters, 0 mismatches**. F₂ nested terms occur in b, e, h, j. P-d2′: the F₂ nested terms of f2a + f2b with
    rows vanish, which covers the W♯ and sharp-vertex rows of h (their reduced graphs are of type f2a or f2b).
  - Without the s₂ rows and without the product row, the bare sums also agree, at two structures, (0,0) and (−1,0). These were the first runs. They were not recorded
    as files; the runs on disk include all rows.
  - Negative controls: family e with flipped sign gives a mismatch at (0,0) (`nest_test_neg2_54.out`). Dropping the s₂ rows on the F₂ side only leaves an uncancelled
    power structure (−1,0) (`nest_test_neg3_55.out`). Dropping the rows of h (and so the product row) also leaves (−1,0) uncancelled (`nest_test_neg1_53.out`).
  - What the run showed beyond the argument in `SOFT.md` §2.3: the rows Σ_os of a photon that is soft in D **do** contribute to the nested terms, against the power structure
    (−1, 0) of the bare graph. The earlier [A] sentence ("UV letters whose photon is soft in D have no D face") is false for Σ_os rows and true for W♯ and sharp rows (Lemma N).
    The relation holds either way.

**Consequence.** Soft terms = S₁K_{2,2} + X_{F₂} = S₁K_{2,2} + (S₂ − S₁²)F, and S₁J₂ + S₂F = S₁K_{2,2} − S₁²F + S₂F. **Hence E = 0.** ∎ (Theorem S, given P-d1 and P-d3.)

## 6. Nested UV letters (Proposition I(c))

A UV letter T_X (block X: one-loop self-energy or vertex, or a two-loop block P, PA, PB) inside a soft term acts by Proposition I(c) of ROUTE-A [I]:
∫T_X f ∏dα = w_X(a_X)·(reduced graph at fixed photon parameters). Here w_X is the zero-momentum constant (V♯, W♯, Q♯) or the on-shell density.
- *Soft photon not in X.* The soft expansion acts on the reduced graph only, so T_C T_X f = w_X ⊗ T_C(reduced) [P]. For one-loop blocks this is already inside Lemmas R and W.
  For the f3j A sharp part with random stand-ins for w, the run `ij_full.py` confirms it [X].
- *Soft photon in X.* Sharp constants have no face (Lemma N(a)). On-shell densities: Lemma N(b).
- *P, PA, PB of the i, j groups.* Their reduced graphs are the soft photon over the tree, or over one unit insertion. The first has no F₂ face (Lemma T). The second has none at
  ω ≤ 0 (**fact (ii)**, [X] `ij_full_*.out`, confirmed by the auditor's own code [S, AUDIT 3]; F₂ starts at ω = 1). I have no paper proof of (ii): its leading term has three soft poles,
  so Lemma T does not apply directly. Fact (ii) is therefore a named exact-computation input.
- *Soft photon over two unit insertions* has F₂ coefficients (3 raw). No term of the i, j groups reduces to it: each has a single block on the soft line. It occurs only as the
  row product AB → I of f3h, which Theorem O and the run treat together with the bare graph.

## 7. The three no-face facts

| fact | where needed | status |
|---|---|---|
| (i) soft photon over the tree: no F₂ face | Theorem O (μ bare), P-d2 | **[P]** Lemma T; [X]; [S] |
| (ii) soft photon over one unit insertion: no F₂ face at ω ≤ 0 | P, PA, PB terms (§6) | [X] + [S]; **no paper proof** |
| (iii) soft photon over an f2a-type end block: no F₂ face | Theorem O (μ bare with an end block) | **[P]** Lemma W + Lemma T; [X]; [S, analytic] |

Projector sensitivity: over one unit insertion F₃ ≠ 0 at ω = 0 [S, AUDIT 3], so facts (ii) and Lemma T need (H3) in the form "P₂ annihilates q^μ".

## 8. What this gives for hresM and hresD; the power infrared divergences

**What Theorem S supplies.** In ROUTE Theorem B, input (DEF) asks that E have the same limit on M and D. Theorem S gives **E ≡ 0** as an identity of densities, for the scheme
fixed by (H1)–(H4): undamped soft letters, sharp UV constants, the true mass row, and the projector (H3). So (DEF) holds with e* = 0, and the Δ-block majorants listed for (DEF)
in ROUTE §6 are no longer needed **for that scheme**. Theorem B then gives `hmodel`, `hDR`, `hresM`, `hresD` with

    c = (−j₁*a₂* − j₂*F* + y₂*F′*)/64,    j₁* = 9/2,  F* = 2,  a₂* = −5.5066622…,  so −j₁*a₂* = 24.7799799…,

and the consistency check c = a1SixSetE − Σ fin f (ROUTE Lemma 1) involves no new input. j₂* and y₂*F′* are limits of lower-loop admissible functions; their values are not computed here.

**hresD.** As before: it follows from `hDR`, `hasm`, `hM`, `hN`, `hN0` (ROUTE Lemma 1) with the same c. E = 0 is not needed for it.

**Still missing for hresM** (each item is an input of Theorem B, not a consequence of E = 0):
1. **(FAM) in the matching scheme.** The family packets must use exactly the scheme of Theorem S. The f3j and f3c pilots use e^{−Φ} UV damping (their E ≠ 0; the audit's
   remark). Either redo them in the sharp scheme with the true insertion (the laptop's rays, item (3) of its 2026-12-24 news, are in this scheme), or add their E_f as an
   admissible term. Each family needs a majorant uniform in λ, the IR part of which is Lemma F (one soft photon [P]; two soft photons [A]) plus uniformity in the hard parameters, which is not done.
2. **(LOW)**: majorants for J₂, j₂, y₂ (and j₁), and F, F′ admissible. F′ = ∂_yR_{2,1}: its density must be integrable at λ = 0. Fact (ii) gives this at the level of faces:
   one mass insertion gives no F₂ face at ω ≤ 0. The representation of F′ as one density is audit item 6 (open).
3. **(TOT-M)**: the identification Σ a f = a₃(4,λ,Λ)/64 at fixed (λ,Λ). It includes p10d's counterterm total (`plans/p10d/PLAN2.md` (a)–(c)) and the statement that the scheme's rows equal
   the counterterm graphs up to the terms collected in Lemma 4 (A-1, A-2, A-3 of ROUTE-A, given Proposition I).
4. **(TOT-D)** with complex-d analyticity of the densities (ROUTE Lemma 3 caveat), `hasm`.
5. The inputs of Theorem S that are not proved by hand: P-d1, P-d3 ([X] only, not run by a second person), fact (ii), and the projector property (H3) in general.

**The power divergences 1/m_γ (question of the coordinator, from p10d).** p10d measures, in units e²/8π² with m = 1, that the counterterm part contains
μ²·V12 with V12 = ½∂²F/∂M² ~ −(π/2)/m_γ, and μ·V21 (two-loop skeleton s = 1, one mass insertion) ~ 1/m_γ. Here μ = δm − δ₂ ≈ −[(3/2)ln Λ² + 3/4].

- *Check of the numbers [P].* With Feynman parameters (x, y, z = photon), Δ = (1−z)²m² + (1−z)(M² − m²) + zλ². The F₂ numerator with an internal mass M is 4mMz − 2m²z(1+z), and
  F₂ = ∫dxdydz δ(1−x−y−z)·N/Δ is 1 at M = m, λ = 0. With t = 1 − z → 0, the 1/λ part of ½∂²(N/Δ)/∂M² at M = m comes from ½N·8M²t²/Δ³ and from N′·(−2Mt/Δ²):

      8m⁴∫t⁴dt/(m²t²+λ²)³ − 8m²∫t²dt/(m²t²+λ²)² = (3π/2 − 2π)/(mλ) = −π/(2mλ).

  This agrees with p10d's fit λ·V12 = −1.572 at λ = 10⁻⁴ (−π/2 = −1.5708). The closed formula, evaluated directly (`soft/v12_check.py`, `v12_check.out` [N]), reproduces p10d's table:
  (V10, V11, V12) = (0.7732, 1.6337, −16.070), (0.9703, 1.9548, −161.38), (0.99689, 1.99532, −1579.62) at λ = 0.1, 0.01, 0.001. The one-loop on-shell value Σ_os = (3/2)ln(Λ²/m²) + 3/4 + o(1) gives 21.4730 at Λ = 1000, which is p10d's −μ.
  I did not check V21.
- *Where they sit.* A mass insertion off shell next to a soft photon is a power face (Lemma C(d)). Two insertions (V12) are the soft photon over two unit insertions.
  This graph has F₂ coefficients (§6), and in the families it is exactly the row product AB → I of f3h. One insertion in a two-loop skeleton (V21) is the soft photon over
  [hard block + one unit insertion]. In the families these are the rows A → I of f3b and f3e (one soft photon) and the Σ_os(h) rows of g, h, j in the two-soft and nested terms.
  One insertion on the *one-loop* skeleton (V11) has no F₂ power face (fact (ii)), in agreement with V11 being finite.
- *Where they cancel.* In each family's subtracted density, at the level of the integrand, against the power faces of the bare diagrams: Lemma C(b) with Lemma R [P]. This is checked [X]:
  orders −1, −2 vanish family by family in f3h, f3b, f3e (`hbe_test_1.out`: "power faces nonzero: []" for each family), and the nested order (−1,0) cancels once the product row is
  included (P-d3 runs). The cancellation needs the **true** on-shell insertion Σ_os at the block's photon parameter. With the study's row M (2·insertion − (2/3)·graph), (1 − T_A)Σ does
  not vanish on shell, and a family density keeps a face a^{−1/2}, whose integral against R_u is ~1/λ. (FAM) would then be false.
- *Does Theorem B contain the cancellation?* Yes, and it assumes nothing about logarithmic behaviour of individual pieces. (TOT-M) and Lemma 4 are exact identities at fixed (λ, Λ).
  The 1/m_γ terms occur in Σ a f, in famDiag and famCt of the same family, and in J₃ (through K: y₁ is put inside K, so ½y₁²∂²_yR_{2,1} ↔ μ²V12 and y₁∂_yR_{2,2} ↔ μV21 are terms of J₃).
  On the right-hand side of a₃ = Σ I_f + E − j₁a₂ − j₂F + y₂F′ every term is required to be admissible: one density, integrable at λ = 0 (ROUTE §2), which excludes power terms.
  The only lower-loop mass derivative left outside the families is F′ (one insertion, finite). So the power terms must cancel inside each I_f, and (FAM) is exactly where this is
  demanded. They cancel there by Lemma R. No statement of ROUTE or of this file assumes only logarithmic infrared behaviour. ROUTE §2 already records that the on-shell mass must sit
  inside the subtracted density.
- *Consequence for p10d's plan.* The split "famDiag per family + CtTotalLink" (PLAN2 (c)) is legitimate at fixed m_γ, Λ, but neither part has a limit by itself. The limit exists only for
  each family's diagrams together with its own counterterm rows (or for the sum). So aCt should enter `hresM` only together with the rows, as PLAN2 already says.

## 9. Engine provenance

None of my scripts imports the study's scan engine (`eng3`, `forest.py`, `run2.py`). Checked with grep over `plans/schemeB/`. The only matches of those names in packages that I import
are a docstring word in `f3jdom/pieces.py` and a local function `run2` in `f3jdom/lp2.py`, which I do not import. My engine is `soft/core.py`, `lower.py`, `face*.py` and `lap2.py`,
with traces from `f3jcoef/trace2b.py` and dcompB labels for `t_norm.py`. So the repair of the series truncation of `eng3` does not affect any result here.
