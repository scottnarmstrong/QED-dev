# Graded perturbation theory and on-shell renormalization

[All definitions](README.md) · [The form factors](06-form-factors.md)

Write $X=\gamma^\mu p_\mu$, $M$ for the mass of the external fermion, and $T^{\mu\nu}(k)=k^2g^{\mu\nu}-k^\mu k^\nu$. The counters in this section specify coefficients of formal powers of $e$.

## D58

**Coefficients of the counterterms**

[Counterterms.lean](../../QED/Frozen/Graded/Counterterms.lean#L26)

```lean
structure Counterterms (F : Type) where
  d₁ : F → ℕ → ℝ
  d₂ : F → ℕ → ℝ
  dm : F → ℕ → ℝ
  d₃ : ℕ → ℝ
```

Store three coefficient arrays $d_i(f,k)$ for $i=1,2,m$, each flavour $f$ and level $k\ge0$, and one photon array $d_3(k)$ shared by all flavours.

$$
\delta_i=\sum_{k\ge0}e^{2(k+1)}d_i(f,k),\qquad
\delta_3=\sum_{k\ge0}e^{2(k+1)}d_3(k).
$$

These are formal series, with one term used at a vertex by D55.

**Books and conversion.** S (62.2–3), p. 369 has $\delta_i=Z_i-1$, including $\delta_m=Z_m-1$. PS (10.38), p. 331 has dimensionful mass coefficient $M\delta_m$. W (11.1.5–9), p. 473 has $m_B=M-\delta m_W$, so $M\delta_m=(Z_2-1)M-Z_2\delta m_W$ and uses $Z_1=Z_2$.

**Check.** At levels 0, 1, 2 the gauge counterterm powers are $e^3,e^5,e^7$ and the two-point counterterm powers are $e^2,e^4,e^6$.

**Result.** Same after change of conventions

## D59

**The counterterm vertex set**

[CtVertex.lean](../../QED/Frozen/Graded/CtVertex.lean#L17)

```lean
abbrev CtVertex {N : ℕ} (κ : Fin N → Wick.VertexKind) : Type :=
  {t : Fin N // κ t ≠ .gauge}
```

The counterterm set contains exactly the vertices with $\kappa(t)\ne\text{gauge}$.

**Books and conversion.** PS (10.38), p. 331 lists the three counterterm interactions. D58 supplies levels for those three labels.

**Check.** The sequence (ordinary, fermion counterterm, photon counterterm, ordinary) has counterterm indices $\{1,2\}$.

**Result.** Bookkeeping

## D60

**Assigning levels**

[Grading.lean](../../QED/Frozen/Graded/Grading.lean#L19)

```lean
abbrev Grading {N : ℕ} (κ : Fin N → Wick.VertexKind) : Type :=
  CtVertex κ → ℕ
```

A grading is a function from D59's counterterm set to the nonnegative integers.

**Books and conversion.** Expand the coefficients of PS (10.38), p. 331 as formal series (D58). Each occurrence of a counterterm chooses a term independently.

**Check.** Two counterterm vertices can have levels 0 and 1, even with identical kinds. With no counterterm vertices there is exactly one grading, the empty function.

**Result.** Bookkeeping

## D61

**The total power of the charge**

[GradedOrder.lean](../../QED/Frozen/Graded/GradedOrder.lean#L21)

```lean
def gradedOrder {N : ℕ} (κ : Fin N → Wick.VertexKind) (g : Grading κ) : ℕ :=
  ∑ t, (κ t).order + ∑ t : CtVertex κ, 2 * g t
```

The total power of $e$ is $K=\sum_t o(\kappa(t))+\sum_{t\in\mathrm{Ct}}2h(t)$, with base powers from D20 and grading $h$.

**Books and conversion.** PS (10.38), p. 331 and S (62.2–3), p. 369 yield powers $1,3+2k,2+2k,2+2k$ by substituting D58. Multiplying the vertex factors adds these exponents; propagators at fixed parameters have no $e$ factor.

**Check.** Two ordinary vertices, level-one fermion counterterm and level-zero gauge counterterm have power $1+1+4+3=9$.

**Result.** Same after change of conventions

## D62

**The selected perturbation series**

[SelectedPart.lean](../../QED/Frozen/Graded/SelectedPart.lean#L29)

```lean
noncomputable def selectedPart (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (nf nA : ℕ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf nA κ → Grading κ → Prop)
    (K : ℕ) (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf nA κ)).filter (fun C => Sel C g),
          ((fermionSign C : ℤ) : ℂ) * contractionValue P Φ D C g pOut pIn kIn αOut βIn μ
```

For charge order $K$, a selector `Sel`, and specified external momenta and indices, the value is

$$
\sum_{N=0}^K\frac1{N!}\sum_{\kappa}\sum_{h:\ o(\kappa,h)=K}\sum_{C:\mathrm{Sel}(C,h)}s_F(C)V(C,h).
$$

The second sum is over words of $N$ vertex kinds; levels range from 0 to $K$. Here $s_F$ is D41 and $V$ is D57. Each vertex costs at least one power, so $N\le K$ and all allowed levels occur in the range.

**Books and conversion.** W (3.5.13), p. 144 gives the time-ordered Dyson expansion with factorial $1/N!$; (6.1.2), p. 260 splits the interaction into types. PS (4.31), p. 87 divides by vacuum normalization. In covariant perturbation theory the Lagrangian vertex has factor $i$ (D25), and Wick's theorem gives each pairing. If a word contains multiplicities $m_a$ of distinct kinds and levels, there are $N!/\prod_a m_a!$ arrangements, giving the net Taylor weight $1/\prod_a m_a!$. D40 or D80 excludes disconnected vacuum components from the physical correlators. Arbitrary selectors can break graph symmetries.

**Check.** Two ordinary vertices and one level-zero fermion counterterm have order 4. The three arrangements have weight $1/3!$ each, totaling $1/2$. With two counterterms of distinct levels there are two orderings of weight $1/2!$, giving one copy of their mixed product.

**Result.** Same after change of conventions for the perturbative graph expansion

## D63

**The one-particle-irreducible part**

[OnePIPart.lean](../../QED/Frozen/Graded/OnePIPart.lean#L20)

```lean
noncomputable def onePIPart (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (nf nA K : ℕ) (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) : ℂ :=
  selectedPart P Φ D nf nA (fun C _ => IsOnePI C) K pOut pIn kIn αOut βIn μ
```

Use D62 with `Sel` equal to D40's one-particle irreducibility condition, independent of grading.

**Books and conversion.** PS (10.39), p. 331 and S (62.4), p. 369 use the sum of 1PI insertions with external propagators removed. D55 already omits those factors and the overall conservation delta.

**Check.** Join two gauge vertices by two parallel internal lines, one photon and one fermion. Either can be cut; connectivity remains. An exterior-leg correction has a bridge and fails the test.

**Result.** Same for the stated two-point and three-point graphs

## D64

**The fermion self-energy at one order**

[SelfEnergyPart.lean](../../QED/Frozen/Graded/SelfEnergyPart.lean#L23)

```lean
noncomputable def selfEnergyPart (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (f : F) (n : ℕ) (p : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β =>
    (1 / I) * onePIPart P { Φ with openLine := f } D 1 0 (2 * n) ![p] ![p] ![] ![α] ![β] ![]
```

For external flavour $f$ of mass $M$, take the amputated 1PI sum with one external fermion pair of equal momentum $p$, no external photons, order $2n$, divided by $i$. This is the matrix $\Sigma_{n,\varepsilon}(p)$.

**Books and conversion.** PS (10.39), p. 331 uses insertion $-i\Sigma_{PS}$; our insertion is $i\Sigma$, so $\Sigma_{PS}(-X)=-\Sigma(X)$. LL (105.7), p. 470 has inverse $X_{LL}-M-\mathcal M$, with $\mathcal M=-\Sigma$ after metric conversion. W (11.4.3), p. 494 and S (62.27), p. 373 give reduced inverse $X+M-\Sigma$ after $iX_W=X$ and prescription removal away from poles. Finite positive prescription is quadratic in D26.

**Check.** At level $n-1$ the single fermion counterterm divided by $i$ is $-e^{2n}(d_2X+d_mM1_4)$. Its sign agrees with S (62.28), p. 374. With two ordinary vertices, the two line factors and two vertex factors multiply to $e^2$, so division by $i$ gives the one-loop coefficient $-ie^2$.

**Result.** Same after change of conventions

## D65

**The photon self-energy at one order**

[VacuumPolarizationPart.lean](../../QED/Frozen/Graded/VacuumPolarizationPart.lean#L23)

```lean
noncomputable def vacuumPolarizationPart (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  (1 / I) * onePIPart P Φ D 0 2 (2 * n) ![] ![] ![k, -k] ![] ![] ![μ, ν]
```

The photon tensor $\Pi_{n,\varepsilon}^{\mu\nu}(k)$ is the 1PI sum at order $2n$ for two external photons with momenta $k,-k$, divided by $i$.

**Books and conversion.** PS (10.39), p. 331 and W (11.2.15–16), p. 478 define the insertion $i\Pi^{\mu\nu}$ after removing W's Fourier factor. With $h=-g$, $k_h^2 h^{\mu\nu}-k^\mu k^\nu=T^{\mu\nu}(k)$, so the scalar arguments of PS and W differ by sign.

**Check.** The one-vertex photon counterterm has two external slot assignments, each giving $-e^{2n}d_3T/2$ after division by $i$. Together they give $-e^{2n}d_3T$. For the two-vertex loop, the Wick sign $-1$ gives $ie^2$ for the trace in $\Pi$ after dividing the insertion by $i$, as in S (62.12), p. 371.

**Result.** Same after change of conventions

## D66

**The fermion-photon vertex at one order**

[VertexPart.lean](../../QED/Frozen/Graded/VertexPart.lean#L23)

```lean
noncomputable def vertexPart (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (f : F) (n : ℕ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (1 / I) *
    onePIPart P { Φ with openLine := f } D 1 1 (2 * n + 1) (fun _ => p') (fun _ => p)
      (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)
```

The vertex $V^\mu_{n,\varepsilon}(p',p)$ is the 1PI sum of order $2n+1$ with one external fermion pair and one external photon, divided by $i$. Its incoming photon momentum is $p'-p$. The chosen external flavour fixes the open fermion line.

**Books and conversion.** PS (10.39), p. 331 has $-ie_{PS}\Gamma^\mu$, S (62.39), p. 375 has $iV^\mu$. Comparing upper-index diagram factors with $e_{PS}=-e$ gives $V=e\Gamma$. Equivalently keep signed charge and change lower external potential by $h=-g$. W (11.3.8), p. 488 gives $\Gamma^\mu=(Z_2-1)\gamma_W^\mu$ for the counterterm, which yields $e(Z_2-1)\gamma^\mu$ after multiplication by $ie$. His scattering vertex also includes exterior photon polarization, excluded here by D40.

**Check.** The ordinary tree gives $ie\gamma^\mu/i=e\gamma^\mu$. A single level-$(n-1)$ gauge counterterm contributes $e^{2n+1}d_1\gamma^\mu$.

**Result.** Same after change of conventions

## D67

**Mass and fermion residue conditions**

[IsOnShellAt.lean](../../QED/Frozen/Graded/IsOnShellAt.lean#L29)

```lean
def IsOnShellAt (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Counterterms F) (f : F) (n : ℕ) : Prop :=
  ∃ r > 0, ∃ A B : ℝ → ℂ,
    (∀ p : Fin 4 → ℝ, -(Φ.mass f + r) ^ 2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun ε : ℝ => selfEnergyPart { P with ε := ε } Φ D f n p α β) (𝓝[>] 0)
        (𝓝 ((A (Minkowski.dot p p) • Dirac.slash p
          + (B (Minkowski.dot p p) * Φ.mass f) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β))) ∧
    A (-Φ.mass f ^ 2) * ((-Φ.mass f : ℝ) : ℂ) + B (-Φ.mass f ^ 2) * Φ.mass f = 0 ∧
    HasDerivAt (fun z : ℝ => A (-z ^ 2) * (z : ℂ) + B (-z ^ 2) * Φ.mass f) 0 (-Φ.mass f)
```

For some $r>0$ and complex functions $A,B$ of real $s=p^2$, require the entrywise limits

$$
\begin{aligned}
\lim_{\varepsilon\downarrow0}\Sigma_{n,\varepsilon}(p)&=A(s)X+B(s)M1_4,\quad s>-(M+r)^2,\\
H(z)&=z A(-z^2)+M B(-z^2),\\
H(-M)&=H'(-M)=0.
\end{aligned}
$$

**Books and conversion.** PS (10.40), p. 332 has vanishing self-energy and slash derivative at $X_{PS}=M$. With $\Sigma_{PS}(y)=-H(-y)$, the value and derivative become $-H(-M),H'(-M)$. W (10.3.30–31), p. 442 uses slash $-iz$, giving $H(-M)=\Sigma_W(im)$ and $H'(-M)=-i\Sigma_W'(im)$. LL (110.9), p. 490 and (110.19–20), p. 493 fixes the pole residue to one. The inverse on the physical eigenbranch is $z+M-H(z)$. The two conditions imply $(z+M)/(z+M-H(z))\to1$. Continuity of the other eigenbranch is required to identify the full matrix residue; the actual regulated proof establishes this regularity (D81).

**Check.** For differentiable $A,B$, $H(-M)=M(B-A)(-M^2)$ and

$$
H'(-M)=A(-M^2)-2M^2 A'(-M^2)+2M^2 B'(-M^2).
$$

Thus at positive mass the first condition gives $A(-M^2)=B(-M^2)$ and the second tests their derivatives.

**Residue one is proved.** For regulators as in S1 and shared counterterms, [`electron_unit_residue_iff`](../../QED/Textbook/ElectronBridge.lean#L83) states that D67 holds at orders $e^2,e^4,e^6$ if and only if the propagator $(X+m-\Sigma)^{-1}$, expanded in $e^2$, differs from the free one at these orders only by matrices that are analytic at the mass shell. So the pole stays at $m$ with residue one, order by order.

**Result.** Same after change of conventions; residue one is proved for the electron through order $e^6$

## D68

**Photon normalization on the light cone**

[IsPhotonOnShellAt.lean](../../QED/Frozen/Graded/IsPhotonOnShellAt.lean#L24)

```lean
def IsPhotonOnShellAt (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ) : Prop :=
  ∀ k : Fin 4 → ℝ, Minkowski.dot k k = 0 → ∀ μ ν : Fin 4,
    Tendsto (fun ε : ℝ => vacuumPolarizationPart { P with ε := ε } Φ D n k μ ν) (𝓝[>] 0) (𝓝 0)
```

Require $\lim_{\varepsilon\downarrow0}\Pi_{n,\varepsilon}^{\mu\nu}(k)=0$ for **every lightlike momentum** $k^2=0$, including nonzero $k$.

**Books and conversion.** S (62.6–7, 62.11), p. 370 and PS (10.40), p. 332 require a transverse scalar tensor $\Pi^{\mu\nu}=T^{\mu\nu}\Pi(k^2)$ with $\Pi(0)=0$. PS's metric conversion is D65. LL (103.20), p. 465 and (110.6–7), p. 489 uses $\mathcal P(s_h)/s_h\to0$. With $s_h=-s$, raising indices and multiplying the insertion $i\mathcal P/4\pi$ by $4\pi$ converts this scalar to ours. A continuous transverse scalar yields residue one in $1/[s(1-\Pi(s))]$.

**Check.** At $k=(1,1,0,0)$, $T^{00}=-1$, so D68 is equivalent to $\Pi(0)=0$ if the tensor has the transverse scalar form. For the full residue one needs continuity near a nonzero lightlike momentum. Along $k(s)=(\sqrt{1-s},1,0,0)$, $T^{00}=-1$ for all small $s$, so continuity of the tensor there gives continuity of the scalar.

**The transverse form is proved.** Taken alone, D68 would also allow a tensor like $c k^2g^{\mu\nu}$, which vanishes on the light cone and would change the photon residue. [`photon_pole_bridge`](../../QED/Textbook/PhotonBridge.lean#L109) excludes this. For $n=1,2,3$, regulators as in S1 and counterterms on shell below order $e^{2n}$, there is one real-analytic function $\Pi_n$ with $\lim_{\varepsilon\downarrow0}\Pi_{n,\varepsilon}^{\mu\nu}(k)=(k^2g^{\mu\nu}-k^\mu k^\nu)\,\Pi_n(k^2)$ for all $k^2>-\rho^2$, where $\rho=\min(m,m_\gamma,\Lambda)$. It is unique, and D68 holds if and only if $\Pi_n(0)=0$. This is the textbook condition: the massless pole of the propagator keeps residue one between conserved currents, order by order.

**Result.** Same after change of conventions; the transverse form is proved through order $e^6$

## D69

**Charge normalization at zero transfer**

[IsChargeNormalizedAt.lean](../../QED/Frozen/Graded/IsChargeNormalizedAt.lean#L27)

```lean
def IsChargeNormalizedAt (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (f : F) (n : ℕ) : Prop :=
  ∀ p : Fin 4 → ℝ, Minkowski.dot p p = -Φ.mass f ^ 2 → 0 < p 0 → ∀ (μ : Fin 4)
    (u w : Fin 4 → ℂ), Dirac.slash p *ᵥ u = -((Φ.mass f : ℂ) • u) →
    w ᵥ* Dirac.slash p = -((Φ.mass f : ℂ) • w) →
    Tendsto (fun ε : ℝ => w ⬝ᵥ (vertexPart { P with ε := ε } Φ D f n p p μ *ᵥ u)) (𝓝[>] 0)
      (𝓝 0)
```

For $p^2=-M^2$, $p^0>0$ and $Xu=-Mu$, $wX=-Mw$, require

$$
\lim_{\varepsilon\downarrow0}w V^\mu_{n,\varepsilon}(p,p)u=0.
$$

For $n\ge1$ this makes the correction to the physical charge vanish at zero transfer.

**Books and conversion.** S (63.2), p. 379 gives the full value $e\bar u\gamma^\mu u=2ep^\mu$. PS (10.40), p. 332 fixes the full vertex to the tree at zero transfer; multiply its normalized bracket by $e$ and use $X_{PS}=-X$. W (12.2.13), p. 510 uses physical matrix elements (the last spin index on the right should be the incoming spin index), and $i\gamma_W^\mu=\gamma^\mu$. Any normalization factors multiply both sides. For positive mass the projector $P=(1-X/M)/2$ has rank two, and physical spinors and adjoints span the right and left solution spaces. D69 imposes the resulting linear equality for all their linear combinations.

**Check.** Multiply $X\gamma^\mu+\gamma^\mu X=-2p^\mu1_4$ by $P$ on both sides to get $P\gamma^\mu P=p^\mu P/M$. At rest $u=(1,0,1,0)^t,w=u^t$ gives $w\gamma^0u=2$, a nonzero test of the charge counterterm. The equality of vertex and field counterterms is proved at levels 0 and 1 ([`d₁_eq_d₂_zero`](../../QED/Frozen/Graded/WardIdentityZero.lean#L23), [`d₁_eq_d₂_one`](../../QED/Frozen/Graded/WardIdentityOne.lean#L26)). The full equality at level 2 has not been found in Lean.

**Result.** Same after change of conventions in the physical domain

## D70

**Sharing counterterms with auxiliary fermions**

[LeptonRep.lean](../../QED/Frozen/Graded/LeptonRep.lean#L21)

```lean
def leptonRep {n : ℕ} : Fin 3 ⊕ Fin n × Fin 3 → Fin 3 ⊕ Fin n × Fin 3
  | .inl _ => .inl 0
  | .inr x => .inr (x.1, 0)
```

Map each electron-block flavour to its physical electron label, and each heavy-lepton label $(\ell,i)$ to $(\ell,0)$. The fixed points are the physical leptons. D71 uses this map to equate the fractional coefficients of all three flavours within a block.

**Books and conversion.** BS (33.17–19), pp. 336–337 applies the mass moments to whole cycles. D26 converts its denominator and numerator. PS (10.48), p. 335 has separate fermion field and mass renormalizations for the electron and muon, with shared photon normalization. Our additional prescription uses the same $Z_m,Z_2$ within each regulator block, so the bare masses would be $M_{B,f}=M_f Z_m/Z_2$. The mass insertion is proportional to each individual $M_f$. Common fractional coefficients preserve mass-moment cancellations and the equality $Z_1=Z_2$ within the block.

**Check.** With masses $1,2,3$ and weights $1,-8/5,3/5$, a common coefficient $d$ gives $\sum_f c_fd=\sum_f c_f d M_f^2=0$. A coefficient of 1 only on the physical fermion gives 1 for the first sum instead. Convergence requires the sharing hypothesis.

**Result.** Our choice; cancellation and uniqueness hold within the scheme, comparison to another scheme is open

## D71

**Renormalization through a given order**

[IsRenormalizedThrough.lean](../../QED/Frozen/Graded/IsRenormalizedThrough.lean#L30)

```lean
def IsRenormalizedThrough (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (rep : F → F) (n : ℕ) : Prop :=
  (∀ f k, k < n → D.d₁ f k = D.d₁ (rep f) k ∧ D.d₂ f k = D.d₂ (rep f) k ∧
    D.dm f k = D.dm (rep f) k) ∧
  ∀ j, 1 ≤ j → j ≤ n →
    (∀ f, rep f = f → IsOnShellAt P Φ D f j ∧ IsChargeNormalizedAt P Φ D f j) ∧
      IsPhotonOnShellAt P Φ D j
```

For map $R$ and levels $k<n$, require $d_i(f,k)=d_i(R(f),k)$ for $i=1,2,m$. At each order $j=1,\ldots,n$, impose mass, residue and charge conditions D67 and D69 at the fixed points of $R$, and the combined photon condition D68. With D70 every flavour maps to a fixed point.

**Books and conversion.** PS (10.40), p. 332 and (10.42–46), pp. 333–334 solve the four equations successively. W (12.2.9–10), p. 510 uses the Ward identity to equate two of the coefficients. Fix earlier levels. New two-point counterterms contribute only their trees at order $2j$; the proper vertex at $2j+1$ gets only the new gauge counterterm tree. With $E=e^{2j}$, the preceding loop eigenvalue $L(z)$, photon scalar $P_0$ at zero, and relative charge correction $C_0$, the equations, assuming the transverse forms, are

$$
\begin{aligned}
L(-M)+EM(d_2-d_m)&=0,& L'(-M)-Ed_2&=0,\\
P_0-Ed_3&=0,& C_0+Ed_1&=0.
\end{aligned}
$$

These are the PS equations with $L(z)=-\Sigma_{PS,\mathrm{loop}}(-z)$ and D58's mass conversion. For nonzero $e$, positive $M$, and appropriate real loop coefficients they determine the new entries uniquely. Existence and uniqueness within the regulator scheme used in the statements are proved (see [convergence](08-convergence.md)).

**Check.** Set $e=1,M=2,L(-M)=3,L'(-M)=5,P_0=7,C_0=-5$. The answer is $d_2=5,d_m=13/2,d_3=7,d_1=5$. Substitution makes each equation zero.

**Result.** Our choice of scheme; the textbook equations and uniqueness through the required levels are established, subject to D68–D70
