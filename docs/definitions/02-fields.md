# Fields, vertices, propagators and regulators

[All definitions](README.md) · [Wick contractions](03-wick.md)

Let $X=\gamma^\mu p_\mu$. In this guide the signed electron charge is $e$, with $\alpha=e^2/(4\pi)$. The two heavy fermions in each physical species' regulator block have masses $M_1,M_2$ and weights $c_1,c_2$.

## D11

**Parameters of the regulated model**

[Params.lean](../../QED/Frozen/WickModel/Params.lean#L28)

```lean
structure Params where
  e : ℝ
  δ₁ : ℝ
  δ₂ : ℝ
  δm : ℝ
  δ₃ : ℝ
  m : ℝ
  mγ : ℝ
  Λ : ℝ
  ε : ℝ
  M₁ : ℝ
  M₂ : ℝ
  c₁ : ℝ
  c₂ : ℝ
```

The record stores thirteen reals: $e,m$, the four counterterms $\delta_1,\delta_2,\delta_m,\delta_3$, photon masses $m_\gamma,\Lambda$, pole prescription $\varepsilon$, and the fermion masses and weights. Inequalities and regulator moment equations are imposed by the statements.

**Books and conversion.** S (58.1), p. 345 has signed charge $e<0$. PS (4.3), p. 78 has $-e\bar\psi\gamma^\mu\psi A_\mu$ with signed $e$. With the same upper potential and $h=-g$, $A_{PS,\mu}=-A_\mu$, giving the S interaction. W (11.1.8), p. 473 uses $e_W=-e$ and $\gamma_W=-i\gamma$, giving the same product. The regulator and counterterm conventions are D13 and D25–27.

**Check.** For $A^\mu=(\Phi,0,0,0)$ the interaction density is $-e\Phi\psi^\dagger\psi$. The Hamiltonian contribution is $+e\Phi$, as in LL (32.2), p. 118.

**Result.** Bookkeeping. The parameters and their required physical domain are accounted for.

## D12

**Mass of a flavour**

[ParamsMass.lean](../../QED/Frozen/WickModel/ParamsMass.lean#L28)

```lean
def Params.mass (P : Params) : Fin 3 → ℝ :=
  ![P.m, P.M₁, P.M₂]
```

$(M_0,M_1,M_2)=(m,M_1,M_2)$ indexed by $0,1,2$.

**Books and conversion.** BS (33.18), p. 336 supplies a propagator for each mass. Index zero is the physical contribution. PS p. 248 also discusses several auxiliary fermions.

**Check.** With masses $1,3,5$, the three lookups give $1,3,5$.

**Result.** Bookkeeping.

## D13

**Weights of closed fermion loops**

[ParamsLoopCoeff.lean](../../QED/Frozen/WickModel/ParamsLoopCoeff.lean#L29)

```lean
def Params.loopCoeff (P : Params) : Fin 3 → ℝ :=
  ![1, P.c₁, P.c₂]
```

$(c_0,c_1,c_2)=(1,c_1,c_2)$. Each weight multiplies a whole closed fermion cycle. The other definitions ensure that every line in it has the same mass.

**Books and conversion.** BS (33.17–18), p. 336 sums whole traces over masses. Its (16.22), p. 153 gives the two moment conditions for two auxiliary masses, $\sum_f c_f=\sum_f c_fM_f^2=0$. D26 converts its mostly-minus propagator to our convention. PS p. 248 discusses Pauli–Villars fermions, then uses dimensional regularization for polarization. W (11.2.3), p. 474 gives the ordinary closed-loop trace; converting its two gamma matrices by $-i$ gives coefficient $ie^2$ for the polarization tensor (D65), including the loop sign.

**Check.** Solving the moment equations gives

$$
c_1=\frac{m^2-M_2^2}{M_2^2-M_1^2},\qquad c_2=\frac{M_1^2-m^2}{M_2^2-M_1^2}.
$$

At masses $1,3,5$ the weights are $1,-3/2,1/2$. Both sums vanish. Choosing distinct heavy masses above any threshold ensures the admissible set is nonempty. Nearly equal heavy masses give large weights, so uniform removal also needs estimates of the weighted sum.

**Result.** Same. The closed-cycle prescription and the two moment equations agree with BS. Uniform removal of the regulator masses requires the additional estimates just described.

## D14

**General flavour data**

[Flavors.lean](../../QED/Frozen/Lepton/Flavors.lean#L22)

```lean
structure Flavors (F : Type) where
  mass : F → ℝ
  coeff : F → ℝ
  openLine : F
```

For a flavour set $F$, store $M:F\to\mathbb R$, $c:F\to\mathbb R$ and a distinguished external flavour $f_0$. The source comment about counterterms using the external flavour is outdated. D55 uses each fermion's own flavour and mass.

**Books and conversion.** BS (33.17–18), p. 336 supplies the masses and weights. PS below (4.3), p. 78 introduces multiple species by repeating the Dirac and interaction terms. Our mass counterterm is $M_f\delta_m$, with a common fractional coefficient within each block (D70).

**Check.** A mass counterterm on a fermion of mass 3 with $\delta_m=2$ has mass part $-6i$ (D25), including when the external mass is 1.

**Result.** Bookkeeping. The comment about the mass and flavour of the counterterm must be corrected.

## D15

**Data for a heavier lepton**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[HeavyLepton.lean](../../QED/Frozen/Lepton/HeavyLepton.lean#L20)

```lean
structure HeavyLepton where
  m : ℝ
  M₁ : ℝ
  M₂ : ℝ
  c₁ : ℝ
  c₂ : ℝ
```

One heavier physical lepton and its two auxiliaries are specified by $(m_\ell,M_{\ell,1},M_{\ell,2},c_{\ell,1},c_{\ell,2})$.

**Books and conversion.** W p. 472 identifies the three charged leptons. BS (16.22), p. 153 and (33.17), p. 336 regulates one species. Apply the same two equations separately to each physical lepton, with weight 1 on its physical mass.

**Check.** At masses $2,4,6$ the auxiliary weights are $-8/5,3/5$. Both moment sums vanish.

**Result.** Our choice. Separate regulator pairs implement the BS prescription per species. Equality with other regulator schemes requires decoupling in the renormalized amplitudes.

## D16

**The set of all flavours**

[LeptonFlavors.lean](../../QED/Frozen/Lepton/LeptonFlavors.lean#L25)

```lean
def leptonFlavors (P : Params) {n : ℕ} (H : Fin n → HeavyLepton) :
    Flavors (Fin 3 ⊕ Fin n × Fin 3) where
  mass := Sum.elim P.mass fun x => ![(H x.1).m, (H x.1).M₁, (H x.1).M₂] x.2
  coeff := Sum.elim P.loopCoeff fun x => ![1, (H x.1).c₁, (H x.1).c₂] x.2
  openLine := .inl 0
```

The flavour set is the disjoint union $\{0,1,2\}\sqcup(\{0,\ldots,n-1\}\times\{0,1,2\})$. Each block looks up its mass and weight as in D12–13. The external flavour is the electron, `inl 0`.

**Books and conversion.** PS p. 78 and BS (33.17), p. 336 give the species and loop sums. The two parts of the index identify physical species and the auxiliary mass, with the physical entry at zero.

**Check.** For one heavier species there are six flavours, with weight 1 on both physical entries. For zero heavier species only the electron block remains.

**Result.** Bookkeeping.

## D17

**Electron-only flavour set**

[ElectronFlavors.lean](../../QED/Frozen/FourLoop/ElectronFlavors.lean#L18)

```lean
noncomputable abbrev electronFlavors (P : Params) : Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3) :=
  Lepton.leptonFlavors P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)
```

This is D16 with $n=0$. The function on `Fin 0` is empty.

**Books and conversion.** BS (33.17), p. 336 supplies a single-species auxiliary sum. The map from `inl j` to $j$ identifies the three masses and weights of D12–13.

**Check.** There are $3+0\cdot3=3$ labels, hence $3^2=9$ flavour assignments to two independent closed cycles.

**Result.** Bookkeeping.

## D18

**Four kinds of vertex**

[VertexKind.lean](../../QED/Frozen/Wick/VertexKind.lean#L15)

```lean
inductive VertexKind where
  | gauge
  | gaugeCt
  | fermionCt
  | photonCt
  deriving DecidableEq
```

Four vertex kinds: ordinary interaction, its counterterm, a fermion counterterm and a photon counterterm. The mass and kinetic counterterms share the fermion insertion.

**Books and conversion.** PS (10.38), p. 331 and S (62.1–3), p. 369 have these four factors after splitting $Z_1=1+\delta_1$ and combining the two fermion terms.

**Check.** Both fermion counterterms have two fermion fields and no photon, so their matrix factors can be added at one insertion.

**Result.** Bookkeeping.

## D19

**Enumeration of vertex kinds**

[VertexKindFintype.lean](../../QED/Frozen/Wick/VertexKindFintype.lean#L16)

```lean
instance VertexKind.instFintype : Fintype VertexKind :=
  ⟨{.gauge, .gaugeCt, .fermionCt, .photonCt}, fun x => by cases x <;> simp⟩
```

The finite set enumerates the four labels of D18.

**Books and conversion.** The interaction terms in D18 give the four possibilities. The finite enumeration just supplies them to the sums.

**Check.** Its cardinality is four, including the photon counterterm.

**Result.** Bookkeeping.

## D20

**Lowest powers of the charge**

[VertexKindOrder.lean](../../QED/Frozen/Wick/VertexKindOrder.lean#L17)

```lean
def VertexKind.order : VertexKind → ℕ
  | .gauge => 1
  | .gaugeCt => 3
  | .fermionCt => 2
  | .photonCt => 2
```

The minimum powers of $e$ in the four vertex kinds are $1,3,2,2$.

**Books and conversion.** S p. 371 after (62.12) has $Z_1=1+O(e^2)$; W below (11.1.9), p. 473 starts the counterterms at second order. The ordinary and counterterm gauge vertices carry $e$ and $e\delta_1$ respectively; two-point counterterms carry $\delta_i$. D58 contributes $e^{2k+2}$ for level $k$.

**Check.** One ordinary vertex, level-one gauge counterterm and level-zero photon counterterm have total power $1+5+2=8$ (D61).

**Result.** Same after change of conventions for the lowest order, with higher orders supplied by D61.

## D21

**Number of photon fields at each vertex**

[VertexKindPhotonSlots.lean](../../QED/Frozen/Wick/VertexKindPhotonSlots.lean#L17)

```lean
def VertexKind.photonSlots : VertexKind → ℕ
  | .gauge => 1
  | .gaugeCt => 1
  | .fermionCt => 0
  | .photonCt => 2
```

The photon field counts of the four kinds are $1,1,0,2$.

**Books and conversion.** PS (10.38), p. 331 and S (62.3), p. 369 contain respectively $\bar\psi A\psi$ for each gauge vertex, $\bar\psi\psi$ for the fermion insertion, and the square of the field strength for the photon insertion.

**Check.** One of each kind has four photon fields and three fermion pairs.

**Result.** Bookkeeping.

## D22

**Vertices carrying a fermion pair**

[FermionVertex.lean](../../QED/Frozen/Wick/FermionVertex.lean#L16)

```lean
abbrev FermionVertex {N : ℕ} (κ : Fin N → VertexKind) : Type :=
  {t : Fin N // κ t ≠ .photonCt}
```

For a sequence $\kappa$ of $N$ vertices, the fermion-bearing set is $V_F=\{t:0\le t<N,\ \kappa(t)\ne\text{photonCt}\}$.

**Books and conversion.** Count one barred and one unbarred field in each of the first three interaction terms of D18.

**Check.** For (ordinary, photon counterterm, fermion counterterm), $V_F=\{0,2\}$.

**Result.** Bookkeeping.

## D23

**Individual photon fields**

[PhotonSlot.lean](../../QED/Frozen/Wick/PhotonSlot.lean#L16)

```lean
abbrev PhotonSlot {N : ℕ} (κ : Fin N → VertexKind) : Type :=
  Σ t : Fin N, Fin (κ t).photonSlots
```

The photon slots are $V_A=\{(t,j):0\le t<N,\ 0\le j<s(\kappa(t))\}$, where $s$ is D21's count.

**Books and conversion.** The two occurrences in the quadratic photon counterterm are distinct fields in the Wick expansion of the interaction (D25, D28).

**Check.** D22's sequence has slots $(0,0),(1,0),(1,1)$.

**Result.** Bookkeeping.

## D24

**Numbering the photon fields**

[PhotonKey.lean](../../QED/Frozen/Wick/PhotonKey.lean#L21)

```lean
def photonKey {N : ℕ} {κ : Fin N → VertexKind} (a : PhotonSlot κ) : ℕ :=
  2 * a.1.val + a.2.val
```

The integer key for photon slot $(t,j)$ is $2t+j$.

**Books and conversion.** S rule 8, p. 349 leaves the orientation of loop momentum free. The key orders the two ends of a photon line. Changing the independent loop momenta gives the unit-Jacobian changes in D51.

**Check.** Reduce equal keys modulo two to obtain equal $j$, then equal $t$. D23's keys are $0,2,3$.

**Result.** Bookkeeping. The orientation and associated integration coordinates do not affect the value.

## D25

**Factors for vertices in momentum space**

[VertexFactor.lean](../../QED/Frozen/Wick/VertexFactor.lean#L33)

```lean
noncomputable def vertexFactor (e δ₁ δ₂ δm δ₃ m : ℝ) {N : ℕ} {κ : Fin N → VertexKind}
    (α β : FermionVertex κ → Fin 4) (lor : PhotonSlot κ → Fin 4)
    (kψ : FermionVertex κ → Fin 4 → ℝ) (kA : PhotonSlot κ → Fin 4 → ℝ) (t : Fin N) : ℂ :=
  match h : κ t with
  | .gauge => I * e * Dirac.gamma (lor ⟨t, ⟨0, by simp [h, VertexKind.photonSlots]⟩⟩)
      (α ⟨t, by simp [h]⟩) (β ⟨t, by simp [h]⟩)
  | .gaugeCt => I * ((δ₁ * e : ℝ) : ℂ) *
      Dirac.gamma (lor ⟨t, ⟨0, by simp [h, VertexKind.photonSlots]⟩⟩)
        (α ⟨t, by simp [h]⟩) (β ⟨t, by simp [h]⟩)
  | .fermionCt => -I * (((δ₂ : ℂ) • Dirac.slash (kψ ⟨t, by simp [h]⟩)
      + ((δm * m : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
        (α ⟨t, by simp [h]⟩) (β ⟨t, by simp [h]⟩))
  | .photonCt =>
      let k := kA ⟨t, ⟨0, by simp [h, VertexKind.photonSlots]⟩⟩;
      let μ := lor ⟨t, ⟨0, by simp [h, VertexKind.photonSlots]⟩⟩;
      let ν := lor ⟨t, ⟨1, by simp [h, VertexKind.photonSlots]⟩⟩;
      -(I / 2) * ((δ₃ * (Minkowski.dot k k * Minkowski.metric μ ν - k μ * k ν) : ℝ) : ℂ)
```

At a vertex read the matrix entries with the assigned spinor and upper photon labels. Write $X=\gamma^\mu p_\mu$ for the entering fermion momentum and $k$ for the momentum at the first photon slot. The four factors are

$$
\begin{aligned}
ie\gamma^\mu,\qquad & ie\delta_1\gamma^\mu,\\
-i(\delta_2X+\delta_m m1_4),\qquad &-\frac i2\delta_3(k^2g^{\mu\nu}-k^\mu k^\nu).
\end{aligned}
$$

**Books and conversion.** S (62.1–3), p. 369 defines $\delta_i=Z_i-1$, including $\delta_m=Z_m-1$. Expand the action with a factor $i$ for each vertex. The derivative of the entering wave is $ip_\mu$, so the kinetic term contributes $-i\delta_2X$. Expanding $-\delta_3 F_{ab}F^{ab}/4$ with opposite incoming photon momenta gives the displayed ordered factor. The two assignments of its photon fields cancel the factor $1/2$, reproducing S (62.12), p. 371. PS (10.36–38), pp. 330–331 and Fig. 10.4, p. 332 use $X_{PS}=-X$, $A_{PS,\mu}=-A_\mu$, and their dimensionful mass counterterm is $Z_2m_0-m=m\delta_m$. Thus $i(\delta_2X_{PS}-m\delta_m)=-i(\delta_2X+m\delta_m)$, and $k_{PS}^2h^{\mu\nu}=k^2g^{\mu\nu}$. The photon rule is for both assignments together. W (11.1.5–9), p. 473 uses $\delta_mm=(Z_2-1)m-Z_2\delta m_W$ and has already set $Z_1=Z_2$.

**Check.** Set $p=(2,0,0,0)$, $m=1$, $\delta_2=2$, $\delta_m=3$. The fermion insertion at matrix entries $(0,2)$ and $(0,0)$ is $4i,-3i$. For $k=(2,1,0,0)$ and $\delta_3=1$, the ordered mixed photon entry $(0,1)$ is $i$, giving $2i$ after both assignments.

**Result.** Same after change of conventions, including the individual-field factor of one half.

## D26

**Electron line factor**

[ElectronPropagator.lean](../../QED/Frozen/OneLoop/ElectronPropagator.lean#L20)

```lean
noncomputable def electronPropagator (m ε : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (((Minkowski.dot p p + m ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹ • ((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Dirac.slash p)
```

$$
\widetilde S_\varepsilon(p)=\frac{m1_4-X}{p^2+m^2-i\varepsilon}.
$$

D55 multiplies this by $-i$ for the actual propagator.

**Books and conversion.** S p. 371 below (62.12) gives this fraction. W (11.4.2), p. 494 agrees since $i\gamma_W^\mu p_\mu=X$. In PS (A.4), p. 801, substitute $p_{PS}^2=-p^2$ and $X_{PS}=-X$:

$$
\frac{i(X_{PS}+m)}{p_{PS}^2-m^2+i\varepsilon}=-i\widetilde S_\varepsilon(p).
$$

BS (33.18), p. 336 has the same fraction after that metric conversion and the line factor $1/i$ (24.4), p. 231. PS Fig. 10.4, p. 332 uses the inverse-matrix prescription $i/(X_{PS}-m+i\varepsilon)$, which has different finite-$\varepsilon$ poles but the same positive-mass boundary prescription.

**Check.** D5 gives $(m+X)\widetilde S_\varepsilon=(1+i\varepsilon/(p^2+m^2-i\varepsilon))1_4$. At $p^2=-m^2$ the product is zero, even for positive $\varepsilon$. A strictly positive prescription avoids a zero denominator; evaluation directly at zero can give Lean's default zero.

**Result.** Same after change of conventions, using the scalar-denominator prescription. The matrix-inverse shorthand is valid only as a boundary-value prescription.

## D27

**Regulated photon line factor**

[PhotonPropagator.lean](../../QED/Frozen/OneLoop/PhotonPropagator.lean#L20)

```lean
noncomputable def photonPropagator (mγ Λ ε : ℝ) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  ((Minkowski.metric μ ν : ℝ) : ℂ) *
    ((((Minkowski.dot k k + mγ ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹
      - (((Minkowski.dot k k + Λ ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹)
```

$$
\widetilde D_{\mu\nu}(k)=g_{\mu\nu}\left(\frac1{k^2+m_\gamma^2-i\varepsilon}-\frac1{k^2+\Lambda^2-i\varepsilon}\right).
$$

The line in D55 is $-i\widetilde D$. The first mass regulates the infrared and the second the ultraviolet.

**Books and conversion.** S (62.29), p. 374 gives the massive Feynman-gauge fraction. PS (6.51), p. 194 subtracts a heavy line and p. 195 introduces a small mass. With $h=-g$ both denominators and metric reverse sign, giving the line above. W (11.4.5), p. 494 has the same difference at $m_\gamma=0$. BS (27.9), p. 267 chooses one auxiliary photon with weight $-1$. LL (76.10), p. 302 and (119.2), p. 524 give the massive line with Gaussian normalization: divide by $4\pi$ and change metric for the first term.

**Check.** Combine the fractions to get numerator $\Lambda^2-m_\gamma^2$ over the product of denominators. It falls as $R^{-4}$ at large Euclidean radius. For real $k=(R,R,0,0)$ it is constant, so Euclidean power counting alone cannot justify the real integrals. See D54–57 and [convergence](08-convergence.md).

**Result.** Our choice. The line follows standard prescriptions. Equality with other regulators requires the renormalized limits.
