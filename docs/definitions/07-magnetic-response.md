# From scattering amplitude to the Landé factor

[All definitions](README.md) · [Convergence](08-convergence.md)

These definitions are used for the three-loop magnetic-response statements. Set $x=\alpha/\pi$, $m>0$, and $e\ne0$ for their physical domain. The moment $\mu$ is signed, with energy shift $-\mu B$ for spin up in a static field along axis 3.

## D80

**Connected diagrams with free external propagators removed**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[ConnectedPart.lean](../../QED/Frozen/Graded/ConnectedPart.lean#L22)

```lean
noncomputable def connectedPart (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (nf nA K : ℕ) (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) : ℂ :=
  selectedPart P Φ D nf nA (fun C _ => ExternalsAttached C ∧ VerticesConnected C) K pOut pIn kIn
    αOut βIn μ
```

This is D62 with selection `ExternalsAttached C ∧ VerticesConnected C`. It includes connected reducible diagrams as well as the 1PI vertex. The free external line factors are omitted as in D55.

**Books and conversion.** PS (7.42), p. 227 and (7.46), p. 229 describe external propagators and reduction of the amputated part. S (41.17), pp. 265–266 gives the two fermion external factors. D26 gives the fermion factor $-i(m-X)/(p^2+m^2-i\varepsilon)$ after changing PS's metric. The same change gives D27's photon factor. Inversion of the free propagator away from its poles and omission of it agree after taking the prescription limit.

**Check.** For one external fermion pair and one photon at $K=1$, the single ordinary gauge vertex has Wick sign $(-1)(-1)=1$. The amputated result is $ie\gamma^\mu$. At order three the two electron-leg corrections and the exterior polarization are retained along with the proper vertex; the odd tadpoles cancel.

**Result.** Same after change of conventions, for the three-point domain

## D81

**Reduction to electron states at fixed regulators**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[IsLSZAmplitudePart.lean](../../QED/Frozen/Graded/IsLSZAmplitudePart.lean#L31)

```lean
def IsLSZAmplitudePart (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (p' p : Fin 4 → ℝ)
    (M : Fin 2 → Fin 2 → Fin 4 → ℂ) : Prop :=
  ∀ (s' s : Fin 2) (μ : Fin 4) (η : ℝ), 0 < η → ∃ δ > 0, ∀ r' r : Fin 4 → ℝ,
    Minkowski.dot r' r' ≠ -Φ.mass Φ.openLine ^ 2 → Minkowski.dot r r ≠ -Φ.mass Φ.openLine ^ 2 →
    dist r' p' < δ → dist r p < δ →
    ∃ G : ℂ, Tendsto (fun ε : ℝ => (1 / I) *
        (Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' s') ⬝ᵥ
          (Matrix.of (fun α β => connectedPart { P with ε := ε } Φ D 1 1 K ![r'] ![r]
            ![r' - r] ![α] ![β] ![μ]) *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p s)))
      (𝓝[>] 0) (𝓝 G) ∧ ‖G - M s' s μ‖ < η
```

Let $G^{\rho,(K)}_\varepsilon(r',r)$ be D80's amputated three-point matrix including the incoming photon momentum $r'-r$. For each spin pair and index, use target spinors on shell, but compute the matrix at off-shell momenta. Require a joint limit

$$
M^\rho_{s's}=\lim_{\substack{r'\to p',\ r\to p\\r'^2,r^2\ne-m^2}}
\lim_{\varepsilon\downarrow0}\frac1i\bar u_{s'}(p')G^{\rho,(K)}_\varepsilon(r',r)u_s(p).
$$

At every sufficiently near off-shell pair the inner limit is required to exist. D82 supplies the future shell condition on $p,p'$.

**Books and conversion.** S (41.17–19), pp. 265–266 uses inverse Dirac operators on both exterior fermions. Integration by parts gives $i(X_r+m)$ and D26 gives $i(X_r+m)S_F(r)=(r^2+m^2)/(r^2+m^2-i\varepsilon)$. For nonzero $r^2+m^2$ this tends to one. PS (7.46), p. 229 uses the residue factor $Z_2$ of both legs; D67 makes it one. W (10.3.28–31), p. 442 has the same inverse and two conditions after $iX_W=X_r$. On the physical eigenbranch the exterior self-energy correction is $H(-\lambda)/(m-\lambda)\to0$, where $\lambda=\sqrt{-r^2}$, by D67. On the other branch, continuity of the scalar coefficients and the limiting projector killing the external spinors make the correction vanish. The regulated proofs [`exists_leg_limit`](../../QED/GradedProof/Lande/LegLimits.lean#L151) and [`leg_limit`](../../QED/GradedProof/LeptonFamilies/Legs.lean#L94) supply this continuity even for nearly tangent approaches.

PS (6.30), p. 185 puts exterior photon polarization into the applied field, as does LL (116.7), p. 514. D81 includes it. At fixed positive photon masses the propagator is bounded near zero. D68 and differentiability imply $\Pi(Q)=o(\lvert Q\rvert)$: the derivative annihilates the spanning null vectors $(1,\pm\mathbf e_j)$. Hence the exterior photon insertion times the bounded propagator and vertex is $o(q)$ for the static momentum $Q=(0,q,0,0)$. This is enough for the magnetic slope in D82. The results [`vacuumLimit_isLittleO`](../../QED/GradedProof/LeptonFamilies/Legs.lean#L53) and [`photonLeg_isLittleO`](../../QED/GradedProof/LeptonFamilies/OneMoment.lean#L138) justify this estimate for multiple lepton blocks.

**Check.** With $a=r^2+m^2$, the amputating multiplier $a/(a-i\varepsilon)$ tends to one at fixed $a\ne0$, equals zero at $a=0$ and equals $(1+i)/2$ when $a=\varepsilon$. The source comment claiming that a limit exists only with unit residue is too strong: $H(z)=c(z+m)$ gives a finite nonzero leg correction $c$ and a wrong residue. The statements impose residue one explicitly.

**Result.** Our choice of reduction and photon-leg limits

## D82

**The magnetic response**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[IsLSZResponseMomentThrough.lean](../../QED/Frozen/Graded/IsLSZResponseMomentThrough.lean#L25)

```lean
def IsLSZResponseMomentThrough {F : Type} [Fintype F] [DecidableEq F] (P : Params)
    (Φ : Lepton.Flavors F) (D : Counterterms F) (L : ℕ) (μ : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ (q : ℝ) (p' p : Fin 4 → ℝ),
    Minkowski.dot p' p' = -Φ.mass Φ.openLine ^ 2 → Minkowski.dot p p = -Φ.mass Φ.openLine ^ 2 →
    0 < p' 0 → 0 < p 0 → 0 < q → q < δ → p' 1 = q / 2 → p 1 = -(q / 2) → p' 2 = 0 → p 2 = 0 →
    p' 3 = 0 → p 3 = 0 →
    ∃ M : ℕ → Fin 2 → Fin 2 → Fin 4 → ℂ,
      (∀ j ≤ L, IsLSZAmplitudePart P Φ D (2 * j + 1) p' p (M j)) ∧
      ‖∑ j ∈ Finset.range (L + 1), M j 0 0 2 - 2 * I * Φ.mass Φ.openLine * μ * q‖ ≤ η * q
```

For each sufficiently small positive $q$, use Breit momenta

$$
p=(E,-q/2,0,0),\quad p'=(E,q/2,0,0),\quad E=\sqrt{m^2+q^2/4}.
$$

Require existence of D81's amplitudes $M_j$ at all orders $2j+1$, $j=0,\ldots,L$, and

$$
\left\lvert\sum_{j=0}^L M_j(0,0,2)-2im\mu q\right\rvert\le\eta q
$$

for every tolerance $\eta>0$ and sufficiently small $q$. Spin label zero means up along axis 3.

**Books and conversion.** S (64.6–7), p. 384 and LL (41.1), p. 152 define the spin-up energy shift $-\mu B$. Use the static Fourier component $A_y=a e^{iqx}$, giving $B_z=iqA_y$. The covariantly normalized current is divided by $2E$ for its energy matrix element. Thus $-M^2_{++}A_y/(2E)=-\mu iq A_y+o(q A_y)$, giving $M^2_{++}=2im\mu q+o(q)$. The average spatial momentum vanishes. D72 converts PS (6.33), p. 186, and LL (116.6), p. 514 to our Dirac and Pauli matrices. LL (116.15), p. 517 uses the anomalous moment $e_{LL}F_2/(2m)$; rationalized units multiply it by $\sqrt{4\pi}$, with $e=\sqrt{4\pi} e_{LL}$. W (10.6.24), p. 457 gives $eF_W(0)/(2m)$, with $F_W=F_1+F_2$.

**Check.** Set $a=\sqrt{(m+E)/2}$, $b=q/(2\sqrt{2(m+E)})$. D10 gives $u=(a,b,a,-b)^t$, $u'=(a,-b,a,b)^t$, with $4ab=q$ and $a^2-b^2=m$. Direct multiplication gives $\bar u'\gamma^2u=iq$ and $\bar u'J^{21}u=-m$. Hence the tree has $M^2_{++}=ieq$ and $\mu=e/(2m)$, yielding $g=2$. With D72 the exact matrix element is $ieq(F_1+F_2)$. With charge normalization, vertex regularity and the leg results of D81, the moment is $e(1+F_2(0))/(2m)$ for the truncated sum, as in PS (6.37), p. 188.

**Result.** Same after change of conventions (using D81)

## D83

**The Landé factor after removing the regulators**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[IsLandeFactorThrough.lean](../../QED/Frozen/Graded/IsLandeFactorThrough.lean#L31)

```lean
def IsLandeFactorThrough {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ) (L : ℕ) (g : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := Lepton.leptonFlavors P fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩
        (∃ D, IsRenormalizedThrough P Φ D leptonRep L) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep L →
          (∃ μ, IsLSZResponseMomentThrough P Φ D L μ) ∧
          ∀ μ, IsLSZResponseMomentThrough P Φ D L μ → |4 * P₀.m * μ / P₀.e - g| < η
```

Fix $P_0$, the heavier physical masses, maximum loop order $L$, and a candidate real $g$. At every tolerance $\eta>0$ choose an outer mass threshold so that for every allowed regulator block (masses above the threshold and physical mass, with D13's two moments) there are photon bounds $\delta>0,R$. For all $0<m_\gamma<\delta$, $\Lambda>\max(0,R)$, renormalized counterterms through $e^{2L}$ exist, and every such record has a D82 response moment. Every such moment obeys

$$
\left\lvert\frac{4m\mu}{e}-g\right\rvert<\eta.
$$

The order is the prescription boundary value, the joint electron-shell approach, small transfer, simultaneous photon limits, then the heavy-fermion limit. The regulator choices are uniform within each set of bounds, including almost equal heavy masses.

**Books and conversion.** S (64.16), p. 385 gives $\mu=g(e/(2m))/2$. LL (118.2), p. 521 gives $\mu=e_{LL}(1+\alpha/(2\pi))/(2m)$ at one loop. Converting fields multiplies the moment and charge by the same $\sqrt{4\pi}$, leaving $g$ unchanged. PS (6.37), p. 188 agrees. The nested regulator order is the extra prescription in the definition.

**Check.** For each physical mass $m_f>0$, take $M_1=2m_f,M_2=3m_f$ and $c_1=-8/5,c_2=3/5$. Both moment equations hold. Arbitrarily large distinct masses also admit weights by D13. With common regulator choices and a common moment, the estimates for two proposed values $g,g'$ give $\lvert g-g'\rvert<2\eta$ for every $\eta>0$; hence uniqueness in the physical domain.

## Equivalence at fixed regulators

The reduction results for the electron alone and for multiple leptons are [`isLSZResponseMomentThrough_iff_vertex_of_le_four`](../../QED/GradedProof/Lande/LszVertexLeFour.lean#L126) and [`isLSZResponseMomentThrough_iff_vertex_lepton`](../../QED/GradedProof/LeptonFamilies/MuonTau.lean#L33). Use these with the fixed-regulator hypotheses in S2 and S3. They justify the electron-leg cancellation and the use of the proper vertex for the magnetic slope.

**Result.** Our choice of nested regulator limit

## S2

**Electron and photon through three loops**

[LandeFactorThroughThreeLoops.lean](../../QED/Frozen/Graded/LandeFactorThroughThreeLoops.lean#L36)

```lean
theorem landeFactor_through_three_loops (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (η : ℝ) (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := Lepton.leptonFlavors P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)
        (∃ D, IsRenormalizedThrough P Φ D leptonRep 3) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep 3 →
          (∃ μ, IsLSZResponseMomentThrough P Φ D 3 μ) ∧
          ∀ μ, IsLSZResponseMomentThrough P Φ D 3 μ →
            |4 * P₀.m * μ / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
              P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
              P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR)| < η :=
```

For the electron alone with positive mass and nonzero charge, take $L=3$ in D83. The theorem gives the target

$$
g=2(1+x/2+x^2 A_1^{(4)}+x^3 A_1^{(6)}).
$$

The two constants are D77 and D78. The factors agree with LL (118.1–3), pp. 521–522 and PS (6.59), p. 196 since $e^{2j}/(4^j\pi^{2j})=x^j$. The connected order-seven amplitude can contain an $e^6$ exterior self-energy insertion multiplying the order-one tree, explaining the need for counterterms through $e^6$.

The same statement with $L=4$ and the further term $x^4A$, for the four-loop coefficient $A$ of the vertex, is [`landeFactor_through_four_loops_of_coefficient`](../../QED/Textbook/GFourFinal.lean#L25).

**Check.** In LL (118.1), substitute $t=\sqrt{1-1/z}$ in $\alpha/(4\pi)\int_1^\infty dz/(z^{3/2}\sqrt{z-1})$. The differential is $2dt$ over $(0,1)$, giving $\alpha/(2\pi)=x/2$.

**Result.** Our choice of three-loop regulator limit

## S3

**Electron with muon and tau through three loops**

[ExistsLandeFactorMuonTau.lean](../../QED/Frozen/Graded/ExistsLandeFactorMuonTau.lean#L30)

```lean
theorem exists_landeFactor_muon_tau {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.181233 : ℝ) 1.181235, ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      P₀.m / mμ = yμ → P₀.m / mτ = yτ →
      ThreeLoop.IsOrderSevenPauliLimit P₀ ![mμ, mτ] (fun C _ => IsOnePI C) A ∧
        IsLandeFactorThrough P₀ ![mμ, mτ] 3
          (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) + P₀.e ^ 4 / (16 * Real.pi ^ 4) *
            (TwoLoop.a1Four + Lepton.a2Four yμ + Lepton.a2Four yτ) +
            P₀.e ^ 6 / (64 * Real.pi ^ 6) * A)) :=
```

For any ratios in the two closed intervals specified in the theorem, there exists $1.181233<A<1.181235$. For all nonzero charges and positive masses with these ratios, D76 holds for the order-seven 1PI vertex with coefficient $A$. D83 holds with the two physical heavy leptons, $L=3$, and the target

$$
g=2\left(1+\frac x2+x^2[A_1^{(4)}+A_2^{(4)}(y_\mu)+A_2^{(4)}(y_\tau)]+x^3 A\right).
$$

The coefficient can depend on the ratios; it is chosen before the charge and mass scale. PS p. 78 supplies distinct fermion species and LL (118.6–9), pp. 522–523 explains the heavier mass in the internal polarization. The D76 statement requires counterterms through $e^4$, while the response requires them through $e^6$.

**Check.** Both ratios lie in $(0,1)$, forcing $m_\mu=m/y_\mu>m$ and $m_\tau=m/y_\tau>m$. D79 has the small-ratio behaviour $y^2/45+O(y^4(1+\lvert\log y\rvert))$, obtained by expanding its logarithms and dilogarithms and canceling the constant and $y^{-2}$ terms. Thus the heavier-species two-loop corrections decrease with the square of the electron-to-heavy mass ratio.

**Result.** Our choice of multi-lepton regulator limit
