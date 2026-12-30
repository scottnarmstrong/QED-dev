# Form factors and the four-loop statement

[All definitions](README.md) · [The magnetic response](07-magnetic-response.md)

Set $q=p'-p$, $Q=\sqrt{q^2}$ for spacelike transfer and $x=\alpha/\pi=e^2/(4\pi^2)$. The physical domain in the statements has $m>0$, $e\ne0$, and future on-shell electron momenta.

## D72

**The pair of form factors**

[IsFormFactorPair.lean](../../QED/Frozen/OneLoop/IsFormFactorPair.lean#L26)

```lean
def IsFormFactorPair (e m : ℝ) (p' p : Fin 4 → ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : ℂ × ℂ) : Prop :=
  ∀ (μ : Fin 4) (u w : Fin 4 → ℂ), Dirac.slash p *ᵥ u = -((m : ℂ) • u) →
    w ᵥ* Dirac.slash p' = -((m : ℂ) • w) →
    w ⬝ᵥ (V μ *ᵥ u) = (e : ℂ) * (w ⬝ᵥ ((F.1 • Dirac.gamma μ - (I / (m : ℂ) * F.2) •
      ∑ ν, ((Minkowski.lower (p' - p) ν : ℝ) : ℂ) • Dirac.lorentzGen μ ν) *ᵥ u))
```

Define $T^\mu=-iJ^{\mu\nu}q_\nu/m=[\gamma^\mu,\gamma^\nu]q_\nu/(4m)$, with $J$ from D8. For every column $u$ and row $w$ satisfying $X_pu=-mu$ and $wX_{p'}=-mw$, the form-factor pair satisfies

$$
wV^\mu u=e\,w(F_1\gamma^\mu+F_2 T^\mu)u.
$$

For physical momenta the two kernels have dimension two, so their arbitrary vectors represent all linear combinations of electron spin states and adjoints. The source comment's on-shell interpretation also requires positive energy. Existence of a pair and reality of the coefficients require additional properties of the vertex.

**Books and conversion.** S (63.18), p. 381 uses exactly the displayed bracket. PS (6.33), p. 186 has $\gamma^\mu F_1+i\sigma_{PS}^{\mu\nu}q_{PS,\nu} F_2/(2m)$. With $\sigma_{PS}=2J$, $q_{PS,\nu}=-q_\nu$ this is our bracket. PS's $F_j(-Q^2)$ equals ours at $Q^2$, and converting the external potential leaves $V=e\Gamma$ as in D66. LL (116.6), p. 514 uses $\sigma_{LL}=U(-2iJ)U^\dagger$ and $k_{LL,\nu}=-q_\nu$ (D8), so conjugating its bracket gives $F_1=f(-Q^2)$ and $F_2=g(-Q^2)$ in its notation. W (10.6.15, 17–18), pp. 455–456 uses $\gamma_W=-i\gamma$. Multiplying the bracket by $i$ gives $\gamma^\mu F_{1W}+2m T^\mu F_{2W}$. Thus $F_{1W}=F_1$, $2mF_{2W}=F_2$, and W's alternative $F_W=F_1+F_2$, $G_W=-F_2$. His spinors include $1/\sqrt{2E}$, which cancels in the bracket comparison. Remove his exterior photon factor for the 1PI comparison.

**Check.** By anticommutation and the two Dirac equations, $wT^\mu u=w\gamma^\mu u-(p'+p)^\mu wu/(2m)$. In the Breit frame $p=(E,-Q/2,0,0)$, $p'=(E,Q/2,0,0)$ the spin-up states of D10 give $wu=2E$, $w\gamma^0u=2m$ and $w\gamma^2u=iQ$ (D82). Thus the two component equations have coefficient matrix

$$
\begin{pmatrix}2m&-Q^2/(2m)\\ iQ&iQ\end{pmatrix},\quad\det=2iQE^2/m.
$$

For $Q>0$, $m>0$ and $e\ne0$ the two form factors are unique. At zero transfer the second column vanishes; the Pauli factor must be determined at nonzero transfer and then continued to zero. Off-shell kernels can be zero, making the algebraic predicate vacuous. The theorem statements require the physical domain.

**Result.** Same after change of conventions. For an arbitrary vertex, verify existence separately.

## D73

**Vertex of selected diagrams at fixed prescription**

[FamilyVertex.lean](../../QED/Frozen/Graded/FamilyVertex.lean#L29)

```lean
noncomputable def familyVertex (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    (K : ℕ) (p' p : Fin 4 → ℝ) (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (1 / I) *
    selectedPart P Φ D 1 1 Sel K (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i)
      (fun _ => j) (fun _ => μ)
```

For a selector of contractions and gradings, assemble $V^\mu_{ab}$ by dividing D62's selected order-$K$ sum by $i$, with incoming $p,q$, outgoing $p'$ and $q=p'-p$.

**Books and conversion.** S (62.39), p. 375 uses $iV^\mu$ for the vertex sum. PS p. 185 extracts $-ie$ for its normalized $\Gamma^\mu$ and separates off exterior photon polarization. D66 converts the charge and external field convention. The 1PI selector D40 reproduces the proper vertex, with the specified measure and signed multiplicities.

**Check.** For $K=1$ and the 1PI selector the one ordinary vertex contributes $ie\gamma^\mu$ with positive Wick sign. Division by $i$ gives $e\gamma^\mu$.

**Result.** Bookkeeping.

## D74

**Limit of the selected vertex**

[IsFamilyVertexLimit.lean](../../QED/Frozen/Graded/IsFamilyVertexLimit.lean#L21)

```lean
def IsFamilyVertexLimit (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    (K : ℕ) (p' p : Fin 4 → ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ μ i j, Tendsto (fun ε => familyVertex { P with ε := ε } Φ D Sel K p' p μ i j) (𝓝[>] 0)
    (𝓝 (V μ i j))
```

At fixed masses, counterterms and selector, require $\lim_{\varepsilon\downarrow0}V^\mu_{\varepsilon,ab}(p',p)=V^\mu_{ab}$ for all indices, replacing only the prescription in the parameter record.

**Books and conversion.** W (11.3.1), p. 485 uses denominators $(p'-k)^2+m^2-i\varepsilon$, $(p-k)^2+m^2-i\varepsilon$, $k^2-i\varepsilon$. PS (6.38), p. 189 uses the opposite metric and $+i\varepsilon$, giving the negatives of these denominators. The photon subtraction and small positive photon mass are D27. Finite-dimensional entrywise convergence gives matrix convergence. The real-energy integral and the contour boundary values are justified for the relevant graphs by [separate theorems](08-convergence.md).

**Check.** The tree limit is its constant entry. If two limits $z,z'$ exist, choose positive $\varepsilon$ sufficiently small that the distances to both are below $h/2$; then $\lvert z-z'\rvert<h$ for every $h>0$, giving equality.

**Result.** Our choice of energy-first integral and boundary-value limit. The convergence and contour passage for the regulated vertices are justified by additional theorems.

## D75

**The mass-independent coefficient of vertex order nine**

[IsOrderNineCoefficient.lean](../../QED/Frozen/FourLoop/IsOrderNineCoefficient.lean#L39)

```lean
def IsOrderNineCoefficient (A : ℝ) : Prop :=
  ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        ∀ P : Params, P = { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 3) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 3 →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit P (electronFlavors P) D
              (fun C _ => IsOnePI C) 9 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit P (electronFlavors P) D
              (fun C _ => IsOnePI C) 9 p' p V →
              (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η
```

A real number $A$ has this property if, for every $e\ne0$, $m>0$ and tolerance $\eta>0$, there is a mass threshold $R_M$. For every pair $M_a>\max(m,R_M)$ with weights obeying D13, there are photon bounds $\delta>0,R$. For all $0<m_\gamma<\delta$, $\Lambda>\max(0,R)$, counterterms satisfying D71 through $e^6$ exist. For every such counterterm record there is $q_0>0$ such that for all future on-shell pairs with $0<Q^2<q_0$, an order-nine 1PI vertex limit exists. For every such limit form factors exist, and all pairs satisfy

$$
\left\lvert\frac{256\pi^8 F_2}{e^8}-A\right\rvert<\eta.
$$

**Books and conversion.** PS (6.58–59), p. 196 and LL (118.1–2), p. 521 use the expansion of the anomaly $a_e=(g-2)/2$ in $x$. D49 counts $2L+1$ ordinary vertices for an $L$-loop proper vertex. D72 extracts the external $e$, leaving $e^8$ at order nine. Since $x^4=e^8/(256\pi^8)$ the normalized quantity is the fourth coefficient. The four-loop comparison value is $-1.91224576492644557415264716743983005406\ldots$ (Laporta, arXiv:1704.06996v2, (1–2), p. 1). The highest gauge counterterm $e^9 d_1(3)\gamma^\mu$ changes only $F_1$; a level-three two-point insertion would give a bridge at this order. This explains the requirement of renormalization through $e^6$.

**Check.** At masses $m,M_1,M_2=1,2,3$, weights $-8/5,3/5$ solve both moment equations. Distinct masses can be chosen beyond every threshold. Choose $p,p'=(\sqrt{m^2+t^2},\mp t,0,0)$ with $0<t<\sqrt{q_0}/2$, giving $Q^2=4t^2$. A common choice of sufficiently restrictive bounds and common counterterms, vertex and form factors for two proposed values $A,B$ forces $\lvert A-B\rvert<2\eta$. Hence there is at most one such number.

The specified order of removal is the boundary value $\varepsilon\downarrow0$, small transfer $Q\to0$, simultaneous photon limits, then heavy-fermion limits. The bounds are nested tolerances; separate intermediate limits require additional results. [`soft_limit`](../../QED/FourLoop/PowerCounting/PlaneCertified.lean#L56) and [`form_factors`](../../QED/FourLoop/PowerCounting/PlaneCertified.lean#L47) supply the fixed-regulator forward limit and pair existence. For example $Q^2/(Q^2+m_\gamma^2)$ goes to zero with $Q\to0$ first and to one with $m_\gamma\to0$ first.

**Result.** Our choice of regulator limits, with the standard coefficient normalization.

## D76

**The three-loop Pauli coefficient with heavy leptons**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[IsOrderSevenPauliLimit.lean](../../QED/Frozen/ThreeLoop/IsOrderSevenPauliLimit.lean#L27)

```lean
def IsOrderSevenPauliLimit {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop)
    (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin n × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin n × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D Graded.leptonRep 2 →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D
              Sel 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D
              Sel 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (A : ℂ)‖ < η
```

Fix the physical electron parameters, heavier physical masses $m_H(\ell)$, selector and real $A$. Use D75's nested tolerances, with a separate pair of regulator masses and the two moment equations for **every** physical lepton, all with masses beyond the common threshold and above their physical mass. Replace D75's renormalization order by $e^4$ and use the selected order-seven vertex. The required bound is

$$
\left\lvert\frac{64\pi^6 F_2}{e^6}-A\right\rvert<\eta.
$$

Existence of the counterterms, vertex limit and form-factor pair is explicit at their respective stages.

**Books and conversion.** PS p. 78 repeats the QED terms by species; LL (118.6–8), pp. 522–523 changes the mass in vacuum polarization while keeping the external electron mass. Dividing the order-seven vertex by $e$ leaves $e^6=64\pi^6x^3$. For the 1PI selector the highest free charge counterterm is pure Dirac, and a new two-point counterterm would give a bridge. The mass-dependent expansion has pure-electron, single-heavy and two-heavy contributions. See D79 and S3.

**Check.** With $n=0$ the heavier-lepton arrays are empty. With $n=2$ repeat the D75 mass-weight construction independently for the electron and two heavier species. At nonzero charge, positive masses and the physical selection, the same common-bounds argument proves at most one $A$.

**Result.** Our choice of regulator and selection statement.

## D77

**Fourth-order mass-independent number**

[A1Four.lean](../../QED/Frozen/TwoLoop/A1Four.lean#L24)

```lean
noncomputable def a1Four : ℝ :=
  197 / 144 + Real.pi ^ 2 / 12 - Real.pi ^ 2 / 2 * Real.log 2 +
    3 / 4 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3
```

Shift the summation index by one to obtain $\zeta(3)=\sum_{k\ge1}k^{-3}$. The expression is

$$
A_1^{(4)}=\frac{197}{144}+\frac{\pi^2}{12}-\frac{\pi^2}{2}\log2+\frac34\zeta(3).
$$

**Books and conversion.** LL (118.3), p. 522 gives exactly this parenthesis multiplying $x^2$ in its Pauli factor. PS (6.59), p. 196 uses the normalization $a_e=F_2(0)$ also at higher orders. Passera (hep-ph/0606174v2), (9), p. 1 gives the identical exact coefficient after commuting the final two terms.

**Check.** LL (118.9), p. 523 gives the polarization contribution $119/36-\pi^2/3$. Subtract it: the rational term is $-31/16$ and the $\pi^2$ coefficient is $5/12$, with the other two terms unchanged. The full expression is approximately $-0.328478965579$.

**Result.** Same.

## D78

**Sixth-order mass-independent number**

[A1SixLR.lean](../../QED/Frozen/ThreeLoop/A1SixLR.lean#L26)

```lean
noncomputable def a1SixLR : ℝ :=
  83 / 72 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 -
    215 / 24 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 +
    100 / 3 * ((∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 + Real.log 2 ^ 4 / 24) -
      Real.pi ^ 2 * Real.log 2 ^ 2 / 24) -
    239 / 2160 * Real.pi ^ 4 + 139 / 18 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 -
    298 / 9 * Real.pi ^ 2 * Real.log 2 + 17101 / 810 * Real.pi ^ 2 + 28259 / 5184
```

Write $Z_s=\zeta(s)=\sum_{k\ge1}k^{-s}$, $H=\sum_{k\ge1}2^{-k}/k^4$ and $L=\log2$. Then

$$
\begin{aligned}
A_1^{(6)}={}&\frac{83}{72}\pi^2 Z_3-\frac{215}{24} Z_5
 +\frac{100}{3}(H+L^4/24-\pi^2 L^2/24)\\
&-\frac{239}{2160}\pi^4+\frac{139}{18}Z_3-\frac{298}{9}\pi^2 L
 +\frac{17101}{810}\pi^2+\frac{28259}{5184}.
\end{aligned}
$$

**Books and conversion.** BS (41.40), p. 438 gives an older numerical estimate $1.21\pm0.07$ multiplying $x^3$ in $\mu/\mu_0$, with $\mu_0=e/(2m)$. LL (118.2–3), pp. 521–522 uses the same moment normalization. The exact expression is given by Passera (14), p. 2, based on the later evaluation by Laporta and Remiddi. Subtract 1 from $\mu/\mu_0$ to obtain the anomaly, and identify $H=\operatorname{Li}_4(1/2)$. Expand $(L^2-\pi^2)L^2/24$ and rearrange terms to get the Lean order. The cited textbooks do not give the exact sixth-order expression.

**Check.** With ten terms of each $Z_s$, the tail lies between $11^{1-s}/(s-1)$ and $10^{1-s}/(s-1)$; for $H$ the tail is below $2^{-10}/11^4$. Substitution bounds the coefficient between $1.173$ and $1.191$. The full series gives $1.1812414565872\ldots$. This lies in the older BS interval. All three series converge absolutely.

**Result.** Same.

## D79

**Mass-dependent fourth-order number**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[A2Four.lean](../../QED/Frozen/Lepton/A2Four.lean#L40)

```lean
noncomputable def a2Four (y : ℝ) : ℝ :=
  -25 / 36 + Real.log y / 3 + (4 - 3 * Real.log y) / y ^ 2 +
    (y ^ 2 - 5) / (2 * y ^ 3) *
      (Real.log y * Real.log ((1 - y) / (1 + y)) +
        ∑' n : ℕ, y ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
        ∑' n : ℕ, (-y) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) +
    (2 * Real.log y * Real.log (1 - y ^ 2) +
      ∑' n : ℕ, (y ^ 2) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) / y ^ 4
```

For a heavier virtual lepton of mass $M$, set $y=m/M$ with $0<y<1$, $L=\log y$ and $D(z)=\operatorname{Li}_2(z)=\sum_{n\ge1}z^n/n^2$. The formula is

$$
\begin{aligned}
A_2^{(4)}(y)={}&-25/36+L/3+(4-3L)/y^2\\
&+\frac{y^2-5}{2y^3}\left(L\log\frac{1-y}{1+y}+D(y)-D(-y)\right)\\
&+\frac{2L\log(1-y^2)+D(y^2)}{y^4}.
\end{aligned}
$$

**Books and conversion.** LL (118.6–8), pp. 522–523 gives the dispersive polarization contribution using (113.10), p. 503. Use $M$ in the polarization operator and keep $m$ outside. PS (7.79), p. 248 gives the corresponding polarization integral used in the subtraction. The explicit closed expression is Passera (10), p. 2, with reciprocal ratio $z=1/y>1$. Use $\ln z=-L$ and the inversion identities

$$
\begin{aligned}
\operatorname{Re}\operatorname{Li}_2(z)&=\pi^2/3-L^2/2-D(y),\\
\operatorname{Li}_2(-z)&=-\pi^2/6-L^2/2-D(-y),\\
\operatorname{Re}\operatorname{Li}_2(z^2)&=\pi^2/3-2L^2-D(y^2).
\end{aligned}
$$

The real logarithms of $(1-z)/(1+z)$ and $1/z-z$ are $\log((1-y)/(1+y))$ and $\log(1-y^2)-L$. Substitute these in the two brackets in Passera (10); the constants and $L^2$ terms cancel, yielding the displayed real series. On the principal complex branches the imaginary terms cancel as well. The prefactors become $(y^2-5)/(2y^3)$ and $1/y^4$.

**Check.** As $y\uparrow1$, $L\to0$ and $L\log(1-y)\to0$. With $D(1)=\pi^2/6$ and $D(-1)=-\pi^2/12$, the limit is $-25/36+4-2(\pi^2/4)+\pi^2/6=119/36-\pi^2/3$, the equal-mass polarization correction in LL (118.9), p. 523.

**Result.** Same after change of conventions on the intended mass-ratio domain.

## S1

**The four-loop electron Pauli statement**

[WholeSumFinal.lean](../../certificates/group-v-478/theorems/WholeSumFinal.lean#L32)

```lean
theorem electron_pauli_through_four_loops :
    ∃ A : ℝ, IsOrderNineCoefficient A ∧ (∀ B, IsOrderNineCoefficient B → B = A) ∧
      |A - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 ∧
      ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
        ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
          1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
          ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
            let P : Params := { P₀ with
              M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            let Φ := electronFlavors P
            (∃ D, IsRenormalizedThrough P Φ D leptonRep 3) ∧
            ∀ D, IsRenormalizedThrough P Φ D leptonRep 3 →
              ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
                Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
                0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
                let Lim (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :=
                  ∀ ν i j, Tendsto (fun ε => ∑ n ∈ Finset.range 5,
                    familyVertex { P with ε := ε } Φ D (fun C _ => IsOnePI C)
                      (2 * n + 1) p' p ν i j)
                    (𝓝[>] 0) (𝓝 (V ν i j))
                (∃ V, Lim V) ∧ ∀ V, Lim V →
                  (∃ F : ℂ × ℂ, IsFormFactorPair P₀.e P₀.m p' p V F) ∧
                  ∀ F : ℂ × ℂ, IsFormFactorPair P₀.e P₀.m p' p V F →
                    ‖F.2 - ((P₀.e ^ 2 / (8 * Real.pi ^ 2) +
                      P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
                      P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR +
                      P₀.e ^ 8 / (256 * Real.pi ^ 8) * A : ℝ) : ℂ)‖ < η :=
```

The theorem asserts existence and uniqueness of the real $A$ of D75 and the stated error bound around

$$
-1.9122457649264455741526471674398300088200.
$$

It further proves that, using D75's quantifier order for the sum of vertex orders $1,3,5,7,9$, the Pauli form factor approaches

$$
\frac x2+x^2 A_1^{(4)}+x^3 A_1^{(6)}+x^4 A.
$$

Finite sums commute with the entrywise prescription limits, and D72 is linear in the vertex and the form factors, so the sum uses the individual coefficient estimates at common admissible regulators. This is the mass-independent four-loop vertex result. The scattering-amplitude-to-magnetic-response step is proved through three loops (S2–S3). The error radius on $A$ is $987060001/10^{40}=9.87060001\times10^{-32}$, which contains the four-loop comparison value given in D75. It bounds the coefficient, with the contribution to the anomaly multiplied by $x^4$.

**Result.** Our choice of precise regulator statement. The polynomial and interval agree with the published coefficients.
