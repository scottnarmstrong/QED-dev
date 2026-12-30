# Momenta, loop integrals and the value of a diagram

[All definitions](README.md) · [Renormalization](05-renormalization.md) · [Convergence and contour deformation](08-convergence.md)

Use D28's pairing permutations and external labels. The line orientations and labels are those of D34–35. All external momenta are incoming except the explicitly outgoing fermions. A vertex of physical momentum transfer $q$ has $q=p'-p$.

## D47

**External momentum at a vertex**

[ExternalMomentum.lean](../../QED/Frozen/WickModel/ExternalMomentum.lean#L32)

```lean
noncomputable def externalMomentum {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (v : Fin N) : Fin 4 → ℝ :=
  (∑ i, if ∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inr t) = .inl i then pIn i else 0)
    + (∑ j, if ∃ a : Wick.PhotonSlot κ, a.1 = v ∧ C.1.2 (.inl j) = .inr a then kIn j else 0)
    - (∑ i, if ∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inl i) = .inr t then pOut i else 0)
```

The injection at vertex $v$ is

$$
b_v=\sum_{i:\sigma(v)=x_i}p_i^{\mathrm{in}}+\sum_{j:\tau(z_j)\text{ at }v}k_j^{\mathrm{in}}-\sum_{i:\sigma(x_i)=v}p_i^{\mathrm{out}}.
$$

Fermion sums only apply at fermion vertices.

**Books and conversion.** PS §4.7, rules 4–5, p. 118 and (6.38), p. 189 use incoming $p,q$ and outgoing $p'$. The upper components are unchanged by changing metric. For attached externals the sum of injections is the total incoming minus outgoing momentum. The conservation rule is also S rule 8, p. 349.

**Check.** With three vertices along the electron line and photon at the middle vertex, the injections are $p,q,-p'$ and sum to zero when $q=p'-p$.

**Result.** Same

## D48

**Choice of independent lines**

[IsChord.lean](../../QED/Frozen/TwoLoop/IsChord.lean#L35)

```lean
def IsChord {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ}
    (f : Line C) : Prop :=
  Relation.ReflTransGen (Joined C {g | g.label ≤ f.label}) f.ends.1 f.ends.2
```

A chord is a line whose endpoints are connected by a walk using only higher-labelled lines.

**Books and conversion.** PS §4.7 rule 5, p. 118 and LL §77 rule 7, p. 310 leave the independent momenta free. Process lines from largest to smallest label, keeping a line when it joins different components. The discarded lines are exactly D48's chords, and the kept lines form a spanning forest. At every step the kept lines connect the same components as all lines already processed.

**Check.** A triangle with labels $0,1,2$ discards 0. Parallel edges keep the larger label; a self-loop is always discarded.

**Result.** Bookkeeping

## D49

**Number of independent momenta**

[LoopCount.lean](../../QED/Frozen/TwoLoop/LoopCount.lean#L33)

```lean
noncomputable def loopCount {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) : ℕ :=
  (Finset.univ.filter fun f : Line C => IsChord f).card
```

The loop count $L$ is the number of chords. With $I$ internal lines, $N$ vertices and $c$ connected components, $L=I-N+c$.

**Books and conversion.** LL §112, p. 497 counts $I-(N-1)$ independent four-momenta for a connected diagram. PS rule 5, p. 118 integrates one for each such variable. The forest has $N-c$ lines. If $V_3$ counts three-legged vertices and external fields attach, counting legs gives $2L=V_3-2n_f-n_A+2c$. Thus for connected three-point graphs of charge order $K$, $L\le(K-1)/2$.

**Check.** A triangle has $I=N=3$, $c=1$, so $L=1$. With a two-vertex bubble inserted on its photon line, $I=6,N=5$, so $L=2$.

**Result.** Same

## D50

**Numbering independent momenta**

[ChordMomentum.lean](../../QED/Frozen/TwoLoop/ChordMomentum.lean#L31)

```lean
noncomputable def chordMomentum {nf nA N L : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction nf nA κ} (ℓ : Fin L → Fin 4 → ℝ) (f : Line C) : Fin 4 → ℝ :=
  if h : (Finset.univ.filter fun g : Line C => IsChord g ∧ g.label < f.label).card < L then
    ℓ ⟨_, h⟩
  else 0
```

Assign the variable $\ell_r$ to a chord of rank $r$, the number of lower-labelled chords. If $r\ge L$, the code returns zero.

**Books and conversion.** The integration rule in D48 leaves the numbering free. D57 sets $L$ to the chord count, so every chord receives exactly one variable.

**Check.** Chord labels 2 and 7 have ranks 0 and 1. With two loop variables they get $\ell_0,\ell_1$.

**Result.** Bookkeeping

## D51

**Routing all internal momenta**

[LineMomentum.lean](../../QED/Frozen/TwoLoop/LineMomentum.lean#L37)

```lean
noncomputable def lineMomentum₂ {nf nA N L : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (f : Line C) : Fin 4 → ℝ :=
  if IsChord f then chordMomentum ℓ f else
    ∑ v ∈ Finset.univ.filter (fun v => Relation.ReflTransGen
        (Joined C {g | g = f ∨ IsChord g}) f.ends.1 v),
      (externalMomentum C pOut pIn kIn v
        + ∑ g ∈ Finset.univ.filter (fun g : Line C => IsChord g),
          ((if g.ends.2 = v then chordMomentum ℓ g else 0)
            - (if g.ends.1 = v then chordMomentum ℓ g else 0)))
```

Let $a_f,b_f$ be the tail and head of a line $f$, $H$ the set of chords, and $T$ the remaining forest. Write $U_f$ for the tail's component after removing a forest edge $f$. With D47's injections $b_v$ the routing is

$$
\begin{aligned}
K_f&=\ell_{r(f)}\quad(f\in H),\\
J_v&=b_v+\sum_{g\in H}(\mathbf1_{b_g=v}-\mathbf1_{a_g=v})K_g,\\
K_f&=\sum_{v\in U_f}J_v\quad(f\in T).
\end{aligned}
$$

**Books and conversion.** PS rule 4, p. 118 and (6.38), p. 189 impose momentum conservation. If total external injection vanishes on each component, summing over a side of a tree cut cancels internal momenta except the cut edge. Thus the cut sum is forced. Subtracting the sums of the branches incident on a vertex gives the conservation equation there. The solution at fixed chord momenta is unique. Changing forests gives an integer affine change $\ell'=A\ell+b$ whose inverse also has integer linear part, hence $\det A=\pm1$. This acts separately on energies and each spatial component and preserves both integrals of D54. W (11.2), p. 475 and PS pp. 191, 218 shift loop momenta under their prescriptions.

**Check.** With arrows $0\to1\to2$, photon $0\to2$, injections $p,q,-p'$, choose $K_{01}=k$ as chord. The cut sums give $K_{12}=k+q$, $K_{02}=p-k$. Conservation holds at all three vertices when $p'=p+q$. Choosing the photon as chord with $r=p-k$ gives the usual internal fermion momenta $p-r,p'-r$.

**Result.** Our choice of forest; invariant under the changes proved above

## D52

**Incoming fermion momentum at a vertex**

[PsiMomentum.lean](../../QED/Frozen/TwoLoop/PsiMomentum.lean#L29)

```lean
noncomputable def psiMomentum₂ {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (pIn : Fin nf → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (t : Wick.FermionVertex κ) : Fin 4 → ℝ :=
  match h : C.1.1 (.inr t) with
  | .inl i => pIn i
  | .inr _ => k (.inl ⟨t, by simp [h]⟩)
```

At a fermion vertex $t$, use $p_i^{\mathrm{in}}$ when $\sigma(t)=x_i$, and otherwise use the momentum of the line $(\sigma(t),t)$.

**Books and conversion.** PS (4.117), p. 119 writes successive fermion propagators along the electron arrow. In a self-energy with photon momentum $r$ the internal fermion momentum is $p-r$. S (62.28), p. 374 uses $p+\ell$, so set $\ell=-r$. The fermion counterterm derivative uses this entering momentum.

**Check.** Insert a two-point counterterm on the internal line. Its two fermion momenta both equal $p-r$ by conservation.

**Result.** Same

## D53

**Momentum through a photon slot**

[PhotonMomentum.lean](../../QED/Frozen/TwoLoop/PhotonMomentum.lean#L32)

```lean
noncomputable def photonMomentum₂ {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (kIn : Fin nA → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (a : Wick.PhotonSlot κ) : Fin 4 → ℝ :=
  (∑ j, if C.1.2 (.inl j) = .inr a then kIn j else 0) +
    ∑ g : PhotonLine C, ((if g.head = a then k (.inr g) else 0)
      - (if g.1 = a then k (.inr g) else 0))
```

The momentum at a photon slot is the incoming external momentum if externally paired, $+K_f$ at an internal head or $-K_f$ at its tail.

**Books and conversion.** PS Fig. 10.4, p. 332 uses the tensor $-i\delta_3(k_h^2 h^{\mu\nu}-k^\mu k^\nu)$. For all-incoming slots the momenta are $k,-k$. The tensor is even in $k$, and $k_h^2h^{\mu\nu}=k^2g^{\mu\nu}$ gives S (62.12), p. 371 after accounting for D25's factor of two.

**Check.** For a photon self-line the two slots receive $-r,+r$, which cancel. Reversing the orientation and $r$ preserves the slot momenta.

**Result.** Same

## D54

**All loop energies integrated first**

[JointEnergyFirstIntegral.lean](../../QED/Frozen/TwoLoop/JointEnergyFirstIntegral.lean#L38)

```lean
noncomputable def jointEnergyFirstIntegral (L : ℕ) (F : (Fin L → Fin 4 → ℝ) → ℂ) : ℂ :=
  ∫ v : Fin L → Fin 3 → ℝ, ∫ t : Fin L → ℝ, F fun s => (Fin.cons (t s) (v s) : Fin 4 → ℝ)
```

For $L$ loops, let $t\in\mathbb R^L$ and $v\in\mathbb R^{3L}$ denote all energies and all spatial components. The integral is

$$
\mathcal J_L(F)=\int_{\mathbb R^{3L}}dv\int_{\mathbb R^L}dt\,F((t_s,\mathbf v_s)_s).
$$

A nonintegrable inner fiber is assigned zero, and a nonintegrable outer function gives zero. For $L=0$ the empty tuple has volume one.

**Books and conversion.** PS (6.48–49), p. 193 rotates energy to $iu$; W p. 475 shifts and rotates below threshold. Under a justified rotation, a mostly-plus denominator becomes $u^2+\mathbf v^2+M^2-i\varepsilon$ and each $dt$ gives $i\,du$. PS's denominator has an additional minus sign. Absolute four-dimensional integrability would justify exchanging the stages by Fubini. Real Minkowski integrals can fail that stronger condition. The contour may need a shift or a small tilt. The relevant Lean results are linked in [convergence](08-convergence.md).

**Check.** For $a=M^2-i\varepsilon$ with $M,\varepsilon>0$, take $F=(r^2+a-t^2)^{-3}$ and $r=\lvert\mathbf v\rvert$. Rotate $t=iu$ and twice differentiate $\pi/\sqrt{r^2+a}$ in $a$, dividing by two. The energy integral is $3i\pi/(8(r^2+a)^{5/2})$. Integrate with $4\pi r^2dr$ to get $i\pi^2/(2a)$, or $i/(32\pi^2a)$ with the loop measure. PS (6.49) gives this after three denominator sign changes.

**Result.** Our choice of integral; convergence and the contour prescription are justified under the relevant hypotheses (D57)

## D55

**Matrix integrand of a fixed pairing**

[ContractionAmplitude.lean](../../QED/Frozen/Graded/ContractionAmplitude.lean#L38)

```lean
noncomputable def contractionAmplitude (P : Params) {F : Type} (Φ : Lepton.Flavors F)
    (D : Counterterms F) {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ)
    (φ : Flavoring F κ) (g : Grading κ) (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) : ℂ :=
  ∑ α : Wick.FermionVertex κ → Fin 4, ∑ β : Wick.FermionVertex κ → Fin 4,
    ∑ lor : Wick.PhotonSlot κ → Fin 4,
      (if (∀ i t, C.1.1 (.inl i) = .inr t → α t = αOut i) ∧
          (∀ t i, C.1.1 (.inr t) = .inl i → β t = βIn i) ∧
          (∀ j a, C.1.2 (.inl j) = .inr a → lor a = μ j) then 1 else 0) *
        ((∏ t, (let lv : ℕ := if h : κ t = .gauge then 0 else g ⟨t, h⟩
            let fl : F := if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩
            let c : ℝ := P.e ^ (2 * (lv + 1))
            Wick.vertexFactor P.e (c * D.d₁ fl lv) (c * D.d₂ fl lv) (c * D.dm fl lv)
              (c * D.d₃ lv) (Φ.mass fl) α β lor (psiMomentum₂ C pIn k)
              (photonMomentum₂ C kIn k) t)) *
          (∏ f : FermionLine C, (1 / I) *
            QED.OneLoop.electronPropagator (Φ.mass (φ f.1)) P.ε (k (.inl f))
              (β f.1) (α f.tail)) *
          ∏ g' : PhotonLine C, (1 / I) *
            QED.OneLoop.photonPropagator P.mγ P.Λ P.ε (k (.inr g')) (lor g'.1) (lor g'.head))
```

At fermion vertices let $\alpha_t,\beta_t$ be barred and unbarred matrix labels, and at photon slots let $\lambda_a$ be their Lorentz labels. All range from 0 to 3. For fixed pairing, routing, flavouring and grading, let $U_t$ be the D25 vertex entry with mass $M_t$ and D59 counterterms. Let $D_{\mathrm{ext}}$ be the product of Kronecker deltas identifying attached slots with the given external indices. The integrand is

$$
\begin{aligned}
\mathcal A=\sum_{\alpha,\beta,\lambda}D_{\mathrm{ext}}\prod_t U_t
&\prod_{f=(s,t)\in E_F}[-i\widetilde S_{M_t}(K_f)]_{\beta_t\alpha_s}\\
&\times\prod_{j=(a,b)\in E_A}[-i\widetilde D(K_j)]_{\lambda_a\lambda_b}.
\end{aligned}
$$

Here photon endpoints $a,b$ denote slots. The integrand has no external propagators. D56 supplies the flavour weights, D57 the integral and D62 the Wick sign and factorial.

**Books and conversion.** PS (6.38), p. 189 and (7.16), p. 217 give the vertex and self-energy products. Converting $X_h=-X_p$, $h=-g$ yields $i(X_h+M)/(k_h^2-M^2+i\varepsilon)=-i\widetilde S_M$ and $-ih/(k_h^2+i\varepsilon)=-ig/(k^2-i\varepsilon)$. For these rules with fixed photon index, compare the vertex as $-ie_{PS}\gamma^\mu$ with $e_{PS}=-e$ (equivalently convert the lower external potential). W (11.3.1), p. 485 restores the external vertex factor $e_W$, with $e_W=-e$ and $\gamma_W=-i\gamma$. His fermion factor is $-i\widetilde S$ and his photon factor is $-ig/(k^2-i\varepsilon)$. He distributes Fourier factors over vertices and lines; D57 gives the net measure. S (62.40), p. 376 uses three $ie$ factors and three $1/i$ factors. The changes apply also to the counterterms by D25.

**Check.** For the one-loop vertex, with photon momentum $r$ and electron momenta $p,p'$, the sums over internal indices contract to

$$
e^3\gamma^\rho\widetilde S(p'-r)\gamma^\mu\widetilde S(p-r)\gamma^\sigma\widetilde D_{\sigma\rho}(r).
$$

Indeed $(ie)^3(-i)^3=e^3$. There is no closed fermion loop, so the Wick sign for one external pair is $+1$. Setting $\ell=-r$ gives S's product. The scalar denominator prescription is the one in D26.

**Result.** Same after change of conventions, with the scalar-denominator prescription and the sign from D62

## D56

**Sum over regulator flavours**

[RegulatedAmplitude.lean](../../QED/Frozen/Graded/RegulatedAmplitude.lean#L23)

```lean
noncomputable def regulatedAmplitude (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (g : Grading κ) (pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4)
    (μ : Fin nA → Fin 4) : ℂ :=
  ∑ φ ∈ (Finset.univ : Finset (Flavoring F κ)).filter (Preserves Φ C),
    (loopWeight Φ C φ : ℂ) * contractionAmplitude P Φ D C φ g pIn kIn k αOut βIn μ
```

Sum the integrand over preserving flavourings from D45, weighted by D46's product over closed cycles:

$$
\mathcal R(C,g;K)=\sum_{\phi\text{ preserving}}\left(\prod_{q\text{ closed}}c_{\phi(q)}\right)\mathcal A(C,\phi,g;K).
$$

Here $g$ is the grading and $\phi(q)$ is the common label on cycle $q$.

**Books and conversion.** BS (33.17–19), pp. 336–337 sums complete propagator traces over masses with two vanishing mass moments. Converting its numerator $M+X_h=M-X_p$ and denominator $M^2-p_h^2-i\varepsilon=M^2+p^2-i\varepsilon$, then adding $1/i$, gives D26. PS p. 248 discusses auxiliary fermions for polarization. The sum is inside the integral, and shared fractional counterterms preserve the two cancellations in the expansion in $M^2$.

**Check.** With $m=0.8$, $M_1=2.1$, $M_2=3.7$, solve $c_1+c_2=-1$, $4.41c_1+13.69c_2=-0.64$. The answer is $c_1=-45/32$, $c_2=13/32$. A two-vertex bubble has three equal-label assignments, weighted once each. Two independent cycles have nine assignments.

**Result.** Our choice of Pauli–Villars scheme (agrees with BS on ordinary closed cycles)

## D57

**Integrated value of one pairing**

[ContractionValue.lean](../../QED/Frozen/Graded/ContractionValue.lean#L25)

```lean
noncomputable def contractionValue (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (g : Grading κ) (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) : ℂ :=
  QED.TwoLoop.jointEnergyFirstIntegral (loopCount C) fun ℓ =>
    (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
      regulatedAmplitude P Φ D C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ
```

With $L$ from D49 and $K(\ell)$ from D51, the value of one graded pairing is

$$
V(C,g)=\mathcal J_L\big(\ell\mapsto(2\pi)^{-4L}\mathcal R(C,g;K(\ell))\big).
$$

**Books and conversion.** PS (6.38), p. 189 and (7.71), p. 245 give $d^4k/(2\pi)^4$ per loop. W (11.2.2), p. 474 gives $(2\pi)^4$ per vertex and $(2\pi)^{-4}$ per internal line. Divide out the common conservation factor $(2\pi)^4$. Using $N-I=1-L$ gives $(2\pi)^{-4L}$. The real-energy measure contains no $i$; a justified rotation to imaginary energy supplies $i^L$.

**Check.** A tree gives $ie\gamma^\mu_{AB}$ since $L=0$. A triangle carries $(2\pi)^{-4}$, and a triangle with a bubble on the photon carries $(2\pi)^{-8}$.

**Same as the Wick-rotated integral.** For the vertex, the self-energy and the vacuum polarization of S1, [`wick_rotation_bridge`](../../QED/Textbook/EnergyMain.lean#L55) proves that the limit $\varepsilon\downarrow0$ of $V(C,g)$ is $i^L$ times the absolutely convergent integral of the same integrand over imaginary loop energies. For external momenta near zero this is the plain Wick rotation. On the mass shell the energies are first shifted by a real amount that stays clear of the poles, and the value does not depend on the shift. It is the analytic continuation from small momenta.

See [convergence](08-convergence.md) for the two-stage integrability and contour results. Their hypotheses include positive prescription, connectivity, external attachment, vanishing regulator moments and sharing of counterterms.

**Result.** Our choice of integral; its limit is proved equal to the Wick-rotated integral on the domain of S1
