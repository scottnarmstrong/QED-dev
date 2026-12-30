/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyBridge

/-!
# Finite sums of Wick-rotated graph values
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

variable {P : Params} {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ} {D : Ct}

/-- An admissible displacement whenever one exists, chosen to be zero whenever zero clears
the poles. -/
def energyOffset (P : Params) (C : Contraction nf na κ) (p : ExternalMomenta ℝ nf na) :
    EnergyOffsets (n C) :=
  if energyOffsetsOK P C p 0 then 0
  else if h : ∃ θ, energyOffsetsOK P C p θ then h.choose else 0

/-- The chosen displacement satisfies the clearance condition if any displacement does. -/
theorem energyOffset_ok {p : ExternalMomenta ℝ nf na}
    (h : ∃ θ, energyOffsetsOK P C p θ) :
    energyOffsetsOK P C p (energyOffset P C p) := by
  unfold energyOffset
  split
  · assumption
  · exact h.choose_spec

/-- The sum of the imaginary-energy integrals of the selected contractions, each with its
factorial, fermion sign and `I ^ L`. They converge absolutely if `selected_wick` applies. -/
def wickSum (P : Params) (D : Ct) (nf na : ℕ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (p : ExternalMomenta ℝ nf na)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => Sel C g),
          ((fermionSign C : ℤ) : ℂ) *
            (I ^ n C * ∫ ℓ, imaginaryDensity P D C g p a b μ (energyOffset P C p) ℓ)

variable {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}

/-- A selected 1PI sum has the limit given by the sum of its imaginary-energy integrals.
The allowed orders are nine for the vertex, six for the self-energy and vacuum polarization. -/
theorem selected_wick (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (hk : (nf = 1 ∧ na = 1 ∧ K ≤ 9) ∨
      (nf = 1 ∧ na = 0 ∧ K ≤ 6) ∨ (nf = 0 ∧ na = 2 ∧ K ≤ 6))
    (hc : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    {p : ExternalMomenta ℝ nf na} (h : p ∈ momentumRegion P nf na) :
    Tendsto (fun ε => selectedPart {P with ε} (electronFlavors P) D nf na Sel K
      p.1 p.2.1 p.2.2 a b μ) (𝓝[>] 0) (𝓝 (wickSum P D nf na Sel K p a b μ)) := by
  have hl : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2) := by
    rcases hk with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr (.inl ⟨h₁, h₂⟩)
    · exact .inr (.inr ⟨h₁, h₂⟩)
  have hn : 0 < nf + na := by
    rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  unfold selectedPart wickSum
  refine tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hC => Tendsto.const_mul _ ?_
  have hg' := (Finset.mem_filter.mp hg).2
  have hC' := hc C g hg' (Finset.mem_filter.mp hC).2
  have ho : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6 := by
    rw [hg']
    rcases hk with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> omega
  have ht := energyOffset_ok (region_offsets hp hC' hl h)
  have hh := energyLimit_eq (a := a) (b := b) (μ := μ) hp hD hC' hn ho ht
  exact hh.2.2.2 ▸ hh.2.2.1

/-- The limit of a family vertex with a 1PI selection, of order up to nine. -/
theorem familyVertex_wick (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hc : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    {p' p : Vec} (h : ((fun _ => p'), (fun _ => p), (fun _ => p' - p)) ∈ momentumRegion P 1 1)
    (μ i j : Fin 4) :
    Tendsto (fun ε => familyVertex {P with ε} (electronFlavors P) D Sel K p' p μ i j)
      (𝓝[>] 0) (𝓝 ((1/I) * wickSum P D 1 1 Sel K
        ((fun _ => p'), (fun _ => p), (fun _ => p' - p)) (fun _ => i) (fun _ => j)
          (fun _ => μ))) := by
  simp only [familyVertex, Matrix.of_apply]
  have hh := selected_wick (a := fun _ => i) (b := fun _ => j) (μ := fun _ => μ)
    (p := ((fun _ => p'), (fun _ => p), (fun _ => p' - p)))
    hp hD Sel K (.inl ⟨rfl, rfl, hk⟩) hc h
  exact hh.const_mul (1/I)

/-- The vertex at each order up to nine is the signed sum of the imaginary-energy integrals. -/
theorem vertexPart_wick (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    {k : ℕ} (hk : k ≤ 4) {p' p : Vec}
    (h : ((fun _ => p'), (fun _ => p), (fun _ => p' - p)) ∈ momentumRegion P 1 1)
    (μ i j : Fin 4) :
    Tendsto (fun ε => vertexPart {P with ε} (electronFlavors P) D (.inl 0) k p' p μ i j)
      (𝓝[>] 0) (𝓝 ((1/I) * wickSum P D 1 1 (fun C _ => IsOnePI C) (2*k+1)
        ((fun _ => p'), (fun _ => p), (fun _ => p' - p)) (fun _ => i) (fun _ => j)
          (fun _ => μ))) := by
  have he : {electronFlavors P with openLine := Sum.inl 0} = electronFlavors P := rfl
  simp only [vertexPart, Matrix.of_apply, onePIPart, he]
  have hh := selected_wick (a := fun _ : Fin 1 => i) (b := fun _ => j) (μ := fun _ => μ)
    (p := ((fun _ => p'), (fun _ => p), (fun _ => p' - p)))
    hp hD (fun C _ => IsOnePI C) (2*k+1) (.inl ⟨rfl, rfl, by omega⟩)
    (fun _ _ _ hC => hC) h
  exact hh.const_mul (1/I)

/-- The self-energy at each order up to six is the signed sum of the imaginary-energy integrals. -/
theorem selfEnergyPart_wick (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    {k : ℕ} (hk : k ≤ 3) {p : Vec} (h : -(P.m + lightRadius P)^2 < Minkowski.dot p p)
    (i j : Fin 4) :
    Tendsto (fun ε => selfEnergyPart {P with ε} (electronFlavors P) D (.inl 0) k p i j)
      (𝓝[>] 0) (𝓝 ((1/I) * wickSum P D 1 0 (fun C _ => IsOnePI C) (2*k)
        (![p], ![p], ![]) ![i] ![j] ![])) := by
  have he : {electronFlavors P with openLine := Sum.inl 0} = electronFlavors P := rfl
  simp only [selfEnergyPart, Matrix.of_apply, onePIPart, he]
  have hh := selected_wick (a := ![i]) (b := ![j]) (μ := ![])
    (p := (![p], ![p], ![])) hp hD (fun C _ => IsOnePI C) (2*k)
    (.inr (.inl ⟨rfl, rfl, by omega⟩)) (fun _ _ _ hC => hC) (by
      simpa [momentumRegion] using h)
  exact hh.const_mul (1/I)

/-- The vacuum polarization at each order up to six is the signed sum of the imaginary-energy
integrals. In particular this holds in a neighbourhood of zero photon momentum. -/
theorem vacuumPolarizationPart_wick (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    {k : ℕ} (hk : k ≤ 3) {p : Vec} (h : -(lightRadius P)^2 < Minkowski.dot p p)
    (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationPart {P with ε} (electronFlavors P) D k p μ ν)
      (𝓝[>] 0) (𝓝 ((1/I) * wickSum P D 0 2 (fun C _ => IsOnePI C) (2*k)
        (![], ![], ![p, -p]) ![] ![] ![μ, ν])) := by
  simp only [vacuumPolarizationPart, onePIPart]
  have hr : (![], ![], ![p, -p]) ∈ momentumRegion P 0 2 := by
    refine ⟨by simp [Fin.sum_univ_two], by simp, by simp, ?_⟩
    intro i
    fin_cases i
    · exact h
    · change -(lightRadius P)^2 < Minkowski.dot (-p) (-p)
      rw [show Minkowski.dot (-p) (-p) = Minkowski.dot p p by
        simp only [Minkowski.dot_eq, Pi.neg_apply]
        ring]
      exact h
  have hh := selected_wick (a := ![]) (b := ![]) (μ := ![μ, ν])
    (p := (![], ![], ![p, -p])) hp hD (fun C _ => IsOnePI C) (2*k)
    (.inr (.inr ⟨rfl, rfl, by omega⟩)) (fun _ _ _ hC => hC) hr
  exact hh.const_mul (1/I)

/-- The sum of the rotated integrals is analytic along polynomial momentum paths throughout
the subthreshold region, including the scaling path from zero. -/
theorem wickSum_analytic (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (hk : (nf = 1 ∧ na = 1 ∧ K ≤ 9) ∨
      (nf = 1 ∧ na = 0 ∧ K ≤ 6) ∨ (nf = 0 ∧ na = 2 ∧ K ≤ 6))
    (hc : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    {p : ℝ → ExternalMomenta ℝ nf na} (hu : ExternalCurve (fun t => (p t).1)
      (fun t => (p t).2.1) (fun t => (p t).2.2)) {s : ℝ}
    (hs : p s ∈ momentumRegion P nf na) :
    AnalyticAt ℝ (fun t => wickSum P D nf na Sel K (p t) a b μ) s := by
  have hl : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2) := by
    rcases hk with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩
    · exact .inl ⟨h₁,h₂⟩
    · exact .inr (.inl ⟨h₁,h₂⟩)
    · exact .inr (.inr ⟨h₁,h₂⟩)
  have hn : 0 < nf + na := by
    rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hu' : ExternalCurve (fun t => (p (s+t)).1) (fun t => (p (s+t)).2.1)
      (fun t => (p (s+t)).2.2) :=
    ⟨fun i => curve_translate (hu.outgoing i) s, fun i => curve_translate (hu.incoming i) s,
      fun i => curve_translate (hu.probes i) s⟩
  apply Plane.from_zero
  unfold wickSum
  refine Finset.analyticAt_fun_sum _ fun N _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_sum _ fun κ _ => Finset.analyticAt_fun_sum _ fun g hg =>
    Finset.analyticAt_fun_sum _ fun C hC => analyticAt_const.mul ?_
  have hg' := (Finset.mem_filter.mp hg).2
  have hC' := hc C g hg' (Finset.mem_filter.mp hC).2
  have ho : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6 := by
    rw [hg']
    rcases hk with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> omega
  obtain ⟨θ,hθ⟩ := region_offsets hp hC' hl hs
  have ht : LineClear P (electronFlavors P) (p (s+0)).1 (p (s+0)).2.1 (p (s+0)).2.2 C θ := by
    rw [add_zero]
    exact (energyOffsetsOK_iff hp).1 hθ
  have ha : AnalyticAt ℝ (fun t => energyLimit P D C g (p (s+t)) a b μ) 0 :=
    limitValue_analytic a b μ (admissible_one hp).toBlocks
      (electron_blocked hD hC' ho) (External.of_one hC' hn) ⟨θ,ht⟩ hu'
  apply ha.congr
  filter_upwards [ht.open_path hu'] with t ht'
  have hok := energyOffset_ok ⟨θ, (energyOffsetsOK_iff hp).2 ht'⟩
  exact (energyLimit_eq hp hD hC' hn ho hok).2.2.2

end

end QED.GradedProof.Bridge

end
