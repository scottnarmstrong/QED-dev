/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyBridge
public import QED.GradedProof.LeptonFamilies.Joint

/-!
# Local holomorphic extensions in independent external momentum components
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies QED.PowerCounting.Joint
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

variable {P : Params} {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ} {D : Ct}

/-- Embedding real external momentum components in the complex momentum space. -/
def complexMomenta (p : ExternalMomenta ℝ nf na) : ExternalMomenta ℂ nf na :=
  (fun i j => (p.1 i j : ℂ),
   fun i j => (p.2.1 i j : ℂ),
   fun i j => (p.2.2 i j : ℂ))

private abbrev Port (nf na : ℕ) := Fin nf ⊕ (Fin nf ⊕ Fin na)

private abbrev ports (nf na : ℕ) := Fintype.card (Port nf na)

private def index (i : Port nf na) : Fin (ports nf na) := Fintype.equivFin _ i

private def packData {𝕜 : Type} (p : ExternalMomenta 𝕜 nf na) :
    Fin (ports nf na) → FourMomentum 𝕜 :=
  fun i => Sum.elim p.1 (Sum.elim p.2.1 p.2.2) ((Fintype.equivFin (Port nf na)).symm i)

private theorem pack_at {𝕜 : Type} (p : ExternalMomenta 𝕜 nf na) (i : Port nf na) :
    packData p (index i) = Sum.elim p.1 (Sum.elim p.2.1 p.2.2) i := by
  simp [packData, index]

private theorem pack_diff {𝕜 : Type} [NontriviallyNormedField 𝕜] :
    Differentiable 𝕜 (@packData nf na 𝕜) := by
  apply differentiable_pi.mpr
  intro i
  unfold packData
  generalize (Fintype.equivFin (Port nf na)).symm i = j
  rcases j with j | j
  · change Differentiable 𝕜 (fun p : ExternalMomenta 𝕜 nf na => p.1 j)
    fun_prop
  · rcases j with j | j
    · change Differentiable 𝕜 (fun p : ExternalMomenta 𝕜 nf na => p.2.1 j)
      fun_prop
    · change Differentiable 𝕜 (fun p : ExternalMomenta 𝕜 nf na => p.2.2 j)
      fun_prop

private theorem pack_real (p : ExternalMomenta ℝ nf na) :
    packData (complexMomenta p) = into (packData p) := by
  funext i
  obtain ⟨k, rfl⟩ := (Fintype.equivFin (Port nf na)).surjective i
  change packData (complexMomenta p) (index k) = cv (packData p (index k))
  rw [pack_at, pack_at]
  rcases k with k | k
  · rfl
  · rcases k <;> rfl

private theorem into_sub {r : ℕ} (x y : Data r) : into (x-y) = into x - into y := by
  funext i j
  exact Complex.ofReal_sub _ _

private theorem integral_diff_near {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ Z] {G : Z → Loops (n C) → ℂ} (hG : Domination G) :
    ∀ᶠ z in 𝓝 (0 : Z), DifferentiableAt ℂ (fun w => ∫ x, G w x) z := by
  obtain ⟨M, hM, h⟩ := hG
  filter_upwards [h.eventually_nhds] with z hz
  have ht : Tendsto (fun w : Z => w+z) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun w : Z => w+z) := continuous_id.add continuous_const
    simpa only [zero_add] using hc.tendsto (0 : Z)
  have hd : Domination (fun w => G (w+z)) := by
    refine ⟨M, hM, ?_⟩
    filter_upwards [ht.eventually hz] with w hw
    exact ⟨hw.1, fun x => ⟨(hw.2 x).1.comp w (differentiableAt_id.add_const z), (hw.2 x).2⟩⟩
  have hu := hd.hasFDeriv.differentiableAt
  have hv : DifferentiableAt ℂ (fun w : Z => w-z) z := differentiableAt_id.sub_const z
  have hu' : DifferentiableAt ℂ (fun w => ∫ x, G (w+z) x) (z-z) := by
    rw [sub_self]
    exact hu
  simpa only [Function.comp_def, sub_add_cancel] using hu'.comp (f := fun w : Z => w-z) z hv

variable {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}

/-- A graph limit on the subthreshold region has a common complex-differentiable extension
in a ball of all the external momentum components. The extension agrees with the real limit
for all sufficiently close real momenta. -/
theorem energyLimit_local_holomorphic (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) (hc : IsOnePI C)
    (hlegs : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2))
    (horder : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6)
    {p : ExternalMomenta ℝ nf na} (hs : p ∈ momentumRegion P nf na) :
    ∃ W : ExternalMomenta ℂ nf na → ℂ,
      (∀ᶠ z in 𝓝 (complexMomenta p), DifferentiableAt ℂ W z) ∧
      (∀ᶠ p' in 𝓝 p, W (complexMomenta p') = energyLimit P D C g p' a b μ) := by
  have h₀ : 0 < nf + na := by
    rcases hlegs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  let po (t : Data (ports nf na)) (i : Fin nf) := p.1 i + t (index (.inl i))
  let pi (t : Data (ports nf na)) (i : Fin nf) := p.2.1 i + t (index (.inr (.inl i)))
  let q (t : Data (ports nf na)) (i : Fin na) := p.2.2 i + t (index (.inr (.inr i)))
  have hpo : po 0 = p.1 := by funext i; simp [po]
  have hpi : pi 0 = p.2.1 := by funext i; simp [pi]
  have hq : q 0 = p.2.2 := by funext i; simp [q]
  have hu : ExternalChart po pi q :=
    ⟨fun i => (Chart.const _).add (Chart.port _),
      fun i => (Chart.const _).add (Chart.port _),
      fun i => (Chart.const _).add (Chart.port _)⟩
  obtain ⟨θ, hθ⟩ := region_offsets hp hc hlegs hs
  have ht : LineClear P (electronFlavors P) (po 0) (pi 0) (q 0) C θ := by
    rw [hpo, hpi, hq]
    exact (energyOffsetsOK_iff hp).1 hθ
  have hB : Blocks (electronFlavors P) leptonRep := (admissible_one hp).toBlocks
  have hb := electron_blocked hD hc horder
  obtain ⟨G, hG, hGe⟩ := density_joint (C := C) a b μ hB hb (External.of_one hc h₀) ht hu
  let H (z : ExternalMomenta ℂ nf na) := packData z - packData (complexMomenta p)
  let W (z : ExternalMomenta ℂ nf na) := zeta^n C * ∫ x, G (H z) x
  have hH : Differentiable ℂ H := pack_diff.sub_const _
  refine ⟨W, ?_, ?_⟩
  · have hz : H (complexMomenta p) = 0 := sub_self _
    have htend : Tendsto H (𝓝 (complexMomenta p)) (𝓝 0) := hz ▸ hH.continuous.tendsto _
    filter_upwards [htend.eventually (integral_diff_near hG)] with z hz'
    exact ((hz'.comp z (hH z)).const_mul _)
  · let T (p' : ExternalMomenta ℝ nf na) := packData p' - packData p
    have hT : Continuous T := (pack_diff (𝕜 := ℝ)).continuous.sub continuous_const
    have htz : T p = 0 := sub_self _
    have htend : Tendsto T (𝓝 p) (𝓝 0) := htz ▸ hT.tendsto _
    filter_upwards [htend.eventually hGe, htend.eventually (ht.open_chart hu)] with p' h' hclear
    have he : H (complexMomenta p') = into (T p') := by
      simp only [H, T, pack_real, into_sub]
    have ho' : po (T p') = p'.1 := by
      funext i
      simp [po, T, pack_at]
    have hi' : pi (T p') = p'.2.1 := by
      funext i
      simp [pi, T, pack_at]
    have hq' : q (T p') = p'.2.2 := by
      funext i
      simp [q, T, pack_at]
    rw [ho', hi', hq'] at hclear h'
    unfold W energyLimit
    rw [he, h']
    exact (limitValue_eq a b μ hB hb (External.of_one hc h₀) hclear).symm

/-- The graph value is jointly differentiable in all real external momentum components
at every point of the subthreshold region. -/
theorem energyLimit_joint_differentiable (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) (hc : IsOnePI C)
    (hlegs : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2))
    (horder : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6)
    {p : ExternalMomenta ℝ nf na} (h : p ∈ momentumRegion P nf na) :
    DifferentiableAt ℝ (fun q => energyLimit P D C g q a b μ) p := by
  obtain ⟨W, hd, he⟩ := energyLimit_local_holomorphic (a := a) (b := b) (μ := μ)
    hp hD hc hlegs horder h
  have hEmb : Differentiable ℝ (complexMomenta (nf := nf) (na := na)) := by
    unfold complexMomenta
    fun_prop
  exact ((hd.self_of_nhds.restrictScalars ℝ).comp p (hEmb p)).congr_of_eventuallyEq
    (he.mono fun _ hh => hh.symm)

end

end QED.GradedProof.Bridge

end
