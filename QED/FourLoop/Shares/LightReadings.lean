/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LimitsC
public import QED.FourLoop.Shares.Readings
public import QED.FourLoop.PowerCounting.SharpTwo
public import QED.FourLoop.Roster.SourceNull

/-!
# The vacuum polarization of a selection of irreducible graphs on the light cone

At fixed admissible regulators and counterterms renormalized through order `e⁴`, the prescription
limit of any selection of one-particle irreducible vacuum-polarization graphs of order `e⁶` exists
near the light cone, is covariant and is real. If the limit vanishes at zero momentum in one
transverse direction, then at every lightlike momentum it is a real multiple of `k^μ k^ν`.
-/

@[expose] public section
namespace QED.FourLoop.Shares
noncomputable section
open scoped Classical
open MeasureTheory Filter Topology Matrix Complex
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.Numerical.Level QED.OrderNine QED.PowerCounting QED.PowerCounting.Plane
open QED.PowerCounting.Source (lightPair light_action light_admits act_two act_empty mul_curve
  on_null)
open QED.PowerCounting.RealForm QED.PowerCounting.Frame
open QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.SetANestedAt QED.Dirac QED.OneLoop
open Minkowski (dot dot_eq)
open scoped ComplexConjugate Matrix.Norms.Operator

/-- On the light cone the prescription limit of the selected vacuum polarization of order `e⁶` is
`b k^μ k^ν`, with a real number `b`. -/
def LightReading (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Counterterms F) (Sel : Selection 0 2) (b : ℝ) : Prop :=
  ∀ k : Fin 4 → ℝ, dot k k = 0 → ∀ μ ν : Fin 4,
    Tendsto (fun ε : ℝ => vacuumPolarizationSelPart { P with ε := ε } Φ D Sel 3 k μ ν) (𝓝[>] 0)
      (𝓝 ((b * (k μ * k ν) : ℝ) : ℂ))

variable {P : Params} {D : Ct} {p : Vec} {S : Selection 0 2}

/-- The prescription limit. -/
def lightAt (P : Params) (D : Ct) (S : Selection 0 2) (p : Vec) (μ ν : Fin 4) : ℂ :=
  (1 / I) * selected0 P D 0 2 S 6 ![] ![] ![p, -p] ![] ![] ![μ, ν]

/-- At order `e⁶` only the levels below `2` of the electron counterterms enter closed loops. -/
theorem light_sources {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
    {g : Grading κ} (hu : Uniform (flavors P) D 2) (hc : IsOnePI C) (hg : gradedOrder κ g = 6) :
    Shared (flavors P) D g C := by
  intro φ hp f hf
  refine hu _ _ ?_
  have h := slot_bound g f.1 hf
  obtain ⟨a,ha⟩ := photon_slot hc.1 0
  obtain ⟨b,hb⟩ := photon_slot hc.1 1
  have hn : a ≠ b := by
    rintro rfl
    exact absurd (Sum.inl_injective (C.1.2.injective (ha.trans hb.symm))) (by decide)
  have h₁ : 1 < Fintype.card (Wick.PhotonSlot κ) := Fintype.one_lt_card_iff.mpr ⟨a,b,hn⟩
  have h₂ : Fintype.card (Wick.PhotonSlot κ) = ∑ i, (κ i).photonSlots := by
    simp [Wick.PhotonSlot]
  omega

theorem light_tendsto (hp : Regulated P) (hu : Uniform (flavors P) D 2) (hs : Irreducible S)
    (h : -(lightRadius P)^2 < dot p p) (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationSelPart {P with ε} (flavors P) (D) S 3 p μ ν)
      (𝓝[>] 0) (𝓝 (lightAt P (D) S p μ ν)) := by
  refine Tendsto.const_mul (1 / I) (selected_pass (P:=P) (D:=D) S
    (K:=6) (po:=![]) (pi:=![]) (q:=![p,-p]) (a:=![]) (b:=![]) (μ:=![μ,ν]) ?_)
  intro N κ C g hg hc
  have hi := hs C g hc
  exact (chosen_passage ![] ![] ![μ,ν] hp (.of_one hi (by decide))
    (light_sources hu hi hg) (photon_clear hp hi h)).limit

theorem light_selected (hp : Regulated P) (hu : Uniform (flavors P) D 2) (hs : Irreducible S)
    {M : RealMat} {A B : Mat} (h : IsSpinLift M A B) (hr : -(lightRadius P)^2 < dot p p) :
    Covariant M A B (chosenEntries P (D) S 6 ![] ![] ![p,-p])
      (chosenEntries P (D) S 6 ![] ![] ![M *ᵥ p,-(M *ᵥ p)]) := by
  refine chosen_sum _ ?_
  intro N κ C g hg hc
  have hi := hs C g hc
  have ht := light_admits hp hi (p:=M *ᵥ p) (by rwa [spin_orth h p p])
  simpa only [act_two,act_empty] using
    Plane.along hp (.of_one hi (by decide)) (light_sources hu hi hg)
      h (light_admits hp hi hr) (by rw [act_two,act_empty]; exact ht)

theorem light_covariant (hp : Regulated P) (hu : Uniform (flavors P) D 2) (hs : Irreducible S) :
    VP2.TCov (lightRadius P) (lightAt P (D) S) := by
  intro a ha p hr
  rw [← reflectMatrix_mulVec]
  funext i j
  have hv := light_selected hp hu hs (isSpinLift_reflect ha) hr (lightPair (i,j))
  rw [← lightPair.sum_comp] at hv
  simp only [Fintype.sum_prod_type,light_action] at hv
  exact hv

theorem light_continuity (hp : Regulated P) (hu : Uniform (flavors P) D 2) (hs : Irreducible S)
    (v : Vec) (i j : Idx) :
    Tendsto (fun t : ℝ => lightAt P (D) S (t • v) i j)
      (𝓝[>] 0) (𝓝 (lightAt P (D) S 0 i j)) := by
  have h : -(lightRadius P)^2 < dot ((0:ℝ) • v) ((0:ℝ) • v) := by
    simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos (radius_pos hp))
  have ht : Varies (fun t : ℝ => lightAt P (D) S (t • v) i j)
      ((1/I) * selectedD P (D) 0 2 S 6 (fun _ => ![]) (fun _ => ![])
        (fun t : ℝ => ![t • v,-(t • v)]) ![] ![] ![i,j]) := by
    unfold lightAt
    refine Varies.scale _ (vary_selected S ?_)
    intro N κ C g hg hc
    have hi := hs C g hc
    exact vary0 hp (.of_one hi (by decide)) (light_sources hu hi hg)
      (photon_clear hp hi h) (mul_curve v).photon_path _ _ _
  simpa only [zero_smul] using
    ht.analytic.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

theorem light_fixed (hp : Regulated P) (hu : Uniform (flavors P) D 2) (hs : Irreducible S)
    (hr : -(lightRadius P)^2 < dot p p) (i j : Idx) :
    conj (lightAt P (D) S p i j) = lightAt P (D) S p i j := by
  have hx : Fixed (chosenEntries P (D) S 6 ![] ![] ![p,-p]) := by
    apply RealForm.selected
    intro N κ C g hg hc
    have hi := hs C g hc
    exact conjugate hp (.of_one hi (by decide)) (light_sources hu hi hg)
      (light_admits hp hi hr)
  have he := hx (lightPair (i,j))
  unfold transform RealForm.mirror at he
  rw [← lightPair.sum_comp] at he
  simp only [Fintype.sum_prod_type,light_action] at he
  refine (light_sum (fun μ ν => conj (lightAt P (D) S p μ ν)) i j).symm.trans ?_
  exact he

/-- **The light-cone reading of a selection**, if its limit at zero momentum vanishes in one
transverse direction. -/
theorem light_reading (hp : Regulated P) (hu : Uniform (flavors P) D 2) (hs : Irreducible S)
    (hz : Tendsto (fun ε => vacuumPolarizationSelPart {P with ε} (flavors P) (D) S 3
      0 2 2) (𝓝[>] 0) (𝓝 0)) :
    ∃ b : ℝ, LightReading P (flavors P) (D) S b := by
  have hr0 : -(lightRadius P)^2 < 0 := neg_neg_of_pos (sq_pos_of_pos (radius_pos hp))
  have h0 : -(lightRadius P)^2 < dot (0 : Vec) 0 := by simpa [dot_eq] using hr0
  have hz' : lightAt P (D) S 0 2 2 = 0 :=
    tendsto_nhds_unique (light_tendsto hp hu hs h0 2 2) hz
  have hn : dot SE2.nullVec SE2.nullVec = 0 := SE2.dot_nullVec
  have hre := light_fixed hp hu hs (p:=SE2.nullVec) (by rwa [hn]) 0 0
  refine ⟨(lightAt P (D) S SE2.nullVec 0 0).re, fun k hk μ ν => ?_⟩
  have ht := light_tendsto hp hu hs (p:=k) (by rwa [hk]) μ ν
  rw [on_null (light_covariant hp hu hs) hr0 (light_continuity hp hu hs _ _ _) hz' hk] at ht
  rw [ofReal_mul, show ((lightAt P (D) S SE2.nullVec 0 0).re : ℂ) =
    lightAt P (D) S SE2.nullVec 0 0 from Complex.conj_eq_iff_re.mp hre]
  exact ht

/-- The number in a light-cone reading is unique. -/
theorem light_unique {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F}
    {E : Counterterms F} {b b' : ℝ} (h : LightReading P Φ E S b)
    (h' : LightReading P Φ E S b') : b = b' := by
  have hk := QED.Lepton.Proof.HM.dot_lightlike
  have e := Complex.ofReal_eq_zero.mp (by
    simpa using sub_eq_zero.mpr (tendsto_nhds_unique (h _ hk 0 0) (h' _ hk 0 0)) :
      ((b - b' : ℝ) : ℂ) = 0)
  linarith

end
end QED.FourLoop.Shares
end
