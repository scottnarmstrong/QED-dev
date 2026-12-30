/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyLocal
import Mathlib.Analysis.Convex.PathConnected

/-!
# Continuation to a connected complex neighbourhood of the real momentum region
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

variable {nf na : ℕ}

private def realMomenta (z : ExternalMomenta ℂ nf na) : ExternalMomenta ℝ nf na :=
  (fun i j => (z.1 i j).re, fun i j => (z.2.1 i j).re, fun i j => (z.2.2 i j).re)

private def imagMomenta (z : ExternalMomenta ℂ nf na) : ExternalMomenta ℝ nf na :=
  (fun i j => (z.1 i j).im, fun i j => (z.2.1 i j).im, fun i j => (z.2.2 i j).im)

private theorem norm_embed {k : ℕ} (p : Fin k → Vec) :
    ‖fun i j => (p i j : ℂ)‖ = ‖p‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun j => ?_
    exact (Complex.norm_real _).le.trans
      ((norm_le_pi_norm (p i) j).trans (norm_le_pi_norm p i))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rw [← Complex.norm_real]
    exact (norm_le_pi_norm (fun j => (p i j : ℂ)) j).trans
      (norm_le_pi_norm (fun i j => (p i j : ℂ)) i)

private theorem embed_dist (p q : ExternalMomenta ℝ nf na) :
    dist (complexMomenta p) (complexMomenta q) = dist p q := by
  have he : complexMomenta p - complexMomenta q = complexMomenta (p-q) := by
    ext i j <;> simp [complexMomenta]
  rw [dist_eq_norm, dist_eq_norm, he]
  simp only [complexMomenta, Prod.norm_def, norm_embed]

private theorem embed_cont : Continuous (complexMomenta (nf := nf) (na := na)) := by
  have h : Isometry (complexMomenta (nf := nf) (na := na)) := Isometry.of_dist_eq embed_dist
  exact h.continuous

private theorem norm_real_projection {k : ℕ} (z : Fin k → CVec) (p : Fin k → Vec) :
    ‖fun i j => (z i j).re - p i j‖ ≤ ‖fun i j => z i j - (p i j : ℂ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [Real.norm_eq_abs, ← Complex.ofReal_re (p i j), ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_le_pi_norm (fun j => z i j - (p i j : ℂ)) j).trans
      (norm_le_pi_norm (fun i j => z i j - (p i j : ℂ)) i))

private theorem real_dist (z : ExternalMomenta ℂ nf na) (p : ExternalMomenta ℝ nf na) :
    dist (realMomenta z) p ≤ dist z (complexMomenta p) := by
  rw [dist_eq_norm, dist_eq_norm]
  simp only [realMomenta, complexMomenta, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    ]
  exact max_le_max (norm_real_projection z.1 p.1)
    (max_le_max (norm_real_projection z.2.1 p.2.1) (norm_real_projection z.2.2 p.2.2))

private theorem real_line (r y : ExternalMomenta ℝ nf na) (t : ℝ) :
    complexMomenta (r+t•y) = complexMomenta r + (t:ℂ) • complexMomenta y := by
  ext i j <;> simp [complexMomenta]

private theorem re_im (z : ExternalMomenta ℂ nf na) :
    complexMomenta (realMomenta z) + I • complexMomenta (imagMomenta z) = z := by
  ext i j <;> simp [complexMomenta, realMomenta, imagMomenta, Complex.re_add_im,
    mul_comm I]

private theorem real_accumulate {f g : ℂ → ℂ}
    (he : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) :
    ∃ᶠ z : ℂ in 𝓝[≠] 0, f z = g z := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using hx
  by_contra! hn
  have he' := eventually_nhdsWithin_of_eventually_nhds he (s := ({0} : Set ℝ)ᶜ)
  exact ((ht.eventually hn).and he').exists.elim fun _ h => h.1 h.2

private theorem ball_agree {V : ExternalMomenta ℝ nf na → ℂ}
    {W₁ W₂ : ExternalMomenta ℂ nf na → ℂ} {p₁ p₂ : ExternalMomenta ℝ nf na}
    {r₁ r₂ : ℝ}
    (hd₁ : ∀ z ∈ ball (complexMomenta p₁) r₁, DifferentiableAt ℂ W₁ z)
    (hd₂ : ∀ z ∈ ball (complexMomenta p₂) r₂, DifferentiableAt ℂ W₂ z)
    (he₁ : ∀ p ∈ ball p₁ r₁, W₁ (complexMomenta p) = V p)
    (he₂ : ∀ p ∈ ball p₂ r₂, W₂ (complexMomenta p) = V p)
    {z : ExternalMomenta ℂ nf na}
    (hz₁ : z ∈ ball (complexMomenta p₁) r₁)
    (hz₂ : z ∈ ball (complexMomenta p₂) r₂) : W₁ z = W₂ z := by
  let k (t : ℂ) := complexMomenta (realMomenta z) + t • complexMomenta (imagMomenta z)
  let A := k ⁻¹' (ball (complexMomenta p₁) r₁ ∩ ball (complexMomenta p₂) r₂)
  have h₁ : realMomenta z ∈ ball p₁ r₁ :=
    mem_ball.mpr ((real_dist z p₁).trans_lt (mem_ball.mp hz₁))
  have h₂ : realMomenta z ∈ ball p₂ r₂ :=
    mem_ball.mpr ((real_dist z p₂).trans_lt (mem_ball.mp hz₂))
  have hk : Differentiable ℂ k := by
    unfold k
    fun_prop
  have hA : IsOpen A := (isOpen_ball.inter isOpen_ball).preimage hk.continuous
  have h0 : 0 ∈ A := by
    unfold A
    rw [mem_preimage]
    simp only [k, zero_smul, add_zero, mem_inter_iff, mem_ball, embed_dist]
    exact ⟨mem_ball.mp h₁, mem_ball.mp h₂⟩
  have hI : I ∈ A := by
    unfold A
    rw [mem_preimage]
    rw [show k I = z from re_im z]
    exact ⟨hz₁, hz₂⟩
  have hconv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    have he : k (a • x + b • y) = a • k x + b • k y := by
      calc
        _ = complexMomenta (realMomenta z) +
            (a • (x • complexMomenta (imagMomenta z)) +
              b • (y • complexMomenta (imagMomenta z))) := by
          simp only [k, add_smul, smul_assoc]
        _ = (a • complexMomenta (realMomenta z) + b • complexMomenta (realMomenta z)) +
            (a • (x • complexMomenta (imagMomenta z)) +
              b • (y • complexMomenta (imagMomenta z))) := by
          rw [← add_smul a b (complexMomenta (realMomenta z)), hab, one_smul]
        _ = _ := by simp only [k, smul_add]; abel
    unfold A
    rw [mem_preimage, he]
    exact ((convex_ball _ _).inter (convex_ball _ _)) hx hy ha hb hab
  have ha₁ : AnalyticOnNhd ℂ (W₁ ∘ k) A :=
    (show DifferentiableOn ℂ (W₁ ∘ k) A from fun t ht =>
      ((hd₁ _ ht.1).comp t (hk t)).differentiableWithinAt).analyticOnNhd hA
  have ha₂ : AnalyticOnNhd ℂ (W₂ ∘ k) A :=
    (show DifferentiableOn ℂ (W₂ ∘ k) A from fun t ht =>
      ((hd₂ _ ht.2).comp t (hk t)).differentiableWithinAt).analyticOnNhd hA
  have he : ∀ᶠ t : ℝ in 𝓝 0, (W₁ ∘ k) t = (W₂ ∘ k) t := by
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa only [ofReal_zero] using continuous_ofReal.tendsto 0
    filter_upwards [ht.eventually (hA.mem_nhds h0)] with t ht'
    have hh : k (t:ℂ) = complexMomenta (realMomenta z+t•imagMomenta z) :=
      (real_line _ _ _).symm
    change W₁ (k t) = W₂ (k t)
    rw [hh]
    change k (t:ℂ) ∈ _ at ht'
    rw [hh] at ht'
    exact (he₁ _ (mem_ball.mpr (by rw [← embed_dist]; exact mem_ball.mp ht'.1))).trans
      (he₂ _ (mem_ball.mpr (by rw [← embed_dist]; exact mem_ball.mp ht'.2))).symm
  have heq := ha₁.eqOn_of_preconnected_of_frequently_eq ha₂ hconv.isPreconnected h0
    (real_accumulate he) hI
  change W₁ (k I) = W₂ (k I) at heq
  rwa [show k I = z from re_im z] at heq

variable {P : Params} {N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ} {D : Ct}
variable {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}

/-- The graph value extends to a holomorphic function (complex Fréchet differentiable
at every point) on a connected open complex neighbourhood of its full real subthreshold
momentum region. -/
theorem energyLimit_holomorphic (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) (hc : IsOnePI C)
    (hlegs : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2))
    (horder : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6) :
    ∃ U : Set (ExternalMomenta ℂ nf na), ∃ W : ExternalMomenta ℂ nf na → ℂ,
      IsOpen U ∧ IsPreconnected U ∧ (∀ z ∈ U, DifferentiableAt ℂ W z) ∧
      ∀ p ∈ momentumRegion P nf na, complexMomenta p ∈ U ∧
        W (complexMomenta p) = energyLimit P D C g p a b μ := by
  let R := {p : ExternalMomenta ℝ nf na // p ∈ momentumRegion P nf na}
  let V (p : ExternalMomenta ℝ nf na) := energyLimit P D C g p a b μ
  have hlocal (p : R) : ∃ W : ExternalMomenta ℂ nf na → ℂ, ∃ r > 0,
      (∀ z ∈ ball (complexMomenta p.1) r, DifferentiableAt ℂ W z) ∧
      ∀ q ∈ ball p.1 r, W (complexMomenta q) = V q := by
    obtain ⟨W, hd, he⟩ := energyLimit_local_holomorphic (a := a) (b := b) (μ := μ)
      hp hD hc hlegs horder p.2
    obtain ⟨r, hr, hd'⟩ := eventually_nhds_iff_ball.mp hd
    obtain ⟨s, hs, he'⟩ := eventually_nhds_iff_ball.mp he
    exact ⟨W, min r s, lt_min hr hs,
      fun z hz => hd' z ((ball_subset_ball (min_le_left _ _)) hz),
      fun q hq => he' q ((ball_subset_ball (min_le_right _ _)) hq)⟩
  choose W r hr hd he using hlocal
  let B (p : R) := ball (complexMomenta p.1) (r p)
  let U := ⋃ p : R, B p
  let S := complexMomenta '' momentumRegion P nf na
  have hS : IsPreconnected S := (region_preconnected hp).image _ embed_cont.continuousOn
  have hSU : S ⊆ U := by
    rintro z ⟨p, hp', rfl⟩
    exact mem_iUnion.mpr ⟨⟨p,hp'⟩, mem_ball_self (hr _)⟩
  have hpre : IsPreconnected U := by
    by_cases hne : S.Nonempty
    · have heq : U = ⋃ p : R, S ∪ B p := by
        ext z
        simp only [U, mem_iUnion, mem_union]
        exact ⟨fun ⟨p,hp⟩ => ⟨p,.inr hp⟩, fun ⟨p,hp⟩ => hp.elim
          (fun h => mem_iUnion.mp (hSU h)) (fun h => ⟨p,h⟩)⟩
      rw [heq]
      apply isPreconnected_iUnion
      · obtain ⟨z,hz⟩ := hne
        exact ⟨z, mem_iInter.mpr fun _ => .inl hz⟩
      · intro p
        exact hS.union' ⟨complexMomenta p.1, ⟨⟨p.1,p.2,rfl⟩, mem_ball_self (hr p)⟩⟩
          (convex_ball _ _).isPreconnected
    · have hu : U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨p,hp'⟩ := mem_iUnion.mp hz
        exact hne ⟨complexMomenta p.1,p.1,p.2,rfl⟩
      rw [hu]
      exact isPreconnected_empty
  let H (z : ExternalMomenta ℂ nf na) :=
    if h : ∃ p : R, z ∈ B p then W h.choose z else 0
  have hH (p : R) (z : ExternalMomenta ℂ nf na) (hz : z ∈ B p) : H z = W p z := by
    have hh : ∃ p : R, z ∈ B p := ⟨p,hz⟩
    unfold H
    rw [dite_eq_left hh]
    exact ball_agree (hd hh.choose) (hd p) (he hh.choose) (he p) hh.choose_spec hz
  refine ⟨U, H, isOpen_iUnion (fun _ => isOpen_ball), hpre, ?_, ?_⟩
  · intro z hz
    obtain ⟨p,hz'⟩ := mem_iUnion.mp hz
    apply (hd p z hz').congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz'] with w hw
    exact hH p w hw
  · intro p hp'
    let p' : R := ⟨p,hp'⟩
    have hh : complexMomenta p ∈ B p' := mem_ball_self (hr p')
    exact ⟨mem_iUnion.mpr ⟨p',hh⟩, (hH p' _ hh).trans (he p' p (mem_ball_self (hr p')))⟩

end

end QED.GradedProof.Bridge

end
