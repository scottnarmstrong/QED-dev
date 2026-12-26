/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixOutside

/-!
# A sufficiently small tilt and twelfth-power photon decay
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {Y : Type} {u s : ℝ}


theorem start_est {E : Energy.Data 0 0} (c : ℂ) {A B R : ℝ} {k : Mom}
    (ha : 0 ≤ A)
    (hs : ‖Energy.spin E P (-k)‖ ≤ A) (hd : ‖Energy.delta P (-k)‖ ≤ B * R⁻¹^4) :
    ‖startC P E c k‖ ≤ ‖c‖ * (A * B^3) * (R^12)⁻¹ := by
  simp only [startC,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg _) hd 3) (by positivity) ha)
    (norm_nonneg _)).trans_eq ?_
  rw [mul_pow,← pow_mul,inv_pow]
  ring

theorem outside (he : 0 < P.ε) (E : Energy.Data 0 0) (c : ℂ) :
    ∃ u, 0 < u ∧ u ≤ 1 ∧ Outer (startC P E c) u := by
  let r := 1 + E.p 0 ^ 2 + (E.p 0 + E.transfer 0) ^ 2
  have hr : 0 < r := by unfold r; positivity
  let u := min 1 (P.ε/(4*r))
  have hu : 0 < u := lt_min one_pos (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  have key (x : ℝ) (hx : x ≤ u) (a : ℝ) (ha : a^2 ≤ r) : x * a^2 ≤ P.ε/4 := by
    refine (mul_le_mul (hx.trans (min_le_right _ _)) ha (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h₁ : E.p 0^2 ≤ r := by unfold r;linarith [sq_nonneg (E.p 0 + E.transfer 0)]
  have h₂ : (E.p 0 + E.transfer 0)^2 ≤ r := by unfold r;linarith [sq_nonneg (E.p 0)]
  have hp := key u le_rfl _ h₁
  have hp' := key u le_rfl _ h₂
  refine ⟨u,hu,hu1,⟨fun hz k => start_diff he E c hp hp' hz k,fun w => ?_,fun s hs ht => ?_⟩⟩
  · obtain ⟨A,hA,h⟩ := Energy.spin_rect E P he (-w) hu1 hp hp'
    obtain ⟨B,hB,g⟩ := Energy.del_rect P he (-w) u
    refine ⟨‖c‖*(A*B^3),by positivity,fun z hz t => ?_⟩
    have hf := h z hz (-t)
    have hd := g z hz (-t)
    rw [arg_neg] at hf hd
    rw [abs_neg] at hd
    exact start_est c hA hf hd
  · have hs1 := ht.le.trans hu1
    obtain ⟨A,hA,h⟩ := Energy.spin_rot E P he hs hs1 (key s ht.le _ h₁) (key s ht.le _ h₂)
    obtain ⟨B,hB,g⟩ := Energy.del_rot P he hs
    refine ⟨‖c‖*(A*B^3),by positivity,fun k => ?_⟩
    have hf := h (-(k 0)) (-Fin.tail k)
    have hd := g (-(k 0)) (-Fin.tail k)
    rw [arg_neg] at hf hd
    simp only [RepsIntBB.sig,abs_neg,norm_neg] at hd
    apply start_est c hA hf
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [inv_pow (height k)]
    exact inv_sig k 4

theorem Outer.regular {O : Mom → ℂ} (h : Outer O u) (hu : 0 < u) :
    Continuous (O ∘ cv) := by
  rw [← show tilt 1 = cv from funext tilt_one]
  exact continuous_iff_continuousAt.mpr fun x =>
    (h.diff (one_mem_rotRect hu.le) x).continuousAt.comp ((tilt_cont 1).continuousAt (x:=x))

end

end QED.ChainPilot.Mixed
end
