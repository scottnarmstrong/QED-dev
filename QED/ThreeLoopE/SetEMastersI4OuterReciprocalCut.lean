/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorFTC

/-!
# Set (e), master I₄: sector endpoint values at a moving cut

The transport expression for the regularized endpoint is independent
of the cut used to join its forward and reversed anchored words.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

theorem i4_reciprocal_endpoint_eq_at_cut {r : α → ℝ} {a b : α}
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (w : List α) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    i4ReciprocalEndpointWord r a b w = i4OuterWordTransport (i4ReciprocalWord r a b)
      (fun u x => i4ReciprocalWord r b a u (1 - x)) [] w t := by
  have hn (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have h₀ : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  exact i4_outer_word_transport_eq (K := i4ReciprocalKernel r a b) h₀ ht
    (fun x _ => hn x) (fun x _ => hn x)
    (fun _ hx e v => i4_reciprocal_word_hasDerivAt hinj hab hno e v hx)
    (fun _ hx e v => i4_reciprocal_reverse_word_hasDerivAt hinj hab hno e v hx) w

theorem i4_outer_sector_gpl_eq_at_cut (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (w : List I4OuterRoot)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    i4OuterSectorGPL j w z =
      i4OuterWordTransport (i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish)
        (fun u x => i4ReciprocalWord (I4OuterRoot.value z) j.finish j.start u (1 - x))
        [] w t := by
  have hab : j.start ≠ j.finish :=
    fun h => (i4_outer_sector_start_lt_finish j hz).ne (congrArg (I4OuterRoot.value z) h)
  rw [i4_outer_sector_gpl_eq_reciprocal j hz]
  exact i4_reciprocal_endpoint_eq_at_cut (i4_outer_half_root_injective hz) hab
    (i4_outer_sector_chart_avoids j hz) w ht

end QED.ThreeLoopE

end
