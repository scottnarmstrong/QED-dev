/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterTwoRootWord
import QED.ThreeLoopE.SetEMastersI4OuterWordRelabel

/-!
# Set (e), master I₄: a fixed model for two-root endpoint values

When only the two endpoint roots appear in a word, the reciprocal
word in either orientation is preserved by relabelling the roots
by the two harmonic letters. The transport limit therefore agrees
with the fixed three-letter model restricted to zero and one.
-/

@[expose] public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- Fixed physical locations of the harmonic letters. -/
def i4OuterHarmonicRoot : Letter → ℝ
  | .zero => 0
  | .one => 1
  | .negOne => -1

omit [DecidableEq α] in
theorem i4_outer_harmonic_root_injective : Function.Injective i4OuterHarmonicRoot := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [i4OuterHarmonicRoot] at h

private theorem i4_two_root_word_forward_model {a b : α} (hab : a ≠ b)
    {w : List α} (hw : ∀ e ∈ w, e = a ∨ e = b) (x : ℝ) :
    i4OuterWord (i4OuterTwoRootKernel a b) a w x =
      i4ReciprocalWord i4OuterHarmonicRoot .zero .one (w.map (i4OuterBinaryLabel a)) x := by
  apply i4_outer_word_relabel
  · intro e he
    rcases hw e he with rfl | rfl <;> simp [i4OuterBinaryLabel, hab.symm]
  · intro e he
    funext t
    rcases hw e he with rfl | rfl <;>
      simp [i4OuterTwoRootKernel, i4OuterBinaryLabel, i4ReciprocalKernel, i4ReciprocalCoordinate,
        i4OuterHarmonicRoot, hab.symm]

private theorem i4_two_root_word_backward_model {a b : α} (hab : a ≠ b)
    {w : List α} (hw : ∀ e ∈ w, e = a ∨ e = b) (x : ℝ) :
    i4OuterWord (i4OuterTwoRootKernel b a) b w x =
      i4ReciprocalWord i4OuterHarmonicRoot .one .zero (w.map (i4OuterBinaryLabel a)) x := by
  apply i4_outer_word_relabel
  · intro e he
    rcases hw e he with rfl | rfl <;> simp [i4OuterBinaryLabel, hab, hab.symm]
  · intro e he
    funext t
    rcases hw e he with rfl | rfl <;>
      simp [i4OuterTwoRootKernel, i4OuterBinaryLabel, i4ReciprocalKernel, i4ReciprocalCoordinate,
        i4OuterHarmonicRoot, hab, hab.symm]

theorem i4_outer_two_root_endpoint_model {a b : α} (hab : a ≠ b)
    {w : List α} (hw : ∀ e ∈ w, e = a ∨ e = b) :
    i4OuterTwoRootEndpoint a b w =
      i4ReciprocalEndpointWord i4OuterHarmonicRoot .zero .one (w.map (i4OuterBinaryLabel a)) := by
  unfold i4OuterTwoRootEndpoint i4ReciprocalEndpointWord
  exact i4_outer_word_transport_relabel (i4OuterBinaryLabel a) {e | e = a ∨ e = b}
    (by simp) hw (1 / 2)
    (fun _ hu => i4_two_root_word_forward_model hab hu _)
    (fun _ hu => i4_two_root_word_backward_model hab hu _)

end QED.ThreeLoopE

end
