/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliCov
public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.RegDecouple

/-!
# Set (d): the fixed-regulator Pauli value

The per-flavour value is the axis-averaged projector (author ruling D-63, item 4) applied to the
per-flavour soft tensor at the rest momentum, in the normalization of the sixth-order coefficient
(`fixedLink_setD_of_tendsto` has limit `e⁶ a / (64 π⁶)`). The set (d) fixed-regulator value is the
Pauli–Villars combination `pvValue` of the per-flavour values (plan PLAN-MODELLINK-W2, section 1.3).
-/

@[expose] public section

open QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDPauli

/-- Per-flavour fixed-regulator Pauli value, real, in the (HD₆) normalization. -/
noncomputable def sdPauliFlavour (e m mγ Λ M : ℝ) : ℝ :=
  (64 * Real.pi ^ 6 / e ^ 6) *
    (covariantPauliValue e m
      (SetDWard.sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m))).re

/-- The set (d) fixed-regulator value: the Pauli–Villars combination of the per-flavour values. -/
noncomputable def sdPauliValue (e m : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  RegDecouple.pvValue m (fun mγ Λ M => sdPauliFlavour e m mγ Λ M)

end QED.ChainProof.SetDPauli
