/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyBad
public import QED.FourLoop.SetThree.Num.CutA0.Pole
public import QED.FourLoop.SetThree.Num.CutA1.Pole
public import QED.FourLoop.SetThree.Num.CutB0.Pole
public import QED.FourLoop.SetThree.Num.CutB1.Pole
public import QED.FourLoop.SetThree.Num.CutB2.Pole
public import QED.FourLoop.SetThree.Num.CutC0.Pole
public import QED.FourLoop.SetThree.Num.CutC1.Pole
public import QED.FourLoop.SetThree.Num.CutD0.Pole
public import QED.FourLoop.SetThree.Num.CutD1.Pole
public import QED.FourLoop.SetThree.Num.CutD2.Pole
public import QED.FourLoop.SetThree.Num.CutG0.Pole
public import QED.FourLoop.SetThree.Num.CutG2.Pole
public import QED.FourLoop.SetThree.Num.CutH0.Pole
public import QED.FourLoop.SetThree.Num.CutH1.Pole
public import QED.FourLoop.SetThree.Num.CutI0.Pole
public import QED.FourLoop.SetThree.Num.CutI1.Pole
public import QED.FourLoop.SetThree.Num.CutJ0.Pole
public import QED.FourLoop.SetThree.Num.CutJ1.Pole
public import QED.FourLoop.SetThree.Num.CutJ2.Pole

/-!
# The bare densities in the form for the assembly

For each pair of a family and a massive photon the real part of the bare density is a combination of
labels, up to a remainder that tends to zero.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

theorem toFour_nhds : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds

theorem toFour_irr_real : ∀ᶠ d : ℝ in toFour, Irr d := toFour_dims.mono fun _ hd => irr_of_dims hd


theorem small_A0 : Small badSet fun d T => (bareVal d T 0 0).re -
    (rightComb CutA0.box CutA0.q 1 0 CutA0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutA0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_A1 : Small badSet fun d T => (bareVal d T 0 1).re -
    (rightComb CutA1.box CutA1.q 1 1 CutA1.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutA1.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_B0 : Small badSet fun d T => (bareVal d T 1 0).re -
    (rightComb CutB0.box CutB0.q 1 3 CutB0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutB0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (quad_b0 h0 h1)

theorem small_B1 : Small badSet fun d T => (bareVal d T 1 1).re -
    (rightComb CutB1.box CutB1.q 1 4 CutB1.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutB1.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_B2 : Small badSet fun d T => (bareVal d T 1 2).re -
    (rightComb CutB2.box CutB2.q 1 5 CutB2.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutB2.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_C0 : Small badSet fun d T => (bareVal d T 2 0).re -
    (rightComb CutC0.box CutC0.q 1 6 CutC0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutC0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_C1 : Small badSet fun d T => (bareVal d T 2 1).re -
    (rightComb CutC1.box CutC1.q 1 7 CutC1.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutC1.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_D0 : Small badSet fun d T => (bareVal d T 3 0).re -
    (rightComb CutD0.box CutD0.q 1 9 CutD0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutD0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_D1 : Small badSet fun d T => (bareVal d T 3 1).re -
    (rightComb CutD1.box CutD1.q 1 10 CutD1.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutD1.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_D2 : Small badSet fun d T => (bareVal d T 3 2).re -
    (rightComb CutD2.box CutD2.q 1 11 CutD2.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutD2.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_G0 : Small badSet fun d T => (bareVal d T 6 0).re -
    (rightComb CutG0.box CutG0.q 1 12 CutG0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutG0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_G2 : Small badSet fun d T => (bareVal d T 6 2).re -
    (rightComb CutG2.box CutG2.q 1 14 CutG2.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutG2.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (quad_g2 h0 h1)

theorem small_H0 : Small badSet fun d T => (bareVal d T 7 0).re -
    (rightComb CutH0.box CutH0.q 1 15 CutH0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutH0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_H1 : Small badSet fun d T => (bareVal d T 7 1).re -
    (rightComb CutH1.box CutH1.q 1 16 CutH1.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutH1.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_I0 : Small badSet fun d T => (bareVal d T 8 0).re -
    (rightComb CutI0.box CutI0.q 1 18 CutI0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutI0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_I1 : Small badSet fun d T => (bareVal d T 8 1).re -
    (rightComb CutI1.box CutI1.q 1 19 CutI1.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutI1.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_J0 : Small badSet fun d T => (bareVal d T 9 0).re -
    (rightComb CutJ0.box CutJ0.q 1 21 CutJ0.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutJ0.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_J1 : Small badSet fun d T => (bareVal d T 9 1).re -
    (rightComb CutJ1.box CutJ1.q 1 22 CutJ1.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutJ1.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

theorem small_J2 : Small badSet fun d T => (bareVal d T 9 2).re -
    (rightComb CutJ2.box CutJ2.q 1 23 CutJ2.masters).val prob d T :=
  small_bare (by decide +kernel) (by decide +kernel) fun T₀ h0 h1 =>
    CutJ2.tendsto_bare_of_ne toFour_nhds toFour_irr_real h0
      (ne_bad h1 (by simp [badSet]))
      (ne_bad h1 (by simp [badSet]))

end QED.FourLoop.SetThree.Num

end
