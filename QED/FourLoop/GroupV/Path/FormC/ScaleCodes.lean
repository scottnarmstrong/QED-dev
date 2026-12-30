/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Packed

/-!
# Soundness of multiplication by a denominator

The scaled residue represents multiplication by the integer and by every factor.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.P3

open Polynomial
open QED.Algebra.RowCert (Pol2 co ev py)
open QED.Algebra.RatCert (Bd Fac)
open QED.Algebra.RatCert.Replay

/-- Multiply the witness by a bounded factor and retain the low h-strips. -/
private theorem p3_masked_mul_reads {g : Grid} {a : Code} {x f : Pol2}
    {r B dz de : ℕ} (hf : Fac f B dz de)
    (hr : (g.modulus : ℤ) ∣ g.eval f - (r : ℤ)) (ha : Reads g a x) :
    Reads g ⟨g.low (r * a.x), B * a.B, dz + a.z, a.ok⟩ (f * x) := by
  intro hq hok
  obtain ⟨u, hu, bu, eu⟩ := ha hq hok
  have hfu := hf bu
  have hp : (g.modulus : ℤ) ∣ g.eval (f * u) - ((r * a.x : ℕ) : ℤ) := by
    have hd := dvd_add (dvd_mul_of_dvd_right eu (g.eval f))
      (dvd_mul_of_dvd_left hr (a.x : ℤ))
    convert hd using 1
    simp only [Grid.eval, map_mul, Nat.cast_mul]
    ring
  refine (low_reads (v := ⟨g.low (r * a.x), B * a.B, dz + a.z, a.ok⟩)
    (t := f * u) ?_ ?_ ?_ ?_) hq hok
  · rw [← mul_sub]
    exact dvd_mul_of_dvd_right hu f
  · simpa only [sub_add_sub_cancel] using dvd_add hp (g.low_dvd (r * a.x))
  · exact fun i j _ => hfu.abs i j
  · exact fun i j _ hi => hfu.degx i j (by simpa only [Nat.add_comm] using hi)

private theorem p3_short_norm (l : ShortPoly) : shortPolyNorm l = shortPolySum l := rfl

private theorem p3_factor_fac (f : Factor) (hp : degreesLe f.p f.dz f.de = true)
    (hn : degreesLe f.n f.dz f.de = true) :
    Fac f.pol (shortPolySum f.p + shortPolySum f.n) f.dz f.de := by
  have hp' : Fac f.p.pol (shortPolySum f.p) f.dz f.de := by
    simpa only [p3_short_norm] using ShortPoly.fac hp
  have hn' : Fac f.n.pol (shortPolySum f.n) f.dz f.de := by
    simpa only [p3_short_norm] using ShortPoly.fac hn
  have hneg : Fac (-f.n.pol) (shortPolySum f.n) f.dz f.de := by
    have hcast : ((-1 : ℤ) : Pol2) = -(1 : Pol2) := by rw [Int.cast_neg, Int.cast_one]
    have hmul : ((-1 : ℤ) : Pol2) * f.n.pol = -f.n.pol :=
      (congrArg (fun v : Pol2 => v * f.n.pol) hcast).trans (_root_.neg_one_mul f.n.pol)
    simpa only [hmul, show (-1 : ℤ).natAbs = 1 from rfl, one_mul, Nat.zero_add] using
      (Fac.intCast (-1)).mul hn'
  rw [Factor.pol, sub_eq_add_neg]
  exact hp'.add hneg

private theorem p3_short_eval (g : Grid) (l : ShortPoly) :
    g.eval l.pol = (shortPolyValue g.cls l : ℤ) :=
  ShortPoly.ev ⟨g.w, g.n, 0, 0, 0, 0, 0, 0⟩ l

/-- Reduce both signs before taking the shifted difference in the natural numbers. -/
private theorem p3_factor_eval (g : Grid) (f : Factor) :
    (g.modulus : ℤ) ∣ g.eval f.pol -
      ((g.modulus + g.low (shortPolyValue g.cls f.p) -
        g.low (shortPolyValue g.cls f.n) : ℕ) : ℤ) := by
  let p := shortPolyValue g.cls f.p
  let n := shortPolyValue g.cls f.n
  have hval : g.eval f.pol = (p : ℤ) - (n : ℤ) := by
    simpa only [Grid.eval, Factor.pol, map_sub] using
      congrArg₂ (· - ·) (p3_short_eval g f.p) (p3_short_eval g f.n)
  have hM : 0 < g.modulus := by
    rw [Grid.modulus, show Nat.shiftLeft 1 g.size = 2 ^ g.size from Nat.one_shiftLeft _]
    exact Nat.two_pow_pos _
  have hn : g.low n < g.modulus := by
    rw [g.low_eq]
    exact Nat.mod_lt _ hM
  have hsub : g.low n ≤ g.modulus + g.low p := by omega
  change (g.modulus : ℤ) ∣ g.eval f.pol - ((g.modulus + g.low p - g.low n : ℕ) : ℤ)
  rw [hval, Nat.cast_sub hsub, Nat.cast_add]
  have hd := dvd_sub (dvd_sub (g.low_dvd p) (g.low_dvd n)) (dvd_refl (g.modulus : ℤ))
  convert hd using 1
  ring

private theorem p3_step_reads (f : Factor) {g : Grid} {a : Code} {x : Pol2}
    (ha : Reads g a x) : Reads g (step g f a) (f.pol * x) := by
  intro hq hok
  have h : degreesLe f.p f.dz f.de = true ∧ degreesLe f.n f.dz f.de = true ∧
      a.ok = true := by
    simpa only [step, Bool.and_eq_true, and_assoc] using hok
  exact p3_masked_mul_reads (p3_factor_fac f h.1 h.2.1) (p3_factor_eval g f) ha hq h.2.2

theorem scale_reads (A : Bank) (D : Den) {g : Grid} {a : Code} {x : Pol2}
    (ha : Reads g a x) : Reads g (scale g A D a) (D.pol A * x) := by
  rcases D with ⟨k, ids⟩
  induction ids with
  | nil =>
    have hf : Fac (k : Pol2) k 0 0 := by simpa using Fac.intCast (k : ℤ)
    have he : (g.modulus : ℤ) ∣ g.eval (k : Pol2) - (k : ℤ) := by simp [Grid.eval]
    simpa only [scale, Den.pol, List.foldr_nil, List.map_nil, List.prod_nil, mul_one,
      Nat.zero_add] using p3_masked_mul_reads hf he ha
  | cons i ids ih =>
    have he : (Den.pol A ⟨k, i :: ids⟩) * x =
        (A.f i).pol * ((Den.pol A ⟨k, ids⟩) * x) := by
      simp only [Den.pol, List.map_cons, List.prod_cons]
      ac_rfl
    rw [he]
    exact p3_step_reads (A.f i) ih

end QED.FourLoop.GroupV.Path.FormC.P3

end
