/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicCrossMove
public import QED.FourLoop.SetOne.CubicLadderMove
public import QED.FourLoop.SetOne.CubicSelfMove
public import QED.FourLoop.SetOne.CubicCornerMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact finite-regulator reuse of all twelve transverse placements
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open Sample
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink

private theorem twelve (f : Fin 12 → ℝ) :
    (∑ i, f i) = (f 0 + f 1) + (f 2 + f 3) + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ]
  ring!

theorem Sample.extra_add (a b T : ℝ) (f g : ℝ → ℝ) :
    extra a b T (fun x => f x + g x) = extra a b T f + extra a b T g := by
  unfold extra
  ring

theorem Sample.extra_sub (a b T : ℝ) (f g : ℝ → ℝ) :
    extra a b T (fun x => f x - g x) = extra a b T f - extra a b T g := by
  unfold extra
  ring

theorem Sample.extra_mul (a b T c : ℝ) (f : ℝ → ℝ) :
    extra a b T (fun x => c * f x) = c * extra a b T f := by
  unfold extra
  ring

theorem Sample.extra_div (a b T : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    extra a b T (fun x => f x / c) = extra a b T f / c := by
  unfold extra
  ring

def main (P : Params) (p q t : ℝ) := ∑ i : Fin 12, single P i p q t

/-- All twelve normalized transverse terms at finite regulators. Only the
pair sum is used for the crossed placements. -/
theorem main_pullback (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : (p/P.m)^2 ≠ T) (hb : (q/P.m)^2 ≠ T) :
    let a := p/P.m
    let b := q/P.m
    extra (a^2) (b^2) T (main P p q) = ∑ i, placements (line3 1 a b T) a b i := by
  intro a b
  let f := fun i => single P i p q
  let g := placements (line3 1 a b T) a b
  have e0 : extra (a^2) (b^2) T (f 0) = g 0 :=
    ladder_pullback P he hm true hp hpq ht ha hb
  have e1 : extra (a^2) (b^2) T (f 1) = g 1 :=
    ladder_pullback P he hm false hp hpq ht ha hb
  have e4 : extra (a^2) (b^2) T (f 4) = g 4 :=
    (corner_pullback P he hm true true hp hpq ht ha hb).2.2
  have e5 : extra (a^2) (b^2) T (f 5) = g 5 :=
    (corner_pullback P he hm true false hp hpq ht ha hb).2.2
  have e6 : extra (a^2) (b^2) T (f 6) = g 6 :=
    self_pullback P he hm true true hp hpq ht ha hb
  have e7 : extra (a^2) (b^2) T (f 7) = g 7 :=
    self_pullback P he hm true false hp hpq ht ha hb
  have e8 : extra (a^2) (b^2) T (f 8) = g 8 :=
    (corner_pullback P he hm false false hp hpq ht ha hb).2.2
  have e9 : extra (a^2) (b^2) T (f 9) = g 9 :=
    (corner_pullback P he hm false true hp hpq ht ha hb).2.2
  have e10 : extra (a^2) (b^2) T (f 10) = g 10 :=
    self_pullback P he hm false true hp hpq ht ha hb
  have e11 : extra (a^2) (b^2) T (f 11) = g 11 :=
    self_pullback P he hm false false hp hpq ht ha hb
  have e23 : extra (a^2) (b^2) T (fun t => f 2 t + f 3 t) = g 2 + g 3 := by
    have h := crossed_pullback P he hm hp hpq ht ha hb
    have e : xKer P p q = fun t => f 2 t + f 3 t := by
      funext t
      exact kerNorm_add P _ _
    rw [e,crossed_eq P he,two_mul] at h
    exact h
  have e : main P p q = fun t =>
      (f 0 t + f 1 t) + (f 2 t + f 3 t) + f 4 t + f 5 t + f 6 t + f 7 t + f 8 t + f 9 t + f 10 t + f 11 t := by
    funext t
    exact twelve (fun i => f i t)
  rw [e, twelve g]
  rw [extra_add] at e23
  simp only [extra_add,e23,e0,e1,e4,e5,e6,e7,e8,e9,e10,e11]

end
end QED.ChainPilot.Cubic
end
