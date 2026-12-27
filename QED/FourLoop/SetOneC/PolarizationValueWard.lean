/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueLoops

/-!
# The Ward identity for the main electron loop

If both ends of the inner photon are contracted with its momentum `q`, the sum of the three traces
of the main loop is the difference of the one-loop trace at `x + q` and at `x`, plus a term that is
linear in `q`.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.DressedLoop.PolarizationValue
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4

/-! ### Linearity of the contour -/

theorem bend_add (r x q : Vec) : bend r (x + q) = bend r x + bend 0 q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Pi.add_apply, bend_zero_apply, Pi.zero_apply]
    push_cast
    ring
  · simp only [Pi.add_apply, bend_succ_apply, Pi.zero_apply]
    push_cast
    ring

theorem bend_neg (q : Vec) : bend 0 (-q) = -bend 0 q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Pi.neg_apply, bend_zero_apply, Pi.zero_apply]
    push_cast
    ring
  · simp only [Pi.neg_apply, bend_succ_apply, Pi.zero_apply]
    push_cast
    ring

theorem slashC_add (p q : CVec) : slashC (p + q) = slashC p + slashC q := by
  simp only [slashC, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]

theorem slashC_neg (q : CVec) : slashC (-q) = -slashC q := by
  simp only [slashC, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_smul]

/-! ### The contracted vertex -/

/-- The components of a momentum with lowered index. -/
def lowered (q : CVec) (α : Idx) : ℂ := ∑ ν, (Minkowski.metric α ν : ℂ) * q ν

/-- The vertex contracted with a momentum. -/
def contracted (P : Params) (q : CVec) : Mat := (I * P.e) • slashC q

theorem contracted_sum (P : Params) (q : CVec) :
    contracted P q = ∑ α, lowered q α • gaugeV P α := by
  simp only [contracted, slashC, lowered, gaugeV, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ => smul_comm _ _ _

theorem contracted_neg (P : Params) (q : CVec) : contracted P (-q) = -contracted P q := by
  rw [contracted, slashC_neg, smul_neg]; rfl

/-- **The Ward identity for one line.** -/
theorem line_ward {P : Params} {f : Fields} {p p' q : CVec} (h : p' = p + q)
    (hp : denC ((flavors P).mass f) 0 p ≠ 0) (hp' : denC ((flavors P).mass f) 0 p' ≠ 0) :
    prop P 0 f p * contracted P q * prop P 0 f p' =
        (P.e : ℂ) • (prop P 0 f p - prop P 0 f p') ∧
      prop P 0 f p' * contracted P q * prop P 0 f p =
        (P.e : ℂ) • (prop P 0 f p - prop P 0 f p') := by
  set m := (flavors P).mass f
  have inv (v : CVec) (hv : denC m 0 v ≠ 0) :
      (I • companion m v) * prop P 0 f v = 1 ∧ prop P 0 f v * (I • companion m v) = 1 := by
    have h1 : (I • companion m v) * prop P 0 f v = 1 := by
      change (I • companion m v) * ((1/I) • ((denC m 0 v)⁻¹ • numC m v)) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, companion_prod, smul_smul, smul_smul,
        smul_smul, one_div, mul_assoc I, ← mul_assoc I, mul_inv_cancel₀ I_ne_zero, one_mul,
        inv_mul_cancel₀ hv, one_smul]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hc : contracted P q = (P.e : ℂ) • (I • companion m p' - I • companion m p) := by
    rw [h, companion, companion, slashC_add, contracted, ← smul_sub, smul_smul, mul_comm I]
    congr 1
    abel
  obtain ⟨a1, a2⟩ := inv p hp
  obtain ⟨b1, b2⟩ := inv p' hp'
  constructor
  · rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, a2, one_mul,
      mul_assoc, b1, mul_one]
  · rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, b2, one_mul,
      mul_assoc, a1, mul_one]

/-! ### The three words -/

/-- The algebra behind the cancellation of the three words. -/
theorem words_ward {e : ℂ} {V W Q a a' b b' : Mat}
    (h1 : a * Q * a' = e • (a - a')) (h2 : a' * Q * a = e • (a - a'))
    (h3 : b * Q * b' = e • (b - b')) (h4 : b' * Q * b = e • (b - b')) :
    V * a * (W * b) * (Q * b') * (Q * b) + V * a * (Q * a') * (W * b') * (Q * b) +
        V * a * (Q * a') * (Q * a) * (W * b) =
      e ^ 2 • (V * a' * (W * b') - V * a * (W * b)) +
        e • (V * a * (W * b) * (Q * b) + V * a * (Q * a) * (W * b)) := by
  have t0 : V * a * (W * b) * (Q * b') * (Q * b) = V * a * W * (b * Q * b') * Q * b := by
    simp only [mul_assoc]
  have t0' : V * a * W * (b' * Q * b) = V * a * W * b' * Q * b := by simp only [mul_assoc]
  have t1 : V * a * (Q * a') * (W * b') * (Q * b) = V * (a * Q * a') * W * (b' * Q * b) := by
    simp only [mul_assoc]
  have t2 : V * a * (Q * a') * (Q * a) * (W * b) = V * (a * Q * a') * Q * a * W * b := by
    simp only [mul_assoc]
  have t2' : V * (a' * Q * a) * W * b = V * a' * Q * a * W * b := by simp only [mul_assoc]
  rw [t0, t1, t2, h1, h3, h4]
  rw [h4] at t0'
  rw [h2] at t2'
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul] at t0' t2' ⊢
  rw [← t0', ← t2']
  simp only [smul_sub, smul_add, smul_smul, mul_assoc, pow_two]
  abel

/-- The one-loop trace of one flavour with the two external photons. -/
def oneTraceAt (P : Params) (k : Vec) (o : Fin 2 → Idx) (f : Fields) (x : Vec) : ℂ :=
  (gaugeV P (o 0) * lineAt P f (-k) x * (gaugeV P (o 1) * lineAt P f 0 x)).trace

/-- The one-loop trace. -/
def oneTrace (P : Params) (k : Vec) (o : Fin 2 → Idx) (x : Vec) : ℂ :=
  ∑ f, ((flavors P).coeff f : ℂ) * oneTraceAt P k o f x

/-- The one-loop trace with one contracted vertex on one of the two lines. -/
def linearAt (P : Params) (k : Vec) (o : Fin 2 → Idx) (f : Fields) (x q : Vec) : ℂ :=
  (gaugeV P (o 0) * lineAt P f (-k) x * (gaugeV P (o 1) * lineAt P f 0 x) *
      (contracted P (bend 0 q) * lineAt P f 0 x) +
    gaugeV P (o 0) * lineAt P f (-k) x * (contracted P (bend 0 q) * lineAt P f (-k) x) *
      (gaugeV P (o 1) * lineAt P f 0 x)).trace

def linear (P : Params) (k : Vec) (o : Fin 2 → Idx) (x q : Vec) : ℂ :=
  ∑ f, ((flavors P).coeff f : ℂ) * linearAt P k o f x q

/-- The part `linear` is odd in the photon momentum. -/
theorem linear_neg (P : Params) (k : Vec) (o : Fin 2 → Idx) (x q : Vec) :
    linear P k o x (-q) = -linear P k o x q := by
  simp only [linear, linearAt, bend_neg, contracted_neg, Matrix.neg_mul,
    ← neg_add, Matrix.trace_neg, mul_neg, Finset.sum_neg_distrib]

/-- Both ends of the inner photon contracted, for one word and one flavour. -/
theorem contracted_loops (P : Params) (k : Vec) (o : Fin 2 → Idx) (f : Fields) (x q : Vec) :
    (∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * loop0 P k o α β f x q) =
        (gaugeV P (o 0) * lineAt P f (-k) x * (gaugeV P (o 1) * lineAt P f 0 x) *
          (contracted P (bend 0 q) * lineAt P f 0 (x+q)) *
          (contracted P (bend 0 q) * lineAt P f 0 x)).trace ∧
      (∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * loop1 P k o α β f x q) =
        (gaugeV P (o 0) * lineAt P f (-k) x * (contracted P (bend 0 q) * lineAt P f (-k) (x+q)) *
          (gaugeV P (o 1) * lineAt P f 0 (x+q)) *
          (contracted P (bend 0 q) * lineAt P f 0 x)).trace ∧
      (∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * loop2 P k o α β f x q) =
        (gaugeV P (o 0) * lineAt P f (-k) x * (contracted P (bend 0 q) * lineAt P f (-k) (x+q)) *
          (contracted P (bend 0 q) * lineAt P f (-k) x) *
          (gaugeV P (o 1) * lineAt P f 0 x)).trace := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [contracted_sum]
    simp only [loop0, loop1, loop2, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring_nf

theorem line_safe {P : Params} (hp : Regulated P) {r : Vec} (hr : |r 0| < P.m) (f : Fields)
    (v : Vec) : denC ((flavors P).mass f) 0 (bend r v) ≠ 0 :=
  bend_den (hr.trans_le (le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂ (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) _)) _

/-- **The Ward identity for the main loop.** -/
theorem main_ward {P : Params} (hp : Regulated P) {k : Vec} (hk : |k 0| < P.m)
    (o : Fin 2 → Idx) (x q : Vec) :
    (∑ j, ∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * mainLoop j P k o α β x q) =
      (P.e : ℂ) ^ 2 * (oneTrace P k o (x+q) - oneTrace P k o x) + (P.e : ℂ) * linear P k o x q := by
  have swap (j : Fin 3) :
      (∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * mainLoop j P k o α β x q) =
        ∑ f, ((flavors P).coeff f : ℂ) *
          ∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * loopAt j P k o α β f x q := by
    simp only [mainLoop, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun f _ => by ring_nf
  have flavour (f : Fields) :
      (∑ j, ∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * loopAt j P k o α β f x q) =
        (P.e : ℂ) ^ 2 * (oneTraceAt P k o f (x+q) - oneTraceAt P k o f x) +
          (P.e : ℂ) * linearAt P k o f x q := by
    have h0 : |(0 : Vec) 0| < P.m := by simpa using hp.hm
    have hk' : |(-k) 0| < P.m := by simpa using hk
    obtain ⟨a1, a2⟩ := line_ward (bend_add (-k) x q) (line_safe hp hk' f x)
      (line_safe hp hk' f (x+q))
    obtain ⟨b1, b2⟩ := line_ward (bend_add 0 x q) (line_safe hp h0 f x) (line_safe hp h0 f (x+q))
    obtain ⟨c0, c1, c2⟩ := contracted_loops P k o f x q
    have hw := congrArg Matrix.trace
      (words_ward (V := gaugeV P (o 0)) (W := gaugeV P (o 1)) a1 a2 b1 b2)
    rw [Fin.sum_univ_three]
    change (∑ α, ∑ β, _ * loop0 P k o α β f x q) + (∑ α, ∑ β, _ * loop1 P k o α β f x q) +
      (∑ α, ∑ β, _ * loop2 P k o α β f x q) = _
    rw [c0, c1, c2, ← Matrix.trace_add, ← Matrix.trace_add]
    refine hw.trans ?_
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
      oneTraceAt, linearAt]
    rfl
  simp only [swap]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, flavour]
  simp only [oneTrace, linear, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by ring_nf

end
end QED.FourLoop.DressedLoop.PolarizationValue
end
