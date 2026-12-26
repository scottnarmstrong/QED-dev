/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The power substitution preserves degree control and the denominator ratio
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
namespace QFT.Slopes
noncomputable section

variable {n d e k : ℕ} {x y : Point n} {f h : Point n → ℂ} {g j : Point n → ℝ}

def major (k d : ℕ) (g : Point n → ℝ) (x : Point n) := raw d g (raised k x)

theorem major_at (g : Point n → ℝ) (d k : ℕ) (x : Point n) :
    major k d g x = scale k x ^ d * g (move k x) := by
  rw [major,raw,mass_raised,point_raised]

theorem major_product (f : Point n → ℂ) (g : Point n → ℝ)
    (e k : ℕ) (hx : x ∈ inside n) :
    pull k f x * major k (e+(n+1)) g x =
      ((k:ℂ)^n * (product x:ℂ)^(k-1)) *
        ((scale k x:ℂ)^e * (f (move k x) * g (move k x))) := by
  have h : (scale k x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos _ hx).ne'
  rw [pull_inside _ _ hx,major_at,jac,Complex.real_smul]
  push_cast
  rw [pow_add _ e (n+1)]
  field_simp

theorem along_product (x y : Point n) (s : ℝ) :
    OnSegment (n+1) (fun t => (product (arc x y s t):ℂ)) := by
  simpa only [product,Complex.ofReal_prod,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,Nat.cast_id,mul_one] using
      (OnSegment.prod (q:=fun _ : Fin (n+1) => 1) Finset.univ
        (fun i _ => arc_form x y s i))

theorem raised_ratio (k : ℕ)
    (hg : Denominator (e+(n+1)) g) (hf : Numerator e g f) :
    RationalOn ((e+(n+1))*k) (pull k f) (major k (e+(n+1)) g) := by
  refine ⟨fun _ hx => hg.raw_pos (raised_pos _ hx),?_,?_⟩
  · intro x hx y hy b hb hs
    unfold major
    have h := hg.grows _ (raised_pos k hx) _ (raised_pos k hy) (b^k) (one_le_pow₀ hb)
      (fun i => (pow_le_pow_left₀ (hy i).le (hs i) k).trans_eq (mul_pow _ _ _))
    rwa [←pow_mul,Nat.mul_comm k] at h
  intro x y s ha
  constructor
  · refine (Form.on_arc hg.poly k s ha).congr ?_
    intro t ht
    simp only [major_at,Complex.ofReal_mul,Complex.ofReal_pow]
  · have hj := ((along_product x y s).pow (k-1)).left ((k:ℂ)^n)
    have he := hj.mul (Form.on_arc hf k s ha)
    refine (he.mono ?_).congr (fun t ht => (major_product f g e k (ha t ht)).symm)
    rw [Nat.add_mul,add_comm,Nat.mul_comm (k-1)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _

def global (n r e : ℕ) (C : ℝ) := constant n ((e+(n+1))*(2*r)) (edgeCost n r C)

theorem global_nn (n r e : ℕ) {C : ℝ} (h : 0 ≤ C) : 0 ≤ global n r e C :=
  const_nn _ _ (edge_nn _ _ h)

theorem global_bound {r : ℕ} {C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (he : Estimate r f C) (hg : Denominator (e+(n+1)) g) (hf : Numerator e g f)
    (x y : Point n) :
    ‖pull (2*r) f x - pull (2*r) f y‖ ≤ global n r e C * ‖x-y‖ :=
  (raised_ratio _ hg hf).lipschitz (edge_pull hr hc he) x y

end
end QFT.Slopes
end
