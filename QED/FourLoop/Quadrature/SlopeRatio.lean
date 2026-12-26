/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeSegment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A polynomial denominator with controlled growth under coordinatewise scaling
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MvPolynomial
namespace QFT.Slopes
noncomputable section

variable {n d e k : ℕ} {x y : Point n} {f h : Point n → ℂ} {g j : Point n → ℝ}

def raw (d : ℕ) (g : Point n → ℝ) (w : Weights n) := mass w ^ d * g (point w)

def RForm (d : ℕ) (g : Point n → ℝ) := Form d (fun x => (g x : ℂ))

def Grows (d : ℕ) (g : Point n → ℝ) :=
  ∀ w, Pos w → ∀ v, Pos v → ∀ b : ℝ, 1 ≤ b →
    (∀ i, v i ≤ b * w i) → raw d g v ≤ b^d * raw d g w

structure Denominator (d : ℕ) (g : Point n → ℝ) : Prop where
  poly : RForm d g
  pos : ∀ x ∈ inside n, 0 < g x
  grows : Grows d g

def Numerator (e : ℕ) (g : Point n → ℝ) (f : Point n → ℂ) :=
  Form e (fun x => f x * g x)

theorem Denominator.raw_pos (hg : Denominator d g) {w} (hw : Pos w) :
    0 < raw d g w := mul_pos (pow_pos hw.total _) (hg.pos _ hw.inside)

theorem Denominator.mul (hg : Denominator d g) (hj : Denominator e j) :
    Denominator (d+e) (fun x => g x * j x) := by
  refine ⟨?_,fun _ hx => mul_pos (hg.pos _ hx) (hj.pos _ hx),?_⟩
  · simpa only [RForm,Complex.ofReal_mul] using Form.mul hg.poly hj.poly
  intro w hw v hv b hb h
  have hh := mul_le_mul (hg.grows _ hw _ hv _ hb h) (hj.grows _ hw _ hv _ hb h)
    (hj.raw_pos hv).le (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) (hg.raw_pos hw).le)
  simp only [raw,pow_add] at hh ⊢
  convert hh using 1 <;> ring

theorem Denominator.pow (hg : Denominator d g) (m : ℕ) :
    Denominator (m*d) (fun x => (g x)^m) := by
  refine ⟨?_,fun _ hx => pow_pos (hg.pos _ hx) m,?_⟩
  · simpa only [RForm,Complex.ofReal_pow] using Form.pow hg.poly m
  intro w hw v hv b hb h
  have hh := pow_le_pow_left₀ (hg.raw_pos hv).le (hg.grows _ hw _ hv _ hb h) m
  simpa only [raw,mul_pow,←pow_mul,Nat.mul_comm d m] using hh

theorem Numerator.left (hf : Numerator e g f) (c : ℂ) :
    Numerator e g (fun x => c * f x) := by
  simpa only [Numerator,mul_assoc] using Form.left hf c

theorem Numerator.right (hf : Numerator e g f) (c : ℂ) :
    Numerator e g (fun x => f x * c) := by
  simpa only [mul_comm c] using hf.left c

theorem Numerator.div (hf : Numerator e g f) (c : ℂ) :
    Numerator e g (fun x => f x/c) := by
  simpa only [div_eq_mul_inv] using hf.right c⁻¹

theorem Numerator.sum {ι : Type} (s : Finset ι) {u : ι → Point n → ℂ}
    (h : ∀ i ∈ s, Numerator e g (u i)) :
    Numerator e g (fun x => ∑ i ∈ s, u i x) := by
  simp only [Numerator,Finset.sum_mul] at h ⊢
  exact Form.sum s h

def raised (k : ℕ) (x : Point n) : Weights n := fun i => simplexPoint x i ^ k

theorem raised_pos (k : ℕ) (hx : x ∈ inside n) : Pos (raised k x) :=
  fun i => pow_pos (hx i) _

theorem mass_raised (k : ℕ) (x : Point n) : mass (raised k x) = scale k x := by
  simp only [mass,raised,scale,Real.rpow_natCast]

theorem point_raised (k : ℕ) (x : Point n) : point (raised k x) = move k x := by
  funext i
  simp only [point,mass_raised,raised,simplexPoint_castSucc,move,liftP,Real.rpow_natCast]

theorem Form.on_arc (hf : Form d f) (k : ℕ) (s : ℝ)
    (ha : ∀ t : ℝ, |t| ≤ 1 → arc x y s t ∈ inside n) :
    OnSegment (d*k) (fun t => (scale k (arc x y s t):ℂ)^d * f (move k (arc x y s t))) := by
  obtain ⟨p,hp,he⟩ := hf
  have hl (i) : OnSegment k (fun t => castW (raised k (arc x y s t)) i) := by
    simpa only [castW,raised,Complex.ofReal_pow,mul_one] using (arc_form x y s i).pow k
  refine (OnSegment.evaluate (u:=fun t => castW (raised k (arc x y s t))) hp hl).congr ?_
  intro t ht
  rw [he _ (raised_pos _ (ha t ht)),mass_raised,point_raised]

end
end QFT.Slopes
end
