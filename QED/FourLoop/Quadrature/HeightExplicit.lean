/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightScale
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit majorant from any finite numerator of the required degree
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open Filter Topology
namespace QFT.Slopes
noncomputable section

variable {n d e r : ℕ} {x : Point n} {g : Point n → ℝ} {f : Point n → ℂ} {w : Weights n}
variable {p : Terms n} {c K : ℝ}

def Identity (e : ℕ) (g : Point n → ℝ) (f : Point n → ℂ) (p : Terms n) :=
  ∀ w, Pos w → MvPolynomial.eval (castW w) p =
    (mass w:ℂ)^e * (f (point w) * g (point w))

def weighted (p : Terms n) (w : Weights n) :=
  ‖MvPolynomial.eval (castW w) p‖ * ∏ i, w i

theorem explicit_at (hp : Identity e g f p) (hg : ∀ x ∈ inside n, 0 < g x)
    (hw : Pos w) :
    weighted p w = ‖f (point w)‖ * product (point w) * raw (e+(n+1)) g w := by
  have hm := hw.total
  rw [weighted,hp _ hw,norm_mul,norm_pow,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hm.le,Real.norm_of_nonneg (hg _ hw.inside).le,hw.product,raw,pow_add _ e (n+1)]
  field_simp

theorem fixed_at (hp : Identity e g f p) (hg : ∀ x ∈ inside n, 0 < g x)
    (hx : x ∈ inside n) :
    weighted p (simplexPoint x) = ‖f x‖ * product x * g x := by
  rw [explicit_at hp hg (show Pos (simplexPoint x) from hx),raw,point_simplex,mass_simplex,
    one_pow,one_mul]

theorem scale_at (hc : Floor d c g) (hx : x ∈ inside n) {k : ℕ} (hk : 0 < k) :
    raw d g (raisedW (simplexPoint x) k) ≤ c * (g x/c)^k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := hc.power _ (show Pos (simplexPoint x) from hx) k
  have he : raw d g (simplexPoint x) = g x := by rw [raw,point_simplex,mass_simplex,one_pow,one_mul]
  rw [he] at h
  refine h.trans_eq ?_
  rw [pow_succ',←mul_assoc,mul_div_cancel₀ _ hc.pos.ne']

theorem power_cost (hp : Identity e g f p) (hg : ∀ x ∈ inside n, 0 < g x)
    (hc : Floor (e+(n+1)) c g) (hx : x ∈ inside n) (hr : n+1 ≤ r)
    (hk : 0 ≤ K) (he : Estimate r f K) {k : ℕ} (hh : 0 < k) :
    weighted p (raisedW (simplexPoint x) k) ≤
      K*c * ((product x ^ (r:ℝ)⁻¹ * ((n:ℝ)+1)) * (g x/c))^k := by
  have hw : Pos (simplexPoint x) := hx
  have hi := (hw.raisedW k).inside
  have hi' := product_pos hi
  rw [explicit_at hp hg (hw.raisedW k)]
  have hq := (he _ hi).trans (mul_le_mul_of_nonneg_left (power_envelope hx hr k) hk)
  have h1 := mul_le_mul hq (scale_at hc hx hh) (hc.nn _ (hw.raisedW k))
    ((mul_nonneg (norm_nonneg _) hi'.le).trans hq)
  exact h1.trans_eq (by rw [mul_pow _ (g x/c)];ring)

def cost (n : ℕ) (c H : ℝ) := H * ((n:ℝ)+1) / c

theorem explicit (hp : Identity e g f p) (hg : ∀ x ∈ inside n, 0 < g x)
    (hc : Floor (e+(n+1)) c g) (hr : n+1 ≤ r) (hb : Controlled r f) :
    Estimate r f (cost n c (height p)) := by
  obtain ⟨_,K,hk,he⟩ := hb
  intro x hx
  have hv := hg _ hx
  have hi := product_pos hx
  have hc' := hc.pos
  have hm : ∀ᶠ k in atTop, weighted p (raisedW (simplexPoint x) k) ≤
      K*c * ((product x ^ (r:ℝ)⁻¹ * ((n:ℝ)+1)) * (g x/c))^k :=
    (eventually_gt_atTop 0).mono fun _ h => power_cost hp hg hc hx hr hk he h
  have hh := height_le (p:=p) (show Pos (simplexPoint x) from hx) (by positivity) hm
  apply le_of_mul_le_mul_right _ hv
  rw [←fixed_at hp hg hx,cost]
  exact hh.trans_eq (by ring)

end
end QFT.Slopes
end
