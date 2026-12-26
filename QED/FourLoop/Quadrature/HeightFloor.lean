/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective lower scales for sums and products of nonnegative terms
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open Filter Topology
namespace QFT.Slopes
noncomputable section

variable {n d e : ℕ} {g j : Point n → ℝ} {c a : ℝ}

/-- A positive lower bound on all nonzero monomial coefficients implies
this condition. Only its consequence on power rays is needed. -/
structure Floor (d : ℕ) (c : ℝ) (g : Point n → ℝ) : Prop where
  pos : 0 < c
  nn : ∀ w, Pos w → 0 ≤ raw d g w
  power : ∀ w, Pos w → ∀ k : ℕ,
    raw d g (raisedW w (k+1)) ≤ raw d g w * (raw d g w / c)^k

theorem Floor.restrict (h : Floor d c g) (ha : 0 < a) (hc : a ≤ c) : Floor d a g := by
  refine ⟨ha,h.nn,fun w hw k => (h.power _ hw k).trans ?_⟩
  have hr := h.nn _ hw
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hr h.pos.le)
    (div_le_div_of_nonneg_left hr ha hc) _) hr

theorem Floor.congr (h : Floor d c g) (hh : ∀ x ∈ inside n, g x = j x) : Floor d c j := by
  have he (w : Weights n) (hw : Pos w) : raw d g w = raw d j w := by
    simp only [raw,hh _ hw.inside]
  exact ⟨h.pos,fun _ hw => (h.nn _ hw).trans_eq (he _ hw),fun _ hw k => by
    rw [←he _ (hw.raisedW _),←he _ hw];exact h.power _ hw k⟩

theorem Floor.const (hc : 0 < c) : Floor 0 c (fun _ : Point n => c) :=
  ⟨hc,by simp [raw,hc.le],by simp [raw,div_self hc.ne']⟩

theorem Floor.zero (n d : ℕ) (hc : 0 < c) : Floor d c (fun _ : Point n => 0) :=
  ⟨hc,by simp [raw],by simp [raw]⟩

theorem Floor.coord (i : Fin (n+1)) :
    Floor 1 1 (fun x : Point n => simplexPoint x i) := by
  have hh (w : Weights n) (hw : Pos w) :
      raw 1 (fun x => simplexPoint x i) w = w i := by
    simp only [raw,pow_one,hw.coord,mul_div_cancel₀ _ hw.total.ne']
  refine ⟨one_pos,fun _ hw => (hh _ hw).symm ▸ (hw i).le,fun w hw k => ?_⟩
  rw [hh _ (hw.raisedW _),hh _ hw,raisedW,div_one,pow_succ']

theorem Floor.add (h : Floor d c g) (k : Floor d c j) :
    Floor d c (fun x => g x+j x) := by
  have he (w : Weights n) :
      raw d (fun x => g x+j x) w = raw d g w + raw d j w := mul_add _ _ _
  refine ⟨h.pos,fun w hw => by rw [he]; exact add_nonneg (h.nn _ hw) (k.nn _ hw),?_⟩
  intro w hw l
  rw [he,he,add_mul]
  have hv (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
      x*(x/c)^l ≤ x*(y/c)^l :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hx h.pos.le)
      (div_le_div_of_nonneg_right hy h.pos.le) _) hx
  exact add_le_add ((h.power _ hw l).trans
    (hv _ _ (h.nn _ hw) (le_add_of_nonneg_right (k.nn _ hw))))
    ((k.power _ hw l).trans (hv _ _ (k.nn _ hw) (le_add_of_nonneg_left (h.nn _ hw))))

theorem Floor.mul (h : Floor d c g) (k : Floor e a j) :
    Floor (d+e) (c*a) (fun x => g x*j x) := by
  have he (w : Weights n) :
      raw (d+e) (fun x => g x*j x) w = raw d g w * raw e j w := by
    simp only [raw,pow_add];ring
  refine ⟨mul_pos h.pos k.pos,fun w hw => by rw [he]; exact mul_nonneg (h.nn _ hw) (k.nn _ hw),?_⟩
  intro w hw l
  rw [he,he,mul_div_mul_comm,mul_pow]
  refine (mul_le_mul (h.power _ hw l) (k.power _ hw l) (k.nn _ (hw.raisedW _))
    ((h.nn _ (hw.raisedW _)).trans (h.power _ hw l))).trans_eq ?_
  ring

theorem Floor.pow (h : Floor d c g) (k : ℕ) :
    Floor (k*d) (c^k) (fun x => (g x)^k) := by
  induction k with
  | zero => simpa using Floor.const (n:=n) one_pos
  | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h

theorem Floor.div (h : Floor d c g) (ha : 0 < a) :
    Floor d (c/a) (fun x => g x/a) := by
  simpa only [div_eq_mul_inv,Nat.add_zero] using h.mul (Floor.const (inv_pos.mpr ha))

theorem Floor.unscale (ha : 0 < a) (h : Floor d c (fun x => a*g x)) : Floor d (c/a) g :=
  (h.div ha).congr fun _ _ => by field_simp

theorem Floor.sum {ι : Type} (s : Finset ι) {u : ι → Point n → ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, Floor d c (u i)) : Floor d c (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Floor.zero n d hc
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Floor.prod {ι : Type} (s : Finset ι) {u : ι → Point n → ℝ}
    (h : ∀ i ∈ s, Floor 1 c (u i)) :
    Floor s.card (c^s.card) (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Floor.const (n:=n) one_pos
  | insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,pow_succ']
    rw [Nat.add_comm]
    exact (h i (Finset.mem_insert_self i _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end
end QFT.Slopes
end
