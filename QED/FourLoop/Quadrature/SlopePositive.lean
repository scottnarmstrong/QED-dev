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
# Algebra of nonnegative forms
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
namespace QFT.Slopes
noncomputable section

variable {n d e : ℕ} {g j : Point n → ℝ}

structure Positive (d : ℕ) (g : Point n → ℝ) : Prop where
  poly : RForm d g
  nn : ∀ x ∈ inside n, 0 ≤ g x
  grows : Grows d g

theorem Positive.const {c : ℝ} (hc : 0 ≤ c) : Positive 0 (fun _ : Point n => c) :=
  ⟨Form.const _,fun _ _ => hc,by simp [Grows,raw]⟩

theorem Positive.coord (i : Fin (n+1)) :
    Positive 1 (fun x : Point n => simplexPoint x i) := by
  refine ⟨Form.coord i,fun _ hx => (hx i).le,?_⟩
  intro w hw v hv b _ h
  simp only [raw,pow_one,hv.coord,hw.coord,mul_div_cancel₀ _ hv.total.ne',
    mul_div_cancel₀ _ hw.total.ne']
  exact h i

theorem Positive.zero (n d : ℕ) : Positive d (fun _ : Point n => 0) :=
  ⟨by simpa [RForm] using Form.zero n d,fun _ _ => le_rfl,by simp [Grows,raw]⟩

theorem Positive.congr (hg : Positive d g) (h : ∀ x ∈ inside n, g x = j x) :
    Positive d j := by
  refine ⟨Form.congr hg.poly (fun x hx => by simp only [h x hx]),fun x hx => ?_,?_⟩
  · exact (hg.nn x hx).trans_eq (h x hx)
  · intro w hw v hv b hb hl
    have hh := hg.grows _ hw _ hv _ hb hl
    simpa only [raw,h _ hw.inside,h _ hv.inside] using hh

theorem Positive.add (hg : Positive d g) (hj : Positive d j) :
    Positive d (fun x => g x+j x) := by
  refine ⟨?_,fun _ hx => add_nonneg (hg.nn _ hx) (hj.nn _ hx),?_⟩
  · simpa only [RForm,Complex.ofReal_add] using Form.add hg.poly hj.poly
  intro w hw v hv b hb h
  simpa only [raw,mul_add] using add_le_add (hg.grows _ hw _ hv _ hb h) (hj.grows _ hw _ hv _ hb h)

theorem Positive.mul (hg : Positive d g) (hj : Positive e j) :
    Positive (d+e) (fun x => g x*j x) := by
  refine ⟨?_,fun _ hx => mul_nonneg (hg.nn _ hx) (hj.nn _ hx),?_⟩
  · simpa only [RForm,Complex.ofReal_mul] using Form.mul hg.poly hj.poly
  intro w hw v hv b hb h
  have hh := mul_le_mul (hg.grows _ hw _ hv _ hb h) (hj.grows _ hw _ hv _ hb h)
    (mul_nonneg (pow_nonneg hv.total.le _) (hj.nn _ hv.inside))
    (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _)
      (mul_nonneg (pow_nonneg hw.total.le _) (hg.nn _ hw.inside)))
  simp only [raw,pow_add] at hh ⊢
  convert hh using 1 <;> ring

theorem Positive.right (hg : Positive d g) {c : ℝ} (hc : 0 ≤ c) :
    Positive d (fun x => g x*c) := hg.mul (Positive.const hc)

theorem Positive.sum {ι : Type} (s : Finset ι) {u : ι → Point n → ℝ}
    (h : ∀ i ∈ s, Positive d (u i)) : Positive d (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Positive.zero n d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Positive.prod {ι : Type} (s : Finset ι) {u : ι → Point n → ℝ}
    (h : ∀ i ∈ s, Positive 1 (u i)) :
    Positive s.card (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Positive.const (n:=n) zero_le_one)
  | insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi]
    rw [add_comm]
    exact (h i (Finset.mem_insert_self i _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Positive.unscale {c : ℝ} (hc : 0 < c)
    (h : Positive d (fun x => c * g x)) : Positive d g :=
  (h.right (inv_pos.mpr hc).le).congr fun x _ => by field_simp

end
end QFT.Slopes
end
