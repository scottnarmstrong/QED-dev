/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeEdge
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous polynomials specified by normalization on the positive orthant
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MvPolynomial
namespace QFT.Slopes
noncomputable section

variable {n d e : ℕ} {f g : Point n → ℂ}

abbrev Weights (n : ℕ) := Fin (n+1) → ℝ
abbrev Terms (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

def mass (w : Weights n) := ∑ i, w i
def Pos (w : Weights n) := ∀ i, 0 < w i
def point (w : Weights n) : Point n := fun j => w j.castSucc / mass w
def castW (w : Weights n) : Fin (n+1) → ℂ := fun j => w j

variable {w : Weights n}

theorem Pos.total (hw : Pos w) : 0 < mass w :=
  Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty

theorem Pos.coord (hw : Pos w) (i : Fin (n+1)) :
    simplexPoint (point w) i = w i / mass w := by
  induction i using Fin.lastCases with
  | last =>
    simp only [simplexPoint_last,point,← Finset.sum_div]
    have he : mass w = (∑ j : Fin n, w j.castSucc) + w (Fin.last n) :=
      Fin.sum_univ_castSucc _
    have := hw.total
    field_simp
    linarith
  | cast => rw [simplexPoint_castSucc];rfl

theorem Pos.inside (hw : Pos w) : point w ∈ inside n :=
  fun i => (hw.coord i).symm ▸ div_pos (hw i) hw.total

def Form (d : ℕ) (f : Point n → ℂ) :=
  ∃ p : Terms n, p.totalDegree ≤ d ∧
    ∀ w, Pos w → eval (castW w) p = (mass w:ℂ)^d * f (point w)

theorem Form.congr (hf : Form d f) (he : ∀ x ∈ inside n, f x = g x) : Form d g := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨p,hp,fun w hw => (h w hw).trans (by rw [he _ hw.inside])⟩

theorem Form.coord (i : Fin (n+1)) :
    Form 1 (fun x : Point n => (simplexPoint x i : ℂ)) := by
  refine ⟨X i,(totalDegree_X i).le,fun w hw => ?_⟩
  simp only [eval_X,castW,hw.coord,Complex.ofReal_div,pow_one,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw.total.ne')]

theorem Form.const (c : ℂ) : Form 0 (fun _ : Point n => c) := by
  refine ⟨C c,(totalDegree_C _).le,fun _ _ => ?_⟩
  simp

theorem Form.zero (n d : ℕ) : Form d (fun _ : Point n => 0) := by
  exact ⟨0,by simp,by simp⟩

theorem Form.add (hf : Form d f) (hg : Form d g) :
    Form d (fun x => f x + g x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  refine ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),fun w hw => ?_⟩
  rw [map_add,h _ hw,k _ hw,mul_add]

theorem Form.sub (hf : Form d f) (hg : Form d g) :
    Form d (fun x => f x - g x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  refine ⟨p-q,(totalDegree_sub _ _).trans (max_le hp hq),fun w hw => ?_⟩
  rw [map_sub,h _ hw,k _ hw,mul_sub]

theorem Form.mul (hf : Form d f) (hg : Form e g) :
    Form (d+e) (fun x => f x * g x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  refine ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),fun w hw => ?_⟩
  rw [map_mul,h _ hw,k _ hw,pow_add]
  ring

theorem Form.left (hf : Form d f) (c : ℂ) : Form d (fun x => c * f x) := by
  simpa only [Nat.zero_add] using (Form.const c).mul hf

theorem Form.right (hf : Form d f) (c : ℂ) : Form d (fun x => f x*c) :=
  hf.mul (Form.const c)

theorem Form.pow (hf : Form d f) (m : ℕ) : Form (m*d) (fun x => f x^m) := by
  obtain ⟨p,hp,h⟩ := hf
  refine ⟨p^m,(totalDegree_pow _ _).trans (Nat.mul_le_mul_left m hp),fun w hw => ?_⟩
  rw [map_pow,h _ hw,mul_pow,←pow_mul,Nat.mul_comm]

theorem Form.sum {ι : Type} (s : Finset ι) {u : ι → Point n → ℂ}
    (h : ∀ i ∈ s, Form d (u i)) : Form d (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Form.zero n d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Form.prod {ι : Type} (s : Finset ι) {u : ι → Point n → ℂ} {q : ι → ℕ}
    (h : ∀ i ∈ s, Form (q i) (u i)) :
    Form (∑ i ∈ s, q i) (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Form.const (n:=n) 1)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end
end QFT.Slopes
end
