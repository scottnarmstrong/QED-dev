/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeForm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pull a multivariate degree bound onto polynomial paths
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open Polynomial
namespace QFT.Slopes
noncomputable section

variable {n d e : ℕ} {f g : ℝ → ℂ}

theorem OnSegment.congr (hf : OnSegment d f)
    (h : ∀ t : ℝ, |t| ≤ 1 → f t = g t) : OnSegment d g := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp,fun t ht => (h t ht).symm.trans (he _ ht)⟩

theorem OnSegment.mono (hf : OnSegment d f) (h : d ≤ e) : OnSegment e f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans h,he⟩

theorem OnSegment.const (c : ℂ) : OnSegment 0 (fun _ => c) :=
  ⟨C c,by simp,by simp⟩

theorem OnSegment.add (hf : OnSegment d f) (hg : OnSegment d g) :
    OnSegment d (fun t => f t + g t) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),
    fun t ht => by simp only [eval_add,h _ ht,k _ ht]⟩

theorem OnSegment.mul (hf : OnSegment d f) (hg : OnSegment e g) :
    OnSegment (d+e) (fun t => f t * g t) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t ht => by simp only [eval_mul,h _ ht,k _ ht]⟩

theorem OnSegment.left (hf : OnSegment d f) (c : ℂ) :
    OnSegment d (fun t => c*f t) := by simpa using (OnSegment.const c).mul hf

theorem OnSegment.pow (hf : OnSegment d f) (m : ℕ) :
    OnSegment (m*d) (fun t => (f t)^m) := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨p^m,natDegree_pow_le.trans (Nat.mul_le_mul_left m hp),
    fun t ht => by simp only [eval_pow,h _ ht]⟩

theorem OnSegment.sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, OnSegment d (u i)) : OnSegment d (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((OnSegment.const 0).mono (Nat.zero_le d))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem OnSegment.prod {ι : Type} (s : Finset ι) {u : ι → ℝ → ℂ} {q : ι → ℕ}
    (h : ∀ i ∈ s, OnSegment (q i) (u i)) :
    OnSegment (∑ i ∈ s, q i) (fun t => ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OnSegment.const 1
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem OnSegment.evaluate {ι : Type} {p : MvPolynomial ι ℂ} (hp : p.totalDegree ≤ d)
    {u : ℝ → ι → ℂ} (h : ∀ i, OnSegment e (fun t => u t i)) :
    OnSegment (d*e) (fun t => MvPolynomial.eval (u t) p) := by
  conv => rhs;ext t;rw [p.as_sum]
  simp only [MvPolynomial.eval_sum,MvPolynomial.eval_monomial,Finsupp.prod]
  apply OnSegment.sum
  intro a ha
  have hD : ∑ i ∈ a.support, a i * e ≤ d * e := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree ha).trans hp)
  exact (((OnSegment.prod a.support (q:=fun i => a i * e)
    (fun i _ => (h i).pow (a i))).left _)).mono hD

theorem arc_form (x y : Point n) (s : ℝ) (i : Fin (n+1)) :
    OnSegment 1 (fun t => (simplexPoint (arc x y s t) i:ℂ)) := by
  have ht : OnSegment 1 (fun t => (t:ℂ)) := ⟨X,by simp,by simp⟩
  have hv := ((OnSegment.const (simplexPoint x i)).mono (Nat.zero_le 1)).add
    (ht.left (((simplexPoint y i - simplexPoint x i)/s:ℝ):ℂ))
  refine hv.congr fun t _ => ?_
  rw [arc_coord]
  push_cast
  ring

end
end QFT.Slopes
end
