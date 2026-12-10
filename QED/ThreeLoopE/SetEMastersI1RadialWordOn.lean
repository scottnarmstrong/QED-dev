/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialWord
public import QED.ThreeLoopE.SetEMastersI1RadialFraction

/-!
# Finite expansions in radial words

The local word expansion is stable under addition, rational scale factors
and the product of two logarithmic expansions. The latter uses the
shuffle identity for two single letters.
-/

public section

open Set Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

/-- A function has a finite rational word expansion of bounded length on a domain. -/
@[expose] def i1RadialWordOn (S : Finset ℝ) (D : Set ℝ) (b : ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ W : List I1RadialWord, (∀ w ∈ W, w.letters.length ≤ m ∧ ∀ r ∈ w.letters, r ∈ S) ∧
    D.EqOn f (i1RadialWordSum S b W)

namespace i1RadialWordOn

variable {S : Finset ℝ} {D : Set ℝ} {b : ℝ} {m n : ℕ} {f g : ℝ → ℝ}

/-- Substitute an equal function on the domain. -/
theorem congr (hf : i1RadialWordOn S D b m f) (h : D.EqOn f g) : i1RadialWordOn S D b m g := by
  obtain ⟨W,hw,he⟩ := hf
  exact ⟨W,hw,h.symm.trans he⟩

/-- Increase the bound on word length. -/
theorem weaken (hf : i1RadialWordOn S D b m f) (h : m ≤ n) : i1RadialWordOn S D b n f := by
  obtain ⟨W,hw,he⟩ := hf
  exact ⟨W,fun w hw' => ⟨(hw w hw').1.trans h,(hw w hw').2⟩,he⟩

/-- One normalized word with letters in the alphabet. -/
theorem word (w : List ℝ) (hn : w.length ≤ m) (hw : ∀ a ∈ w, a ∈ S) :
    i1RadialWordOn S D b m (i1RadialHyperlog b w) := by
  refine ⟨[⟨1,fun _ => 0,w⟩],?_,fun t _ => ?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨hn,hw⟩
  · simp [i1RadialWordSum, i1RadialWordEval]

/-- A rational function uses only the empty word. -/
theorem rational (hf : i1RadialRationalOn S D f) : i1RadialWordOn S D b m f := by
  obtain ⟨P,n,e⟩ := hf
  refine ⟨[⟨P,n,[]⟩], by simp, fun t ht => ?_⟩
  simpa only [i1RadialWordSum, i1RadialWordEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, i1RadialHyperlog, mul_one] using e ht

/-- Add two finite expansions without increasing the word length. -/
theorem add (hf : i1RadialWordOn S D b m f) (hg : i1RadialWordOn S D b m g) :
    i1RadialWordOn S D b m (fun x => f x+g x) := by
  obtain ⟨A,hA,eA⟩ := hf
  obtain ⟨B,hB,eB⟩ := hg
  refine ⟨A++B,fun w hw => (List.mem_append.mp hw).elim (hA w) (hB w), fun t ht => ?_⟩
  dsimp only
  rw [eA ht,eB ht,i1RadialWordSum_append]

/-- Negate by changing only the rational numerators. -/
theorem neg (hf : i1RadialWordOn S D b m f) :
    i1RadialWordOn S D b m (fun x => -f x) := by
  obtain ⟨A,hA,eA⟩ := hf
  refine ⟨A.map i1RadialWordNeg, ?_, fun t ht => ?_⟩
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact hA a ha
  · dsimp only
    rw [eA ht,i1RadialWordSum_neg]

/-- Subtract two finite word expansions. -/
theorem sub (hf : i1RadialWordOn S D b m f) (hg : i1RadialWordOn S D b m g) :
    i1RadialWordOn S D b m (fun x => f x-g x) :=
  (hf.add hg.neg).congr (fun _ _ => (sub_eq_add_neg ..).symm)

/-- Sum finitely many expansions. -/
theorem sum {ι : Type*} (T : Finset ι) (G : ι → ℝ → ℝ)
    (h : ∀ i ∈ T, i1RadialWordOn S D b m (G i)) :
    i1RadialWordOn S D b m (fun x => ∑ i ∈ T, G i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      rational (S := S) (D := D) (b := b) (m := m) (i1RadialRationalOn.constant 0)
  | insert j T hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Multiplication by a rational coefficient does not increase word length. -/
theorem rational_mul (hf : i1RadialRationalOn S D f) (hg : i1RadialWordOn S D b m g) :
    i1RadialWordOn S D b m (fun x => f x*g x) := by
  obtain ⟨P,n,e⟩ := hf
  obtain ⟨W,hW,eW⟩ := hg
  let scale (w : I1RadialWord) : I1RadialWord :=
    ⟨P*w.numerator,fun r => n r+w.order r,w.letters⟩
  refine ⟨W.map scale,?_,fun t ht => ?_⟩
  · intro w hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    exact hW j hj
  · dsimp only
    rw [e ht,eW ht]
    have hScale (w : I1RadialWord) :
        i1RadialWordEval S b (scale w) t =
          (P.eval t/∏ r ∈ S, (t-r)^n r) * i1RadialWordEval S b w t := by
      simp only [i1RadialWordEval, scale, eval_mul, pow_add, Finset.prod_mul_distrib,
        ← div_mul_div_comm, mul_assoc]
    clear hW eW
    induction W with
    | nil => simp [i1RadialWordSum]
    | cons w W ih =>
      rw [List.map_cons, i1RadialWordSum_cons, i1RadialWordSum_cons, hScale, ← ih, mul_add]

/-- Multiply only the scalar coefficients by a constant. -/
theorem const_mul (c : ℝ) (hg : i1RadialWordOn S D b m g) :
    i1RadialWordOn S D b m (fun x => c*g x) :=
  rational_mul (i1RadialRationalOn.constant c) hg

private theorem i1RadialWordEval_rational (w : I1RadialWord) :
    i1RadialRationalOn S D (fun t => w.numerator.eval t / ∏ r ∈ S, (t-r)^w.order r) :=
  ⟨w.numerator,w.order,fun _ _ => rfl⟩

private theorem i1RadialHyperlog_short_prod {l u : ℝ} (hb : b ∈ Ioo l u)
    (hS : ∀ r ∈ S, r ∉ Ioo l u) (v w : List ℝ) (hv : v.length ≤ 1) (hw : w.length ≤ 1)
    (hva : ∀ r ∈ v, r ∈ S) (hwa : ∀ r ∈ w, r ∈ S) :
    i1RadialWordOn S (Ioo l u) b 2
      (fun t => i1RadialHyperlog b v t * i1RadialHyperlog b w t) := by
  rcases v with _ | ⟨a,v⟩
  · exact (word w (hw.trans (by decide)) hwa).congr (fun t _ => by
      simp [i1RadialHyperlog])
  rcases w with _ | ⟨c,w⟩
  · exact (word (a::v) (hv.trans (by decide)) hva).congr (fun t _ => by
      simp [i1RadialHyperlog])
  have he : v = [] := by simpa using hv
  have he' : w = [] := by simpa using hw
  subst v w
  have ha := hva a (List.mem_singleton.mpr rfl)
  have hc := hwa c (List.mem_singleton.mpr rfl)
  have hab (p q : ℝ) (hp : p ∈ S) (hq : q ∈ S) :
      i1RadialWordOn S (Ioo l u) b 2 (i1RadialHyperlog b [p,q]) :=
    word _ (by simp) (fun r hr => (List.mem_cons.mp hr).elim
      (fun hh => hh ▸ hp) (fun hh => (List.mem_singleton.mp hh) ▸ hq))
  exact ((hab a c ha hc).add (hab c a hc ha)).congr (i1RadialHyperlog_shuffle hb (hS a ha)
    (hS c hc)).symm

/-- Products of two weight-one expansions use words of length at most two. -/
theorem mul_short {l u : ℝ} (hb : b ∈ Ioo l u) (hS : ∀ r ∈ S, r ∉ Ioo l u)
    (hf : i1RadialWordOn S (Ioo l u) b 1 f) (hg : i1RadialWordOn S (Ioo l u) b 1 g) :
    i1RadialWordOn S (Ioo l u) b 2 (fun t => f t*g t) := by
  obtain ⟨A,hA,eA⟩ := hf
  obtain ⟨B,hB,eB⟩ := hg
  have hProd (i : Fin A.length) (j : Fin B.length) :
      i1RadialWordOn S (Ioo l u) b 2
        (fun t => i1RadialWordEval S b A[i.1] t*i1RadialWordEval S b B[j.1] t) := by
    have hAi := hA A[i.1] (List.getElem_mem _)
    have hBj := hB B[j.1] (List.getElem_mem _)
    have h := i1RadialHyperlog_short_prod hb hS _ _ hAi.1 hBj.1 hAi.2 hBj.2
    exact (rational_mul ((i1RadialWordEval_rational A[i.1]).mul
      (i1RadialWordEval_rational B[j.1])) h).congr (fun t _ => by
        dsimp only [i1RadialWordEval]
        ring)
  refine (sum (S := S) (D := Ioo l u) (b := b) (m := 2)
    (Finset.univ : Finset (Fin A.length))
    (fun i t => ∑ j : Fin B.length, i1RadialWordEval S b A[i.1] t*i1RadialWordEval S b B[j.1] t)
    (fun i _ => sum Finset.univ _ fun j _ => hProd i j)).congr ?_
  intro t ht
  dsimp only
  rw [eA ht,eB ht]
  simp only [i1RadialWordSum, ← Fin.sum_univ_fun_getElem, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end i1RadialWordOn

end QED.ThreeLoopE
