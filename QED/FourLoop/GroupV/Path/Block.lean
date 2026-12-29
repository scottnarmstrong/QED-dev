/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Base
public import QED.Algebra.RatCert.Table

/-!
# One block of labels: the two tests and the true relations

The elimination test shows that the relations determine the unknown labels, and the replay test
shows that the stored values satisfy the same relations. Hence the stored values are the true ones.
-/

@[expose] public section

open Filter Topology QED.DimReg
open QED.Algebra.RowCert (Pol2 Poly ev px py)

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert (eval_append)
open QED.Algebra.RatCert.Elim (Rel coeff pt test test_sound P)
open QED.Algebra.RatCert.Replay (PackParams Label Relation checkRelation tableValue
    checkRelation_tableValue ShortPoly.eval_poly)

/-- The coefficient of the label `j` in a relation, as one polynomial. -/
def rowPoly (r : Rel) (j : ℕ) : Poly := r.flatMap fun u => if u.1 = j then u.2 else []

/-- The value of the coefficient of a label in a relation. -/
theorem eval_rowPoly {K : Type*} [CommRing K] (x y : K) (j : ℕ) : ∀ r : Rel,
    Poly.eval x y (rowPoly r j) = coeff x y r j
  | [] => by simp [rowPoly, coeff, Poly.eval]
  | u :: r => by
    have h : rowPoly (u :: r) j = (if u.1 = j then u.2 else []) ++ rowPoly r j := rfl
    rw [h, eval_append, eval_rowPoly x y j r, coeff, coeff, List.map_cons, List.sum_cons]
    congr 1
    split_ifs
    · rfl
    · simp [Poly.eval]

/-- A relation as a sum over the first `n` labels and the other terms. -/
theorem sum_rel {K : Type*} [CommRing K] (x y : K) (n : ℕ) (f : ℕ → K) : ∀ r : Rel,
    (∀ u ∈ r, n ≤ u.1 → f u.1 = 0) →
    (r.map fun u => Poly.eval x y u.2 * f u.1).sum = ∑ j : Fin n, coeff x y r j * f j
  | [], _ => by simp [coeff]
  | u :: r, h => by
    have h1 (j : ℕ) : coeff x y (u :: r) j = (if u.1 = j then Poly.eval x y u.2 else 0) +
        coeff x y r j := by
      rw [coeff, coeff, List.map_cons, List.sum_cons]
    rw [List.map_cons, List.sum_cons, sum_rel x y n f r fun v hv => h v (List.mem_cons_of_mem _ hv)]
    simp only [h1, add_mul, Finset.sum_add_distrib]
    congr 1
    by_cases hu : u.1 < n
    · rw [Finset.sum_eq_single (⟨u.1, hu⟩ : Fin n)]
      · simp
      · intro b _ hb
        rw [ite_eq_right (fun h => hb (Fin.ext h.symm)), zero_mul]
      · simp
    · rw [h u List.mem_cons_self (not_lt.1 hu), mul_zero, Finset.sum_eq_zero fun j _ => ?_]
      rw [ite_eq_right (fun h : u.1 = (j : ℕ) => hu (h.trans_lt j.2)), zero_mul]

/-- A sum of products with a difference. -/
theorem sum_map_mul_sub (c : ℕ × Poly → ℂ) (f g : ℕ → ℂ) (r : Rel) :
    (r.map fun u => c u * (f u.1 - g u.1)).sum = (r.map fun u => c u * f u.1).sum -
      (r.map fun u => c u * g u.1).sum := by
  induction r with
  | nil => simp
  | cons u r ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **One block of labels.** `st` are the relations with the operations of the elimination; the
unknown labels have the numbers `f id` below `n`. `val i` is the true value of the label `i`, `Tb i`
its entry in the table. If the relations are true for the integrals (`htrue`) and the table is right
for the other labels of the relations (`hlow`), then it is right for all unknown labels. -/
theorem block_right {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    -- the tests
    {dz de : ℕ} {p : ℕ → PackParams} {a b n : ℕ} {f : ℕ → ℕ} {st : List (Relation × List ℕ)}
    (hel : test a b n (st.map fun x => (x.1.rel f, x.2)) = true) (hok : ∀ x ∈ st, checkRelation dz
        de p x.1 = true)
    {Tb : ℕ → Label} (htb : ∀ x ∈ st, ∀ u ∈ x.1.list, Tb (f u.2.2.id) = u.2.2)
    -- the values
    (G : ℕ) (I : ℕ → ℕ → ℝ → ℝ → ℂ) (val : ℕ → ℝ → ℝ → ℂ)
    (htrue : ∀ x ∈ st, Gen l fun d z => ((x.1.rel f).map fun u => pv u.2 d z * val u.1 d z).sum = 0)
    (hlow : ∀ x ∈ st, ∀ u ∈ x.1.rel f, n ≤ u.1 → Gen l fun d z =>
      val u.1 d z = tableValue p G (I · · d z) z ((d : ℂ) - 4) (Tb u.1)) :
    ∀ i < n, Gen l fun d z => val i d z = tableValue p G (I · · d z) z ((d : ℂ) - 4) (Tb i) := by
  obtain ⟨hn, hdet⟩ := test_sound hel
  rw [List.length_map] at hn
  subst hn
  set w : ℕ → ℝ → ℝ → ℂ := fun i d z => val i d z - tableValue p G (I · · d z) z ((d : ℂ) - 4)
      (Tb i) with hw
  have h1 := gen_unique hl h4 (fun i j : Fin st.length => rowPoly ((st[i.1]).1.rel f) j) (m := P)
    (x := pt a) (y := pt b) ?_ (fun j d z => w j d z) ?_
  · exact fun i hi => h1.mono fun d z h => sub_eq_zero.1 (h ⟨i, hi⟩)
  · simp only [eval_rowPoly]
    simpa only [List.getElem_map] using hdet
  · refine gen_fin fun i => ?_
    have hi : st[i.1] ∈ st := List.getElem_mem _
    refine ((htrue _ hi).and (gen_list ((st[i.1]).1.rel f) fun u hu =>
      (show Gen l fun d z => st.length ≤ u.1 → w u.1 d z = 0 from ?_))).mono fun d z h => ?_
    · by_cases h2 : st.length ≤ u.1
      · exact (hlow _ hi u hu h2).mono fun d z h _ => sub_eq_zero.2 h
      · exact gen_true fun d z h => absurd h h2
    · simp only [pv, eval_rowPoly]
      rw [← sum_rel (z : ℂ) ((d : ℂ) - 4) st.length (fun j => w j d z) _ h.2]
      have h3 := checkRelation_tableValue (hok _ hi) G (I · · d z) z ((d : ℂ) - 4)
      have h5 : (((st[i.1]).1.rel f).map fun u => Poly.eval (z : ℂ) ((d : ℂ) - 4) u.2 *
          tableValue p G (I · · d z) z ((d : ℂ) - 4) (Tb u.1)).sum = 0 := by
        rw [← h3, Relation.rel, List.map_map]
        refine congrArg _ (List.map_congr_left fun u hu => ?_)
        simp only [Function.comp_apply, ShortPoly.eval_poly, htb _ hi u hu]
      have h6 := h.1
      simp only [pv] at h6
      have h7 := sum_map_mul_sub (fun u => Poly.eval (z : ℂ) ((d : ℂ) - 4) u.2) (fun j => val j d z)
        (fun j => tableValue p G (I · · d z) z ((d : ℂ) - 4) (Tb j)) ((st[i.1]).1.rel f)
      rw [h6, h5, sub_zero] at h7
      exact h7

end QED.FourLoop.GroupV.Path

end
