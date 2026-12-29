/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The counterterm at the external vertex is a factor

A graph with a counterterm at the external vertex has the value of the graph without it, times the
coefficient of the counterterm. For graphs with at least one photon, `loopSum_eq_sum_coreSum`
expresses the sum at each order as the corresponding coefficient of `1 + δ₁` times the series
for graphs with an ordinary external vertex.
At order zero the charge tree contributes one and the loop sum vanishes.
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open MeasureTheory
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The sum over the words with counterterms of total order `k` whose external vertex carries no
counterterm. -/
def coreSum (P : Params) (D : Ct) (q : Projection) (k : ℕ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 k, ∑ u ∈ representatives true l,
    (((contactsOfOrder u.sites.length (k - l)).filter (isCore u)).map (entryValue P D q 1 u)).sum

/-! ### The lists of counterterms -/

/-- The counterterms `r` with the counterterm `v` at the vertex `c` in place of the one there. -/
private def withCounterterm (c v : ℕ) (r : Contacts) : Contacts := r.modify c fun t => (v, t.2)

private theorem contactsAt_withCounterterm {c v : ℕ} {r : Contacts} (hc : c < r.length) (i : ℕ) :
    contactsAt (withCounterterm c v r) i =
      if i = c then (v, (contactsAt r c).2) else contactsAt r i := by
  unfold contactsAt withCounterterm
  rw [List.getElem?_modify]
  by_cases h : i = c
  · subst h
    simp [List.getElem?_eq_getElem hc]
  · simp [h, Ne.symm h]

/-- The counterterms on `m` vertices form a list of length `m`. -/
private theorem length_of_mem_contactsOfOrder {m d : ℕ} {r : Contacts}
    (hr : r ∈ contactsOfOrder m d) :
    r.length = m := by
  induction m using Nat.twoStepInduction generalizing d r with
  | zero => by_cases h : d = 0 <;> simp_all [contactsOfOrder]
  | one => simpa [contactsOfOrder] using congrArg List.length (List.mem_singleton.mp hr)
  | more m _ ih =>
    rw [contactsOfOrder] at hr
    obtain ⟨t, _, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hr
    simp [ih ht]

/-- The sum over a concatenation of lists. -/
theorem sum_map_flatMap {A B : Type} (l : List A) (f : A → List B) (g : B → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-- The sum over a filtered list. -/
theorem sum_map_filter {A : Type} (l : List A) (p : A → Bool) (g : A → ℂ) :
    ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

/-- The sum of `g` over the counterterms of total order `d` on `m` vertices. -/
private def contactSum (m d : ℕ) (g : Contacts → ℂ) : ℂ := ((contactsOfOrder m d).map g).sum

private theorem contactSum_succ (m d : ℕ) (g : Contacts → ℂ) :
    contactSum (m + 2) d g = ∑ v ∈ Finset.range (d + 1), ∑ L ∈ lineContacts.toFinset,
      if v + L.sum ≤ d then contactSum (m + 1) (d - (v + L.sum)) fun r => g ((v, L) :: r)
      else 0 := by
  unfold contactSum
  rw [contactsOfOrder, sum_map_flatMap, siteContactsUpTo, sum_map_filter, sum_map_flatMap,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [List.map_map, List.sum_toFinset _ (by decide)]
  simp only [Function.comp_def, List.map_map, decide_eq_true_eq]

private theorem contactSum_zero (m d : ℕ) : contactSum m d (fun _ => 0) = 0 := by
  simp [contactSum]

/-- A sum over a smaller range, written over the larger one. -/
private theorem sum_range_of_le {e d : ℕ} (h : e ≤ d) (f : ℕ → ℂ) :
    ∑ v ∈ Finset.range (e + 1), f v = ∑ v ∈ Finset.range (d + 1), if v ≤ e then f v else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **The sum over all counterterms, sorted by the counterterm at the vertex `c`.** -/
private theorem contactSum_eq (g : Contacts → ℂ) {m c : ℕ} (hc : c < m) (d : ℕ) :
    contactSum m d g = ∑ v ∈ Finset.range (d + 1), contactSum m (d - v) fun r =>
      if (contactsAt r c).1 = 0 then g (withCounterterm c v r) else 0 := by
  induction m using Nat.twoStepInduction generalizing c d g with
  | zero => omega
  | one =>
    obtain rfl : c = 0 := by omega
    rw [Finset.sum_eq_single_of_mem d (by simp)]
    · simp [contactSum, contactsOfOrder, contactsAt, withCounterterm]
    · intro v hv hne
      have h : d - v ≠ 0 := by have := Finset.mem_range.mp hv; omega
      simp [contactSum, contactsOfOrder, contactsAt, h]
  | more m _ ih =>
    rw [contactSum_succ]
    cases c with
    | zero =>
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv : v ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      rw [contactSum_succ]
      refine Eq.symm ((Finset.sum_eq_single_of_mem 0 (by simp) fun w _ hw => ?_).trans ?_)
      · refine Finset.sum_eq_zero fun L _ => ?_
        have h (r : Contacts) : (contactsAt ((w, L) :: r) 0).1 ≠ 0 := hw
        simp only [h, ite_false, contactSum_zero, ite_self]
      · refine Finset.sum_congr rfl fun L _ => ?_
        have h : 0 + L.sum ≤ d - v ↔ v + L.sum ≤ d := by omega
        simp only [h, show d - v - (0 + L.sum) = d - (v + L.sum) by omega]
        rfl
    | succ c =>
      have hterm (v w : ℕ) (L : List ℕ) (e : ℕ) :
          (contactSum (m + 1) e fun r => if (contactsAt ((w, L) :: r) (c + 1)).1 = 0 then
            g (withCounterterm (c + 1) v ((w, L) :: r)) else 0) =
          contactSum (m + 1) e fun r => if (contactsAt r c).1 = 0 then
            g ((w, L) :: withCounterterm c v r) else 0 := rfl
      have hleft (w : ℕ) (L : List ℕ) :
          (if w + L.sum ≤ d then contactSum (m + 1) (d - (w + L.sum)) fun r => g ((w, L) :: r)
            else 0) = ∑ v ∈ Finset.range (d + 1), if w + L.sum + v ≤ d then
              contactSum (m + 1) (d - (w + L.sum + v)) fun r => if (contactsAt r c).1 = 0 then
                g ((w, L) :: withCounterterm c v r) else 0 else 0 := by
        split
        · next h =>
          rw [ih _ (Nat.lt_of_succ_lt_succ hc), sum_range_of_le (Nat.sub_le d (w + L.sum))]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Nat.sub_sub]
          exact if_congr (by omega) rfl rfl
        · next h => exact (Finset.sum_eq_zero fun v _ => ite_eq_right (by omega)).symm
      simp only [hleft]
      simp_rw [Finset.sum_comm (s := lineContacts.toFinset)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv : v ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      rw [contactSum_succ, sum_range_of_le (Nat.sub_le d v)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hterm]
      split
      · refine Finset.sum_congr rfl fun L _ => ?_
        rw [show d - (w + L.sum + v) = d - v - (w + L.sum) by omega]
        exact if_congr (by omega) rfl rfl
      · exact Finset.sum_eq_zero fun L _ => ite_eq_right (by omega)

/-! ### The value of a graph -/

private theorem prod_map_smul {A : Type} (s : A → ℂ) (f : A → SeCtDual) (l : List A) :
    (l.map fun i => s i • f i).prod = (l.map s).prod • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- The factors at the vertices come out of the product along the line. -/
private theorem lineMatrix_mul (u : PlacedWord) (z : ℝ) (ξ : Photon → Reference.ComplexMomentum)
    (s V : ℕ → ℂ) (Y : LineFactor) :
    lineMatrix u z ξ (fun i => s i * V i) Y =
      fun b μ => (∏ i : Fin u.sites.length, s i) • lineMatrix u z ξ V Y b μ := by
  funext b μ
  unfold lineMatrix
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm (∏ i : Fin u.sites.length, s i)]
  congr 1
  have hs : (∏ i : Fin u.sites.length, s i) =
      ((List.finRange u.sites.length).reverse.map fun i : Fin u.sites.length => s i).prod := by
    rw [List.map_reverse, List.prod_reverse, ← List.ofFn_eq_map, List.prod_ofFn]
  rw [hs]
  simp only [List.ofFn_eq_map, ← List.map_reverse]
  rw [← prod_map_smul]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [mul_smul, TrivSqZeroExt.inl_smul]
  split
  · rfl
  · rw [mul_smul_comm]

private theorem projection_smul (q : Projection) (s : ℂ) (A : Fin 3 → Fin 4 → SeCtDual) :
    projection q (fun b μ => s • A b μ) = s * projection q A := by
  unfold projection
  split
  · simpa only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul] using
      QED.ChainProof.SetECtNumLink.seCovPauliValue_smul s
        (fun μ => (A 0 μ).fst) (fun b μ => (A b μ).snd)
  · simp only [TrivSqZeroExt.fst_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mul_div_assoc']

/-- **A counterterm at the external vertex is a factor.** -/
private theorem entryValue_withCounterterm (P : Params) (D : Ct) (q : Projection) (z : ℝ)
    {u : PlacedWord} {r : Contacts} (hr : r.length = u.sites.length)
    (hc : u.cut < u.sites.length) (h0 : (contactsAt r u.cut).1 = 0) (v : ℕ) :
    entryValue P D q z u (withCounterterm u.cut v r) =
      vertexSeries D v * entryValue P D q z u r := by
  have hat := contactsAt_withCounterterm (v := v) (hr ▸ hc)
  have hline : dressedLine D (withCounterterm u.cut v r) = dressedLine D r := by
    funext i p c b
    unfold dressedLine
    rw [hat]
    split
    · next h => rw [h]
    · rfl
  have hone : vertexSeries D 0 = 1 := by simp [vertexSeries, unitCoefficients, countertermCoeff]
  have hvertex : (fun i => vertexSeries D (contactsAt (withCounterterm u.cut v r) i).1) =
      fun i => (if i = u.cut then vertexSeries D v else 1) * vertexSeries D (contactsAt r i).1 := by
    funext i
    rw [hat]
    split
    · next h => rw [h, h0, hone, mul_one]
    · rw [one_mul]
  have hprod : (∏ i : Fin u.sites.length, if i.val = u.cut then vertexSeries D v else 1) =
      vertexSeries D v := by
    rw [Finset.prod_eq_single_of_mem ⟨u.cut, hc⟩ (Finset.mem_univ _)
      fun i _ hi => ite_eq_right fun h => hi (Fin.ext h)]
    exact ite_eq_left rfl
  unfold entryValue
  rw [← integral_const_mul]
  congr 1
  funext y
  unfold entryIntegrand entrySpinFactor
  rw [hline, hvertex, lineMatrix_mul u z _ (fun i => if i = u.cut then vertexSeries D v else 1),
    hprod, projection_smul]
  ring

/-- The external vertex is one of the vertices of the word. -/
theorem cut_lt_length_sites {u : PlacedWord} {l : ℕ} (hu : u ∈ representatives true l) :
    u.cut < u.sites.length := by
  obtain ⟨w, _, hu⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hu).1
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp
    (show p ∈ (Finset.Ico 1 (List.ofFn w).length).image some from hp)
  have := Finset.mem_Ico.mp hj
  simp only [PlacedWord.cut, PlacedWord.sites, Option.getD_some, markedWord,
    List.length_append, List.length_cons, List.length_map, List.length_take, List.length_drop]
  omega

/-- **The sum over graphs of order `n` with at least one photon** is the coefficient of order `n`
in the product of `1 + δ₁` and the series for those with an ordinary external vertex. -/
theorem loopSum_eq_sum_coreSum (P : Params) (D : Ct) {q : Projection} (hq : isVertex q = true)
    (n : ℕ) : loopSum P D q 1 n =
      ∑ v ∈ Finset.range (n + 1), vertexSeries D v * coreSum P D q (n - v) := by
  have hword (l : ℕ) (u : PlacedWord) (hu : u ∈ representatives true l) :
      ((contactsOfOrder u.sites.length (n - l)).map (entryValue P D q 1 u)).sum =
        ∑ v ∈ Finset.range (n - l + 1), vertexSeries D v *
          (((contactsOfOrder u.sites.length (n - l - v)).filter (isCore u)).map
            (entryValue P D q 1 u)).sum := by
    have hc := cut_lt_length_sites hu
    refine (contactSum_eq _ hc _).trans (Finset.sum_congr rfl fun v _ => ?_)
    unfold contactSum
    rw [sum_map_filter, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    by_cases h : (contactsAt r u.cut).1 = 0
    · simp only [h, isCore, beq_self_eq_true, ite_true]
      exact entryValue_withCounterterm P D q 1 (length_of_mem_contactsOfOrder hr) hc h v
    · simp [h, isCore]
  unfold loopSum
  rw [hq, Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl (hword l)]
  simp_rw [coreSum, Finset.mul_sum, Finset.sum_comm (t := Finset.range _)]
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun v => Finset.Icc 1 (n - v))
    fun l v => by simp only [Finset.mem_Icc, Finset.mem_range]; omega]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Nat.sub_right_comm]

end

end QED.FourLoop.GroupV.Link
