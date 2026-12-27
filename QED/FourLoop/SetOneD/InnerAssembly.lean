/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerGroups
import QED.FourLoop.SetOneD.ElectronSumProof
import QED.FourLoop.SetOneD.InnerRatioIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The subtraction terms are the singular parts

`innerLink_of` obtains `InnerLink massRatio` from the subtraction terms in two groups: the 16 terms
in which every inner loop contains one photon, and the 17 terms with an inner loop that contains
both photons. Its hypotheses, which are proved in other files, are

* `TermForms`: the subtraction terms are weights times loops (`termForms`, InnerTermForms.lean);
* the terms of both groups are integrable over the electron parameters (`single_integrable`,
  InnerSingle.lean, and `both_integrable`, InnerBoth.lean);
* the sums of the two groups, with the multiplicities of the classes and both orders of the photons
  (`single_sum` and `both_sum` in the same files).

GroupTheoremFinal.lean puts them together (`innerLink`).

`inner_integral` writes the integral of all subtraction terms of a table as the sum of the integrals
of the terms, and `classSum_groups` collects them in the two groups.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-- The numbers of the subtraction terms of the tables are those of `subTerms`. -/
theorem inner_terms (i : Fin 8) : (inner (classTable i)).terms =
    ((List.range (subTerms i).length).map (· + 1)).map fun k => (classTable i).tm k := by
  fin_cases i <;> rfl

/-! ### The terms of one table -/

theorem second_continuous (W : Loop) : Continuous W.second := by
  have h := (curve_smooth (massRate W.word W.photon W.line)
    (pairsCoeff W.word W.table W.photon W.line)).continuous_iteratedDeriv 2 (by simp)
  exact (h.const_mul 8).const_mul _

theorem list_continuous (L : List (ℝ × Loop)) :
    Continuous fun z => (L.map fun W => W.1 * W.2.second z).sum := by
  induction L with
  | nil => exact continuous_const
  | cons W L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((second_continuous W.2).const_mul W.1).add ih

/-- The integrand of the piece of a subtraction term is integrable. -/
theorem term_interval {S : Data} {k : ℕ} {T : Term} (h : TermForm S k T)
    {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun u => (s - u) * ((only S k).dens 4 (nine p √u)).re) volume 0 s := by
  have hc : Continuous fun u => (s - u) * T.sum (fun W => W.second u) p :=
    (continuous_const.sub continuous_id).mul ((list_continuous _).const_mul _)
  refine (hc.intervalIntegrable 0 s).congr fun u hu => ?_
  rw [uIoc_of_le hs.le] at hu
  have h1 := h p hp √u (Real.sqrt_pos.mpr hu.1)
  rw [Real.sq_sqrt hu.1.le] at h1
  simp only [h1]

/-- The table with the terms with the numbers `K`. -/
def pick (S : Data) (K : List ℕ) : Data := { S with terms := K.map S.tm }

theorem pick_cons (S : Data) (k : ℕ) (K : List ℕ) (α : Fin 9 → ℝ) :
    ((pick S (k :: K)).dens 4 α).re = ((only S k).dens 4 α).re + ((pick S K).dens 4 α).re := by
  have e1 : (pick S (k :: K)).dens 4 α = (∏ i : Fin 9, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) *
      ((S.tm k :: K.map S.tm).map fun X => S.tval X 4 (ThmR.ext α)).sum := rfl
  have e2 : (only S k).dens 4 α = (∏ i : Fin 9, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) *
      ([S.tm k].map fun X => S.tval X 4 (ThmR.ext α)).sum := rfl
  have e3 : (pick S K).dens 4 α = (∏ i : Fin 9, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) *
      ((K.map S.tm).map fun X => S.tval X 4 (ThmR.ext α)).sum := rfl
  rw [e1, e2, e3, List.map_cons, List.sum_cons, List.map_singleton, List.sum_singleton, mul_add,
    Complex.add_re]

/-- The piece of several terms is the sum of the pieces. -/
theorem piece_pick {S : Data} {K : List ℕ} {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {s : ℝ}
    (h : ∀ k ∈ K, IntervalIntegrable (fun u => (s - u) * ((only S k).dens 4 (nine p √u)).re)
      volume 0 s) :
    IntervalIntegrable (fun u => (s - u) * ((pick S K).dens 4 (nine p √u)).re) volume 0 s ∧
      piece (pick S K) s p = (K.map fun k => piece (only S k) s p).sum := by
  induction K with
  | nil =>
    have e (α : Fin 9 → ℝ) : ((pick S []).dens 4 α).re = 0 := by
      have : (pick S []).dens 4 α = (∏ i : Fin 9, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) *
        (([] : List _).map fun X => S.tval X 4 (ThmR.ext α)).sum := rfl
      simp [this]
    simp [piece, e]
  | cons k K ih =>
    obtain ⟨i2, e2⟩ := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    have i1 := h k List.mem_cons_self
    simp only [pick_cons, mul_add]
    refine ⟨i1.add i2, ?_⟩
    rw [List.map_cons, List.sum_cons, ← e2, piece, piece, piece, ← add_div,
      ← intervalIntegral.integral_add i1 i2]
    simp only [pick_cons, mul_add]

/-- **The integral of all subtraction terms of a table** is the sum of the integrals of the
terms. -/
theorem inner_integral (hT : TermForms) (i : Fin 8) {t : ℝ × ℝ} (ht : t ∈ quadrant) {s : ℝ}
    (hs : 0 < s) (hI : ∀ k ∈ (List.range (subTerms i).length).map (· + 1),
      IntegrableOn (fun α => piece (only (classTable i) k) s (t, α)) (posT 6)) :
    pieceInt (inner (classTable i)) t s = (((List.range (subTerms i).length).map (· + 1)).map
      fun k => pieceInt (only (classTable i) k) t s).sum := by
  set K := (List.range (subTerms i).length).map (· + 1) with hK
  have hS : inner (classTable i) = pick (classTable i) K := by
    rw [pick, hK, ← inner_terms]
    rfl
  have e {α : Fin 6 → ℝ} (hα : α ∈ posT 6) : piece (inner (classTable i)) s (t, α) =
      (K.map fun k => piece (only (classTable i) k) s (t, α)).sum := by
    rw [hS]
    refine (piece_pick fun k hk => ?_).2
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact term_interval (hT i j (List.mem_range.mp hj)) ⟨ht, hα⟩ hs
  rw [pieceInt, setIntegral_congr_fun (measurableSet_posT 6) fun α hα => e hα]
  clear_value K
  clear hS e hK
  induction K with
  | nil => simp
  | cons k K ih =>
    simp only [List.map_cons, List.sum_cons]
    have i1 := hI k List.mem_cons_self
    have hI' := fun k hk => hI k (List.mem_cons_of_mem _ hk)
    have i2 : IntegrableOn (fun α => (K.map fun k =>
        piece (only (classTable i) k) s (t, α)).sum) (posT 6) := by
      clear ih i1 hI
      induction K with
      | nil => exact integrableOn_zero
      | cons k K ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hI' k List.mem_cons_self).add (ih fun k hk => hI' k (List.mem_cons_of_mem _ hk))
    rw [integral_add i1 i2, ih hI']
    rfl

/-! ### The assembly -/

/-- The sum over the classes of the integrals of all subtraction terms is the sum of the two
groups. -/
theorem classSum_groups (hT : TermForms) (hP : GroupIntegrable singleTerms)
    (hQ : GroupIntegrable bothTerms) {t : ℝ × ℝ} (ht : t ∈ quadrant) {s : ℝ}
    (hs : 0 < s) : classSum (fun S t => pieceInt (inner S) t s) t =
      groupSum singleTerms t s + groupSum bothTerms t s := by
  have hI (i : Fin 8) {u : ℝ × ℝ} (hu : u ∈ quadrant) :
      ∀ k ∈ (List.range (subTerms i).length).map (· + 1),
        IntegrableOn (fun α => piece (only (classTable i) k) s (u, α)) (posT 6) := fun k hk => by
    rcases List.mem_append.mp ((terms_split i).mem_iff.mpr hk) with h | h
    · exact hP i k h u hu s hs
    · exact hQ i k h u hu s hs
  have ht' : t.swap ∈ quadrant := ⟨ht.2, ht.1⟩
  rw [classSum, groupSum, groupSum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_integral hT i ht hs (hI i ht), inner_integral hT i ht' hs (hI i ht'), ← mul_add,
    ← List.sum_map_add, ← List.sum_append, ← List.map_append]
  congr 1
  exact ((terms_split i).map _).sum_eq.symm

/-- **The subtraction terms are the singular parts**, from the form of the terms and the sums of the
two groups. The four terms with two inner loops give the summand with `-(3 / 16)`. -/
theorem innerLink_of (hT : TermForms)
    (iS : GroupIntegrable singleTerms) (iB : GroupIntegrable bothTerms)
    (single : ∀ t ∈ quadrant, ∀ s, 0 < s → groupSum singleTerms t s =
      -(Copies.singular t.1 * Copies.onePart t.2 s + Copies.singular t.2 * Copies.onePart t.1 s) /
        2 + Copies.singular t.1 * Copies.singular t.2 * Copies.nonePart 2 s +
        Copies.singularTwo (fun _ => -(3 / 16)) t * Copies.nonePart 1 s)
    (both : ∀ t ∈ quadrant, ∀ s, 0 < s → groupSum bothTerms t s =
      Copies.singularTwo (fun r => tableRatio r + 3 / 16) t * Copies.nonePart 1 s) :
    InnerLink massRatio := by
  intro t ht s hs
  rw [classSum_groups hT iS iB ht hs, single t ht s hs, both t ht s hs]
  simp only [Copies.singularTwo, tableRatio_eq_massRatio (div_pos ht.1 ht.2)]
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
