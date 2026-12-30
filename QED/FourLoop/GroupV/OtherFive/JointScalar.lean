/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointTarget
import QED.FourLoop.GroupV.HostTargetSum
import QED.FourLoop.GroupV.SetLimit
import QED.FourLoop.GroupV.SetLimits
import QED.FourLoop.GroupV.SetTables
import QED.FourLoop.GroupV.SetsExist
import QED.FourLoop.GroupV.SetThree.Number

/-!
# An exact reduction independent of any differential system

The trace and Laurent checks alone give an equality with one real
scalar. A proof of the one scalar inequality suffices, whatever
representation is used to transport the row. The target argument
below is the one of `SetValue`, separated from its path hypotheses.
-/

open Finset Filter Topology
open QED.DimReg.GaussCert
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

open Word (labelValue sectorForm)

/-- One functional on the 857 functions. Only the 283 selected values at zero occur. -/
noncomputable def total (G : ℝ → Fin 857 → ℝ) (c : ℕ → ℕ → ℚ) : ℝ :=
  ∑ k ∈ range 283, (c k 0 : ℝ) * G 0 (shellSlot k)

/-- The only numerical estimate needed from any method of solving the path. -/
def ScalarBound (G : ℝ → Fin 857 → ℝ) (c : ℕ → ℕ → ℚ) (v ε : ℚ) : Prop :=
  |total G c - (196608 : ℚ) * v| ≤ ((196608 * ε : ℚ) : ℝ)

/-- All the reduction data except for any proof of a numerical estimate. -/
structure Reduced (D : Family 857) (c : ℕ → ℕ → ℚ) where
  num : ℕ → List ℤ
  traces : Traces num
  reduction : Reduction
  seam : reduction.Seam num D id c
  shell : Shell D id

namespace Reduced

variable {D : Family 857} {c : ℕ → ℕ → ℚ}

/-- The number in `SetData` is unused for the exact identity. -/
private noncomputable def target (H : Reduced D c) : SetData where
  s := 0
  val := Relations.val
  K := hostLabels
  num := H.num
  den := fun _ => [1]
  q := SetThree.targetFactor
  N := 196608
  I := range 283
  C k := c k 0
  n := 857
  loc := shellSlot
  G := D.value
  v := 0

/-- A coefficient of the target is its expansion up to the order `4`. -/
private theorem sub_polynomialOrder_isBigO (N : ℕ) (P : List ℤ) :
    (fun d : ℝ => Relations.ev P ((d : ℂ) - 4) / Relations.ev [1] ((d : ℂ) - 4) -
      laurentFrom N (polynomialOrder P) ((d : ℂ) - 4)) =O[toFour] fun d => ((d : ℂ) - 4) ^ 5 := by
  have hneg : ∀ n : ℤ, n < -((0 : ℕ) : ℤ) → polynomialOrder P n = 0 := fun n hn => by
    rw [polynomialOrder, ite_eq_right (by push_cast at hn; omega)]
  have heq (e : ℂ) : laurentFrom N (polynomialOrder P) e =
      laurent (tableOrder 1 (TargetRows.Data.paddedCoefficients P)) e := by
    rw [laurentFrom_of_le (Nat.zero_le N) hneg, ← laurentFrom_of_le (Nat.zero_le 12) hneg]
    refine sum_congr rfl fun k hk => ?_
    change (polynomialOrder P ((k : ℤ) - 12) : ℂ) * e ^ ((k : ℤ) - 12) = _
    rw [← tableOrder_paddedCoefficients P (mem_range.1 hk)]
  simp only [heq]
  exact sub_laurent_isBigO one_ne_zero (Relations.exp_ok'
    (TargetRows.Data.expOk_paddedCoefficients P) (tendsto_nhdsWithin_iff.2
      ⟨toFour_nhds, Relations.TermLimit.eventually_ne_four toFour_irr_real⟩))

/-- The one remaining Laurent column and the shell sum give the exact target limit. -/
private theorem reduced (H : Reduced D c) : H.target.IsReduced := by
  have h := tendsto_target_of_tablesFrom H.reduction.N (val := Relations.val) (K := hostLabels)
    (Z := fun y => Relations.zeroLab y = true) (T := H.target.targetCoefficient)
    (oT := fun y => polynomialOrder (H.num y)) (o := fun _ : Unit => H.reduction.order)
    (I := range 283) (cof := coefficient c) (q := fun i => D.q (shellSlot i))
    (x := fun i => (D.value 0 (shellSlot i) : ℂ))
    (fun y _ hz => by
      filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d h1 h2
      exact Relations.zero_val' hz h1 h2)
    (fun y hy => Relations.TermLimit.pole (mem_hostLabels.1 hy) toFour_nhds toFour_irr_real)
    (fun y _ _ => sub_polynomialOrder_isBigO H.reduction.N (H.num y))
    (fun _ => H.reduction.zero)
    (fun y hy hz k hk => by
      rw [Fintype.sum_unique]
      exact H.seam y (mem_hostLabels.1 hy) (by simpa using hz) k hk)
    (fun _ _ _ hk => ite_eq_left (by omega))
    (fun i hi _ => D.tendsto_final (H.shell i hi))
    (fun i hi _ => (D.tendsto_final (H.shell i hi)).isBigO_one ℂ)
  rw [SetData.IsReduced]
  refine h.trans_eq (congrArg 𝓝 ?_)
  simp only [SetData.total, target, coefficient, lt_self_iff_false, ite_false, Int.toNat_zero]
  push_cast
  rfl

/-- The value of a sum of label sums. -/
private theorem labelValue_sum {ι : Type*} {q M : ℕ} (E : QED.DimReg.GaussForm 4 (4 + q + M))
    (d : ℝ) (S : Finset ι) (x : ι → Word.LabelSum (4 + q + M)) :
    labelValue E d (∑ s ∈ S, x s) = ∑ s ∈ S, labelValue E d (x s) := by
  classical
  have h0 : labelValue E d 0 = 0 := by
    simpa using (Word.labelValue_add_smul E d 0 0 0).2
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, (Word.labelValue_add_smul E d _ _ 1).1, ih]

/-- The sum of the traces of those terms in `C` that lie on the host `k`. -/
private noncomputable def termSum (C : Multiset (Fin 17 × Word.ReadingTerm)) (k : Fin 17) (d : ℝ) :
    Word.LabelSum (4 + 7 + 3) :=
  ((C.filter fun κ => κ.1 = k).map fun κ =>
    Word.termLabels (Word.hostPhotons κ.1) (hostDots κ.1) d κ.2).sum

/-- The sum of the traces of several collections of terms. -/
private theorem termSum_sum (S : Finset SetIndex)
    (T : SetIndex → Multiset (Fin 17 × Word.ReadingTerm)) (k : Fin 17) (d : ℝ) :
    termSum (∑ s ∈ S, T s) k d = ∑ s ∈ S, termSum (T s) k d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [termSum]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    simp only [termSum, Multiset.filter_add, Multiset.map_add, Multiset.sum_add]

/-- The sum of the traces of a list of terms is a stored sum. -/
private theorem isStoredSum_termSum (C : List (Fin 17 × Word.ReadingTerm)) :
    Word.IsStoredSum Word.hostPhotons hostDots C (termSum C) := fun d k => by
  rw [termSum, Multiset.filter_coe, Multiset.map_coe, Multiset.sum_coe]

/-- The table of a set, with the sums of the traces of its terms. -/
private theorem exists_table_termSum {s : SetIndex} {C : List (Fin 17 × Word.ReadingTerm)}
    (hC : Word.RepresentsSet s C) : ∃ P : ValueTable, P.Agrees Word.wickWords s ∧
      ∀ d : ℝ, P.sum d = ((24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) *
        ∑ k : Fin 17, labelValue (sectorForm 7 3 (prob.sec k) 1) d (termSum C k d) := by
  obtain ⟨P, h1, h2⟩ := hC.exists_table (fun k => prob.sec k) 1 hostDots isWordSector_hosts
    fun k => Word.isDotTable_sectorDots 7 3 prob k (scal k) rfl (sec_K k) (scalOk k) 1
  exact ⟨P, h1, h2 _ (isStoredSum_termSum C)⟩

/-- The integrals of several sets together are the value of the stored target. -/
private theorem exists_tables (H : Reduced D c) {S : Finset SetIndex}
    {T : SetIndex → List (Fin 17 × Word.ReadingTerm)} (hT : ∀ s ∈ S, Word.RepresentsSet s (T s))
    (hC : (otherFiveTerms : Multiset (Fin 17 × Word.ReadingTerm)) = ∑ s ∈ S, (T s : Multiset _)) :
    ∃ P : SetIndex → ValueTable, (∀ s ∈ S, (P s).Agrees Word.wickWords s) ∧
      H.target.IsTarget fun d => ∑ s ∈ S, (P s).sum d := by
  classical
  have hex (s : SetIndex) : ∃ P : ValueTable, s ∈ S → P.Agrees Word.wickWords s ∧
      ∀ d : ℝ, P.sum d = ((24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) *
        ∑ k : Fin 17, labelValue (sectorForm 7 3 (prob.sec k) 1) d (termSum (T s) k d) := by
    by_cases hs : s ∈ S
    · exact (exists_table_termSum (hT s hs)).imp fun _ h _ => h
    · obtain ⟨P, -⟩ := exists_table_agrees s
      exact ⟨P, fun h => (hs h).elim⟩
  choose P hP using hex
  have htarget (k : Fin 17) (d : ℝ) :
      ∑ s ∈ S, labelValue (sectorForm 7 3 (prob.sec k) 1) d (termSum (T s) k d) =
        labelValue (sectorForm 7 3 (prob.sec k) 1) d
          (targetOnHost hostLabels H.num (fun _ => [1]) k d) := by
    rw [← labelValue_sum, ← termSum_sum, ← hC, ← H.traces d k,
      isStoredSum_termSum otherFiveTerms d k]
  refine ⟨P, fun s hs => (hP s hs).1, SetThree.isTarget_of_table (X := fun d => ∑ k : Fin 17,
    labelValue (sectorForm 7 3 (prob.sec k) 1) d
      (targetOnHost hostLabels H.num (fun _ => [1]) k d)) rfl (fun d => ?_)
    (.of_forall (sum_labelValue_targetOnHost fun y hy => (mem_hostLabels.1 hy).1))⟩
  rw [sum_congr rfl fun s hs => (hP s hs).2 d, ← mul_sum, sum_comm]
  simp only [htarget]

/-- The already existing five limits give the limit of the joint host sum. -/
private theorem target_limit (H : Reduced D c) :
    ∃ f : ℝ → ℂ, H.target.IsTarget f ∧ Tendsto f toFour (𝓝 (fiveLimits : ℂ)) := by
  have aux := H.exists_tables (S := otherFiveSets)
    (T := ![Word.setOneTerms, Word.setTwoTerms, [], Word.setFourTerms, Word.setFiveTerms,
      Word.setSixTerms]) (by
      intro s hs
      simp only [otherFiveSets, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact Word.setOneTerms_representSet
      · exact Word.setTwoTerms_representSet
      · exact Word.setFourTerms_representSet
      · exact Word.setFiveTerms_representSet
      · exact Word.setSixTerms_representSet) (by
      rw [otherFiveSets, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_singleton, otherFiveTerms, remainingTerms, ← Multiset.coe_add,
        ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, add_assoc, add_assoc]
      rfl)
  obtain ⟨P, hp, hf⟩ := aux
  refine ⟨_, hf, ?_⟩
  rw [fiveLimits]
  push_cast
  exact tendsto_finsetSum _ fun s hs => ((hp s hs).setCoefficient.2 _).1 (integral_spec s)

/-- The exact reduction of the sum of the five diagram limits.
No equation, path certificate or numerical bound is used. -/
theorem sum_eq (H : Reduced D c) : (196608 : ℝ) * fiveLimits = total D.value c := by
  obtain ⟨f, h, hf⟩ := H.target_limit
  have hq : Tendsto (fun d => (H.target.q d : ℂ)) toFour (𝓝 ((196608 : ℝ) : ℂ)) := by
    have hq' := (Complex.continuous_ofReal.tendsto _).comp SetThree.tendsto_targetFactor
    rw [Rat.cast_ofNat] at hq'
    exact hq'
  have hpow : Tendsto (fun d : ℝ => (((4 * Real.pi) ^ (4 * (2 - d / 2)) : ℝ) : ℂ)) toFour
      (𝓝 1) := by
    have hp : Continuous fun d : ℝ => (4 * Real.pi) ^ (4 * (2 - d / 2)) :=
      continuous_const.rpow (by fun_prop) fun _ => Or.inl (by positivity)
    have ht := (Complex.continuous_ofReal.comp hp).tendsto 4
    norm_num at ht
    exact ht.mono_left toFour_nhds
  have he := tendsto_nhds_unique ((hq.mul hf).congr' h) (hpow.mul H.reduced)
  rw [one_mul, ← Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

/-- Any method giving the required estimate on this scalar proves the joint result. -/
theorem near (H : Reduced D c) {v ε : ℚ} (h : ScalarBound D.value c v ε) :
    |fiveLimits - v| ≤ ε := by
  unfold ScalarBound at h
  rw [← H.sum_eq, Rat.cast_mul, Rat.cast_ofNat, ← mul_sub, abs_mul, abs_of_pos (by norm_num)] at h
  exact le_of_mul_le_mul_left h (by norm_num)

end Reduced

end QED.FourLoop.GroupV.OtherFive
