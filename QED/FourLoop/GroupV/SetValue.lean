/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HostTarget
public import QED.FourLoop.GroupV.Path.PathTables
public import QED.FourLoop.GroupV.RowNumber
public import QED.FourLoop.GroupV.TableReduction
public import QED.FourLoop.GroupV.Relations.LaurentFrom
public import QED.FourLoop.Passage.PathRowsJoint
import QED.FourLoop.GroupV.HostTargetSum
import QED.FourLoop.GroupV.SetLimit
import QED.FourLoop.GroupV.SetLimits
import QED.FourLoop.GroupV.SetTables
import QED.FourLoop.GroupV.SetsExist
import QED.FourLoop.GroupV.SetThree.Number
import QED.FourLoop.Passage.RowUpTo

/-!
# The value of sets of group V from stored data

`ValueData C v ε` is the stored data that a value needs: the target of the terms `C` on the
seventeen hosts, tables of relations, the final integrals, the equations along the path, and the
number `v` with the error `ε`. `ValueData.exists_and_near` is the conclusion for any finite
collection `S` of the six sets, read together: their terms are `C`, and the statement about the
diagrams follows from the limits of their integrals (`frame`). One set is the case of one member.
`near_of_two_rows` gives the numerical part from two rows, on `0 < t < 1` and `t > 1`.

The following is the same for all sets: the seventeen hosts; the factor
`128 * 256 * (d - 1) * (d - 2)` of the target, so that the number is multiplied by `196608` at
`d = 4`; and the last order `4` in `d - 4`, which suffices since every label has a pole of order at
most four. The first order `-N` of the tables is part of the data.
-/

@[expose] public section

open Finset Filter Topology
open QED.DimReg.GaussCert
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

namespace QED.FourLoop.GroupV

open Word (labelValue sectorForm)

/-! ### The functions of the path -/

/-- **The functions of the path of a set**: the combinations `fn i / dn i` of labels, and their
limits `G t i` in the dimension, at the external square `t - 1`. -/
structure PathFamily (n : ℕ) where
  /-- the combinations of labels -/
  fn : Fin n → QED.Algebra.RowCert.Side
  /-- their denominators -/
  dn : Fin n → ℕ
  pos : ∀ i, 0 < dn i
  seed : ∀ i, ∀ u ∈ fn i, ∃ k : Fin 17, prob.Seed 14 k u.1
  /-- the limits in four dimensions -/
  G : ℝ → Fin n → ℝ
  lim : ∀ i t, 0 < t → ∀ L : ℝ,
    Tendsto (fun d => (Path.sideVal (fn i) d (1 - t)).re / dn i) toFour (𝓝 L) → G t i = L

/-- **The final integrals of a set**, with the numbers `I`. -/
structure FinalIntegrals {n : ℕ} (F : PathFamily n) where
  I : Finset ℕ
  /-- the integral `i` is the combination `q i` of labels on the mass shell -/
  q : ℕ → ℕ → ℚ
  /-- its coefficient in the target, in the orders of `d - 4` -/
  cof : ℕ → ℤ → ℚ
  /-- its place among the functions of the path -/
  loc : ℕ → Fin n
  neg : ∀ i ∈ I, ∀ k : ℤ, k < 0 → cof i k = 0
  shell : ∀ i ∈ I, ∃ L : ℝ,
    Tendsto (fun d => ∑ y ∈ hostLabels, (q i y : ℂ) * Relations.val d y) toFour (𝓝 (L : ℂ)) ∧
      (cof i 0 ≠ 0 → F.G 0 (loc i) = L)

/-- **The functions of the path solve the equations** that the tables of the path give. -/
theorem PathFamily.solution {n N : ℕ} (F : PathFamily n) {hn : n ≤ N}
    {row : Fin N → QED.Algebra.RowCert.Side} (hrow : ∀ i, row (Fin.castLE hn i) = F.fn i)
    {e : Fin n → Polynomial ℤ} {m : Fin n → Fin n → Polynomial ℤ}
    (hP : Path.PathTables toFour hn row F.dn e m)
    (hext : ∀ i, ∀ z₀ < 1, QED.DimReg.Ext toFour z₀ 0 fun x => Path.sideVal (row i) x.1 x.2)
    (he : ∀ i, e i ≠ 0) :
    Solution (fun i (t : ℝ) => (e i).aeval t) (fun i j (t : ℝ) => (m i j).aeval t) F.G := by
  obtain ⟨G, h1, h2⟩ := hP.solution toFour_nhds toFour_irr_real F.pos
    (fun i => by rw [hrow]; exact F.seed i) hext he
  refine solution_congr h1 fun t ht => funext fun i => ?_
  have h3 := (h2 t ht i).comp (Passage.tendsto_single (l := toFour) (y := t))
  rw [hrow] at h3
  exact F.lim i t ht _ h3

/-! ### The tables -/

/-- A combination of labels with the orders `o`, from `-N` to `4`, tends to zero. -/
def TabLimitFrom (N : ℕ) (K : Finset ℕ) (o : ℕ → ℤ → ℚ) : Prop :=
  Tendsto (fun d : ℝ => ∑ y ∈ K, laurentFrom N (o y) ((d : ℂ) - 4) * Relations.val d y) toFour
    (𝓝 0)

/-- A table with the orders `-12` to `4` may be used with any lower first order: the orders below
`-12` are zero. -/
theorem TabLimit.tabLimitFrom {N : ℕ} (hN : 12 ≤ N) {K : Finset ℕ} {o : ℕ → ℤ → ℚ}
    (h : TabLimit K o) : TabLimitFrom N K fun y n => if n < -12 then 0 else o y n := by
  refine h.congr fun d => sum_congr rfl fun y _ => congrArg (· * _) ?_
  rw [laurentFrom_of_le hN fun n hn => ite_eq_left (by push_cast at hn; exact hn)]
  refine sum_congr rfl fun k _ => ?_
  have hk : ¬ (k : ℤ) - (12 : ℕ) < -12 := by push_cast; omega
  simp only [ite_eq_right hk]
  rfl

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

/-! ### The value -/

/-- **The stored data for a value.** `C` is the list of the terms on the hosts, `v` the number, `ε`
the error. The fields are data and statements about this data. A theorem that takes a `ValueData` as
a hypothesis claims no number: the data has to be constructed for that. -/
structure ValueData (C : List (Fin 17 × Word.ReadingTerm)) (v ε : ℚ) where
  /-- the stored target: the coefficients of the labels -/
  num : ℕ → List ℤ
  /-- the target is the sum of the traces of the terms -/
  traces : Word.IsStoredSum Word.hostPhotons hostDots C
    (targetOnHost hostLabels num fun _ => [1])
  {n : ℕ}
  /-- the functions of the path -/
  F : PathFamily n
  /-- the final integrals -/
  E : FinalIntegrals F
  /-- the first order of the tables is `-N` -/
  N : ℕ
  {J : Type}
  [fintypeJ : Fintype J]
  /-- the orders of the tables of relations -/
  o : J → ℕ → ℤ → ℚ
  tables : ∀ j, TabLimitFrom N hostLabels (o j)
  /-- the target is the sum of the tables and of the final integrals, order by order -/
  seam : ∀ y, Relations.LabOk y → Relations.zeroLab y = false → ∀ k : ℕ, k < N + 5 →
    polynomialOrder (num y) ((k : ℤ) - N) =
      ∑ j, o j y ((k : ℤ) - N) + ∑ i ∈ E.I, E.cof i ((k : ℤ) - N) * E.q i y
  {R : ℕ}
  {hn : n ≤ R}
  /-- the rows of the tables of the path -/
  row : Fin R → QED.Algebra.RowCert.Side
  row_eq : ∀ i, row (Fin.castLE hn i) = F.fn i
  /-- the equations `e i * G' i = ∑ j, m i j * G j` -/
  e : Fin n → Polynomial ℤ
  m : Fin n → Fin n → Polynomial ℤ
  path : Path.PathTables toFour hn row F.dn e m
  ext : ∀ i, ∀ z₀ < 1, QED.DimReg.Ext toFour z₀ 0 fun x => Path.sideVal (row i) x.1 x.2
  e_ne : ∀ i, e i ≠ 0
  /-- the numerical part, from the equations to the number -/
  near : Solution (fun i (t : ℝ) => (e i).aeval t) (fun i j (t : ℝ) => (m i j).aeval t) F.G →
    |∑ i ∈ E.I, (E.cof i 0 : ℝ) * F.G 0 (E.loc i) - (196608 : ℚ) * v| ≤ ((196608 * ε : ℚ) : ℝ)

attribute [instance] ValueData.fintypeJ

/-- The numbers of the data in the form of `SetData`. -/
private noncomputable def dataOf (num : ℕ → List ℤ) {n : ℕ} {F : PathFamily n}
    (E : FinalIntegrals F) (v : ℚ) : SetData where
  s := 0
  val := Relations.val
  K := hostLabels
  num := num
  den := fun _ => [1]
  q := SetThree.targetFactor
  N := 196608
  I := E.I
  C i := E.cof i 0
  n := n
  loc := E.loc
  G := F.G
  v := v

namespace ValueData

variable {C : List (Fin 17 × Word.ReadingTerm)} {v ε : ℚ}

/-- The target tends to the sum of the final integrals. -/
private theorem isReduced (D : ValueData C v ε) : (dataOf D.num D.E v).IsReduced := by
  have h := tendsto_target_of_tablesFrom D.N (val := Relations.val) (K := hostLabels)
    (Z := fun y => Relations.zeroLab y = true) (T := (dataOf D.num D.E v).targetCoefficient)
    (oT := fun y => polynomialOrder (D.num y)) (o := D.o) (I := D.E.I) (cof := D.E.cof)
    (q := D.E.q) (x := fun i => (D.F.G 0 (D.E.loc i) : ℂ))
    (fun y _ hz => by
      filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d h1 h2
      exact Relations.zero_val' hz h1 h2)
    (fun y hy => Relations.TermLimit.pole (mem_hostLabels.1 hy) toFour_nhds toFour_irr_real)
    (fun y _ _ => sub_polynomialOrder_isBigO D.N (D.num y)) D.tables
    (fun y hy hz k hk => D.seam y (mem_hostLabels.1 hy) (by simpa using hz) k hk)
    (fun i hi k hk => D.E.neg i hi _ (by omega))
    (fun i hi h => by
      obtain ⟨L, h6, h7⟩ := D.E.shell i hi
      rw [h7 h]
      exact h6)
    (fun i hi _ => by
      obtain ⟨L, h6, -⟩ := D.E.shell i hi
      exact h6.isBigO_one ℂ)
  rw [SetData.IsReduced]
  refine h.trans_eq (congrArg 𝓝 ?_)
  rw [SetData.total]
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
private theorem exists_tables (D : ValueData C v ε) {S : Finset SetIndex}
    {T : SetIndex → List (Fin 17 × Word.ReadingTerm)} (hT : ∀ s ∈ S, Word.RepresentsSet s (T s))
    (hC : (C : Multiset (Fin 17 × Word.ReadingTerm)) = ∑ s ∈ S, (T s : Multiset _)) :
    ∃ P : SetIndex → ValueTable, (∀ s ∈ S, (P s).Agrees Word.wickWords s) ∧
      (dataOf D.num D.E v).IsTarget fun d => ∑ s ∈ S, (P s).sum d := by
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
          (targetOnHost hostLabels D.num (fun _ => [1]) k d) := by
    rw [← labelValue_sum, ← termSum_sum, ← hC, ← D.traces d k, isStoredSum_termSum C d k]
  refine ⟨P, fun s hs => (hP s hs).1, SetThree.isTarget_of_table (X := fun d => ∑ k : Fin 17,
    labelValue (sectorForm 7 3 (prob.sec k) 1) d
      (targetOnHost hostLabels D.num (fun _ => [1]) k d)) rfl (fun d => ?_)
    (.of_forall (sum_labelValue_targetOnHost fun y hy => (mem_hostLabels.1 hy).1))⟩
  rw [sum_congr rfl fun s hs => (hP s hs).2 d, ← mul_sum, sum_comm]
  simp only [htarget]

/-- **The value of sets of group V from stored data.** `Claim A` is a statement about diagrams that
holds for at most one number (`uniq`). By `frame` it holds for the sum of the numbers `A s`, if for
each set `s` in `S` the regulated integral converges to `A s`. The terms `T s` stand for the set
`s`, and `C` consists of all these terms. -/
theorem exists_and_near (D : ValueData C v ε) {S : Finset SetIndex} {Claim : ℝ → Prop}
    (frame : ∀ A : SetIndex → ℝ, (∀ s ∈ S, IsGroupVSetCoefficient s (A s)) → Claim (∑ s ∈ S, A s))
    (uniq : ∀ A B : ℝ, Claim A → Claim B → A = B)
    {T : SetIndex → List (Fin 17 × Word.ReadingTerm)} (hT : ∀ s ∈ S, Word.RepresentsSet s (T s))
    (hC : (C : Multiset (Fin 17 × Word.ReadingTerm)) = ∑ s ∈ S, (T s : Multiset _)) :
    (∃ A : ℝ, Claim A) ∧ ∀ A : ℝ, Claim A → |A - v| ≤ ε := by
  obtain ⟨P, hP, htarget⟩ := D.exists_tables hT hC
  have hnumber : (dataOf D.num D.E v).IsNumber (196608 * ε) :=
    D.near (D.F.solution D.row_eq D.path D.ext D.e_ne)
  obtain ⟨A₁, h7, h4⟩ := exists_coefficient_near (Claim := Claim) (dataOf D.num D.E v)
    (fun A hA => by
      choose B hB using exists_isGroupVSetCoefficient
      have hlim : Tendsto (fun d => ∑ s ∈ S, (P s).sum d) toFour (𝓝 ((∑ s ∈ S, B s : ℝ) : ℂ)) := by
        push_cast
        exact tendsto_finsetSum _ fun s hs => ((hP s hs).setCoefficient.2 _).1 (hB s)
      rw [Complex.ofReal_injective (tendsto_nhds_unique hA hlim)]
      exact frame B fun s _ => hB s)
    SetThree.tendsto_targetFactor (show (0 : ℚ) < 196608 by norm_num) htarget D.isReduced hnumber
  refine ⟨⟨A₁, h7⟩, fun A hA => ?_⟩
  rw [uniq A A₁ hA h7]
  refine h4.trans_eq ?_
  change ((196608 * ε : ℚ) : ℝ) / ((196608 : ℚ) : ℝ) = _
  push_cast
  field_simp

/-- **The value of one regulated integral from stored data**: the limit of the integral of the set
`s` exists, and its distance from `v` is at most `ε`. -/
theorem exists_and_near_integral (D : ValueData C v ε) {s : SetIndex}
    (hC : Word.RepresentsSet s C) :
    (∃ A : ℝ, IsGroupVSetCoefficient s A) ∧
      ∀ A : ℝ, IsGroupVSetCoefficient s A → |A - v| ≤ ε :=
  D.exists_and_near (S := {s}) (T := fun _ => C)
    (fun A hA => by simpa only [sum_singleton] using hA s (mem_singleton_self s))
    (fun _ _ => IsGroupVSetCoefficient.unique) (fun r hr => mem_singleton.1 hr ▸ hC)
    (by rw [sum_singleton])

end ValueData

/-- **The numerical part with two rows**, on `0 < t < 1` and `t > 1`. -/
theorem near_of_two_rows {n : ℕ} {F : PathFamily n} (E : FinalIntegrals F)
    {e : Fin n → Polynomial ℤ} {m : Fin n → Fin n → Polynomial ℤ} {bad : Finset ℝ}
    (hbad : ∀ i, ∀ t : ℝ, 0 < t → t ∉ bad → (e i).aeval t ≠ 0) {r r' : RowFunctions (n := n)}
    (first : RowFromZero (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) bad F.G r)
    (second : RowToInfinity (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) bad F.G r')
    {δ : ℚ} (joint : JointAtOneData e m r r' first.l F.G δ) {η β : Fin n → ℚ}
    (hweight : ∀ i, |first.weight i - ∑ k ∈ E.I with E.loc k = i, E.cof k 0| ≤ η i)
    (hvalue : ∀ i, η i ≠ 0 → |F.G 0 i| ≤ β i) {v ε : ℚ}
    (herror : ∑ i, η i * β i + first.ε + δ + second.ε + |second.u - 196608 * v| ≤ 196608 * ε)
    (hG : Solution (fun i (t : ℝ) => (e i).aeval t) (fun i j (t : ℝ) => (m i j).aeval t) F.G) :
    |∑ i ∈ E.I, (E.cof i 0 : ℝ) * F.G 0 (E.loc i) - (196608 : ℚ) * v| ≤ ((196608 * ε : ℚ) : ℝ) :=
  isNumber_of_rows (S := dataOf (fun _ => []) E v) hG
    ⟨fun i => (e i).continuous_aeval, fun i j => (m i j).continuous_aeval, hbad⟩ first second
    (joint.jointAtOne hG) hweight hvalue herror

end QED.FourLoop.GroupV
