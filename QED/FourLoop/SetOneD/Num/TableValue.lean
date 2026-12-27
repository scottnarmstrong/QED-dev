/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableLimit
public import QED.FourLoop.SetOneD.Num.TableWords
public import QED.FourLoop.SetOneD.CopyTwoBound
public import QED.FourLoop.SetOneD.ElectronTableBound
import QED.FourLoop.SetOneD.ElectronMassSets
import QED.FourLoop.SetOneD.InnerOneSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integrals of the tables at `d = 4`

* `twoSum_four`: at `d = 4` the sum of the integrals of the tables with two photons is the
  integral of `restTwo massRatio` over the photon parameters.
* `oneSum_four`: at `d = 4` the sum of the integrals of the tables `oneTableD` is the integral of
  `restOne` over the photon parameter.
* `twoSum_limit`, `oneSum_limit`: these are the limits for `d → 4`, uniformly for
  `0 < s ≤ b`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.ThreeLoopE.ThmR QED.WickModel QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj)
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Copies QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-! ### The first parameter as a separate variable -/

/-- The parameters with the first one apart. -/
theorem posT_split (n : ℕ) : MeasurePreserving
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
    (volume.restrict (posT (n + 1)))
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (posT n))) := by
  rw [posT_measure, posT_measure]
  exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume.restrict (Ioi (0 : ℝ))) 0

theorem split_symm {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p =
      (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

theorem integrable_cons {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IntegrableOn f (posT (n + 1))) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (posT n))) := by
  have h := ((posT_split n).symm _).integrable_comp_of_integrable hf
  refine h.congr (.of_forall fun p => ?_)
  simp only [Function.comp, split_symm]

theorem integral_cons {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IntegrableOn f (posT (n + 1))) :
    ∫ α in posT (n + 1), f α = ∫ a in Ioi (0 : ℝ), ∫ α in posT n, f (Fin.cons a α) := by
  have h := ((posT_split n).symm _).integral_comp' f
  simp only [split_symm] at h
  rw [← h, integral_prod _ (integrable_cons hf)]

/-! ### One table at `d = 4` -/

theorem pieceAt_four {N : ℕ} (S : Data) (s : ℝ) (α : Fin N → ℝ) :
    pieceAt S 4 s α = Fan.piece S s α := by
  simp only [pieceAt, Fan.piece, Complex.ofReal_ofNat]

section Table

variable {S : Data} {K : ℝ}

theorem tableInt_one (h : TableMajor 6 S K) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun a => ∫ α in posT 5, pieceOne S s (a, α)) (Ioi 0) ∧
      tableInt 6 S 4 s = ∫ a in Ioi (0 : ℝ), ∫ α in posT 5, pieceOne S s (a, α) := by
  have hi : IntegrableOn (pieceAt S 4 s) (posT 6) := pieceAt_integrable h (by norm_num) hs
  have e (a : ℝ) (α : Fin 5 → ℝ) : pieceAt S 4 s (Fin.cons a α) = pieceOne S s (a, α) :=
    pieceAt_four _ _ _
  constructor
  · have h1 := (integrable_cons hi).integral_prod_left
    simp only [e] at h1
    exact h1
  · rw [tableInt, integral_cons hi]
    simp only [e]

theorem tableInt_two (h : TableMajor 8 S K) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => pieceInt S t s) quadrant ∧
      tableInt 8 S 4 s = ∫ t in quadrant, pieceInt S t s := by
  have hi : IntegrableOn (pieceAt S 4 s) (posT 8) := pieceAt_integrable h (by norm_num) hs
  have e (a b : ℝ) (α : Fin 6 → ℝ) :
      pieceAt S 4 s (Fin.cons a (Fin.cons b α) : Fin 8 → ℝ) = piece S s ((a, b), α) := by
    rw [pieceAt_four]
    simp only [Fan.piece, piece, nine_point]
  have hq : IntegrableOn (fun t => pieceInt S t s) quadrant :=
    (rooted_piece pieceSlope h.1 (fun α hα => h.2 4 (by norm_num) α hα) measurable_id
      (fun _ ht => ht) fun _ _ => rfl).integrable hs
  refine ⟨hq, ?_⟩
  have hq' := hq
  rw [IntegrableOn, quadrant_measure] at hq'
  rw [tableInt, integral_cons hi, quadrant_measure, integral_prod _ hq']
  refine integral_congr_ae ?_
  filter_upwards [(integrable_cons hi).prod_right_ae] with a ha
  rw [integral_cons (f := fun β : Fin 7 → ℝ => pieceAt S 4 s (Fin.cons a β : Fin 8 → ℝ)) ha]
  simp only [e]
  rfl

end Table

/-! ### The sums -/

theorem oneMajor : ∀ l ∈ loopWords 1 1, ∃ K, TableMajor 6 (oneTableD l) K := fun l hl => by
  obtain ⟨R, hR⟩ := oneTableD_sets l hl
  exact tableMajor_of_sets hR

theorem twoMajors (i : Fin 8) : ∃ K, TableMajor 8 (classTable i) K := by
  obtain ⟨R, hR⟩ := classTable_ok i
  exact tableMajor_of_sets hR.sets

/-- The sum of the integrals of the tables with two photons in the dimension `d`. -/
def twoSum (d s : ℝ) : ℝ := 1 / 48 * ∑ i, (classCount i : ℝ) * tableInt 8 (classTable i) d s

/-- The sum of the integrals of the tables with one photon and one mass insertion in the dimension
`d`. -/
def oneSum (d s : ℝ) : ℝ := 1 / 12 * ∑ l ∈ loopWords 1 1, tableInt 6 (oneTableD l) d s

/-- The conditions on the tables `oneTable`. -/
theorem oneTables_ok : OneTables oneTable := ⟨oneTable_two, oneTable_sets, oneTable_link,
  subtractOne⟩

/-- **The tables with one photon at `d = 4`.** -/
theorem oneSum_four {s : ℝ} (hs : 0 < s) :
    oneSum 4 s = ∫ a in Ioi (0 : ℝ), restOne a s := by
  have e : ∀ l ∈ loopWords 1 1, ∀ a : ℝ, (∫ α in posT 5, pieceOne (oneTableD l) s (a, α)) =
      ∫ α in posT 5, pieceOne (oneTable l) s (a, α) := by
    intro l hl a
    refine integral_congr_ae (.of_forall fun α => ?_)
    simp only [pieceOne, Fan.piece, (massTablesAtFour l hl _ _).1]
  have h (l) (hl : l ∈ loopWords 1 1) := tableInt_one (oneMajor l hl).choose_spec hs
  rw [setIntegral_congr_fun measurableSet_Ioi fun a ha => restOne_eq oneTables_ok ha hs,
    integral_const_mul, integral_finsetSum _ fun l hl => ?_]
  · rw [oneSum]
    refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
    rw [(h l hl).2]
    simp only [e l hl]
  · have h1 := (h l hl).1
    simp only [e l hl] at h1
    exact h1

/-- **The tables with two photons at `d = 4`.** -/
theorem twoSum_four {s : ℝ} (hs : 0 < s) :
    twoSum 4 s = ∫ t in quadrant, restTwo massRatio t s := by
  have h (i : Fin 8) := tableInt_two (twoMajors i).choose_spec hs
  obtain ⟨K, hK⟩ := tableBound
  have sw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.restrict quadrant)
      (volume.restrict quadrant) := by
    rw [quadrant_measure]
    exact Measure.measurePreserving_swap
  have i2 (i : Fin 8) : IntegrableOn (fun t => pieceInt (classTable i) t.swap s) quadrant :=
    sw.integrable_comp_of_integrable (h i).1
  have e2 (i : Fin 8) : ∫ t in quadrant, pieceInt (classTable i) t.swap s =
      ∫ t in quadrant, pieceInt (classTable i) t s :=
    sw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      fun t => pieceInt (classTable i) t s
  have i3 (i : Fin 8) : IntegrableOn (fun t => (classCount i : ℝ) *
      (pieceInt (classTable i) t s + pieceInt (classTable i) t.swap s)) quadrant :=
    ((h i).1.add (i2 i)).const_mul _
  rw [setIntegral_congr_fun quadrant_measurable fun t ht => pieceSum hK innerLink t ht s hs]
  simp only [classSum]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => i3 i, twoSum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  have e3 := integral_add (h i).1 (i2 i)
  rw [e2 i] at e3
  rw [e3, (h i).2]
  ring

/-! ### The limits -/

section Uniform

variable {ι X : Type*} {l : Filter X} {A : Set ℝ}

theorem const_mul_limit {F : X → ℝ → ℝ} {f : ℝ → ℝ} (h : TendstoUniformlyOn F f l A) (c : ℝ) :
    TendstoUniformlyOn (fun x s => c * F x s) (fun s => c * f s) l A :=
  (uniformContinuous_const_smul c).comp_tendstoUniformlyOn h

theorem sum_limit (t : Finset ι) {F : ι → X → ℝ → ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ t, TendstoUniformlyOn (F i) (f i) l A) :
    TendstoUniformlyOn (fun x s => ∑ i ∈ t, F i x s) (fun s => ∑ i ∈ t, f i s) l A := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun u hu => .of_forall fun _ _ _ => refl_mem_uniformity hu
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A factor that converges to a number. -/
theorem factor_limit {F : X → ℝ → ℝ} {f : ℝ → ℝ} (h : TendstoUniformlyOn F f l A) {g : X → ℝ}
    {c B : ℝ} (hg : Tendsto g l (𝓝 c)) (hB : ∀ s ∈ A, |f s| ≤ B) :
    TendstoUniformlyOn (fun x s => g x * F x s) (fun s => c * f s) l A := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hC : 0 < |c| + 1 := by positivity
  have hD : 0 < |B| + 1 := by positivity
  have h1 := h (ε / (2 * (|c| + 1))) (by positivity)
  have h2 := (Metric.tendsto_nhds.1 hg) (min 1 (ε / (2 * (|B| + 1)))) (by positivity)
  filter_upwards [h1, h2] with x k1 k2 s hs
  have m1 := k1 s hs
  have m2 := hB s hs
  rw [dist_comm, Real.dist_eq] at m1 ⊢
  rw [Real.dist_eq] at k2
  have m3 := k2.trans_le (min_le_left _ _)
  have m4 := k2.trans_le (min_le_right _ _)
  have m5 : |g x| ≤ |c| + 1 := by
    have := abs_sub_abs_le_abs_sub (g x) c
    linarith
  have m6 : |f s| ≤ |B| + 1 := by linarith [le_abs_self B]
  have e : g x * F x s - c * f s = g x * (F x s - f s) + (g x - c) * f s := by ring
  rw [e]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have n1 : |g x| * |F x s - f s| ≤ (|c| + 1) * |F x s - f s| :=
    mul_le_mul_of_nonneg_right m5 (abs_nonneg _)
  have n2 : (|c| + 1) * |F x s - f s| < (|c| + 1) * (ε / (2 * (|c| + 1))) :=
    mul_lt_mul_of_pos_left m1 hC
  have n3 : |g x - c| * |f s| ≤ ε / (2 * (|B| + 1)) * (|B| + 1) :=
    mul_le_mul m4.le m6 (abs_nonneg _) (by positivity)
  have p1 : (|c| + 1) * (ε / (2 * (|c| + 1))) = ε / 2 := by field_simp
  have p2 : ε / (2 * (|B| + 1)) * (|B| + 1) = ε / 2 := by field_simp
  linarith

end Uniform

/-- **The limit of the tables with two photons**, uniformly for `0 < s ≤ b`. -/
theorem twoSum_limit (b : ℝ) :
    TendstoUniformlyOn (twoSum) (twoSum 4) (𝓝 4) (Ioc 0 b) :=
  const_mul_limit (sum_limit Finset.univ fun i _ => const_mul_limit
    (tableInt_limit (twoMajors i).choose_spec b) (classCount i : ℝ)) (1 / 48)

/-- **The limit of the tables with one photon**, uniformly for `0 < s ≤ b`. -/
theorem oneSum_limit (b : ℝ) :
    TendstoUniformlyOn (oneSum) (oneSum 4) (𝓝 4) (Ioc 0 b) :=
  const_mul_limit (sum_limit (loopWords 1 1) fun l hl =>
    tableInt_limit (oneMajor l hl).choose_spec b) (1 / 12)

/-- The integral of a table is bounded for `0 < s ≤ b`. -/
theorem tableInt_bound {N : ℕ} {S : Data} {K : ℝ} (h : TableMajor N S K) (b : ℝ) :
    ∃ B, ∀ s ∈ Ioc 0 b, |tableInt N S 4 s| ≤ B := by
  have h4 : ‖((4 : ℝ) : ℂ) - 4‖ ≤ 1 / 6 := by norm_num
  have hi := slabDens_integrable h h4 b
  refine ⟨∫ α in posT N, 1 / 8 * ∫ u in Ioc 0 b, |slabDens S (4 : ℝ) (α, u)|, fun s hs => ?_⟩
  refine norm_integral_le_of_norm_le (G := ℝ) (hi.abs.integral_prod_left.const_mul _) ?_
  filter_upwards [hi.prod_right_ae] with α hα
  rw [Real.norm_eq_abs, pieceAt_eq S 4 hs.1]
  exact weight_le hs.1 hs.2 hα

theorem twoSum_bound (b : ℝ) : ∃ B, ∀ s ∈ Ioc 0 b, |twoSum 4 s| ≤ B := by
  choose B hB using fun i : Fin 8 => tableInt_bound (twoMajors i).choose_spec b
  refine ⟨1 / 48 * ∑ i, (classCount i : ℝ) * B i, fun s hs => ?_⟩
  rw [twoSum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 48)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hB i s hs) (Nat.cast_nonneg _)

theorem oneSum_bound (b : ℝ) : ∃ B, ∀ s ∈ Ioc 0 b, |oneSum 4 s| ≤ B := by
  have h (l) : ∃ B, l ∈ loopWords 1 1 → ∀ s ∈ Ioc 0 b, |tableInt 6 (oneTableD l) 4 s| ≤ B := by
    by_cases hl : l ∈ loopWords 1 1
    · obtain ⟨B, hB⟩ := tableInt_bound (oneMajor l hl).choose_spec b
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose B hB using h
  refine ⟨1 / 12 * ∑ l ∈ loopWords 1 1, B l, fun s hs => ?_⟩
  rw [oneSum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l hl => hB l hl s hs)) (by norm_num)

end

end QED.FourLoop.QuenchedLoop.Num
end
