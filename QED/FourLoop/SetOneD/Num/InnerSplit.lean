/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerOneSum
public import QED.FourLoop.SetOneD.Num.InnerBoth
import QED.FourLoop.SetOneD.CopyIntegral
import QED.FourLoop.SetOneD.ValueTotal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tables in the dimension `d` as sums of their terms

* `tableInt_split`: the integral of a table is the sum of the integrals of its terms, if these are
  integrable;
* `eight_split`: an integral over eight parameters as an integral over the two photons and the six
  lines;
* `group_integral`: the integral over the photons of the sum of a group of subtraction terms.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.FourLoop.Nested QED.WickModel
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (only nine classTable classCount singleTerms bothTerms
  allParams Fan.point)

noncomputable section

/-! ### The terms of a table -/

theorem sum_getD {A : Type} (f : A → ℂ) (a : A) : ∀ L : List A,
    (L.map f).sum = ∑ k ∈ Finset.range L.length, f (L.getD k a)
  | [] => by simp
  | b :: L => by
    rw [List.map_cons, List.sum_cons, sum_getD f a L, List.length_cons, Finset.sum_range_succ',
      add_comm]
    rfl

theorem dens_only (S : Data) {n : ℕ} (d : ℂ) (α : Fin n → ℝ) :
    S.dens d α = ∑ k ∈ Finset.range S.terms.length, (only S k).dens d α := by
  have e (k : ℕ) : (only S k).dens d α = (∏ i : Fin n, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) *
      S.tval (S.tm k) d (ThmR.ext α) := by
    change _ * ([S.tm k].map fun X => S.tval X d (ThmR.ext α)).sum = _
    rw [List.map_singleton, List.sum_singleton]
    rfl
  simp only [e, ← Finset.mul_sum]
  exact congrArg _ (sum_getD (fun X => S.tval X d (ThmR.ext α)) _ S.terms)

variable {N m : ℕ} {S : Data} {K d s : ℝ}

/-- The integrand of the piece of a table is integrable. -/
theorem whole_interval (h : TableMajor N S K) (hd : ‖(d : ℂ) - 4‖ ≤ 1 / 6) (hs : 0 < s)
    {α : Fin N → ℝ} (hα : α ∈ posT N) :
    IntervalIntegrable (fun u => (s - u) * (S.dens d (Fan.point α √u)).re) volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (r := -(1 / 2)) (by norm_num))
  refine (h1.const_mul (s * (K * Electron.Fan.major (1 / 34) α))).mono' ?_ ?_
  · exact ((measurable_const.sub measurable_id).mul
      ((slabDens_measurable S d).comp (measurable_prodMk_left (x := α)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h2 := slabDens_le h hd (q := (α, u)) hα hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    refine (mul_le_mul (by linarith [hu.1]) h2 (abs_nonneg _) hs.le).trans (le_of_eq ?_)
    rw [slabMajor]
    ring

/-- **The integral of a table is the sum of the integrals of its terms.** -/
theorem tableInt_split (h : TableMajor N S K) (hd : ‖(d : ℂ) - 4‖ ≤ 1 / 6) (hs : 0 < s)
    (hm : S.terms.length = m + 1)
    (hi : ∀ k < m, ∀ α ∈ posT N, IntervalIntegrable
      (fun u => (s - u) * ((only S (k + 1)).dens d (Fan.point α √u)).re) volume 0 s)
    (hI : ∀ k, IntegrableOn (pieceAt (only S k) d s) (posT N)) :
    tableInt N S d s = tableInt N (only S 0) d s +
      ∑ k ∈ Finset.range m, tableInt N (only S (k + 1)) d s := by
  have e : ∀ α ∈ posT N, pieceAt S d s α = pieceAt (only S 0) d s α +
      ∑ k ∈ Finset.range m, pieceAt (only S (k + 1)) d s α := fun α hα => by
    have ef (u : ℝ) : (s - u) * (S.dens d (Fan.point α √u)).re =
        (s - u) * ((only S 0).dens d (Fan.point α √u)).re +
          ∑ k ∈ Finset.range m, (s - u) * ((only S (k + 1)).dens d (Fan.point α √u)).re := by
      rw [dens_only, hm, Finset.sum_range_succ', Complex.add_re, Complex.re_sum, mul_add,
        Finset.mul_sum, add_comm]
    have i := whole_interval h hd hs hα
    have i1 : IntervalIntegrable (fun u => ∑ k ∈ Finset.range m,
        (s - u) * ((only S (k + 1)).dens d (Fan.point α √u)).re) volume 0 s := by
      have := IntervalIntegrable.sum (Finset.range m)
        (f := fun k u => (s - u) * ((only S (k + 1)).dens d (Fan.point α √u)).re)
        fun k hk => hi k (Finset.mem_range.1 hk) α hα
      refine this.congr fun u _ => ?_
      simp
    have i0 : IntervalIntegrable (fun u => (s - u) * ((only S 0).dens d (Fan.point α √u)).re)
        volume 0 s := by
      refine (i.sub i1).congr fun u _ => ?_
      simp only [ef, add_sub_cancel_right]
    simp only [pieceAt, ef]
    rw [intervalIntegral.integral_add i0 i1, intervalIntegral.integral_finsetSum
      fun k hk => hi k (Finset.mem_range.1 hk) α hα, add_div, Finset.sum_div]
  rw [tableInt, setIntegral_congr_fun (measurableSet_posT N) e,
    integral_add (hI 0) (integrable_finsetSum _ fun k _ => hI (k + 1)),
    integral_finsetSum _ fun k _ => hI (k + 1)]
  rfl

theorem dims_near (hd : d ∈ Dims) : ‖(d : ℂ) - 4‖ ≤ 1 / 6 := by
  rw [show (d : ℂ) - 4 = ((d - 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
    abs_le]
  constructor <;> linarith [hd.1, hd.2.1]

/-! ### Two photons -/

theorem point_nine (α : Fin 8 → ℝ) (y : ℝ) :
    Fan.point α y = nine ((α 0, α 1), ![α 2, α 3, α 4, α 5, α 6, α 7]) y := by
  funext i
  fin_cases i <;> rfl

theorem two_interval {T : Term} {k : ℕ} (h : TermForm d S k T) (hs : 0 < s) {α : Fin 8 → ℝ}
    (hα : α ∈ posT 8) : IntervalIntegrable
      (fun u => (s - u) * ((only S k).dens d (Fan.point α √u)).re) volume 0 s := by
  have h' : ∀ i, 0 < α i := hα
  have hp : ((α 0, α 1), ![α 2, α 3, α 4, α 5, α 6, α 7]) ∈ allParams 6 :=
    ⟨⟨h' 0, h' 1⟩, fun i => by fin_cases i <;> exact h' _⟩
  have i := (loops_integral (d := d) (T.loops (α 0) (α 1) ![α 2, α 3, α 4, α 5, α 6, α 7]) s).1
  refine (i.const_mul (Real.exp (-T.inside (α 0) (α 1)))).congr fun u hu => ?_
  rw [uIoc_of_le hs.le] at hu
  rw [point_nine, h _ hp √u (Real.sqrt_pos.mpr hu.1), Real.sq_sqrt hu.1.le, Term.sum]
  ring

/-- **Eight parameters** as two photons and six lines. -/
theorem eight_split {f : (Fin 8 → ℝ) → ℝ} (hf : IntegrableOn f (posT 8)) :
    IntegrableOn (fun t : ℝ × ℝ => ∫ α in posT 6,
        f (Fin.cons t.1 (Fin.cons t.2 α : Fin 7 → ℝ) : Fin 8 → ℝ)) quadrant ∧
      ∫ α in posT 8, f α = ∫ t in quadrant, ∫ α in posT 6,
        f (Fin.cons t.1 (Fin.cons t.2 α : Fin 7 → ℝ) : Fin 8 → ℝ) := by
  have i := integrable_cons hf
  have m := (MeasurePreserving.id (volume.restrict (Ioi (0 : ℝ)))).prod ((posT_split 6).symm _)
  have j := m.integrable_comp_of_integrable i
  have j' : Integrable (fun q : ℝ × ℝ × (Fin 6 → ℝ) =>
      f (Fin.cons q.1 (Fin.cons q.2.1 q.2.2 : Fin 7 → ℝ) : Fin 8 → ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (posT 6)))) := by
    refine j.congr (.of_forall fun q => ?_)
    simp only [Function.comp, Prod.map, split_symm, id]
  have a := (measurePreserving_prodAssoc (volume.restrict (Ioi (0 : ℝ)))
    (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (posT 6))).integrable_comp_of_integrable j'
  have g := a.integral_prod_left
  have g' : IntegrableOn (fun t : ℝ × ℝ => ∫ α in posT 6,
      f (Fin.cons t.1 (Fin.cons t.2 α : Fin 7 → ℝ) : Fin 8 → ℝ)) quadrant := by
    rw [IntegrableOn, Copies.quadrant_measure]
    exact g
  refine ⟨g', ?_⟩
  rw [integral_cons hf, Copies.quadrant_measure]
  refine Eq.trans ?_ (integral_prod _ g).symm
  refine integral_congr_ae ?_
  filter_upwards [i.prod_right_ae] with x hx
  exact integral_cons (f := fun β : Fin 7 → ℝ => f (Fin.cons x β : Fin 8 → ℝ)) hx

/-- A term of a table with two photons, integrated over the lines and then over the photons. -/
theorem table_photons (hI : IntegrableOn (pieceAt S d s) (posT 8)) :
    IntegrableOn (fun t => pieceInt d S t s) quadrant ∧
      tableInt 8 S d s = ∫ t in quadrant, pieceInt d S t s := by
  have e (a b : ℝ) (α : Fin 6 → ℝ) : pieceAt S d s (Fin.cons a (Fin.cons b α : Fin 7 → ℝ) :
      Fin 8 → ℝ) = piece d S s ((a, b), α) := by
    simp only [pieceAt, piece, Copies.nine_point]
  have h := eight_split hI
  simp only [e] at h
  exact h

theorem list_integral {f : ℕ → ℝ × ℝ → ℝ} {v : ℕ → ℝ}
    (h : ∀ k, IntegrableOn (f k) quadrant ∧ ∫ t in quadrant, f k t = v k) (L : List ℕ) :
    IntegrableOn (fun t => (L.map fun k => f k t).sum) quadrant ∧
      ∫ t in quadrant, (L.map fun k => f k t).sum = (L.map v).sum := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(h k).1.add ih.1, by rw [integral_add (h k).1 ih.1, (h k).2, ih.2]⟩

/-- **The integral over the photons of a group of terms.** -/
theorem group_integral (hI : ∀ i k, IntegrableOn (pieceAt (only (classTable i) k) d s) (posT 8))
    (P : Fin 8 → List ℕ) : IntegrableOn (fun t => groupSum d P t s) quadrant ∧
      ∫ t in quadrant, groupSum d P t s = 2 * ∑ i, (classCount i : ℝ) *
        ((P i).map fun k => tableInt 8 (only (classTable i) k) d s).sum := by
  have h (i : Fin 8) := list_integral (f := fun k t => pieceInt d (only (classTable i) k) t s +
    pieceInt d (only (classTable i) k) t.swap s)
    (v := fun k => 2 * tableInt 8 (only (classTable i) k) d s) (fun k => by
      obtain ⟨h1, h2⟩ := table_photons (hI i k)
      obtain ⟨h3, h4⟩ := Euclid.quadrant_swap h1
      exact ⟨h1.add h3, by rw [integral_add h1 h3, h4, ← h2]; ring⟩) (P i)
  have j (i : Fin 8) := (h i).1.const_mul (classCount i : ℝ)
  simp only [groupSum]
  refine ⟨integrable_finsetSum _ fun i _ => j i, ?_⟩
  rw [integral_finsetSum _ fun i _ => j i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, (h i).2, List.sum_map_mul_left]
  ring

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
