/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjLines
public import QED.FourLoop.PowerCounting.FlowFiber

/-!
# Power counting with five bases

Let the lines `i` of a graph with `L` loops have the integer rows `r i` in the loop momenta and the
decay powers `e i`. If there are five families `B 0, …, B 4` of `L` lines each, such that the rows
of each family determine the loop momenta, and if the line `i` occurs at most `e i` times in the
five families together, then the product of the factors `(1 + ‖momentum of i‖) ^ (-e i)` is
integrable, over the energies and over the four-momenta (`integrable_decay`).

The product is at most the sum of the five products `∏ₛ (1 + ‖momentum of B j s‖) ^ (-5)`, and these
are integrable, since `5 > 4`. No bound on the number of loops is needed.

* `Packed`: there are such five families; `Packed.of_detZ` is the test by evaluation, with the
  determinants of the families;
* `ProjLines.powerCount_of_bases`: the hypothesis `PowerCount` of the rational loop integrands.
-/

@[expose] public section

open MeasureTheory
open QED.ChainProof.SetALinkV (nu nu_pos one_le_nu)

namespace QED.PowerCounting

variable {L : ℕ} {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The determinant of an integer matrix by expansion in the first row, for evaluation. -/
def detZ : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, M => ∑ j, (-1) ^ j.val * M 0 j * detZ n fun i k => M i.succ (j.succAbove k)

theorem detZ_eq (n : ℕ) (M : Fin n → Fin n → ℤ) : detZ n M = (Matrix.of M).det := by
  induction n with
  | zero => simp [detZ]
  | succ n ih =>
    rw [detZ, Matrix.det_succ_row_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [ih]; rfl

theorem spans_of_detZ {r : Fin L → Row L} (h : detZ L r ≠ 0) : Spans r := by
  intro x hx
  refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Matrix.of r).map (Int.castRingHom ℝ)) ?_ ?_
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← detZ_eq]
    exact Int.cast_ne_zero.2 h
  · funext i
    simpa [Matrix.mulVec, dotProduct, reading] using hx i

/-- The product of positive numbers `≥ 1` over five places is at least the fifth power of the
smallest one. -/
theorem prod_inv_le_sum {p : Fin 5 → ℝ} (hp : ∀ j, 0 < p j) :
    (∏ j, p j)⁻¹ ≤ ∑ j, (p j ^ 5)⁻¹ := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have h : p m ^ 5 ≤ ∏ j, p j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 5 => p m) (g := p)
      (fun _ _ => (hp m).le) fun j hj => hm j hj
    simpa using this
  exact (inv_anti₀ (pow_pos (hp m) 5) h).trans
    (Finset.single_le_sum (f := fun j => (p j ^ 5)⁻¹)
      (fun j _ => (inv_pos.2 (pow_pos (hp j) 5)).le) (Finset.mem_univ m))

/-- How often the line `i` occurs in the five families. -/
def uses [DecidableEq ι] (B : Fin 5 → Fin L → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun x : Fin 5 × Fin L => B x.1 x.2 = i).card

theorem decay_le [DecidableEq ι] (r : ι → Row L) {e : ι → ℕ} {B : Fin 5 → Fin L → ι}
    (he : ∀ i, uses B i ≤ e i) (x : Fin L → E) :
    ∏ i, (nu (reading (r i) x) ^ e i)⁻¹ ≤ ∑ j, major (fun s => r (B j s)) x := by
  refine le_trans ?_ (prod_inv_le_sum (p := fun j => product (fun s => r (B j s)) x)
    fun j => product_pos _ _)
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun j _ => product_pos _ _) ?_
  have k : ∏ j, product (fun s => r (B j s)) x = ∏ i, nu (reading (r i) x) ^ uses B i := by
    unfold product uses
    rw [← Fintype.prod_prod_type' fun j s => nu (reading (r (B j s)) x),
      ← Finset.prod_fiberwise Finset.univ fun y : Fin 5 × Fin L => B y.1 y.2]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.prod_const]
  rw [k]
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (nu_pos _).le _)
    fun i _ => pow_le_pow_right₀ (one_le_nu _) (he i)

/-- **Power counting with five bases.** -/
theorem integrable_decay [DecidableEq ι] (r : ι → Row L) {e : ι → ℕ} {B : Fin 5 → Fin L → ι}
    (hB : ∀ j, Spans fun s => r (B j s)) (he : ∀ i, uses B i ≤ e i) :
    Integrable (fun x : Fin L → ℝ => ∏ i, (nu (reading (r i) x) ^ e i)⁻¹) ∧
      Integrable fun x : Fin L → Fin 4 → ℝ => ∏ i, (nu (reading (r i) x) ^ e i)⁻¹ := by
  have hc (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
      Continuous fun x : Fin L → E => ∏ i, (nu (reading (r i) x) ^ e i)⁻¹ := by
    refine continuous_finsetProd _ fun i _ => Continuous.inv₀ ?_ fun x =>
      (pow_pos (nu_pos _) _).ne'
    unfold nu reading
    fun_prop
  have h0 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Fin L → E) :
      ‖∏ i, (nu (reading (r i) x) ^ e i)⁻¹‖ ≤ ∑ j, major (fun s => r (B j s)) x := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
      inv_nonneg.2 (pow_nonneg (nu_pos _).le _))]
    exact decay_le r he x
  exact ⟨(integrable_finsetSum _ fun j _ => energy (hB j)).mono' (hc ℝ).aestronglyMeasurable
      (.of_forall (h0 ℝ)),
    (integrable_finsetSum _ fun j _ => euclidean (hB j)).mono' (hc _).aestronglyMeasurable
      (.of_forall (h0 _))⟩

/-- **There are five bases** of the loop momenta among the lines that use the line `i` at most `e i`
times. -/
def Packed [DecidableEq ι] (r : ι → Row L) (e : ι → ℕ) : Prop :=
  ∃ B : Fin 5 → Fin L → ι, (∀ j, Spans fun s => r (B j s)) ∧ ∀ i, uses B i ≤ e i

omit [Fintype ι] in
theorem Packed.of_detZ [DecidableEq ι] {r : ι → Row L} {e : ι → ℕ} (B : Fin 5 → Fin L → ι)
    (hB : ∀ j, detZ L (fun s => r (B j s)) ≠ 0) (he : ∀ i, uses B i ≤ e i) : Packed r e :=
  ⟨B, fun j => spans_of_detZ (hB j), he⟩

omit [Fintype ι] in
theorem Packed.mono [DecidableEq ι] {r : ι → Row L} {e e' : ι → ℕ} (h : Packed r e)
    (he : ∀ i, e i ≤ e' i) : Packed r e' :=
  let ⟨B, hB, hu⟩ := h
  ⟨B, hB, fun i => (hu i).trans (he i)⟩

/-- A line with a numerator of degree `d i` and one denominator counts `2 - d i`. The lines that two
denominators have in common, as the two terms of a regulated photon, may be counted together: `g`
sends the index of a denominator to that of its momentum. -/
theorem _root_.QED.ChainProof.SetECtProj.ProjLines.powerCount_of_bases {κ : Type} [Fintype κ]
    [DecidableEq ι] (S : ChainProof.SetECtProj.ProjLines L κ) (d : κ → ℕ) (hd : ∀ i, d i ≤ 2)
    (r : ι → Row L) (g : κ → ι) (hg : ∀ i, S.row i = r (g i))
    (h : Packed r fun i => ∑ a with g a = i, (2 - d a)) : S.PowerCount d := by
  obtain ⟨B, hB, he⟩ := h
  have k (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Fin L → E) :
      S.maj d x = ∏ i, (nu (reading (r i) x) ^ ∑ a with g a = i, (2 - d a))⁻¹ := by
    unfold ChainProof.SetECtProj.ProjLines.maj
    rw [← Finset.prod_fiberwise Finset.univ g]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have h : ChainProof.SetECtProj.rowv (S.row a) x = reading (r i) x := by
      rw [hg a, (Finset.mem_filter.1 ha).2]
      rfl
    rw [h]
    change nu (reading (r i) x) ^ d a * (nu (reading (r i) x) ^ 2)⁻¹ = _
    have hn := (nu_pos (reading (r i) x)).ne'
    rw [← div_eq_mul_inv, eq_comm, inv_eq_one_div, div_eq_div_iff (pow_ne_zero _ hn)
      (pow_ne_zero _ hn), one_mul, ← pow_add, Nat.add_sub_of_le (hd a)]
  have h := integrable_decay r hB he
  exact ⟨by simpa only [funext (k ℝ)] using h.1, by simpa only [funext (k _)] using h.2⟩

end QED.PowerCounting

end
