/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopIntegrals
import QED.Integration.LoopWickLineIBP
import Mathlib.Tactic.FinCases

/-!
# Sums of words whose integral vanishes

The integral `wordInt` of a word is over the loop momentum `L` and the inner momentum `l`, with a
weight `ψ l` and a measure `ν` for `l`. The two-loop case has the volume and the propagator of the
inner photon, the one-loop case the unit mass at zero.

* `sum_places_eq_zero`: the sum over all places of a photon contracted with its momentum;
* `sum_rotations_eq_zero`: the sum over all places of a vertex `γ` at zero momentum, where the
  integrand is a derivative in the loop momentum;
* `sum_pairs_eq_zero`: the sum over all places of a photon and of a vertex `γ` before it, up to
  the words with this `γ` in place of the photon.
-/

@[expose] public section

open Filter Topology Matrix MeasureTheory
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

variable {ν : Measure E4} {ψ : E4 → ℂ}

/-- The integral of a word with the weight `ψ` for the inner momentum. -/
noncomputable def wordInt (ν : Measure E4) (ψ : E4 → ℂ) (U : Mat) (V : Letter → Mat) (k₁ k₃ : E4)
    (w : List Letter) : ℂ := ∫ x, ψ x.2 * val U V k₁ k₃ w x ∂((volume : Measure E4).prod ν)

/-- The integral of a word converges absolutely. -/
def WordOk (ν : Measure E4) (ψ : E4 → ℂ) (w : List Letter) : Prop :=
  ∀ (U : Mat) (V : Letter → Mat) (k₁ k₃ : E4),
    Integrable (fun x => ψ x.2 * val U V k₁ k₃ w x) ((volume : Measure E4).prod ν)

/-- The integral of a finite sum. -/
theorem sum_int {α : Type*} (f : α → E4 × E4 → ℂ) (Z : List α)
    (h : ∀ z ∈ Z, Integrable (fun x => ψ x.2 * f z x) ((volume : Measure E4).prod ν)) :
    Integrable (fun x => ψ x.2 * (Z.map fun z => f z x).sum) ((volume : Measure E4).prod ν) ∧
      ∫ x, ψ x.2 * (Z.map fun z => f z x).sum ∂((volume : Measure E4).prod ν) =
        (Z.map fun z => ∫ x, ψ x.2 * f z x ∂((volume : Measure E4).prod ν)).sum := by
  induction Z with
  | nil => simp
  | cons z Z ih =>
    obtain ⟨i, e⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have h0 := h z List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact ⟨h0.add i, by rw [integral_add h0 i, e]⟩

variable [SFinite ν]

private theorem sum_trace {α : Type*} (U : Mat) (f : α → Mat) (Z : List α) :
    (Z.map fun z => trace (U * f z)).sum = trace (U * (Z.map f).sum) := by
  induction Z with
  | nil => simp
  | cons z Z ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, trace_add]

private theorem sum_flatMap {α β : Type*} (R : List α) (g : α → List β) (f : β → ℂ)
    (h : ∀ r ∈ R, ((g r).map f).sum = 0) : ((R.flatMap g).map f).sum = 0 := by
  induction R with
  | nil => simp
  | cons r R ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, h r List.mem_cons_self,
      ih fun r hr => h r (List.mem_cons_of_mem _ hr), add_zero]

private theorem integral_shear {f : E4 × E4 → ℂ} (hf : Integrable f (volume.prod ν)) {h : E4 → E4}
    (hh : Measurable h) : Integrable (fun x : E4 × E4 => f (x.1 + h x.2, x.2)) (volume.prod ν) ∧
      ∫ x : E4 × E4, f (x.1 + h x.2, x.2) ∂(volume.prod ν) = ∫ x, f x ∂(volume.prod ν) := by
  have hs := shear (ν := ν) hh
  refine ⟨hs.integrable_comp_of_integrable hf, ?_⟩
  rw [← hs.map_eq] at hf
  rw [← integral_map hs.aemeasurable hf.aestronglyMeasurable, hs.map_eq]

/-! ### All places of a photon -/

/-- **The sum over all places of a photon contracted with its momentum.** -/
theorem sum_places_eq_zero {U : Mat} {V : Letter → Mat} {k₁ k₃ k : E4} {p : Letter}
    (hV : V p = slashE (castE k)) (hp : ∀ l, flow k₁ k₃ l p = -k) {T R : List (List Letter)}
    (hT : T.Perm (R.flatMap (ins p))) (hT' : ∀ w ∈ T, WordOk ν ψ w) (hR : ∀ w ∈ R, WordOk ν ψ w) :
    (T.map (wordInt ν ψ U V k₁ k₃)).sum = 0 := by
  rw [(hT.map _).sum_eq]
  refine sum_flatMap R _ _ fun r hr => ?_
  have hi : ∀ w ∈ ins p r, WordOk ν ψ w := fun w hw =>
    hT' w (hT.mem_iff.mpr (List.mem_flatMap.mpr ⟨r, hr, hw⟩))
  have h1 := (sum_int (ν := ν) (ψ := ψ) (val U V k₁ k₃) (ins p r) fun w hw => hi w hw U V k₁ k₃).2
  have e (x : E4 × E4) : ((ins p r).map fun w => val U V k₁ k₃ w x).sum =
      val U V k₁ k₃ r (x.1 + -k, x.2) - val U V k₁ k₃ r x := by
    have h := run_ward x.1 k (r.map (site V k₁ k₃ x.2))
    have hs : site V k₁ k₃ x.2 p = (slashE (castE k), -k) := by rw [site, hV, hp]
    rw [← hs, map_ins, List.map_map] at h
    simp only [val]
    rw [sum_trace U fun w : List Letter => run x.1 (w.map (site V k₁ k₃ x.2))]
    have h' : ((ins p r).map fun w => run x.1 (w.map (site V k₁ k₃ x.2))).sum = _ := h
    rw [h', mul_sub, trace_sub, sub_eq_add_neg x.1 k]
  have h0 := hR r hr U V k₁ k₃
  have h2 := integral_shear h0 (h := fun _ => -k) measurable_const
  change ((ins p r).map fun w => ∫ x, ψ x.2 * val U V k₁ k₃ w x ∂(volume.prod ν)).sum = 0
  rw [← h1]
  simp only [e, mul_sub]
  rw [integral_sub h2.1 h0, h2.2, sub_self]

/-! ### The derivative in the loop momentum -/

private theorem hasDerivAt_val (X : Mat) (V : Letter → Mat) (k₁ k₃ l : E4) (ρ : Fin 4)
    (b : List Letter) (L : E4) (t : ℝ) :
    HasDerivAt (fun u : ℝ => val X V k₁ k₃ b (L + u • axis ρ, l))
      (trace (X * -((ins (gammaE ρ, 0) (b.map (site V k₁ k₃ l))).map
        (run (L + t • axis ρ))).sum)) t := by
  simp only [val, trace, diag_apply, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_run ρ _ L t j i).const_mul _

private theorem weight_le_last (b : List Letter) (x : E4 × E4) :
    ((turns b).map (lineWeight x)).prod ≤ (1 + ‖x.1‖)⁻¹ := by
  induction b with
  | nil => simp [turns, lineWeight]
  | cons s b ih =>
    simp only [turns, List.map_cons, List.prod_cons]
    have h0 : 0 ≤ ((turns b).map (lineWeight x)).prod := List.prod_nonneg fun a ha => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp ha
      exact (lineWeight_pos _ _).le
    exact (mul_le_of_le_one_left h0 (lineWeight_le_one _ _)).trans ih

private theorem val_decay (X : Mat) (V : Letter → Mat) (k₁ k₃ l : E4) (ρ : Fin 4)
    (b : List Letter) (L : E4) {f : Filter ℝ} (hf : Tendsto (fun u : ℝ => |u|) f atTop) :
    Tendsto (fun u : ℝ => val X V k₁ k₃ b (L + u • axis ρ, l)) f (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := norm_val_le X V k₁ k₃ b
  have hn (u : ℝ) : |u| - ‖L‖ ≤ ‖L + u • axis ρ‖ := by
    have h1 : ‖u • axis ρ‖ = |u| := by
      rw [norm_smul, axis, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have h2 := norm_sub_le (L + u • axis ρ) L
    rw [add_sub_cancel_left, h1] at h2
    linarith
  have hle (u : ℝ) : ‖val X V k₁ k₃ b (L + u • axis ρ, l)‖ ≤ C * (1 + ‖L + u • axis ρ‖)⁻¹ :=
    (hb _).trans (mul_le_mul_of_nonneg_left (weight_le_last b _) hC)
  have ht : Tendsto (fun u : ℝ => C * (1 + ‖L + u • axis ρ‖)⁻¹) f (𝓝 (C * 0)) := by
    refine (tendsto_inv_atTop_zero.comp ?_).const_mul C
    refine tendsto_atTop_mono (fun u => ?_) (tendsto_atTop_add_const_right f (1 - ‖L‖) hf)
    linarith [hn u]
  rw [mul_zero] at ht
  exact squeeze_zero_norm hle ht

/-- **The sum over all places of a vertex `γ_ρ` at zero momentum** is a derivative in the loop
momentum, so its integral is zero. -/
theorem integral_deriv_eq_zero (X : Mat) (V : Letter → Mat) (k₁ k₃ : E4) (ρ : Fin 4)
    (b : List Letter) (hi : Integrable (fun x : E4 × E4 => ψ x.2 * trace (X *
      ((ins (gammaE ρ, 0) (b.map (site V k₁ k₃ x.2))).map (run x.1)).sum)) (volume.prod ν)) :
    ∫ x : E4 × E4, ψ x.2 * trace (X * ((ins (gammaE ρ, 0) (b.map (site V k₁ k₃ x.2))).map
      (run x.1)).sum) ∂(volume.prod ν) = 0 := by
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_left_ae] with l hl
  have hz (f : Filter ℝ) (hf : Tendsto (fun u : ℝ => |u|) f atTop) (L : E4) :
      Tendsto (fun u : ℝ => -ψ l * val X V k₁ k₃ b (L + u • axis ρ, l)) f (𝓝 0) := by
    simpa using (val_decay X V k₁ k₃ l ρ b L hf).const_mul (-ψ l)
  refine QED.Integration.LoopWick.integral_eq_zero_of_line_decay_loopWick (v := axis ρ)
    (F := fun L => -ψ l * val X V k₁ k₃ b (L, l)) hl (fun L t => ?_)
    (hz _ tendsto_abs_atBot_atTop) (hz _ tendsto_abs_atTop_atTop)
  refine ((hasDerivAt_val X V k₁ k₃ l ρ b L t).const_mul (-ψ l)).congr_deriv ?_
  rw [mul_neg, trace_neg, neg_mul_neg]

/-! ### Rotations -/

/-- The two ends of the inner photon exchanged. -/
def turnBack (w : List Letter) : List Letter := w.map ![0, 1, 2, 4, 3, 5, 6]

/-- The orientation in which the end `3` of the inner photon comes first. -/
def orient (w : List Letter) : List Letter :=
  if w.idxOf 4 < w.idxOf 3 then turnBack w else w

/-- All rotations of the closed word `0 :: b`. -/
def rotations (b : List Letter) : List (List Letter) :=
  (splits b).map fun p => orient (p.2 ++ 0 :: p.1)

private theorem val_turnBack {V : Letter → Mat} (hV : V 3 = V 4) (U : Mat) (k₁ k₃ : E4)
    (w : List Letter) (x : E4 × E4) :
    val U V k₁ k₃ (turnBack w) (x.1, -x.2) = val U V k₁ k₃ w x := by
  have h (s : Letter) : site V k₁ k₃ (-x.2) (![0, 1, 2, 4, 3, 5, 6] s) = site V k₁ k₃ x.2 s := by
    fin_cases s <;> simp [site, flow, hV]
  simp only [val, turnBack, List.map_map, Function.comp_def, h]

private theorem flip_mp [ν.IsNegInvariant] :
    MeasurePreserving (fun x : E4 × E4 => (x.1, -x.2)) (volume.prod ν) (volume.prod ν) :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg ν)

/-- A word and its orientation have the same integral. -/
private theorem orient_int [ν.IsNegInvariant] (hψ : ∀ l, ψ (-l) = ψ l) {V : Letter → Mat}
    (hV : V 3 = V 4) (U : Mat) (k₁ k₃ : E4) {w : List Letter} (hw : WordOk ν ψ (orient w)) :
    Integrable (fun x => ψ x.2 * val U V k₁ k₃ w x) (volume.prod ν) ∧
      wordInt ν ψ U V k₁ k₃ w = wordInt ν ψ U V k₁ k₃ (orient w) := by
  have h0 := hw U V k₁ k₃
  unfold orient at h0 ⊢
  split_ifs at h0 ⊢ with h
  · have hm := flip_mp (ν := ν)
    have e : (fun x => ψ x.2 * val U V k₁ k₃ w x) =
        (fun x => ψ x.2 * val U V k₁ k₃ (turnBack w) x) ∘ fun x : E4 × E4 => (x.1, -x.2) := by
      funext x
      simp only [Function.comp_apply, val_turnBack hV, hψ]
    refine ⟨e ▸ hm.integrable_comp_of_integrable h0, ?_⟩
    unfold wordInt
    rw [e]
    rw [← hm.map_eq] at h0
    exact (integral_map hm.aemeasurable h0.aestronglyMeasurable).symm.trans (by rw [hm.map_eq])
  · exact ⟨h0, rfl⟩

/-- **The sum over all places of a vertex `γ` at zero momentum.** `T` is a list of words which
consists of all rotations of closed words. -/
theorem sum_rotations_eq_zero [ν.IsNegInvariant] (hψ : ∀ l, ψ (-l) = ψ l) {V : Letter → Mat}
    (hV : V 3 = V 4) (u : Fin 4) (k₁ k₃ : E4) {T B : List (List Letter)}
    (hT : T.Perm (B.flatMap rotations)) (hT' : ∀ w ∈ T, WordOk ν ψ w)
    (hB : ∀ b ∈ B, ∀ l, ((0 :: b).map (flow k₁ k₃ l)).sum = 0) :
    (T.map (wordInt ν ψ (gammaE u) V k₁ k₃)).sum = 0 := by
  rw [(hT.map _).sum_eq]
  refine sum_flatMap B _ _ fun b hb => ?_
  set f : List Letter × List Letter → E4 × E4 → ℂ := fun p x =>
    val (gammaE u) V k₁ k₃ (p.2 ++ 0 :: p.1) (x.1 + total (p.2.map (site V k₁ k₃ x.2)), x.2) with hf
  have hm (w : List Letter) : Measurable fun l : E4 => total (w.map (site V k₁ k₃ l)) := by
    have hs (s : Letter) : Measurable fun l : E4 => flow k₁ k₃ l s := by
      fin_cases s <;> simp [flow] <;> fun_prop
    induction w with
    | nil => simp [total]
    | cons s w ih =>
      simp only [List.map_cons, total_cons]
      exact (hs s).add ih
  have h1 (p) (hp : p ∈ splits b) := orient_int hψ hV (gammaE u) k₁ k₃ (hT' _ (hT.mem_iff.mpr
    (List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem (f := fun p : List Letter × List Letter =>
      orient (p.2 ++ 0 :: p.1)) hp⟩)))
  have h2 (p) (hp : p ∈ splits b) := integral_shear (h1 p hp).1 (hm p.2)
  have h3 := sum_int (ν := ν) (ψ := ψ) f (splits b) fun p hp => (h2 p hp).1
  have e (x : E4 × E4) : ((splits b).map fun p => f p x).sum =
      trace (V 0 * ((ins (gammaE u, 0) (b.map (site V k₁ k₃ x.2))).map (run x.1)).sum) := by
    have ht : total (site V k₁ k₃ x.2 0 :: b.map (site V k₁ k₃ x.2)) = 0 := by
      rw [← List.map_cons, total, List.map_map]
      exact hB b hb x.2
    have h := trace_rotate (gammaE u) (site V k₁ k₃ x.2 0) (b.map (site V k₁ k₃ x.2)) ht x.1
    rw [map_splits, List.map_map] at h
    rw [show (site V k₁ k₃ x.2 0).1 = V 0 from rfl] at h
    rw [h]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [hf, val, Function.comp_apply, List.map_append, List.map_cons]
  simp only [e] at h3
  rw [integral_deriv_eq_zero _ _ _ _ _ _ h3.1] at h3
  rw [rotations, List.map_map, h3.2]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [Function.comp_apply, ← (h1 p hp).2]
  exact (h2 p hp).2.symm

/-! ### A photon and a vertex before it -/

/-- **The sum over all places of a photon and of a vertex `γ_ρ` before it.** The words with `γ_ρ`
in place of the photon remain. -/
theorem sum_pairs_eq_zero {U : Mat} {V : Letter → Mat} {k₁ k₃ k : E4} {ρ : Fin 4}
    (hV : V 2 = slashE (castE k)) (hk : k₃ = -k) (h5 : V 5 = gammaE ρ)
    {T B : List (List Letter)} (hT : T.Perm (B.flatMap (pairs 5 2)))
    (hT' : ∀ w ∈ T, WordOk ν ψ w) (hB : ∀ b ∈ B, 2 ∉ b)
    (h₁ : ∀ w ∈ B.flatMap (ins 5), WordOk ν ψ w) (h₂ : ∀ w ∈ B.flatMap (ins 2), WordOk ν ψ w)
    (h₀ : ((B.flatMap (ins 2)).map
      (wordInt ν ψ U (Function.update V 2 (gammaE ρ)) k₁ k₃)).sum = 0) :
    (T.map (wordInt ν ψ U V k₁ k₃)).sum = 0 := by
  set V' := Function.update V 2 (gammaE ρ)
  have key : ∀ b ∈ B, ((pairs 5 2 b).map (wordInt ν ψ U V k₁ k₃)).sum =
      -((ins 2 b).map (wordInt ν ψ U V' k₁ k₃)).sum := by
    intro b hb
    have i0 := sum_int (ν := ν) (ψ := ψ) (val U V k₁ k₃) (pairs 5 2 b) fun w hw =>
      hT' w (hT.mem_iff.mpr (List.mem_flatMap.mpr ⟨b, hb, hw⟩)) U V k₁ k₃
    have i1 := sum_int (ν := ν) (ψ := ψ) (val U V k₁ k₃) (ins 5 b) fun w hw =>
      h₁ w (List.mem_flatMap.mpr ⟨b, hb, hw⟩) U V k₁ k₃
    have i2 := sum_int (ν := ν) (ψ := ψ) (val U V' k₁ k₃) (ins 2 b) fun w hw =>
      h₂ w (List.mem_flatMap.mpr ⟨b, hb, hw⟩) U V' k₁ k₃
    have s5 (l : E4) : site V k₁ k₃ l 5 = (gammaE ρ, 0) := by rw [site, h5]; rfl
    have s2 (l : E4) : site V k₁ k₃ l 2 = (slashE (castE k), -k) := by
      rw [site, hV, ← hk]; rfl
    have s2' (l : E4) : site V' k₁ k₃ l 2 = (gammaE ρ, -k) := by
      rw [site, show V' 2 = gammaE ρ from Function.update_self .., ← hk]; rfl
    have hb' (l : E4) : b.map (site V' k₁ k₃ l) = b.map (site V k₁ k₃ l) :=
      List.map_congr_left fun s hs => by
        have : s ≠ 2 := fun h => hB b hb (h ▸ hs)
        simp only [site, V', Function.update_of_ne this]
    have e5 (x : E4 × E4) : ((ins 5 b).map fun w => val U V k₁ k₃ w x).sum = trace (U *
        ((ins (gammaE ρ, 0) (b.map (site V k₁ k₃ x.2))).map (run x.1)).sum) := by
      simp only [val]
      rw [sum_trace U fun w : List Letter => run x.1 (w.map (site V k₁ k₃ x.2)), ← s5 x.2, map_ins,
        List.map_map]
      rfl
    have e2 (x : E4 × E4) : ((ins 2 b).map fun w => val U V' k₁ k₃ w x).sum = trace (U *
        ((ins (gammaE ρ, -k) (b.map (site V k₁ k₃ x.2))).map (run x.1)).sum) := by
      simp only [val]
      rw [sum_trace U fun w : List Letter => run x.1 (w.map (site V' k₁ k₃ x.2)), ← hb', ← s2' x.2,
        map_ins, List.map_map]
      rfl
    have e0 (x : E4 × E4) : ((pairs 5 2 b).map fun w => val U V k₁ k₃ w x).sum =
        ((ins 5 b).map fun w => val U V k₁ k₃ w (x.1 + -k, x.2)).sum -
          ((ins 2 b).map fun w => val U V' k₁ k₃ w x).sum := by
      rw [e5, e2]
      simp only [val]
      rw [sum_trace U fun w : List Letter => run x.1 (w.map (site V k₁ k₃ x.2))]
      have h := run_ward_pair x.1 k (gammaE ρ) (b.map (site V k₁ k₃ x.2))
      rw [← s5 x.2, ← s2 x.2, map_pairs, List.map_map] at h
      have h' : ((pairs 5 2 b).map fun w => run x.1 (w.map (site V k₁ k₃ x.2))).sum = _ := h
      rw [h', mul_sub, trace_sub, s5, sub_eq_add_neg x.1 k]
    have i1' := integral_shear i1.1 (h := fun _ => -k) measurable_const
    have z : ∫ x, ψ x.2 * ((ins 5 b).map fun w => val U V k₁ k₃ w x).sum ∂(volume.prod ν) = 0 := by
      have h := i1.1
      simp only [e5] at h ⊢
      exact integral_deriv_eq_zero _ _ _ _ _ _ h
    change ((pairs 5 2 b).map fun w => ∫ x, ψ x.2 * val U V k₁ k₃ w x ∂(volume.prod ν)).sum =
      -((ins 2 b).map fun w => ∫ x, ψ x.2 * val U V' k₁ k₃ w x ∂(volume.prod ν)).sum
    rw [← i0.2, ← i2.2]
    simp only [e0, mul_sub]
    rw [integral_sub i1'.1 i2.1, i1'.2, z, zero_sub]
  rw [(hT.map _).sum_eq]
  have hsum : ∀ B' : List (List Letter), (∀ b ∈ B', b ∈ B) →
      ((B'.flatMap (pairs 5 2)).map (wordInt ν ψ U V k₁ k₃)).sum =
        -((B'.flatMap (ins 2)).map (wordInt ν ψ U V' k₁ k₃)).sum := by
    intro B' h
    induction B' with
    | nil => simp
    | cons b B' ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
        List.sum_append, key b (h b List.mem_cons_self),
        ih fun b hb => h b (List.mem_cons_of_mem _ hb), neg_add]
  rw [hsum B fun _ h => h, h₀, neg_zero]

end QED.FourLoop.LoopB

end
