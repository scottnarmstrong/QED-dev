/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopOuterTensor
public import QED.FourLoop.SetFour.LoopHosts
public import QED.FourLoop.SetFour.LoopTransverse

/-!
# The bound of the loop with a mass insertion

* `massRing_eq`: the 24 graphs with a mass insertion are the loops with five sites with the five
  mass insertions, summed over the orders of the photons and the places of the derivative;
* `exists_massTensor_bound`: the tensor with a mass insertion vanishes at soft photons and decays
  when all three photons are hard.
-/

@[expose] public section

open MeasureTheory Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-- The letters after the external photon: the photons in the order `i`, with `γ_ρ` on the line
`t`. -/
def baseWord (i : Fin 6) (t : Fin 4) : List Letter :=
  (List.ofFn fun r : Fin 3 => Fin.castLE (by norm_num) (source i r)).insertIdx t 5

private theorem perm_mass (i : Fin 6) :
    ((List.finRange 4).flatMap fun v => softWords (wordM i v)).Perm
      (((List.finRange 4).filter fun t => ∃ r, source i r = 2 ∧ t.val ≤ r.val).flatMap fun t =>
        (List.finRange 5).map fun j : Fin 5 => (baseWord i t).insertIdx j.val 6) := by
  revert i
  decide

/-- A word of four letters with a mass insertion. -/
private theorem val_mass (U : Mat) (V : Letter → Mat) (hV : V 6 = 1) (k₁ k₃ L : E4)
    (a b c d : Letter) (j : Fin 5) : val U V k₁ k₃ ([a, b, c, d].insertIdx j 6) (L, 0) =
      five ![U, V a, V b, V c, V d]
        (let P : Fin 5 → E4 := fun j => L + total (([a, b, c, d].drop j).map (site V k₁ k₃ 0))
         Function.update (props P) j (propE (P j) * propE (P j))) := by
  have h6 : site V k₁ k₃ 0 6 = (1, 0) := by simp [site, hV, flow]
  have h1 (s : Letter) : (site V k₁ k₃ 0 s).1 = V s := rfl
  rw [five_eq]
  fin_cases j <;>
    simp [val, run, total, h6, h1, props, Function.update, Matrix.mul_assoc]

private theorem letter_flow (k₁ k₃ l : E4) (r : Fin 3) :
    flow k₁ k₃ l (Fin.castLE (by norm_num) r) = -outMom k₁ k₃ r := by
  fin_cases r <;> simp [flow, outMom]

/-- **The letters of a loop with five sites**: the sites after the external photon, and the momenta
of the lines. -/
theorem base_letters (i : Fin 6) (t : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (V : Letter → Mat)
    (hV : ∀ r : Fin 3, V (Fin.castLE (by norm_num) r) = gammaE (a r)) (h5 : V 5 = gammaE ρ) :
    ∃ b c d e : Letter, baseWord i t = [b, c, d, e] ∧
      ![gammaE u, V b, V c, V d, V e] = (fun n => gammaE (wordSite i t a u ρ n)) ∧
      (∀ k₁ k₃ (n : Fin 5), total (([b, c, d, e].drop n).map (site V k₁ k₃ 0)) =
        wordMom i t k₁ k₃ n) ∧
      ∀ k₁ k₃ l, ∀ s ∈ [b, c, d, e], flow k₁ k₃ l s = flow k₁ k₃ 0 s := by
  set x : Fin 3 → Letter := fun r => Fin.castLE (by norm_num) (source i r) with hxd
  have hx (r : Fin 3) : V (x r) = gammaE (a (source i r)) := hV _
  have hl (k₁ k₃ l : E4) (r : Fin 3) : flow k₁ k₃ l (x r) = flow k₁ k₃ 0 (x r) :=
    (letter_flow k₁ k₃ l _).trans (letter_flow k₁ k₃ 0 _).symm
  have h50 (k₁ k₃ l : E4) : flow k₁ k₃ l 5 = flow k₁ k₃ 0 5 := by simp [flow]
  have hf (k₁ k₃ : E4) (r : Fin 3) : (site V k₁ k₃ 0 (x r)).2 = -outMom k₁ k₃ (source i r) :=
    letter_flow k₁ k₃ 0 _
  have hf5 (k₁ k₃ : E4) : (site V k₁ k₃ 0 5).2 = 0 := by simp [site, flow]
  suffices H : ∃ b c d e : Letter, baseWord i t = [b, c, d, e] ∧
      ![gammaE u, V b, V c, V d, V e] = (fun n => gammaE (wordSite i t a u ρ n)) ∧
      (∀ k₁ k₃ (n : Fin 5), total (([b, c, d, e].drop n).map (site V k₁ k₃ 0)) =
        wordMom i t k₁ k₃ n) ∧ ∀ s ∈ [b, c, d, e], s = 5 ∨ ∃ r, s = x r by
    obtain ⟨b, c, d, e, h1, h2, h3, h4⟩ := H
    refine ⟨b, c, d, e, h1, h2, h3, fun k₁ k₃ l s hs => ?_⟩
    rcases h4 s hs with rfl | ⟨r, rfl⟩
    · exact h50 k₁ k₃ l
    · exact hl k₁ k₃ l r
  fin_cases t
  · refine ⟨5, x 0, x 1, x 2, by simp [baseWord, List.ofFn_succ, hxd], ?_,
      fun k₁ k₃ n => ?_, by simp⟩
    · rw [h5, hx, hx, hx]
      funext n
      fin_cases n <;> rfl
    · fin_cases n <;>
        simp [total, hf, hf5, wordMom, baseMom, Fin.sum_univ_three, Fin.predAbove] <;> abel
  · refine ⟨x 0, 5, x 1, x 2, by simp [baseWord, List.ofFn_succ, hxd], ?_,
      fun k₁ k₃ n => ?_, by simp⟩
    · rw [h5, hx, hx, hx]
      funext n
      fin_cases n <;> rfl
    · fin_cases n <;>
        simp [total, hf, hf5, wordMom, baseMom, Fin.sum_univ_three, Fin.predAbove] <;> abel
  · refine ⟨x 0, x 1, 5, x 2, by simp [baseWord, List.ofFn_succ, hxd], ?_,
      fun k₁ k₃ n => ?_, by simp⟩
    · rw [h5, hx, hx, hx]
      funext n
      fin_cases n <;> rfl
    · fin_cases n <;>
        simp [total, hf, hf5, wordMom, baseMom, Fin.sum_univ_three, Fin.predAbove] <;> abel
  · refine ⟨x 0, x 1, x 2, 5, by simp [baseWord, List.ofFn_succ, hxd], ?_,
      fun k₁ k₃ n => ?_, by simp⟩
    · rw [h5, hx, hx, hx]
      funext n
      fin_cases n <;> rfl
    · fin_cases n <;>
        simp [total, hf, hf5, wordMom, baseMom, Fin.sum_univ_three, Fin.predAbove] <;> abel
private theorem val_base (i : Fin 6) (t : Fin 4) (j : Fin 5) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : val (gammaE u) (vertM (Fin.append a a) ρ) k₁ k₃
      ((baseWord i t).insertIdx j 6) (L, 0) =
        five (fun n => gammaE (wordSite i t a u ρ n))
          (Function.update (props fun n => L + wordMom i t k₁ k₃ n) j
            (propE (L + wordMom i t k₁ k₃ j) * propE (L + wordMom i t k₁ k₃ j))) := by
  obtain ⟨b, c, d, e, h1, h2, h3, -⟩ := base_letters i t a u ρ (vertM (Fin.append a a) ρ)
    (fun r => by fin_cases r <;> rfl) rfl
  rw [h1, val_mass _ _ rfl, h2]
  simp only [h3]

/-- **The graphs with a mass insertion are loops with five sites and five mass insertions.** -/
theorem massRing_eq (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    massRing k₁ k₃ L a u ρ = ∑ i : Fin 6, ∑ t : Fin 4, wordCoeff i t *
      massFive (fun j => gammaE (wordSite i t a u ρ j)) fun j => L + wordMom i t k₁ k₃ j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [softRing_mass]
  set g : List Letter → ℂ := fun w =>
    val (gammaE u) (vertM (Fin.append a a) ρ) k₁ k₃ w (L, 0) with hg
  have h1 : ∑ v : Fin 4, ((softWords (wordM i v)).map g).sum =
      (((List.finRange 4).flatMap fun v => softWords (wordM i v)).map g).sum := by
    rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, ← List.sum_ofFn,
      List.ofFn_eq_map]
    rfl
  have h2 (t : Fin 4) : (((List.finRange 5).map
      fun j : Fin 5 => (baseWord i t).insertIdx j.val 6).map g).sum =
      massFive (fun j => gammaE (wordSite i t a u ρ j)) fun j => L + wordMom i t k₁ k₃ j := by
    rw [List.map_map, massFive, ← List.sum_ofFn, List.ofFn_eq_map]
    exact congrArg List.sum (List.map_congr_left fun j _ => val_base i t j k₁ k₃ L a u ρ)
  have h3 (l : List (Fin 4)) : (((l.filter fun t => ∃ r, source i r = 2 ∧ t.val ≤ r.val).flatMap
      fun t => (List.finRange 5).map
        fun j : Fin 5 => (baseWord i t).insertIdx j.val 6).map g).sum =
      (l.map fun t => wordCoeff i t * massFive (fun j => gammaE (wordSite i t a u ρ j))
        fun j => L + wordMom i t k₁ k₃ j).sum := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
      by_cases h : ∃ r, source i r = 2 ∧ t.val ≤ r.val
      · rw [wordCoeff, ite_eq_left h, one_mul, ← h2 t]
        simp [h]
      · rw [wordCoeff, ite_eq_right h, zero_mul, zero_add]
        simp [h]
  rw [h1, ((perm_mass i).map g).sum_eq, h3, ← List.sum_ofFn, List.ofFn_eq_map]

/-- **The bound of the tensor with a mass insertion.** It vanishes at soft photons and decays when
all three photons are hard. -/
theorem exists_massTensor_bound : ∃ C δ : ℝ, 0 < δ ∧ ∀ (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4), ‖massTensor k₁ k₃ a u ρ‖ ≤
      C * (min 1 (‖k₁‖ + ‖k₃‖) ^ δ * (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-δ)) := by
  obtain ⟨C, hC, h⟩ := tensor_bound
  obtain ⟨K, hK, hn⟩ := near_mass
  set F : (Fin 5 → Fin 4) → (Fin 5 → E4) → ℂ := fun m => massFive fun i => gammaE (m i) with hF
  have hc (m : Fin 5 → Fin 4) : Continuous (F m) := by
    have e (P : Fin 5 → E4) (j i : Fin 5) :
        Function.update (props P) j (propE (P j) * propE (P j)) i =
          if i = j then propE (P i) * propE (P i) else propE (P i) := by
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij, ite_eq_right hij]; rfl
    have hp (i : Fin 5) : Continuous fun P : Fin 5 → E4 => propE (P i) :=
      continuous_propE.comp (continuous_apply i)
    have hs (j i : Fin 5) : Continuous fun P : Fin 5 → E4 =>
        if i = j then propE (P i) * propE (P i) else propE (P i) := by
      split_ifs
      · exact (hp i).matrix_mul (hp i)
      · exact hp i
    refine continuous_finsetSum _ fun j _ => ?_
    simp only [five_eq, e]
    have f (i : Fin 5) := (continuous_const (y := gammaE (m i))).matrix_mul (hs j i)
    exact ((f 0).matrix_mul ((f 1).matrix_mul ((f 2).matrix_mul
      ((f 3).matrix_mul (f 4))))).matrix_trace
  have hb : LoopBounds K F := ⟨fun m => (hc m).measurable, hn⟩
  have e (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : massTensor k₁ k₃ a u ρ =
      ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ L, wordSum F k₁ k₃ L a u ρ := by
    simp only [massTensor, massRing_eq]
    rfl
  have hpi : ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
  have hw (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ∑ μ, (k₁ μ : ℂ) *
      ∫ L, wordSum F k₁ k₃ L (Function.update a 0 μ) u ρ = 0 := by
    have := (transverse_massTensor k₁ k₃).first a u ρ
    simp only [e, mul_left_comm _ (((Real.pi ^ 2 : ℝ) : ℂ)⁻¹), ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left hpi
  refine ⟨C * K, 1 / 96, by norm_num, fun k₁ k₃ a u ρ => ?_⟩
  rw [e, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h hK hb hw k₁ k₃ a u ρ)
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))

end QED.FourLoop.LoopB

end
