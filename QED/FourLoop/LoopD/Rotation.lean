/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracRotation
public import QED.FourLoop.LoopD.ValueLink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the rotation of the external momentum in the dimension `d`

The closed loop with its photons is a sum over letters in the place of the four common indices.
The coefficients contain only scalar products of loop momenta, so they do not change if all loop
momenta are rotated, and `QED.DimReg.Frac.value_rotation` applies to the open line.

* `ratio_word`: the rational function of a diagram as a sum over the letters;
* `sum_wordsE`: the six words with one spatial insertion are the insertions in the open line;
* `rotation_order`: the identity for each order of the photons on the closed loop;
* `rotationAt`: **the identity `RotationAt`**.
-/

@[expose] public section

open Set QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopC (Mom Term numer ix sl el)

namespace QED.FourLoop.LoopD

variable {F : Fin 3} {d : ℝ}

/-- The open line without insertion. -/
def bareLine : List (Factor Mom) := line fun _ => []

/-- The lines of the photons and of the closed loop. -/
noncomputable def outerP (F : Fin 3) : Fld 4 :=
  (([0, 1, 2, 3, 8, 9, 10, 7] : List ℕ).map fun i => (ell F i)⁻¹).prod

/-- The lines of the open line as functions of their momenta. -/
theorem ell_electron (F j : Fin 3) : ell F (4 + j.val) = lineV 1 (LoopC.ext + k j) := by
  have h := (isLines F).electron j
  rw [lineV, map_one, one_pow]
  exact h

/-- The lines of the photons and of the loop do not change under the rotation. -/
theorem ell_still (F : Fin 3) (i : Fin 14) (h : rowU F i 4 = 0) :
    (ell F i)⁻¹ ∈ still (lineU F) massU := by
  have h1 : ell F i = dotV (rowU F i) (rowU F i) + algebraMap ℝ (Fld 4) (massU i) := by
    rw [ell_eq, line_eq, dotV]
    simp only [lineU, map_mul, map_intCast]
  refine still_inv ?_ (by rw [ell_eq]; exact line_inv_mem (shell_union F).on (mem_univ i))
  rw [h1]
  exact add_mem (still_dotV h h) (still_real _)

theorem outer_still (F : Fin 3) : outerP F ∈ still (lineU F) massU := by
  refine Subring.list_prod_mem _ fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have h : ∀ F : Fin 3, ∀ i ∈ [0, 1, 2, 3, 8, 9, 10, 7], ∃ j : Fin 14, j.val = i ∧
    rowU F j 4 = 0 := by decide
  obtain ⟨j, rfl, hj⟩ := h F i hi
  exact ell_still F j hj

/-- The lines `l` are those of the propagators of the word `w`. -/
def Lined (w : List (Factor Mom)) (l : List ℕ) : Prop :=
  ∀ F, (l.map fun i => (ell F i)⁻¹).prod = (denom 1 w)⁻¹

theorem denom_sub (σ : ℕ → Letter Mom) (w : List (Factor Mom)) :
    denom (L := 4) 1 (w.map (Factor.sub σ)) = denom 1 w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with z | v
    · simpa [Factor.sub] using ih
    · exact congrArg (lineV 1 v * ·) ih

/-- **The rational function of a diagram** as a sum over the letters of the closed loop. -/
theorem ratio_word {K : List (Fld 4 × (ℕ → Letter Mom))}
    (hK : ∀ w, twoWord (dimF d) dotV 1 1 (loopWord F) w =
      (K.map fun t => t.1 * wordTrace (dimF d) dotV 1 (w.map (Factor.sub t.2))).sum)
    {w : List (Factor Mom)} {l : List ℕ} (hl : Lined w l) :
    ratio F d (loopWord F, ⟨1, w, [0, 1, 2, 3, 8, 9, 10, 7] ++ l⟩) =
      (K.map fun t => outerP F * t.1 * wordQ d 1 (w.map (Factor.sub t.2))).sum := by
  rw [ratio, numer_dot, hK, List.map_append, List.prod_append, hl F, Int.cast_one, one_mul,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [wordQ, denom_sub, map_one, outerP]
  ring

/-- One insertion `z` on the line `j`, closed with `z`. -/
def oneAt (z : Factor Mom) : Fin 3 → List (Factor Mom)
  | 0 => [z, ix 0, el (k 0), z, el (k 0), ix 1, el (k 1), ix 2, el (k 2), ix 3]
  | 1 => [z, ix 0, el (k 0), ix 1, el (k 1), z, el (k 1), ix 2, el (k 2), ix 3]
  | 2 => [z, ix 0, el (k 0), ix 1, el (k 1), ix 2, el (k 2), z, el (k 2), ix 3]

theorem wordsE_eq : wordsE = (spatial 4).flatMap fun z => (List.finRange 3).map (oneAt z) := rfl

/-- The lines of these words. -/
def oneDen : Fin 3 → List ℕ := ![[4, 4, 5, 6], [4, 5, 5, 6], [4, 5, 6, 6]]

theorem electrons_oneAt : ∀ z ∈ spatial 4, ∀ j, electrons (oneAt z j) = oneDen j := by
  decide +kernel

theorem ell_el (F : Fin 3) : ell F 4 = lineV 1 (LoopC.ext + k 0) ∧
    ell F 5 = lineV 1 (LoopC.ext + k 1) ∧ ell F 6 = lineV 1 (LoopC.ext + k 2) :=
  ⟨ell_electron F 0, ell_electron F 1, ell_electron F 2⟩

/-- The lines belong to the propagators of the words with one insertion. -/
theorem lined_oneAt {z : Factor Mom} (hz : z ∈ spatial 4) (j : Fin 3) :
    Lined (oneAt z j) (oneDen j) := by
  intro F
  obtain ⟨h4, h5, h6⟩ := ell_el F
  have hs : ∃ y, z = .site y := by
    simp only [spatial, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨y, rfl⟩ := hs
  match j with
  | 0 =>
    change ([4, 4, 5, 6].map fun i => (ell F i)⁻¹).prod = _
    simp only [h4, h5, h6, oneAt, ix, el, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, denom_site, denom_prop, denom_nil, mul_inv, inv_one]
  | 1 =>
    change ([4, 5, 5, 6].map fun i => (ell F i)⁻¹).prod = _
    simp only [h4, h5, h6, oneAt, ix, el, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, denom_site, denom_prop, denom_nil, mul_inv, inv_one]
  | 2 =>
    change ([4, 5, 6, 6].map fun i => (ell F i)⁻¹).prod = _
    simp only [h4, h5, h6, oneAt, ix, el, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, denom_site, denom_prop, denom_nil, mul_inv, inv_one]

/-- The lines of the open line without insertion. -/
theorem lined_bare (z : Letter Mom) : Lined (.site z :: bareLine) [4, 5, 6] := by
  intro F
  obtain ⟨h4, h5, h6⟩ := ell_el F
  change _ = (denom 1 [.site z, ix 0, el (k 0), ix 1, el (k 1), ix 2, el (k 2), ix 3])⁻¹
  simp only [h4, h5, h6, ix, el, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, denom_site, denom_prop, denom_nil, mul_inv, inv_one]

/-- The external momentum of the words is the last generator. -/
theorem extV_eq : extV 4 = LoopC.ext := by decide

/-- **The six words** are the insertions in the open line, closed with the inserted letter. -/
theorem sum_wordsE (d : ℝ) {σ : ℕ → Letter Mom} (h4 : σ 4 = .idx 4) :
    (wordsE.map fun w => wordQ d 1 (w.map (Factor.sub σ))).sum =
      closedSum (L := 4) d 1 (.idx 4) (bareLine.map (Factor.sub σ)) +
        closedSum (L := 4) d 1 (.vec (extV 4)) (bareLine.map (Factor.sub σ)) := by
  have he : LoopC.ext 4 = 1 := by decide
  have hk : ∀ j, k j 4 = 0 := by decide
  rw [extV_eq]
  simp [wordsE_eq, spatial, List.finRange_succ, oneAt, closedSum, bareLine, line, inserts, ix, el,
    sl, Factor.sub, Letter.sub, h4, he, hk]
  ring

/-- **The rotation for one order** of the photons on the closed loop. -/
theorem rotation_order (F : Fin 3) (hd : Irr d) (hd0 : 0 < d) :
    wordsL F d wordsE = ((d - 1 : ℝ) : ℂ) * plainL F d [lineS] := by
  have hS : ∀ F, (∀ q, countF q (loopWord F) = if q < 4 then 1 else 0) ∧
      ∀ z ∈ loopWord F, off z = true := by
    have h : ∀ F, (indices (loopWord F)).Perm [0, 1, 2, 3] ∧ ∀ z ∈ loopWord F, off z = true := by
      decide
    exact fun F => ⟨countF_four (h F).1, (h F).2⟩
  have hf := (hS F).1
  obtain ⟨K, hK, hs⟩ := twoWord_eq_sum (S := still (lineU F) massU) (d := dimF d) (B := dotV)
    (P := fun v : Mom => v 4 = 0) (M := 1) ⟨still_real d, fun v w => still_dotV⟩
    (Subring.one_mem _) 1 (loopWord F)
    ⟨fun v h => of_decide_eq_true ((hS F).2 _ h), fun v h => of_decide_eq_true ((hS F).2 _ h)⟩
    fun q => by rw [hf]; split_ifs <;> omega
  have hl : ∀ w ∈ wordsE, Lined w (electrons w) := by
    intro w hw
    rw [wordsE_eq] at hw
    obtain ⟨z, hz, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    rw [electrons_oneAt z hz]
    exact lined_oneAt hz j
  have h1 : wordsL F d wordsE = val F d (K.map fun t => outerP F * t.1 *
      (wordsE.map fun w => wordQ d 1 (w.map (Factor.sub t.2))).sum).sum := by
    have h (w) (hw : w ∈ wordsE) : valueU F d (plainTerm F w) = val F d (K.map fun t =>
        outerP F * t.1 * wordQ d 1 (w.map (Factor.sub t.2))).sum := by
      rw [valueU_eq F hd hd0 (den_plain F w), ← ratio_word hs (hl w hw)]
      congr 2
    have hsum : ∀ W : List (List (Factor Mom)), (∀ w ∈ W, w ∈ wordsE) → wordsL F d W =
        val F d (K.map fun t => outerP F * t.1 *
          (W.map fun w => wordQ d 1 (w.map (Factor.sub t.2))).sum).sum := by
      intro W
      induction W with
      | nil => simp [wordsL]
      | cons w W ih =>
        intro hW
        have h' := ih fun w hw => hW w (List.mem_cons_of_mem _ hw)
        rw [wordsL] at h' ⊢
        rw [List.map_cons, List.sum_cons, h', h w (hW w List.mem_cons_self), ← map_add,
          ← List.sum_map_add]
        refine congrArg _ (congrArg List.sum (List.map_congr_left fun t _ => ?_))
        rw [List.map_cons, List.sum_cons, mul_add]
    exact hsum _ fun _ h => h
  have h2 : plainL F d [lineS] = val F d (K.map fun t => outerP F * t.1 *
      wordQ d 1 (.site (.vec (extV 4)) :: bareLine.map (Factor.sub t.2))).sum := by
    have e : ringTerm F lineS = (loopWord F, ⟨1, .site (.vec (extV 4)) :: bareLine,
      [0, 1, 2, 3, 8, 9, 10, 7] ++ [4, 5, 6]⟩) := by rw [extV_eq]; rfl
    rw [plainL, List.map_singleton, List.map_singleton, List.sum_singleton, e,
      valueU_eq F hd hd0 (by
        change ∀ a ∈ [0, 1, 2, 3, 8, 9, 10, 7, 4, 5, 6], a < 14
        decide), ratio_word hs (lined_bare _)]
    rfl
  rw [h1, h2, ← Complex.real_smul]
  simp only [map_list_sum, List.map_map, List.smul_sum]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨m1, m2, m3, m4⟩ := hK t ht
  have h4 : t.2 4 = .idx 4 := m2 4 (by rw [hf]; rfl)
  have hx := (still (lineU F) massU).mul_mem (outer_still F) m1
  have hp : PairedF (.site (.idx 4) :: .site (.idx 4) :: bareLine.map (Factor.sub t.2)) := by
    have hb : (indices bareLine).Perm [0, 1, 2, 3] := by decide
    have := m4 (letters (ix 4 :: ix 4 :: bareLine)) fun q => by
      rw [count_letters, hf]
      simp only [ix, countF_idx, countF_four hb]
      split_ifs <;> omega
    rw [← letters_sub] at this
    intro q
    rw [← count_letters]
    simpa [ix, Factor.sub, Letter.sub, h4] using this q
  have hprop : ∀ v, .prop v ∈ bareLine.map (Factor.sub t.2) → ∃ j, v = LoopC.ext + k j := by
    intro v h
    simp only [bareLine, line, List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, ix,
      el, Factor.sub, List.mem_cons, List.not_mem_nil, reduceCtorEq, Factor.prop.injEq, false_or,
      or_false] at h
    rcases h with h | h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have key := value_rotation (M := 1) (shell_union F) hd hx.1 hx.2 4
    (bareLine.map (Factor.sub t.2)) hp (fun v h => by
      obtain ⟨z, hz, e⟩ := List.mem_map.1 h
      rcases z with (w | n) | w
      · have : ∀ z ∈ bareLine, letters [z] = [] ∨ (indices [z]).length = 1 := by decide
        have := this _ hz
        simp [letters, indices] at this
      · exact m3 n v (Factor.site.inj e)
      · exact absurd e (by simp [Factor.sub]))
    (fun v h => by
      obtain ⟨j, rfl⟩ := hprop v h
      rw [← ell_electron F j]
      have e := ell_eq F ⟨4 + j.val, by omega⟩
      rw [show ell F (4 + j.val) = _ from e]
      exact line_inv_mem (shell_union F).on (mem_univ _))
    (by
      rw [denom_sub]
      have h := lined_bare (.idx 4) F
      rw [denom_site] at h
      intro h0
      rw [h0, inv_zero, List.prod_eq_zero_iff] at h
      obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      exact inv_ne_zero (ell_ne F i) hi)
  simp only [Function.comp_apply]
  rw [sum_wordsE d h4]
  exact key

/-- **The identity `RotationAt`**: the sum over the spatial insertions, closed with the same
matrix, has `d - 1` times the value of the open line closed with the external momentum. -/
theorem rotationAt (hd : Irr d) (hd0 : 0 < d) : RotationAt d := by
  rw [RotationAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun F _ => rotation_order F hd hd0

end QED.FourLoop.LoopD

end
