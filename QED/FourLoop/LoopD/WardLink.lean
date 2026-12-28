/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Rotation
public import QED.FourLoop.LoopD.WardSum
public import QED.FourLoop.LoopD.WardShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the convergent products have the values of the diagrams

* `value_loop`: the product of a closed loop and an open line is a sum over letters in the place of
  the indices of the photons, with functions that do not contain the loop momentum. The letters and
  the functions are the same for all closed loops;
* `wardAt`: **the two factors of photon momenta** `WardAt`, for each open line with the conditions
  `OpenOk`;
* `subAt_eq`: **`subAt d = bareU d`** for each irrational `d > 1`.
-/

@[expose] public section

open QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopC (Mom Term numer one countF_site one_idx)

namespace QED.FourLoop.LoopD

variable {d : ℝ}

/-- The test that a factor does not contain the loop momentum. -/
def noL : Factor Mom → Bool
  | .site (.vec v) => v 3 = 0
  | .site (.idx _) => true
  | .prop v => v 3 = 0

/-- The conditions for an open line: its lines are the electrons, it does not contain the loop
momentum, the indices of the photons occur once, and the indices `4` and `5` twice or not at
all. -/
def OpenOk (b : Term) : Prop := (∀ i ∈ b.den, i < 7) ∧ (∀ z ∈ b.word, noL z = true) ∧
  (∀ q ∈ indices b.word, q < 6) ∧ (∀ q < 4, (indices b.word).count q = 1) ∧
    ∀ q < 6, 4 ≤ q → (indices b.word).count q = 0 ∨ (indices b.word).count q = 2

instance (b : Term) : Decidable (OpenOk b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem open_count {b : Term} (h : OpenOk b) (q : ℕ) :
    (q < 4 → countF q b.word = 1) ∧ (4 ≤ q → countF q b.word = 0 ∨ countF q b.word = 2) := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  rw [← count_indices]
  refine ⟨h2 q, fun h4 => ?_⟩
  by_cases h6 : q < 6
  · exact h3 q h6 h4
  · exact .inl (List.count_eq_zero.2 fun hq => h6 (h1 q hq))

/-- The lines of the photons and electrons are the same for all orders. -/
theorem ell_same (F : Fin 3) {i : ℕ} (hi : i < 7) : ell F i = ell 0 i := by
  have h : ∀ (F : Fin 3) (i : Fin 7) (a : Fin 5), rowU F i a = rowU 0 i a := by decide
  have h1 := ell_eq F ⟨i, by omega⟩
  have h2 := ell_eq 0 ⟨i, by omega⟩
  rw [line_union] at h1 h2
  rw [show ell F i = _ from h1, show ell 0 i = _ from h2,
    show rowU F i = rowU 0 i from funext (h F ⟨i, hi⟩)]

theorem row_out : ∀ i : Fin 11, i.val < 7 → rowO 0 i 3 = 0 ∧ ∀ a, rowU 0 i a = rowO 0 i a := by
  decide +kernel

theorem ell_out {i : ℕ} (hi : i < 7) : (ell 0 i)⁻¹ ∈ Out := by
  let j : Fin 11 := ⟨i, by omega⟩
  obtain ⟨h1, h2⟩ := row_out j hi
  have h3 : ell 0 i = QED.DimReg.Frac.line (lineO 0) massO j := by
    refine (ell_eq 0 (linesF j)).trans ?_
    rw [line_union, line_order, mass_eqO, show rowU 0 (linesF j) = rowO 0 j from funext h2]
  refine Algebra.subset_adjoin (.inr ⟨j, ?_, by rw [h3]⟩)
  change ((rowO 0 j 3 : ℤ) : ℝ) = 0
  rw [h1, Int.cast_zero]

theorem nums_lt (F : Fin 3) : ∀ w : List (Factor Mom), ∀ i ∈ nums F w, i < 14
  | [], _, h => by simp [nums] at h
  | .site _ :: w, i, h => nums_lt F w i h
  | .prop v :: w, i, h => by
    rcases List.mem_cons.1 h with rfl | h
    · have := num_range F v; omega
    · exact nums_lt F w i h

/-- **The product of a closed loop and an open line** as a sum over letters. -/
theorem value_loop (hd : Irr d) (hd0 : 0 < d) {b : Term} (hb : OpenOk b) :
    ∃ J : List (Fld 4 × (ℕ → Letter Mom)),
      (∀ t ∈ J, t.1 ∈ Out ∧ FourPaired t.2 ∧ NoLoop t.2) ∧
        ∀ (F : Fin 3) (w : List (Factor Mom)) (l : List ℕ) (c : Code), Reads F w l c →
          valueU F d (w, ⟨b.coef, b.word, [0, 1, 2, 3] ++ l ++ b.den⟩) =
            (J.map fun t => V d t.1 t.2 c).sum := by
  have hc := open_count hb
  have hw : HasF (fun v : Mom => v 3 = 0) b.word :=
    ⟨fun v h => of_decide_eq_true (hb.2.1 _ h), fun v h => of_decide_eq_true (hb.2.1 _ h)⟩
  have hfit : ∀ w : List (Factor Mom), (indices w).Perm [0, 1, 2, 3] → Fits w b.word := by
    intro w h q
    rw [countF_four h]
    have h1 := hc q
    split_ifs <;> omega
  obtain ⟨K, hK, hs⟩ := twoWord_eq_sum_first (S := Out.toSubring) (d := dimF d) (B := dotV)
    (P := fun v : Mom => v 3 = 0) ⟨Out.algebraMap_mem d, fun v w hv hw => dotV_free hv hw⟩
    dotV_comm 1 (Subring.one_mem _) b.word hw fun q => by have := hc q; omega
  set y : Fld 4 := b.coef * (([0, 1, 2, 3] ++ b.den).map fun i => (ell 0 i)⁻¹).prod with hy
  have hyO : y ∈ Out := by
    refine mul_mem (intCast_mem _ _) (Subalgebra.list_prod_mem _ fun z hz => ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    refine ell_out ?_
    rcases List.mem_append.1 hi with hi | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    · exact hb.1 i hi
  have hg : ∀ t ∈ K, y * t.1 ∈ Out ∧ FourPaired t.2 ∧ NoLoop t.2 := by
    intro t ht
    obtain ⟨m1, -, m3, m4⟩ := hK t ht
    refine ⟨mul_mem hyO m1, fun q => ?_, m3⟩
    have := m4 [.site (.idx 0), .site (.idx 1), .site (.idx 2), .site (.idx 3)]
      (hfit _ (by decide)) q
    simpa [Factor.sub, Letter.sub, countF_site, add_assoc] using this
  refine ⟨K.map fun t => (y * t.1, t.2), fun t ht => ?_, fun F w l c h => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact hg s hs
  have h2 := h.2.1
  have hden : ∀ i ∈ [0, 1, 2, 3] ++ l ++ b.den, i < 14 := by
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (hi | hi) | hi
    · omega
    · exact nums_lt F w i (h2.mem_iff.1 hi)
    · have := hb.1 i hi; omega
  have e1 : (([0, 1, 2, 3] ++ b.den).map fun i => (ell 0 i)⁻¹) =
      ([0, 1, 2, 3] ++ b.den).map fun i => (ell F i)⁻¹ := by
    refine List.map_congr_left fun i hi => ?_
    rw [ell_same F]
    rcases List.mem_append.1 hi with hi | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    · exact hb.1 i hi
  rw [valueU_eq F hd hd0 hden, ratio, numer_dot]
  have e2 : b.coef * twoWord (dimF d) dotV 1 1 w b.word *
      (([0, 1, 2, 3] ++ l ++ b.den).map fun i => (ell F i)⁻¹).prod =
        (K.map fun t => y * t.1 * wordQ d 1 (w.map (Factor.sub t.2))).sum := by
    rw [hs w (hfit w h.2.2.1), hy, e1, List.map_append, List.map_append, List.prod_append,
      List.prod_append, den_eq h.1 h2, List.map_append, List.prod_append,
      ← List.sum_map_mul_left, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [wordQ, denom_sub, map_one]
    ring
  refine (congrArg _ e2).trans ?_
  rw [map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨m1, m2, m3⟩ := hg t ht
  exact val_code hd hd0 m1 m2 m3 h

theorem sum_swap {α β : Type*} (f : α → β → ℂ) (J : List α) : ∀ C : List β,
    (C.map fun c => (J.map fun t => f t c).sum).sum = (J.map fun t => (C.map (f t)).sum).sum
  | [] => by simp
  | c :: C => by
    simp only [List.map_cons, List.sum_cons, sum_swap f J C, List.sum_map_add]

theorem sum_two {α β : Type*} {R : α → β → Prop} {f : α → ℂ} {g : β → ℂ}
    (h : ∀ a c, R a c → f a = g c) {A : List α} {C : List β} (hR : List.Forall₂ R A C) :
    (A.map f).sum = (C.map g).sum := by
  induction hR with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h _ _ h1, ih]

/-- The values of a list of closed loops with a list of open lines. -/
theorem valL_sum (F : Fin 3) (d : ℝ) (L : List Term) : valL F d L = ((boxes F).map fun a =>
    (L.map fun b => valueU F d (a.word, ⟨a.coef * b.coef, b.word,
      [0, 1, 2, 3] ++ a.den ++ b.den⟩)).sum).sum := by
  rw [valL, full]
  generalize boxes F = A
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map, List.map_cons,
      List.sum_cons]
    rfl

/-- The two factors of photon momenta for one open line. -/
theorem wardAt_one (hd : Irr d) (hd0 : 0 < d) {b : Term} (hb : OpenOk b) : WardAt d [b] := by
  obtain ⟨J, hJ, hv⟩ := value_loop hd hd0 hb
  have e0 (F : Fin 3) : valL F d [b] =
      ((boxCodes F).map fun c => (J.map fun t => V d t.1 t.2 c).sum).sum := by
    rw [valL_sum]
    simp only [List.map_cons, List.map_nil, List.sum_singleton]
    refine sum_two (R := fun a c => a.coef = 1 ∧ Reads F a.word a.den c) (fun a c h => ?_)
      (reads_boxes F)
    rw [h.1, one_mul]
    exact hv F a.word a.den c h.2
  have e1 (F : Fin 3) : valL F d [b] =
      (J.map fun t => ((boxCodes F).map (V d t.1 t.2)).sum).sum :=
    (e0 F).trans (sum_swap (fun (t : Fld 4 × (ℕ → Letter Mom)) c => V d t.1 t.2 c) J (boxCodes F))
  have e2 (F : Fin 3) : plainL F d [b] = (J.map fun t => V d t.1 t.2 (plainCode F)).sum := by
    rw [plainL, List.map_singleton, List.map_singleton, List.sum_singleton]
    exact hv F _ _ _ (reads_plain F)
  rw [WardAt]
  simp only [e1, e2, Fin.sum_univ_three, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨m1, m2, m3⟩ := hJ t ht
  have := codeSum hd hd0 t.1 m1 t.2 m2 m3
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
  exact this.symm

theorem valL_cons (F : Fin 3) (d : ℝ) (b : Term) (L : List Term) :
    valL F d (b :: L) = valL F d [b] + valL F d L := by
  simp only [valL_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.sum_map_add]

/-- **The two factors of photon momenta** for a list of open lines. -/
theorem wardAt (hd : Irr d) (hd0 : 0 < d) : ∀ L : List Term, (∀ b ∈ L, OpenOk b) → WardAt d L
  | [], _ => by
    have h (F : Fin 3) : valL F d [] = 0 := by simp [valL_sum]
    simp [WardAt, h, plainL]
  | b :: L, h => by
    have h1 := wardAt_one hd hd0 (h b List.mem_cons_self)
    have h2 := wardAt hd hd0 L fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h3 (F : Fin 3) : plainL F d (b :: L) = plainL F d [b] + plainL F d L := by simp [plainL]
    rw [WardAt] at h1 h2 ⊢
    simp only [valL_cons _ _ b L, h3, Finset.sum_add_distrib, h1, h2]

theorem open_lineP : ∀ b ∈ lineP, OpenOk b := by decide +kernel

theorem open_lineS : ∀ b ∈ [lineS], OpenOk b := by decide +kernel

theorem open_lineM : ∀ b ∈ lineM, OpenOk b := by decide +kernel

/-- **The convergent products have the values of the eighteen diagrams.** -/
theorem subAt_eq (hd : Irr d) (h1 : 1 < d) : subAt d = bareU d :=
  have h0 : 0 < d := by linarith
  subAt_eq_bareU hd h1 (wardAt hd h0 _ open_lineP) (wardAt hd h0 _ open_lineS)
    (wardAt hd h0 _ open_lineM) (rotationAt hd h0)

end QED.FourLoop.LoopD

end
