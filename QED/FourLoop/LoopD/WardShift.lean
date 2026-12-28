/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.WardTurn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the closed loops of the three orders and their codes

* `Reads`: a closed loop of an order, with its lines, is the loop of a code after a shift of the
  loop momentum and a rotation of the word; `reads_plain` and `reads_boxes` check this for the
  loops `loopWord` and `boxes`;
* `val_code`: **the value of such a loop** is the value `V` of its code;
* `den_eq`: the lines of the loop are the propagators of its word.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopC (Mom Term)

namespace QED.FourLoop.LoopD

/-! ### The shifts of the loop momentum -/

/-- What is added to `l`, so that `l` is the line after the photon `2`. -/
def sh : Fin 3 → Mom := ![![0, 0, 1, 0, 0], 0, ![1, -1, 1, 0, 0]]

/-- The matrix that adds `w` to the loop momentum. -/
def shZ (w : Mom) : Matrix (Fin 5) (Fin 5) ℤ :=
  of fun a b => (if a = b then 1 else 0) + if a = 3 then w b else 0

/-- A momentum after the shift. -/
def shV (F : Fin 3) (v : Mom) : Mom := v ᵥ* shZ (sh F)

theorem fix_sh : ∀ F, FixExt (L := 4) ((shZ (sh F)).map Int.cast) ∧
    FixExt (L := 4) ((shZ (-sh F)).map Int.cast) := by
  have h : ∀ F, (∀ j : Fin 4, shZ (sh F) (Fin.last 4) j.castSucc = 0 ∧
      shZ (-sh F) (Fin.last 4) j.castSucc = 0) ∧ shZ (sh F) (Fin.last 4) (Fin.last 4) = 1 ∧
        shZ (-sh F) (Fin.last 4) (Fin.last 4) = 1 := by decide
  intro F
  exact ⟨⟨fun j => by rw [map_apply, ((h F).1 j).1, Int.cast_zero],
    by rw [map_apply, (h F).2.1]; simp⟩, ⟨fun j => by rw [map_apply, ((h F).1 j).2, Int.cast_zero],
    by rw [map_apply, (h F).2.2]; simp⟩⟩

theorem sh_mul (F : Fin 3) : ((shZ (sh F)).map Int.cast : Matrix _ _ ℝ) *
    (shZ (-sh F)).map Int.cast = 1 := by
  have h : ∀ F, shZ (sh F) * shZ (-sh F) = 1 := by decide
  have h1 := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℤ => A.map (Int.castRingHom ℝ)) (h F)
  simp only [Matrix.map_mul] at h1
  refine (show _ = _ from h1).trans ?_
  ext a b
  simp [one_apply]

theorem sh_det (F : Fin 3) :
    |(loopBlock (L := 4) ((shZ (-sh F)).map Int.cast : Matrix _ _ ℝ)).det| = 1 := by
  have h : (loopBlock (L := 4) ((shZ (-sh F)).map Int.cast : Matrix _ _ ℝ)).det =
      (((of fun a b : Fin 4 => shZ (-sh F) a.castSucc b.castSucc).det : ℤ) : ℝ) :=
    (Int.cast_det (R := ℝ) (of fun a b : Fin 4 => shZ (-sh F) a.castSucc b.castSucc)).symm
  have h1 : ∀ F, (of fun a b : Fin 4 => shZ (-sh F) a.castSucc b.castSucc).det = 1 := by
    decide +kernel
  rw [h, h1]
  norm_num

theorem sh_inj (F : Fin 3) :
    Function.Injective (substP (L := 4) ((shZ (sh F)).map Int.cast)) :=
  substP_injective (fix_sh F).1 (fix_sh F).2 (sh_mul F)

theorem sh_low {F : Fin 3} {v : Mom} (h : v 3 = 0) : shV F v = v := by
  have h1 : ∀ a b, shZ (sh F) a b = (if a = b then 1 else 0) + if a = 3 then sh F b else 0 :=
    fun a b => rfl
  funext b
  simp only [shV, vecMul, dotProduct, h1, mul_add, Finset.sum_add_distrib]
  simp [h]

/-! ### The lines -/

/-- The order of the photons `0, 1, 3` for each of the three orders on the loop. -/
def ordO : Fin 3 → Fin 6 := ![4, 0, 3]

/-- The number of a line of the loop after the shift. -/
def toO : Fin 3 → Fin 11 → Fin 11 := ![![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7],
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], ![0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]]

theorem toO_inj : ∀ F, Function.Injective (toO F) := by decide

theorem sh_row : ∀ (F : Fin 3) (i : Fin 11),
    (∀ a, shV F (rowU F i) a = rowO (ordO F) (toO F i) a) ∧ (toO F i < 4 ↔ i < 4) := by
  decide +kernel

theorem low_row : ∀ (F : Fin 3) (i : Fin 11), rowO 0 i 3 = 0 → ∀ a, rowU F i a = rowO 0 i a := by
  decide +kernel

theorem line_union (F : Fin 3) (i : Fin 14) : Frac.line (lineU F) massU i =
    dotV (rowU F i) (rowU F i) + algebraMap ℝ (Fld 4) (massU i) := by
  rw [line_eq, dotV]
  simp only [lineU, map_mul, map_intCast]

theorem mass_eqO (i : Fin 11) : massU (linesF i) = massO i := by
  have h : ∀ i : Fin 11, linesF i < 4 ↔ i < 4 := by decide
  rw [massU, massO]
  simp only [h i]

/-- The functions of the photons and of the open line, for the lines of one order. -/
theorem out_union (F : Fin 3) {x : Fld 4} (hx : x ∈ Out) :
    x ∈ reg (lineU F) massU (range linesF) := by
  refine Algebra.adjoin_le ?_ hx
  rintro y (⟨a, b, -, -, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact dot_mem _ _
  · have h : rowO 0 i 3 = 0 := Int.cast_eq_zero.1 hi
    have e : Frac.line (lineO 0) massO i = Frac.line (lineU F) massU (linesF i) := by
      rw [line_order, line_union, mass_eqO, show rowU F (linesF i) = rowO 0 i from
        funext (low_row F i h)]
    rw [e]
    exact line_inv_mem (shell_union F).on (mem_range_self i)

/-! ### Loops and their codes -/

/-- The number of the line of the loop with the momentum `v`. -/
def num (F : Fin 3) (v : Mom) : ℕ :=
  if ∀ a, v a = rowU F 7 a then 7 else if ∀ a, v a = rowU F 8 a then 8 else
    if ∀ a, v a = rowU F 9 a then 9 else 10

/-- The test that a propagator is a line of the loop, and that a vector is without `l`. -/
def onLoop (F : Fin 3) : Factor Mom → Bool
  | .site (.vec v) => v 3 = 0
  | .site (.idx _) => true
  | .prop v => ∀ a, v a = rowU F (num F v) a

/-- The numbers of the lines of a word. -/
def nums (F : Fin 3) : List (Factor Mom) → List ℕ
  | [] => []
  | .site _ :: w => nums F w
  | .prop v :: w => num F v :: nums F w

/-- The test that two factors agree. -/
def same2 : Factor Mom → Factor Mom → Bool
  | .site (.vec v), .site (.vec w) => ∀ a, v a = w a
  | .site (.idx q), .site (.idx r) => q = r
  | .prop v, .prop w => ∀ a, v a = w a
  | _, _ => false

theorem same2_eq : ∀ {y z : Factor Mom}, same2 y z = true → y = z
  | .site (.vec v), .site (.vec w), h =>
    congrArg (fun v => Factor.site (.vec v)) (funext (of_decide_eq_true h))
  | .site (.idx q), .site (.idx r), h =>
    congrArg (fun v => Factor.site (.idx v)) (of_decide_eq_true h)
  | .prop v, .prop w, h => congrArg Factor.prop (funext (of_decide_eq_true h))
  | .site (.vec _), .site (.idx _), h => absurd h (by simp [same2])
  | .site (.idx _), .site (.vec _), h => absurd h (by simp [same2])
  | .site (.vec _), .prop _, h => absurd h (by simp [same2])
  | .site (.idx _), .prop _, h => absurd h (by simp [same2])
  | .prop _, .site (.vec _), h => absurd h (by simp [same2])
  | .prop _, .site (.idx _), h => absurd h (by simp [same2])

/-- The test that two words agree. -/
def sameW : List (Factor Mom) → List (Factor Mom) → Bool
  | [], [] => true
  | y :: v, z :: w => same2 y z && sameW v w
  | _, _ => false

theorem sameW_eq : ∀ {v w : List (Factor Mom)}, sameW v w = true → v = w
  | [], [], _ => rfl
  | y :: v, z :: w, h => by
    rw [sameW, Bool.and_eq_true] at h
    rw [same2_eq h.1, sameW_eq h.2]
  | [], _ :: _, h => absurd h (by simp [sameW])
  | _ :: _, [], h => absurd h (by simp [sameW])

/-- A word after the shift. -/
def shW (F : Fin 3) (w : List (Factor Mom)) : List (Factor Mom) := w.map (Factor.on (shV F))

/-- **The loop `a` of the order `F` is the loop of the code `c`** after the shift and a rotation of
the word, and its lines are those of the word. -/
def Reads (F : Fin 3) (w : List (Factor Mom)) (l : List ℕ) (c : Code) : Prop :=
  (∀ z ∈ w, onLoop F z = true) ∧ l.Perm (nums F w) ∧ (indices w).Perm [0, 1, 2, 3] ∧ Full c ∧
    In (ordO F) c ∧ ∃ n < 13, sameW (toWord (fun q => .idx q) c)
      ((shW F w).drop n ++ (shW F w).take n) = true

instance (F : Fin 3) (w : List (Factor Mom)) (l : List ℕ) (c : Code) : Decidable (Reads F w l c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∃ n < 13, _))

/-- The loops with four plain vertices. -/
theorem reads_plain : ∀ F, Reads F (loopWord F) [8, 9, 10, 7] (plainCode F) := by decide +kernel

/-- The loops with two factors of photon momenta. -/
theorem reads_boxes (F : Fin 3) : List.Forall₂ (fun a c => a.coef = 1 ∧ Reads F a.word a.den c)
    (boxes F) (boxCodes F) := by
  have h : ∀ F : Fin 3, (boxes F).length = (boxCodes F).length ∧
      ∀ t ∈ (boxes F).zip (boxCodes F), t.1.coef = 1 ∧ Reads F t.1.word t.1.den t.2 := by
    decide +kernel
  exact List.forall₂_iff_zip.2 ⟨(h F).1, fun hab => (h F).2 _ hab⟩

theorem num_range (F : Fin 3) (v : Mom) : 7 ≤ num F v ∧ num F v < 11 := by
  unfold num; split_ifs <;> omega

theorem ell_num {F : Fin 3} {v : Mom} (h : ∀ a, v a = rowU F (num F v) a) :
    ell F (num F v) = lineV 1 v := by
  have h1 := num_range F v
  have h2 := ell_dot F ⟨num F v, by omega⟩ (by simp [Fin.lt_def]; omega)
  rw [show rowU F _ = v from (funext h).symm] at h2
  rw [show ell F (num F v) = _ from h2, lineV, map_one, one_pow]
  rfl

/-- **The lines of the loop** are the propagators of its word. -/
theorem den_eq {F : Fin 3} {l : List ℕ} : ∀ {w : List (Factor Mom)},
    (∀ z ∈ w, onLoop F z = true) → l.Perm (nums F w) →
      (l.map fun i => (ell F i)⁻¹).prod = (denom 1 w)⁻¹ := by
  intro w hw hl
  rw [(hl.map _).prod_eq]
  clear hl
  induction w with
  | nil => simp [nums]
  | cons z w ih =>
    have h := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
    rcases z with z | v
    · rw [nums, denom_site, h]
    · rw [nums, denom_prop, List.map_cons, List.prod_cons, h,
        ell_num (of_decide_eq_true (hw _ List.mem_cons_self)), mul_inv]

theorem toWord_sub (σ : ℕ → Letter Mom) : ∀ c : Code,
    (toWord (fun q => .idx q) c).map (Factor.sub σ) = toWord σ c
  | [] => rfl
  | t :: c => by
    have h : ∀ i : Fin 6, Letter.sub σ (lett (fun q => .idx q) i) = lett σ i := by
      intro i; fin_cases i <;> rfl
    rw [toWord, toWord, List.map_cons, List.map_cons, toWord_sub σ c, Factor.sub, Factor.sub, h]

/-- The shift of a word in which the indices are replaced. -/
theorem shift_sub {F : Fin 3} {σ : ℕ → Letter Mom} (hσ : NoLoop σ) (w : List (Factor Mom)) :
    (w.map (Factor.sub σ)).map (Factor.on (shV F)) = (shW F w).map (Factor.sub σ) := by
  rw [shW, List.map_map, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  rcases z with (v | q) | v
  · rfl
  · change Factor.site ((σ q).on (shV F)) = .site (σ q)
    rcases e : σ q with v | r
    · rw [Letter.on, sh_low (hσ q v e)]
    · rfl
  · rfl

variable {d : ℝ} (hd : Irr d) (hd0 : 0 < d) {x : Fld 4} (hx : x ∈ Out) {σ : ℕ → Letter Mom}

include hd hd0 hx in
/-- **The value of a loop of one order** is the value of its code. -/
theorem val_code (hσ : FourPaired σ) (hl : NoLoop σ) {F : Fin 3} {w : List (Factor Mom)}
    {l : List ℕ} {c : Code} (h : Reads F w l c) :
    val F d (x * wordQ d 1 (w.map (Factor.sub σ))) = V d x σ c := by
  obtain ⟨h1, -, -, h3, h4, n, -, h5⟩ := h
  have h6 := congrArg (List.map (Factor.sub σ)) (sameW_eq h5)
  rw [toWord_sub, List.map_append] at h6
  have hp := paired_code hσ h3
  rw [h6] at hp
  have hw : subst _ (sh_inj F) (wordQ d 1 (w.map (Factor.sub σ))) = wordQ d 1 (toWord σ c) := by
    rw [subst_wordQ_int (fix_sh F).1 (sh_inj F), h6, wordQ_append_comm hp, ← List.map_append,
      List.take_append_drop, ← shift_sub hl]
    rfl
  have hx1 : subst _ (sh_inj F) x = x := subst_free (u := lineO 0) (m := massO) (j := 3)
    (fix_sh F).1 (fun a ha b => by
      have h1 : shZ (sh F) a b = (if a = b then 1 else 0) + if a = 3 then sh F b else 0 := rfl
      rw [map_apply, h1, ite_eq_right (show ¬a = 3 from ha), add_zero]
      simp only [eq_comm (a := a)]
      split_ifs <;> simp) hx
  have hy : x * wordQ d 1 (w.map (Factor.sub σ)) ∈ reg (lineU F) massU (range linesF) := by
    refine mul_mem (out_union F hx) (wordQ_reg fun v hv => ?_)
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hv
    rcases z with z | v'
    · exact absurd e (by simp [Factor.sub])
    · obtain rfl : v' = v := by simpa [Factor.sub] using e
      have h7 := num_range F v'
      rw [← ell_num (of_decide_eq_true (h1 _ hz)),
        show ell F (num F v') = _ from ell_eq F ⟨num F v', by omega⟩]
      exact line_inv_mem (shell_union F).on ⟨⟨num F v', h7.2⟩, rfl⟩
  have hu (i : Fin 11) : lineU F (linesF i) ᵥ* (shZ (sh F)).map Int.cast =
      lineO (ordO F) (toO F i) := by
    funext a
    rw [lineO, ← (sh_row F i).1]
    simp [shV, vecMul, dotProduct, lineU, linesF]
  have hb (F : Fin 3) (i : Fin 4) : ∃ j, toO F j = (![0, 1, 3, 7] : Fin 4 → Fin 11) i := by
    revert F i; decide
  choose b hb using hb F
  have e := value_move (hi := sh_inj F) (shell_union F) (shell_order (ordO F)) hd hd0 (fix_sh F).1
    (fix_sh F).2 (sh_mul F) (sh_det F) (f := linesF) (f' := ⟨toO F, toO_inj F⟩)
    (fun i => by rw [hu]; rfl) (fun i => by
      rw [mass_eqO]
      change massO i = massO (toO F i)
      rw [massO, massO]; simp only [(sh_row F i).2])
    (base_family F) ⟨b, by
      have e : (of fun k => loopPart (L := 4)
          (lineO (ordO F) ∘ (⟨toO F, toO_inj F⟩ : Fin 11 ↪ Fin 11)) (b k)) = of fun k =>
            loopPart (L := 4) (lineO (ordO F)) ((![0, 1, 3, 7] : Fin 4 → Fin 11) k) := by
        ext k a
        change lineO (ordO F) (toO F (b k)) _ = lineO (ordO F) _ _
        rw [hb]
      rw [IsBase, e]
      exact base_order (ordO F)⟩ hy
  rw [map_mul, hx1, hw] at e
  rw [V_eq hd hd0 hx h4, e, val]

end QED.FourLoop.LoopD

end
