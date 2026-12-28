/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.FirstWord
public import QED.FourLoop.LoopD.WardCodes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Group IV(d): a closed loop read backwards, in values

* `Full`, `paired_code`: the loops with each index of the photons once, whose words are paired;
* `subst_wordQ_int`: a change of the momenta with integers, in a word over its lines;
* `V_turn`: **the value of a loop read backwards**, where each line is replaced by the one with the
  other photons. The sign is that of the number of vertices.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopC (Mom one countF_site one_idx one_vec)

namespace QED.FourLoop.LoopD

/-! ### Paired loops -/

/-- Each of the letters of the photons occurs once. -/
def Full (w : Code) : Prop := ((w.map Prod.fst).filter (· < 4)).Perm [0, 1, 2, 3]

instance (w : Code) : Decidable (Full w) :=
  inferInstanceAs (Decidable (List.Perm _ _))

theorem countF_code (σ : ℕ → Letter Mom) (q : ℕ) : ∀ w : Code, countF q (toWord σ w) =
    (((w.map Prod.fst).filter (· < 4)).map fun i => one q (lett σ i)).sum
  | [] => rfl
  | t :: w => by
    rw [toWord, countF_site, countF_prop, countF_code σ q w, List.map_cons, List.filter_cons]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons]
    · have h1 : ∀ i : Fin 6, ¬i < 4 → i = 4 ∨ i = 5 := by decide
      have h2 : one q (lett σ t.1) = 0 := by
        rcases h1 t.1 (by simpa using h) with e | e <;> rw [e] <;> exact one_vec q _
      rw [h2, zero_add]

theorem paired_code {σ : ℕ → Letter Mom} (hσ : FourPaired σ) {w : Code} (h : Full w) :
    PairedF (toWord σ w) := by
  intro q
  rw [countF_code, (h.map _).sum_eq]
  simpa [lett, add_assoc] using hσ q

theorem paired_insert {σ : ℕ → Letter Mom} (hσ : FourPaired σ) {z : Fin 6} {w : Code}
    (h : Full ((z, 0) :: w)) : PairedF (.site (lett σ z) :: toWord σ w) := fun q => by
  have := paired_code hσ h q
  rwa [toWord, countF_site, countF_prop, ← countF_site] at this

theorem noLoop_lett {σ : ℕ → Letter Mom} (h : NoLoop σ) : ∀ i v, lett σ i = .vec v → v 3 = 0 := by
  intro i v hv
  fin_cases i
  · exact h 0 v hv
  · exact h 1 v hv
  · exact h 2 v hv
  · exact h 3 v hv
  · rw [← Letter.vec.inj hv]; rfl
  · rw [← Letter.vec.inj hv]; rfl

/-! ### A change of the momenta with integers -/

/-- The matrix of the scalar products. -/
noncomputable def dotM : Matrix (Fin 5) (Fin 5) (Fld 4) := of fun a b => Frac.dot a b

theorem dotV_matrix (v w : Mom) : dotV v w =
    (fun a => (v a : Fld 4)) ⬝ᵥ (dotM *ᵥ fun b => (w b : Fld 4)) := by
  simp only [dotV, dotProduct, mulVec, dotM, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

section Change

variable {T : Matrix (Fin 5) (Fin 5) ℤ} (hT : FixExt (L := 4) (T.map Int.cast))
  (hi : Function.Injective (substP (L := 4) (T.map Int.cast)))

include hT

/-- A scalar product after the change. -/
theorem subst_int (v w : Mom) :
    subst (T.map Int.cast) hi (dotV v w) = dotV (v ᵥ* T) (w ᵥ* T) := by
  let Z : Matrix (Fin 5) (Fin 5) (Fld 4) := T.map Int.cast
  have h1 (v : Mom) : (fun a => ((v ᵥ* T) a : Fld 4)) = (fun a => (v a : Fld 4)) ᵥ* Z := by
    funext b
    simp [vecMul, dotProduct, Z]
  have h2 : subst (T.map Int.cast) hi (dotV v w) =
      (fun a => (v a : Fld 4)) ⬝ᵥ ((Z * dotM * Zᵀ) *ᵥ fun b => (w b : Fld 4)) := by
    have h3 (a b : Fin 5) : subst (T.map Int.cast) hi (Frac.dot a b) = (Z * dotM * Zᵀ) a b := by
      rw [subst_dot hT, mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Z, dotM, map_apply, of_apply, transpose_apply, map_mul, map_intCast]
      ring
    rw [dotV_matrix]
    simp only [dotProduct, mulVec, map_sum, map_mul, map_intCast, ← h3]
    rfl
  rw [h2, dotV_matrix, h1, h1, ← dotProduct_mulVec, ← mulVec_transpose Z, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

theorem subst_lineV_int (v : Mom) :
    subst (T.map Int.cast) hi (lineV 1 v) = lineV 1 (v ᵥ* T) := by
  rw [lineV, map_add, subst_int hT, map_pow, AlgHom.commutes, lineV]

/-- A word over its lines after the change. -/
theorem subst_wordQ_int {d : ℝ} (s : List (Factor Mom)) : subst (T.map Int.cast) hi
    (wordQ d 1 s) = wordQ d 1 (s.map (Factor.on fun v => v ᵥ* T)) := by
  have h1 : subst (T.map Int.cast) hi (denom 1 s) =
      denom 1 (s.map (Factor.on fun v => v ᵥ* T)) := by
    induction s with
    | nil => simp
    | cons z s ih =>
      rcases z with z | v
      · rw [denom_site, ih, List.map_cons, Factor.on, denom_site]
      · rw [denom_prop, map_mul, ih, List.map_cons, Factor.on, denom_prop, subst_lineV_int hT]
  have h2 := map_wordTrace (subst (T.map Int.cast) hi).toRingHom (algebraMap ℝ (Fld 4) d)
    (algebraMap ℝ (Fld 4) 1) dotV s
  rw [wordQ, map_mul, map_inv₀, h1, wordQ]
  refine congrArg _ (h2.trans ?_)
  change wordTrace (subst (T.map Int.cast) hi (algebraMap ℝ (Fld 4) d))
    (fun v w => subst (T.map Int.cast) hi (dotV v w))
    (subst (T.map Int.cast) hi (algebraMap ℝ (Fld 4) 1)) s = _
  rw [AlgHom.commutes, AlgHom.commutes]
  exact wordTrace_on _ _ _ (subst_int hT hi) s

end Change

/-! ### The change of the loop momentum -/

/-- What is added to `l` in the change `l ↦ -l + k₁ - k₂`. -/
def add : Mom := ![0, 1, -1, -2, 0]

/-- The matrix of the change with integers. -/
def turnZ : Matrix (Fin 5) (Fin 5) ℤ := of fun a b => (if a = b then 1 else 0) +
  if a = 3 then add b else 0

/-- The change `l ↦ -l + k₁ - k₂`. -/
def turnR : Matrix (Fin 5) (Fin 5) ℝ := turnZ.map Int.cast

/-- A momentum after the change. -/
def turnV (v : Mom) : Mom := v ᵥ* turnZ

theorem fix_turn : FixExt (L := 4) turnR where
  last j := by
    have h : ∀ j : Fin 4, turnZ (Fin.last 4) j.castSucc = 0 := by decide
    rw [turnR, map_apply, h, Int.cast_zero]
  ext := by
    have h : turnZ (Fin.last 4) (Fin.last 4) = 1 := by decide
    rw [turnR, map_apply, h]; simp

theorem turn_mul : turnR * turnR = 1 := by
  have h : turnZ * turnZ = 1 := by decide
  have h1 := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℤ => A.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h1
  refine (show turnR * turnR = _ from h1).trans ?_
  ext a b
  simp [one_apply]

theorem turn_det : |(loopBlock (L := 4) turnR).det| = 1 := by
  have h : (loopBlock (L := 4) turnR).det = (((of fun a b : Fin 4 =>
      turnZ a.castSucc b.castSucc).det : ℤ) : ℝ) :=
    (Int.cast_det (R := ℝ) (of fun a b : Fin 4 => turnZ a.castSucc b.castSucc)).symm
  have h1 : (of fun a b : Fin 4 => turnZ a.castSucc b.castSucc).det = -1 := by
    decide +kernel
  rw [h, h1]
  norm_num

theorem turn_inj : Function.Injective (substP turnR) := substP_injective fix_turn fix_turn turn_mul

theorem turn_lin : ∀ m : Fin 8, turnV (lin m) = -lin (7 - m) := by decide

theorem turn_low {v : Mom} (h : v 3 = 0) : turnV v = v := by
  have h1 : ∀ a b, turnZ a b = (if a = b then 1 else 0) + if a = 3 then add b else 0 :=
    fun a b => rfl
  funext b
  simp only [turnV, vecMul, dotProduct, h1, mul_add, Finset.sum_add_distrib]
  simp [h]

/-! ### The loop read backwards -/

/-- The loop with the lines of the other photons. -/
def flipC (w : Code) : Code := w.map fun t => (t.1, 7 - t.2)

/-- The rest of a loop, read backwards, after the letter `y`. The line `m` follows `y` in the
given loop. -/
def backC (y : Fin 6) (m : Fin 8) : Code → Code
  | [] => [(y, 7 - m)]
  | t :: w => backC y t.2 w ++ [(t.1, 7 - m)]

/-- **The loop read backwards** from the same vertex. -/
def revC : Code → Code
  | [] => []
  | t :: w => backC t.1 t.2 w

variable {σ : ℕ → Letter Mom}

theorem toWord_back (y : Fin 6) : ∀ (m : Fin 8) (w : Code), toWord σ (backC y m w) =
    .site (lett σ y) :: (.prop (lin (7 - m)) :: toWord σ (flipC w)).reverse
  | m, [] => rfl
  | m, t :: w => by
    rw [backC, toWord_append, toWord_back y t.2 w]
    simp [flipC, toWord]

theorem lineV_neg (v : Mom) : lineV (L := 4) 1 (-v) = lineV 1 v := by simp [lineV, dotV]

theorem denom_turn (l : List (Factor Mom)) : denom (L := 4) 1 (l.map turn) = denom 1 l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with z | v
    · rw [List.map_cons, turn, denom_site, denom_site, ih]
    · rw [List.map_cons, turn, denom_prop, denom_prop, ih, lineV_neg]

theorem denom_rev (l : List (Factor Mom)) : denom (L := 4) 1 l.reverse = denom 1 l :=
  ((List.reverse_perm l).map _).prod_eq

theorem wordQ_turn {d : ℝ} (l : List (Factor Mom)) (h : PairedF l) :
    wordQ (L := 4) d 1 (l.map turn) = (-1) ^ sites l * wordQ d 1 l.reverse := by
  have h1 := wordTrace_turn_reverse (algebraMap ℝ (Fld 4) d) dotV_comm
    (fun v w => by simp [dotV]) (algebraMap ℝ (Fld 4) 1) l.reverse
    (fun q => by rw [countF, List.countP_reverse]; exact h q)
  have h2 : sites l.reverse = sites l := by rw [sites, sites, List.countP_reverse]
  rw [List.map_reverse, List.reverse_reverse, h2] at h1
  rw [wordQ, wordQ, denom_turn, denom_rev, h1]
  ring

theorem sites_code : ∀ w : Code, sites (toWord σ w) = w.length
  | [] => rfl
  | t :: w => by
    have := sites_code w
    simp only [sites] at this ⊢
    simp [toWord, this]

theorem on_code (hσ : NoLoop σ) : ∀ w : Code,
    (toWord σ w).map (Factor.on turnV) = (toWord σ (flipC w)).map turn
  | [] => rfl
  | t :: w => by
    have h1 : (lett σ t.1).on turnV = lett σ t.1 := by
      rcases e : lett σ t.1 with v | q
      · rw [Letter.on, turn_low (noLoop_lett hσ _ _ e)]
      · rfl
    have h2 := on_code hσ w
    simp only [flipC] at h2
    simp only [toWord, flipC, List.map_cons, Factor.on, turn, h1, turn_lin, h2]

theorem subst_wordQ_turn {d : ℝ} (s : List (Factor Mom)) :
    subst turnR turn_inj (wordQ d 1 s) = wordQ d 1 (s.map (Factor.on turnV)) :=
  subst_wordQ_int fix_turn turn_inj s

theorem flipC_back {w : Code} (h : PairedF (toWord σ w)) (hσ : NoLoop σ) {d : ℝ} :
    subst turnR turn_inj (wordQ d 1 (toWord σ w)) =
      (-1) ^ w.length * wordQ d 1 (toWord σ (revC w)) := by
  have hc : ∀ (q : ℕ) (w : Code), countF q (toWord σ (flipC w)) = countF q (toWord σ w) := by
    intro q w
    induction w with
    | nil => rfl
    | cons t w ih =>
      simp only [flipC] at ih
      simp only [flipC, List.map_cons, toWord, countF_site, countF_prop, ih]
  have hp : PairedF (toWord σ (flipC w)) := fun q => by rw [hc]; exact h q
  rw [subst_wordQ_turn, on_code hσ, wordQ_turn _ hp, sites_code, flipC, List.length_map, ← flipC]
  congr 1
  cases w with
  | nil => rfl
  | cons t w =>
    have e : (toWord σ (flipC (t :: w))).reverse =
        (.prop (lin (7 - t.2)) :: toWord σ (flipC w)).reverse ++ [.site (lett σ t.1)] := by
      simp [flipC, toWord]
    rw [e, revC, toWord_back, wordQ_append_comm fun q => by
      rw [← e, countF, List.countP_reverse]; exact hp q]
    rfl

/-! ### The value -/

/-- The order read backwards. -/
def backO : Fin 6 → Fin 6 := ![5, 3, 4, 1, 2, 0]

/-- The number of a line in the order read backwards. -/
def backL (i : Fin 11) : Fin 11 := if i.val < 7 then i else Fin.ofNat 11 (17 - i.val)

theorem backL_inj : Function.Injective backL := by decide

theorem back_row : ∀ (s : Fin 6) (i : Fin 11),
    (turnV (rowO s i) = rowO (backO s) (backL i) ∨
      turnV (rowO s i) = -rowO (backO s) (backL i)) ∧ (backL i < 4 ↔ i < 4) := by decide +kernel

theorem back_chain : ∀ (s : Fin 6) (i : Fin 4), ∃ j, chain (backO s) j = 7 - chain s i := by decide

theorem in_back (s : Fin 6) (y : Fin 6) : ∀ (m : Fin 8) (w : Code), (∃ i, chain s i = m) →
    In s w → In (backO s) (backC y m w)
  | m, [], ⟨i, hi⟩, _ => by
    intro t ht
    simp only [backC, List.mem_singleton] at ht
    rw [ht, ← hi]
    exact back_chain s i
  | m, t :: w, ⟨i, hi⟩, h => by
    intro r hr
    simp only [backC, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact in_back s y t.2 w (h t (by simp)) (fun r hr => h r (by simp [hr])) r hr
    · rw [← hi]; exact back_chain s i

theorem in_rev {s : Fin 6} {w : Code} (h : In s w) : In (backO s) (revC w) := by
  cases w with
  | nil => intro t ht; simp [revC] at ht
  | cons t w => exact in_back s t.1 t.2 w (h t (by simp)) fun r hr => h r (by simp [hr])

/-- **The value of a loop read backwards.** -/
theorem V_turn {d : ℝ} (hd : Irr d) (hd0 : 0 < d) {x : Fld 4} (hx : x ∈ Out) (hσ : NoLoop σ)
    {s : Fin 6} {w : Code} (h : In s w) (hp : PairedF (toWord σ w)) :
    V d x σ (revC w) = (-1) ^ w.length * V d x σ w := by
  have hr (i : Fin 11) : lineO s i ᵥ* turnR = fun a => (turnV (rowO s i) a : ℝ) := by
    funext a
    simp [turnV, vecMul, dotProduct, turnR, lineO]
  have hu (i : Fin 11) : vecMulVec (lineO s i ᵥ* turnR) (lineO s i ᵥ* turnR) =
      vecMulVec (lineO (backO s) (backL i)) (lineO (backO s) (backL i)) := by
    rw [hr]
    rcases (back_row s i).1 with e | e
    · rw [e]; rfl
    · rw [e]
      ext a b
      simp [vecMulVec_apply, lineO]
  have hx1 : subst turnR turn_inj x = x := subst_free (u := lineO 0) (m := massO) (j := 3) fix_turn
    (fun a ha b => by
      have h1 : turnZ a b = (if a = b then 1 else 0) + if a = 3 then add b else 0 := rfl
      rw [turnR, map_apply, h1, ite_eq_right (show ¬a = 3 from ha), add_zero]
      simp only [eq_comm (a := a)]
      split_ifs <;> simp) hx
  have hy : x * wordQ d 1 (toWord σ w) ∈
      reg (lineO s) massO (range (Function.Embedding.refl (Fin 11))) := by
    have e : range (Function.Embedding.refl (Fin 11)) = univ := range_id
    rw [e]
    refine mul_mem (Algebra.adjoin_le ?_ (out_free s hx)) (wordQ_reg fun v hv => ?_)
    · rintro y (⟨a, b, -, -, rfl⟩ | ⟨i, -, rfl⟩)
      · exact dot_mem _ _
      · exact line_inv_mem (shell_order s).on (mem_univ _)
    · obtain ⟨c, hc, rfl⟩ := prop_toWord hv
      obtain ⟨j, hj⟩ := h c hc
      rw [← hj, lineV_lin]
      exact line_inv_mem (shell_order s).on (mem_univ _)
  have hb (i : Fin 4) : ∃ j, backL j = (![0, 1, 3, 7] : Fin 4 → Fin 11) i := by revert i; decide
  choose b hb using hb
  have e := value_move (hi := turn_inj) (shell_order s) (shell_order (backO s)) hd hd0 fix_turn
    fix_turn turn_mul turn_det (f := Function.Embedding.refl _) (f' := ⟨backL, backL_inj⟩)
    hu (fun i => by
      change massO i = massO (backL i)
      rw [massO, massO]; simp only [(back_row s i).2])
    ⟨_, base_order s⟩ ⟨b, by
      have e : (of fun k => loopPart (L := 4)
          (lineO (backO s) ∘ (⟨backL, backL_inj⟩ : Fin 11 ↪ Fin 11)) (b k)) = of fun k =>
            loopPart (L := 4) (lineO (backO s)) ((![0, 1, 3, 7] : Fin 4 → Fin 11) k) := by
        ext k a
        change lineO (backO s) (backL (b k)) _ = lineO (backO s) _ _
        rw [hb]
      rw [IsBase, e]
      exact base_order (backO s)⟩ hy
  rw [map_mul, hx1, flipC_back hp hσ] at e
  rw [V_eq hd hd0 hx (in_rev h), V_eq hd hd0 hx h, ← e]
  have h1 : (-1 : ℂ) ^ w.length * (-1) ^ w.length = 1 := by rw [← mul_pow]; simp
  rcases Nat.even_or_odd w.length with h2 | h2
  · rw [h2.neg_one_pow, h2.neg_one_pow, one_mul, one_mul]
  · rw [h2.neg_one_pow, h2.neg_one_pow, neg_one_mul, neg_one_mul, mul_neg, map_neg, neg_neg]

end QED.FourLoop.LoopD

end
