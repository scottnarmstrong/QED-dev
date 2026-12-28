/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Labels
public import QED.DimReg.GaussCert.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The relations between Gaussian integrals as rows of a certificate

`Prob.relTerms` is a relation of integration by parts as a list of terms. If a template `tp` agrees
with this list up to a common factor (`tplOk`), then the function which computes its terms from the
seed satisfies the two conditions for certificates by rows:

* `relTerms_fits`: the labels and the degrees are in range, and only the coefficient of the seed
  itself contains `d - 4`;
* `relTerms_opSound`: the terms are a relation between the values of the packed labels.
-/

@[expose] public section

namespace QED.DimReg.GaussCert

open QED.Algebra.CompactCert QED.Algebra.RowCert

deriving instance DecidableEq for Term

/-- The template agrees with the list of terms, divided by `D`. -/
def tplOk (N : ℕ) (D : ℤ) (fr : Bool) : List Term → List Tm → Bool
  | [], [] => true
  | u :: ts, m :: tp => tmOk N D fr (shNum N u.sh) u m && tplOk N D fr ts tp
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- The template of a term of a relation, divided by `D`. Nothing has to be proved about this
function: `tmOk` checks its result. -/
def tmOf (N : ℕ) (D : ℤ) (fr : Bool) (u : Term) : Tm :=
  let c := fun e j => QED.Algebra.RowCert.coef (termEnts N fr u) e j / D
  ⟨shNum N u.sh, (c 0 N, c 1 N, c 2 N), (List.range N).filterMap fun j =>
    bif c 0 j == 0 && c 1 j == 0 && c 2 j == 0 then none else some (j, c 0 j, c 1 j, c 2 j)⟩

/-- The greatest common divisor of the coefficients of a relation. -/
def gcdOf (ts : List Term) : ℕ :=
  ts.foldl (fun a u => u.lin.foldl (fun a w => a.gcd w.2.2.natAbs) a) 0

/-! ### The labels of the terms -/

section Labels

variable {N Nl k κ a b : ℕ}

/-- The digits of a shifted seed. -/
theorem seed_shift (h : IsSeed N Nl k κ) (a b : ℕ) :
    (κ + shNum N (shE N a b) - 16 ^ N) / 16 ^ N = k ∧
      ∀ c < N, (dgt (κ + shNum N (shE N a b) - 16 ^ N) c : ℤ) =
        dgt κ c + ((if c = a then 1 else 0) - if c = b then 1 else 0) := by
  obtain ⟨h1, h2⟩ := label_shift (N := N) (κ := κ) (sh := shE N a b) (by simp [shE])
    fun c hc => by
      have := h.dig c hc
      rw [shE_getD a b hc]
      constructor <;> split_ifs <;> omega
  refine ⟨h1.trans h.fam, fun c hc => ?_⟩
  have h3 := congrFun h2 ⟨c, hc⟩
  simp only [idx, vec, Pi.add_apply, shE_getD a b hc] at h3
  linarith

/-- The shift `0`. -/
theorem seed_shift_zero (N κ : ℕ) : κ + shNum N (shE N N N) - 16 ^ N = κ := by
  have h1 : ∀ l : List ℤ, (∀ s ∈ l, s = 0) → shInt l = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s l ih =>
      intro h
      have h2 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      have h3 := h s List.mem_cons_self
      change s + 16 * shInt l = 0
      omega
  have h2 : shInt (shE N N N) = 0 := h1 _ fun s hs => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hs
    exact sub_self _
  rw [shNum, h2, add_zero, Int.toNat_natCast, Nat.add_sub_cancel]

/-- The label of a term is in range, unless the power of a numerator becomes positive. -/
theorem isLab_shift {F : ℕ → Prop} (h : IsSeed N Nl k κ) (hF : F k)
    (ha : a < N → Nl ≤ a → dgt κ a ≠ 6) :
    IsLab N Nl F (κ + shNum N (shE N a b) - 16 ^ N) := by
  obtain ⟨h1, h2⟩ := seed_shift h a b
  refine ⟨by rwa [h1], fun c hc => ?_, fun c hc hN => ?_⟩
  · have h3 := h2 c hc
    have h4 := h.dig c hc
    split_ifs at h3 <;> omega
  · have h3 := h2 c hc
    have h4 := h.num c hc hN
    split_ifs at h3 with h5 h6 h6
    · omega
    · subst h5
      have := ha hc hN
      omega
    · omega
    · omega

end Labels

/-! ### The terms of a relation -/

/-- The shifts and the coefficients of the terms: a term which raises the power `a` has the factor
`n_a`, and only the term without a shift contains `d - 4`. -/
theorem mem_relTerms_lin {P : Prob} {k : ℕ} {q : Scal} {o i j : ℕ} {u : Term}
    (h : u ∈ P.relTerms k q o i j) : ∃ a b, u.sh = shE (P.sec k).K a b ∧
      (a < (P.sec k).K → ∀ w ∈ u.lin, w.2.1 = a) ∧
        ((∃ w ∈ u.lin, w.1 = 1) → a = (P.sec k).K ∧ b = (P.sec k).K) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1
  have key : ∃ a b, v.sh = shE (P.sec k).K a b ∧
      (a < (P.sec k).K → ∀ w ∈ v.lin, w.2.1 = a) ∧
        ((∃ w ∈ v.lin, w.1 = 1) → a = (P.sec k).K ∧ b = (P.sec k).K) := by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, _, rfl, fun h => absurd h (lt_irrefl _), fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨a, -, hv⟩ := List.mem_flatMap.1 hv
      rcases List.mem_cons.1 hv with rfl | hv
      · refine ⟨_, _, rfl, fun _ w hw => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> rfl
        · rintro ⟨w, hw, h1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp at h1
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
        refine ⟨_, _, rfl, fun _ w hw => ?_, ?_⟩
        · rw [List.mem_singleton.1 hw]
        · rintro ⟨w, hw, h1⟩
          rw [List.mem_singleton.1 hw] at h1
          simp at h1
  obtain ⟨a, b, h1, h2, h3⟩ := key
  exact ⟨a, b, h1, fun ha w hw => h2 ha w (List.mem_filter.1 hw).1,
    fun ⟨w, hw, h4⟩ => h3 ⟨w, (List.mem_filter.1 hw).1, h4⟩⟩

section Terms

variable {N Nl k κ s : ℕ} {D : ℤ} {fr : Bool} {u : Term} {m : Tm}

/-- The value of the coefficient. -/
theorem tm_value (h : tmOk N D fr s u m = true) (κ : ℕ) {K : Type*} [CommRing K] {x y t : K}
    (h1 : fr = true → x = t) (h2 : fr = false → t = 1) :
    (D : K) * ev x y (wordPol (m.word (dgt κ))) = u.coeff y t 0 (idx N κ) := by
  obtain ⟨-, ⟨b0, b1, b2⟩, h3⟩ := tmOk_iff h
  have hd : ∀ j, dgt κ j ≤ 15 := fun j => Nat.lt_succ_iff.1 (dgt_lt κ j)
  obtain ⟨e0, e1, e2⟩ := m.word_spec hd b0 b1 b2
  have h4 := h3 κ (V := fun e => if e = 0 then 1 else if e = 1 then y else x) (x := y) (y := t)
    (fun i hi => by
      cases fr
      · interval_cases i <;> simp [var, cls, h2]
      · interval_cases i <;> simp [var, cls, h1])
  rw [← h4, ev_wordPol, e0, e1, e2]
  simp
  ring

/-- The word has the digits of the parts of the coefficient. -/
theorem tm_word (h : tmOk N D fr s u m = true) (κ : ℕ) :
    ((dig1 (m.word (dgt κ)) : ℤ) = 2 ^ 30 + m.part (dgt κ) 0) ∧
      ((digY (m.word (dgt κ)) : ℤ) = 2 ^ 15 + m.part (dgt κ) 1) ∧
      ((digX (m.word (dgt κ)) : ℤ) = 2 ^ 15 + m.part (dgt κ) 2) := by
  obtain ⟨-, ⟨b0, b1, b2⟩, -⟩ := tmOk_iff.{0} h
  exact m.word_spec (fun j => Nat.lt_succ_iff.1 (dgt_lt κ j)) b0 b1 b2

/-- If the coefficient has no term with `d - 4`, then the word has none. -/
theorem tm_noY (h : tmOk N D fr s u m = true) (hD : D ≠ 0) (κ : ℕ)
    (hu : ¬ ∃ w ∈ u.lin, w.1 = 1) : digY (m.word (dgt κ)) = 32768 := by
  obtain ⟨-, -, h3⟩ := tmOk_iff h
  have h4 := h3 κ (V := fun e => if e = 0 then (1 : ℤ) else if e = 1 then 0 else 1) (x := 0)
    (y := 1) fun i hi => by cases fr <;> interval_cases i <;> simp [var, cls]
  have h5 := h3 κ (V := fun e => if e = 0 then (1 : ℤ) else if e = 1 then 1 else 1) (x := 1)
    (y := 1) fun i hi => by cases fr <;> interval_cases i <;> simp [var, cls]
  have h6 : u.coeff (0 : ℤ) 1 0 (idx N κ) = u.coeff (1 : ℤ) 1 0 (idx N κ) := by
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    have h7 : var (0 : ℤ) 1 0 w.1 = var (1 : ℤ) 1 0 w.1 := by
      have h8 : w.1 ≠ 1 := fun h => hu ⟨w, hw, h⟩
      generalize w.1 = i at h8
      match i with
      | 0 => rfl
      | 1 => exact absurd rfl h8
      | 2 => rfl
      | _ + 3 => rfl
    rw [h7]
  rw [← h4, ← h5] at h6
  have h7 := mul_left_cancel₀ (by exact_mod_cast hD) h6
  have h8 := (tm_word h κ).2.1
  simp at h7
  omega

/-- Without a variable for the mass the word has no term with it. -/
theorem tm_noX (h : tmOk N D false s u m = true) (hD : D ≠ 0) (κ : ℕ) :
    digX (m.word (dgt κ)) = 32768 := by
  obtain ⟨-, -, h3⟩ := tmOk_iff h
  have h4 := h3 κ (V := fun e => if e = 0 then (1 : ℤ) else 0) (x := 0)
    (y := 1) fun i hi => by interval_cases i <;> simp [var, cls]
  have h5 := h3 κ (V := fun e => if e = 0 then (1 : ℤ) else if e = 1 then 0 else 1) (x := 0)
    (y := 1) fun i hi => by interval_cases i <;> simp [var, cls]
  have h7 := mul_left_cancel₀ (by exact_mod_cast hD) (h4.trans h5.symm)
  have h8 := (tm_word h κ).2.2
  simp at h7
  omega

/-- If the coefficient vanishes, then its word is the word of `0`. -/
theorem tm_zero (h : tmOk N D fr s u m = true) (hD : D ≠ 0) (κ : ℕ)
    (hu : ∀ w ∈ u.lin, comp (idx N κ) w.2.1 = 0) : m.word (dgt κ) = zeroW := by
  obtain ⟨-, -, h3⟩ := tmOk_iff h
  have h0 : ∀ x y : ℤ, u.coeff x y 0 (idx N κ) = 0 := fun x y => by
    refine List.sum_eq_zero fun c hc => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
    rw [hu w hw]
    simp
  have hD' : ((D : ℤ) : ℤ) ≠ 0 := by exact_mod_cast hD
  have h4 := (mul_eq_zero.1 ((h3 κ (V := fun e => if e = 0 then (1 : ℤ) else if e = 1 then 0 else 1)
    (x := 0) (y := 1) fun i hi => by cases fr <;> interval_cases i <;> simp [var, cls]).trans
      (h0 _ _))).resolve_left hD'
  have h5 := (mul_eq_zero.1 ((h3 κ (V := fun e => if e = 0 then (1 : ℤ) else if e = 1 then 1 else 1)
    (x := 1) (y := 1) fun i hi => by cases fr <;> interval_cases i <;> simp [var, cls]).trans
      (h0 _ _))).resolve_left hD'
  have h6 : m.part (dgt κ) 2 = 0 := by
    cases fr
    · have h7 := tm_noX h hD κ
      have h8 := (tm_word h κ).2.2
      omega
    · have h7 := (mul_eq_zero.1 ((h3 κ (V := fun e => if e = 0 then (1 : ℤ) else 0)
        (x := 0) (y := 0) fun i hi => by interval_cases i <;> simp [var, cls]).trans
          (h0 _ _))).resolve_left hD'
      simp at h4 h7
      omega
  obtain ⟨e0, e1, e2⟩ := tm_word h κ
  simp at h4 h5
  have a0 : dig1 (m.word (dgt κ)) = m.word (dgt κ) / 4294967296 := Nat.shiftRight_eq_div_pow _ _
  have a1 : digY (m.word (dgt κ)) = m.word (dgt κ) / 65536 % 65536 :=
    congrArg (· % 65536) (Nat.shiftRight_eq_div_pow _ _)
  have a2 : digX (m.word (dgt κ)) = m.word (dgt κ) % 65536 := rfl
  have a3 : zeroW = 4611686020574904320 := rfl
  rw [a0] at e0
  rw [a1] at e1
  rw [a2] at e2
  rw [a3]
  omega

end Terms

/-! ### The relations as rows -/

section Rows

variable {P : Prob} {N Nl k : ℕ} {q : Scal} {o i j : ℕ} {D : ℤ} {fr : Bool} {tp : List Tm}
  {T : ℕ → Terms}

theorem body_len (d : ℕ → ℕ) : ∀ tp : List Tm, (Tpl.body d tp).len = tp.length
  | [] => rfl
  | _ :: tp => congrArg (· + 1) (body_len d tp)

/-- **The conditions which do not depend on the values.** The coefficient with `d - 4` stands at the
seed itself. The list `ts` is the relation, written out. -/
theorem relTerms_fits (hK : (P.sec k).K = N) (hD : D ≠ 0) {ts : List Term}
    (he : P.relTerms k q o i j = ts) (h : tplOk N D fr ts tp = true) (hl : tp.length ≤ 1024)
    (hT : ∀ κ, T κ = Tpl.body (digK κ) tp) {B : QED.Algebra.RowCert.Box}
    (hB : fr = true → B.D + 1 ≤ B.S) {F : ℕ → Prop} (hF : F k) {ok : ℕ → Bool}
    (hok : ∀ κ, ok κ = true → IsSeed N Nl k κ) : OpFitsAt (16 ^ N) B (IsLab N Nl F) ok T := by
  intro κ hκ
  replace hκ := hok κ hκ
  rw [hT, digK_eq]
  refine ⟨(body_len _ tp).trans_le hl, ?_⟩
  have hu := fun u (hu : u ∈ P.relTerms k q o i j) => mem_relTerms_lin hu
  rw [hK, he] at hu
  clear hl hT he
  induction ts generalizing tp with
  | nil =>
    cases tp with
    | nil => trivial
    | cons m tp => exact absurd h Bool.false_ne_true
  | cons u ts ih =>
    cases tp with
    | nil => exact absurd h Bool.false_ne_true
    | cons m tp =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      refine ⟨fun hw => ?_, ih h2 fun u hu' => hu u (List.mem_cons_of_mem _ hu')⟩
      obtain ⟨a, b, e, ha, hb⟩ := hu u List.mem_cons_self
      have hs : m.s = shNum N (shE N a b) := by rw [(tmOk_iff.{0} h1).1, e]
      rw [hs]
      refine ⟨isLab_shift hκ hF fun haN _ h6 => hw (tm_zero h1 hD κ fun w hw => ?_), ?_,
        fun hY => ?_⟩
      · rw [ha haN w hw, comp, dite_eq_left haN]
        simp only [idx, h6]
        norm_num
      · cases fr
        · exact .inl (tm_noX h1 hD κ)
        · exact .inr (hB rfl)
      · have h3 : ∃ w ∈ u.lin, w.1 = 1 := by
          by_contra h3
          exact hY (tm_noY h1 hD κ h3)
        obtain ⟨rfl, rfl⟩ := hb h3
        exact seed_shift_zero _ _

/-- **The rows are relations between the values of the labels.** The first variable of the
certificate is the square `t` of the mass, or `t = 1`; the second is `d - 4`. -/
theorem relTerms_opSound (hK : (P.sec k).K = N) (hN : (P.sec k).N = Nl) {d t : ℝ}
    (hs : P.scalOk k q = true) (hFi : P.Fine d t k) (hi : i < P.L) (hj : j ≤ P.L) (hD : D ≠ 0)
    {ts : List Term} (he : P.relTerms k q o i j = ts) (h : tplOk N D fr ts tp = true)
    (hT : ∀ κ, T κ = Tpl.body (digK κ) tp) {x : ℂ}
    (h1 : fr = true → x = t) (h2 : fr = false → t = 1) {ok : ℕ → Bool}
    (hok : ∀ κ, ok κ = true → IsSeed N Nl k κ) :
    OpSound (16 ^ N) (P.packVal N d t) x ((d : ℂ) - 4) ok T := by
  intro κ hκ
  replace hκ := hok κ hκ
  rw [hT, digK_eq]
  have hκ' : P.Seed N k κ := ⟨hκ.fam,
    fun a ha => ⟨(hκ.dig a ha).1, (hκ.dig a ha).2.trans (by simp)⟩,
    fun a ha hN' => hκ.num a ha (hN ▸ hN')⟩
  have h3 := Prob.relTerms_pack (o := o) hs hFi hK hκ' hi hj
  refine (mul_eq_zero.1 ?_).resolve_left (Int.cast_ne_zero.2 hD : (D : ℂ) ≠ 0)
  rw [← h3, he]
  clear h3 hT he
  induction ts generalizing tp with
  | nil =>
    cases tp with
    | nil => exact mul_zero _
    | cons m tp => exact absurd h Bool.false_ne_true
  | cons u ts ih =>
    cases tp with
    | nil => exact absurd h Bool.false_ne_true
    | cons m tp =>
      obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h
      rw [List.map_cons, List.sum_cons, ← ih h5, ← tm_value h4 κ h1 fun h => by rw [h2 h]; simp,
        ← (tmOk_iff.{0} h4).1]
      change (D : ℂ) * (_ * _ + _) = _
      rw [mul_add, mul_assoc]
      rfl

end Rows

end QED.DimReg.GaussCert
