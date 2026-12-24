/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedFamily
public import QED.ThreeLoopE.SetEI1TStep
public import QED.ThreeLoopE.SetEI1TabWB2Def

/-!
# The `s` step of side B: from the lists of `WB2` to packed sums

The finite part over `s` of a simple pole times a word is the word at infinity with the pole put in
front. `packOk W Z ρ P E` compares, term by term and in the same order, the lists of `WB2` with a
packed sum `E`. Here `P` lists `(m, c, T)`: an integer factor, a pole letter and a list of `WB2`;
`ρ` maps the letters of the words in `g` to kernels, and `Z k` is the packed product of moving words
with the value of the constant `i1WB2Const k`. `packOk_eval`: if the comparison accepts, then `E`
has the value of `P`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

/-- The packed word `y` in base `64` is `w`, with the letters mapped by `ρ`. -/
def packY (ρ : ℕ → ℕ) : ℕ → List ℕ → Bool
  | y, [] => Nat.beq y 0
  | y, a :: w => cond (Nat.beq (y % 64) (ρ a + 1)) (packY ρ (y / 64) w) false

/-- The code `c` in base `1024` is `w`; the first argument bounds the length. -/
def packW : ℕ → ℕ → List ℕ → Bool
  | _, c, [] => Nat.beq c 0
  | 0, _, _ :: _ => false
  | f + 1, c, a :: w => cond (Nat.beq (c % 1024) (a + 1)) (packW f (c / 1024) w) false

/-- One packed term agrees with `m` times one term of `WB2` with the pole letter `c` in front. -/
noncomputable def packTerm (W : Table) (Z ρ : ℕ → ℕ) (m : ℤ) (c key a b : ℕ) (t : I1TabTerm) :
    Bool :=
  cond (packY ρ (key % 16777216) t.2.2.2.2)
    (cond (Nat.beq (key / 16777216 / 4096) (Z t.2.2.1))
      (cond (packW 5 (W.code (key / 16777216 % 4096)) (c :: t.2.2.2.1))
        (cond (Nat.beq t.2.1 0) false (decide (Int.subNatNat a b * (t.2.1 : ℤ) = m * t.1)))
        false) false) false

/-- Compare a list of `WB2` with the head of a packed sum, and continue with the rest. -/
noncomputable def packList (W : Table) (Z ρ : ℕ → ℕ) (m : ℤ) (c : ℕ) (K : Sum → Bool) :
    List I1TabTerm → Sum → Bool
  | [], E => K E
  | _ :: _, .nil => false
  | t :: T, .cons key a b E => cond (packTerm W Z ρ m c key a b t) (packList W Z ρ m c K T E) false

/-- Compare all lists with a packed sum. -/
noncomputable def packOk (W : Table) (Z ρ : ℕ → ℕ) : List (ℤ × ℕ × List I1TabTerm) → Sum → Bool
  | [], E => E.isNil
  | p :: P, E => packList W Z ρ p.1 p.2.1 (packOk W Z ρ P) p.2.2 E

/-- Value of a list of `WB2` with the letter `c` put in front of the words in `s`, if `V`
evaluates these words and `Y` the words in `g`. -/
noncomputable def packSum (V Y : List ℕ → ℝ) (c : ℕ) (T : List I1TabTerm) : ℝ :=
  (T.map fun t => (t.1 : ℝ) / t.2.1 * i1WB2Const t.2.2.1 * V (c :: t.2.2.2.1) * Y t.2.2.2.2).sum

/-- Value of the lists `(m, c, T)`. -/
noncomputable def packVal (V Y : List ℕ → ℝ) (P : List (ℤ × ℕ × List I1TabTerm)) : ℝ :=
  (P.map fun p => (p.1 : ℝ) * packSum V Y p.2.1 p.2.2).sum

variable {W : Table} {Z ρ : ℕ → ℕ}

theorem packY_eq {y : ℕ} {w : List ℕ} (h : packY ρ y w = true) :
    keyWord y = w.map fun a => ρ a + 1 := by
  induction w generalizing y with
  | nil =>
    rw [packY] at h
    rw [Nat.eq_of_beq_eq_true h]
    simp [keyWord]
  | cons a w ih =>
    rw [packY] at h
    cases h1 : Nat.beq (y % 64) (ρ a + 1) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      have h2 := Nat.eq_of_beq_eq_true h1
      have h3 : 0 < y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h2
      rw [keyWord, Nat.digits_def' (by norm_num) h3, h2, List.map_cons]
      exact congrArg _ (ih h)

theorem dec_zero (f : ℕ) : dec f 0 = [] := by cases f <;> rfl

theorem packW_eq {f c : ℕ} {w : List ℕ} (h : packW f c w = true) : dec f c = w := by
  induction w generalizing f c with
  | nil =>
    have h : Nat.beq c 0 = true := by cases f <;> exact h
    rw [Nat.eq_of_beq_eq_true h, dec_zero]
  | cons a w ih =>
    cases f with
    | zero => exact absurd h (by simp [packW])
    | succ f =>
      rw [packW] at h
      cases h1 : Nat.beq (c % 1024) (a + 1) with
      | false => rw [h1] at h; exact absurd h (by simp)
      | true =>
        rw [h1] at h
        have h2 := Nat.eq_of_beq_eq_true h1
        have h3 : Nat.beq c 0 = false := beq_ne fun h0 => by simp [h0] at h2
        rw [dec, h3, Bool.cond_false, ih h, h2, Nat.add_sub_cancel]

variable {Y : List ℕ → ℝ} {V : List ℕ → ℝ} (hV : V [] = 1)
  (hZ : ∀ k, digitProd (fun id => V (dec 5 (W.code id))) (Z k) = i1WB2Const k)

include hV hZ

theorem packTerm_eval {m : ℤ} {c key a b : ℕ} {t : I1TabTerm}
    (h : packTerm W Z ρ m c key a b t = true) :
    ((a : ℝ) - b) * keyVal Y (fun id => V (dec 5 (W.code id))) key =
      m * ((t.1 : ℝ) / t.2.1 * i1WB2Const t.2.2.1 * V (c :: t.2.2.2.1) *
        Y (t.2.2.2.2.map fun a => ρ a + 1)) := by
  rw [packTerm] at h
  cases h1 : packY ρ (key % 16777216) t.2.2.2.2 with
  | false => rw [h1] at h; exact absurd h (by simp)
  | true =>
  cases h2 : Nat.beq (key / 16777216 / 4096) (Z t.2.2.1) with
  | false => rw [h1, h2] at h; exact absurd h (by simp)
  | true =>
  cases h3 : packW 5 (W.code (key / 16777216 % 4096)) (c :: t.2.2.2.1) with
  | false => rw [h1, h2, h3] at h; exact absurd h (by simp)
  | true =>
  cases h4 : Nat.beq t.2.1 0 with
  | true => rw [h1, h2, h3, h4] at h; exact absurd h (by simp)
  | false =>
  rw [h1, h2, h3, h4] at h
  have h5 : Int.subNatNat a b * (t.2.1 : ℤ) = m * t.1 := of_decide_eq_true h
  have h6 : (t.2.1 : ℝ) ≠ 0 := by
    intro h0
    rw [Nat.cast_eq_zero] at h0
    simp [h0] at h4
  rw [Int.subNatNat_eq_coe] at h5
  have h7 : ((a : ℝ) - b) * t.2.1 = m * t.1 := by exact_mod_cast h5
  have h8 : V (dec 5 (W.code 0)) = 1 := by rw [Table.code, Table.get_zero, dec_zero, hV]
  rw [keyVal, packY_eq h1, digitProd_step (V := fun id => V (dec 5 (W.code id))) h8,
    Nat.eq_of_beq_eq_true h2, hZ, packW_eq h3, eq_div_of_mul_eq h6 h7]
  ring

theorem packList_eval {m : ℤ} {c : ℕ} {K : Sum → Bool} {T : List I1TabTerm} {E : Sum}
    (h : packList W Z ρ m c K T E = true) : ∃ E', K E' = true ∧
      E.eval (keyVal Y fun id => V (dec 5 (W.code id))) =
        m * packSum V (fun w => Y (w.map fun a => ρ a + 1)) c T +
          E'.eval (keyVal Y fun id => V (dec 5 (W.code id))) := by
  induction T generalizing E with
  | nil => exact ⟨E, h, by simp [packSum]⟩
  | cons t T ih =>
    cases E with
    | nil => exact absurd h (by simp [packList])
    | cons key a b E =>
      rw [packList] at h
      cases h1 : packTerm W Z ρ m c key a b t with
      | false => rw [h1] at h; exact absurd h (by simp)
      | true =>
        rw [h1] at h
        obtain ⟨E', h2, h3⟩ := ih h
        refine ⟨E', h2, ?_⟩
        rw [Sum.eval, h3, packTerm_eval hV hZ h1]
        simp only [packSum, List.map_cons, List.sum_cons]
        ring

/-- **The comparison is sound.** `Y` evaluates words in raw letters (kernel number plus one). -/
theorem packOk_eval {P : List (ℤ × ℕ × List I1TabTerm)} {E : Sum}
    (h : packOk W Z ρ P E = true) :
    E.eval (keyVal Y fun id => V (dec 5 (W.code id))) =
      packVal V (fun w => Y (w.map fun a => ρ a + 1)) P := by
  induction P generalizing E with
  | nil =>
    cases E with
    | nil => rfl
    | cons key a b E => exact absurd h (by simp [packOk, Sum.isNil])
  | cons p P ih =>
    obtain ⟨E', h1, h2⟩ := packList_eval hV hZ h
    rw [h2, ih h1, packVal, packVal, List.map_cons, List.sum_cons]

omit hV hZ

/-- **The bridge to the check by derivatives.** If `E` is the packed form of the lists `P` and the
check accepts `E`, then the lists, with every word in `s` taken at infinity, have the value of the
target. The words in `g` have the kernels `K (ρ a)`. -/
theorem pack_eq {T : MwordTable} {At : Table} {G : Gaps} {B s y : ℝ} {c c' K : ℕ → ℝ → ℝ}
    {Λ : ℕ → ℝ} (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true) (hG : G.Good T)
    (hW : W.Rows fun w d m => rowOk T G W At w d m = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {fuel : ℕ} {E m : Sum} {F : Target}
    (hE : check W fuel E m F = true) (hy : y ∈ Set.Ioo 0 B)
    (hZ : ∀ k, digitProd (fun id => mwordInf ((dec 5 (W.code id)).map (c · y))) (Z k) =
      i1WB2Const k) {P : List (ℤ × ℕ × List I1TabTerm)} (hP : packOk W Z ρ P E = true) :
    packVal (fun w => mwordInf (w.map (c · y))) (fun w => mwordK K 0 (w.map ρ) y) P =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => mwordK K 0 (v.map Nat.pred) y := by
  rw [← h.packed_eq hT hG hW hL hE hy,
    packOk_eval (V := fun w => mwordInf (w.map (c · y))) (by simp) hZ hP]
  simp only [List.map_map]
  rfl

/-- **The finite part over `s`.** The lists `P` with the prefactors `m * s / (s + S c)`. -/
theorem pack_hasFP {S L : ℕ → ℝ} (hS : ∀ k, 0 ≤ S k) (g : ℝ)
    (P : List (ℤ × ℕ × List I1TabTerm)) :
    HasFP (fun s => (P.map fun p =>
        (p.1 : ℝ) * (s * (s + S p.2.1)⁻¹) * i1TabSum S L p.2.2 s g).sum)
      (packVal (fun w => mwordInf (w.map S)) (fun w => mword (w.map L) g) P) := by
  have H := hasFP_list_sum P fun p _ => (hasFP_list_sum p.2.2 fun t _ =>
    (i1A_hasFP_word_pole (hS p.2.1) (List.forall_mem_map.2 fun k _ => hS k) :
      HasFP _ (mwordInf (S p.2.1 :: t.2.2.2.1.map S))).const_mul
        ((t.1 : ℝ) / t.2.1 * i1WB2Const t.2.2.1 * mword (t.2.2.2.2.map L) g)).const_mul (p.1 : ℝ)
  refine (H.congr fun s _ => ?_).congr_val ?_
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [i1TabSum, mul_assoc, ← List.sum_map_mul_left (r := s * (s + S p.2.1)⁻¹)]
    congr 2
    exact List.map_congr_left fun t _ => by ring
  · rw [packVal]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [packSum]
    congr 2
    exact List.map_congr_left fun t _ => by rw [List.map_cons]; ring

end QED.ThreeLoopE

end
