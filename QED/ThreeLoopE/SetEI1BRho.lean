/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BChartGt
public import QED.ThreeLoopE.SetEI1TabWB2

/-!
# Side B, chart `gt`: the row pair with a pole at `w = 0`

The rows 4 and 6 of the table have, with the weight `61` for row 6, the prefactor
`s / (w (1 + s))` times a bounded function. The sum `i1BA` of the two tables vanishes at `w = 0`.
`i1BRho_mem` proves that the product is in the class: the derivative of `i1BA` in `s` is given by
smaller tables of the same kind, and `WexpMem.of_decay` applies when the tables tend to `0` for
`s → ∞`. The tables that vanish identically are recognized by `i1BZero`.

* `i1BA_mem`: the result, **under the hypothesis** that the four tables `i1BA`, `i1BE0`, `i1BE1`,
  `i1BE00` tend to `0` for `s → ∞` (`I1BVanish`), which is not proved in this file.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-! ### Tables that vanish identically -/

/-- Constant, word in `s`, word in `g`. -/
abbrev I1BKey := ℕ × List ℕ × List ℕ

/-- Add the coefficient `x` of the key `k` to a list of coefficients. -/
def i1BIns (k : I1BKey) (x : ℤ) : List (I1BKey × ℤ) → List (I1BKey × ℤ)
  | [] => [(k, x)]
  | c :: L => if c.1 = k then (c.1, c.2 + x) :: L else c :: i1BIns k x L

/-- The coefficients of a table over the common denominator `D`. -/
def i1BCoef (D : ℕ) (T : List I1TabTerm) : List (I1BKey × ℤ) :=
  T.foldr (fun c L => i1BIns c.2.2 (c.1 * (D / c.2.1 : ℕ)) L) []

/-- The table vanishes identically: all coefficients cancel. -/
def i1BZero (D : ℕ) (T : List I1TabTerm) : Bool :=
  decide (D ≠ 0) && T.all (fun c => decide (c.2.1 ≠ 0 ∧ c.2.1 ∣ D)) &&
    (i1BCoef D T).all fun c => decide (c.2 = 0)

section Zero

variable {S G : ℕ → ℝ} {T : List I1TabTerm} {s g : ℝ}

/-- The value of a key. -/
noncomputable def i1BKeyVal (S G : ℕ → ℝ) (s g : ℝ) (k : I1BKey) : ℝ :=
  i1WB2Const k.1 * mword (k.2.1.map S) s * mword (k.2.2.map G) g

theorem i1BIns_sum (V : I1BKey → ℝ) (k : I1BKey) (x : ℤ) (L : List (I1BKey × ℤ)) :
    ((i1BIns k x L).map fun c => (c.2 : ℝ) * V c.1).sum =
      x * V k + (L.map fun c => (c.2 : ℝ) * V c.1).sum := by
  induction L with
  | nil => simp [i1BIns]
  | cons c L ih =>
    unfold i1BIns
    split_ifs with h
    · subst h
      simp only [List.map_cons, List.sum_cons]
      push_cast
      ring
    · simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem i1BCoef_sum {D : ℕ} (hT : ∀ c ∈ T, c.2.1 ≠ 0 ∧ c.2.1 ∣ D) :
    ((i1BCoef D T).map fun c => (c.2 : ℝ) * i1BKeyVal S G s g c.1).sum =
      D * i1TabSum S G T s g := by
  induction T with
  | nil => simp [i1BCoef, i1TabSum]
  | cons c T ih =>
    have h := ih fun c hc => hT c (List.mem_cons_of_mem _ hc)
    obtain ⟨h1, m, rfl⟩ := hT c List.mem_cons_self
    rw [i1TabSum_cons, mul_add, ← h]
    change ((i1BIns c.2.2 _ (i1BCoef _ T)).map _).sum = _
    rw [i1BIns_sum, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h1)]
    have : (c.2.1 : ℝ) ≠ 0 := by exact_mod_cast h1
    unfold i1BKeyVal
    push_cast
    field_simp

/-- **Soundness of `i1BZero`.** -/
theorem i1BZero_sound {D : ℕ} (h : i1BZero D T = true) : i1TabSum S G T s g = 0 := by
  simp only [i1BZero, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := i1BCoef_sum (S := S) (G := G) (s := s) (g := g) h2
  rw [List.sum_eq_zero fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    simp [h3 c hc]] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left (by exact_mod_cast h1)

end Zero

/-! ### The recursion -/

/-- The table tends to `0` for `s → ∞`, for every `g > 0`. -/
def I1BVanish (T : List I1TabTerm) : Prop := ∀ g, 0 < g →
  Tendsto (fun s => i1TabSum (i1WB2SGt g) i1WB2GGt T s g) atTop (𝓝 0)

/-- `s / (w (1 + s))` times a table, in the variables of the class. -/
noncomputable def i1BRho (T : List I1TabTerm) (X Y : ℝ) : ℝ := exp Y * (exp X * (exp X + 1)⁻¹) *
  i1TabSum (i1WB2SGt (i1BG (exp (-Y)))) i1WB2GGt T (exp X) (i1BG (exp (-Y)))

/-- The terms with outermost letter `0` or `w / (1 + w)`, this letter removed. -/
def i1BE (T : List I1TabTerm) : List I1TabTerm := i1BStrip 0 T ++ i1BStrip 2 T

theorem i1BLetters.strip {N l : ℕ} {T : List I1TabTerm} (h : i1BLetters N T) :
    i1BLetters N (i1BStrip l T) := by
  intro c hc a ha
  obtain ⟨⟨n, d, k, v, w⟩, h1, h2⟩ := List.mem_filterMap.1 hc
  cases v with
  | nil => simp at h2
  | cons b v =>
    simp only at h2
    split_ifs at h2
    obtain rfl := Option.some.inj h2
    exact h _ h1 a (List.mem_cons_of_mem _ ha)

theorem i1BLetters.append {N : ℕ} {T U : List I1TabTerm} (h : i1BLetters N T)
    (h' : i1BLetters N U) : i1BLetters N (T ++ U) := fun c hc =>
  (List.mem_append.1 hc).elim (h c) (h' c)

theorem i1BRho_zero {T : List I1TabTerm}
    (h : ∀ S G s g, i1TabSum S G T s g = 0) : WexpMem {0, 1} (i1BRho T) :=
  (WexpMem.const (by simp) 0).congr fun X Y _ => by simp [i1BRho, h]

theorem i1WB2SGt_nonneg {g : ℝ} (hg : 0 < g) (a : ℕ) : 0 ≤ i1WB2SGt g a := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp only [i1WB2SGt]; positivity

/-- **The recursion step.** The outermost letters are `0`, `1` and `w / (1 + w)`. -/
theorem i1BRho_mem {T : List I1TabTerm} (hT : i1BLetters 9 T)
    (h3 : ∀ l ∈ Finset.Ico 3 9, ∀ S G s g, i1TabSum S G (i1BStrip l T) s g = 0)
    (h0 : WexpMem {0, 1} (i1BRho (i1BE T))) (h1 : WexpMem {0, 1} (i1BRho (i1BStrip 1 T)))
    (hv : I1BVanish T) : WexpMem {0, 1} (i1BRho T) := by
  have z : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have k1 := wexpLetter_one.kernel z
  have k2 : WexpMem {0, 1} fun X Y =>
      exp X * (exp X + i1WB2SGt (i1BG (exp (-Y))) 2)⁻¹ := by
    rcases i1B_letters_zero 2 with h | ⟨m, hm, h⟩
    · exact absurd (h 0 le_rfl) (by
        have := i1BG_pos (exp_pos (-0)); simp only [i1WB2SGt]; positivity)
    · exact h.kernel hm
  have kw : WexpMem {0, 1} fun _ Y => exp Y * (exp Y + 1)⁻¹ := by
    simpa using WexpMem.right_var z (wexpE_kernel one_pos) (.inl rfl)
  refine WexpMem.of_decay z (F := fun X Y => i1BRho (i1BE T) X Y +
    exp X * (exp X + 1)⁻¹ * i1BRho (i1BStrip 1 T) X Y -
    exp Y * (exp Y + 1)⁻¹ * ((exp X * (exp X + i1WB2SGt (i1BG (exp (-Y))) 2)⁻¹) *
      ((1 - exp X * (exp X + 1)⁻¹) *
      i1TabSum (i1WB2SGt (i1BG (exp (-Y)))) i1WB2GGt (i1BStrip 2 T) (exp X) (i1BG (exp (-Y))))))
    ((h0.add (k1.mul h1)).sub (kw.mul (k2.mul (((WexpMem.const z 1).sub k1).mul
      (i1BTab_zero hT.strip))))) (fun Y hY X => ?_) fun Y hY => ?_
  · have hg := i1BG_pos (exp_pos (-Y))
    refine ((i1TabSum_hasDerivAt (fun a _ => i1WB2SGt_nonneg hg a) hT (exp_pos X)).comp X
      (hasDerivAt_exp X)).congr_deriv ?_
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 3 by norm_num)
      (show 3 ≤ 9 by norm_num), Finset.sum_eq_zero (s := Finset.Ico 3 9) fun l hl => by
        rw [h3 l hl, mul_zero]]
    have hc : i1WB2SGt (i1BG (exp (-Y))) 2 = (exp Y + 1)⁻¹ := by
      have e := i1BG_eq (exp_pos (-Y))
      set g := i1BG (exp (-Y))
      have e2 : exp Y = g ^ 2 / (2 * g + 1) := by
        rw [← inv_inj, ← exp_neg, ← e, inv_div]
      rw [e2, i1WB2SGt]
      field_simp
      ring
    have h00 : i1WB2SGt (i1BG (exp (-Y))) 0 = 0 := rfl
    have h01 : i1WB2SGt (i1BG (exp (-Y))) 1 = 1 := rfl
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, i1BE,
      i1BRho, i1TabSum_append, hc, h00, h01, Nat.sub_zero, zero_add, add_zero]
    generalize i1TabSum (i1WB2SGt (i1BG (exp (-Y)))) i1WB2GGt (i1BStrip 0 T) (exp X) _ = a
    generalize i1TabSum (i1WB2SGt (i1BG (exp (-Y)))) i1WB2GGt (i1BStrip 1 T) (exp X) _ = b
    generalize i1TabSum (i1WB2SGt (i1BG (exp (-Y)))) i1WB2GGt (i1BStrip 2 T) (exp X) _ = c
    rw [exp_neg, exp_neg]
    have hX := exp_pos X
    have hY := exp_pos Y
    generalize exp X = x at *
    generalize exp Y = y at *
    field_simp
    ring
  · exact (hv _ (i1BG_pos (exp_pos _))).comp tendsto_exp_atTop

/-! ### The row pair -/

/-- Row 4 plus `61` times row 6. -/
def i1BA : List I1TabTerm := i1WB2Gt4 ++ i1WB2Gt6.map fun c => (61 * c.1, c.2)

/-- The tables derived from `i1BA`. -/
def i1BE0 : List I1TabTerm := i1BE i1BA
@[inherit_doc i1BE0] def i1BE1 : List I1TabTerm := i1BStrip 1 i1BA
@[inherit_doc i1BE0] def i1BE00 : List I1TabTerm := i1BE i1BE0

theorem i1BA_letters : i1BLetters 9 i1BA := by decide +kernel

theorem i1BA_strip : ∀ l ∈ Finset.Ico 3 9, i1BZero 48 (i1BStrip l i1BA) = true := by
  decide +kernel

theorem i1BE0_strip : ∀ l ∈ insert 1 (Finset.Ico 3 9), i1BZero 48 (i1BStrip l i1BE0) = true := by
  decide +kernel

theorem i1BE1_strip : i1BZero 48 (i1BE i1BE1) = true ∧
    ∀ l ∈ insert 1 (Finset.Ico 3 9), i1BZero 48 (i1BStrip l i1BE1) = true := by
  decide +kernel

theorem i1BE00_strip : i1BZero 48 (i1BE i1BE00) = true ∧
    ∀ l ∈ insert 1 (Finset.Ico 3 9), i1BZero 48 (i1BStrip l i1BE00) = true := by
  decide +kernel

/-- **`s / (w (1 + s))` times the row pair is in the class**, if the four tables tend to `0` for
`s → ∞`. -/
theorem i1BA_mem (hA : I1BVanish i1BA) (h0 : I1BVanish i1BE0) (h1 : I1BVanish i1BE1)
    (h00 : I1BVanish i1BE00) : WexpMem {0, 1} (i1BRho i1BA) := by
  have lE {T : List I1TabTerm} (h : i1BLetters 9 T) : i1BLetters 9 (i1BE T) :=
    h.strip.append h.strip
  have mem {l : ℕ} (hl : l ∈ Finset.Ico 3 9) : l ∈ insert 1 (Finset.Ico 3 9) :=
    Finset.mem_insert_of_mem hl
  have r00 : WexpMem {0, 1} (i1BRho i1BE00) := i1BRho_mem (lE (lE i1BA_letters))
    (fun l hl _ _ _ _ => i1BZero_sound (i1BE00_strip.2 l (mem hl)))
    (i1BRho_zero fun _ _ _ _ => i1BZero_sound i1BE00_strip.1)
    (i1BRho_zero fun _ _ _ _ =>
      i1BZero_sound (i1BE00_strip.2 1 (Finset.mem_insert_self _ _))) h00
  have r0 : WexpMem {0, 1} (i1BRho i1BE0) := i1BRho_mem (lE i1BA_letters)
    (fun l hl _ _ _ _ => i1BZero_sound (i1BE0_strip l (mem hl))) r00
    (i1BRho_zero fun _ _ _ _ =>
      i1BZero_sound (i1BE0_strip 1 (Finset.mem_insert_self _ _))) h0
  have r1 : WexpMem {0, 1} (i1BRho i1BE1) := i1BRho_mem i1BA_letters.strip
    (fun l hl _ _ _ _ => i1BZero_sound (i1BE1_strip.2 l (mem hl)))
    (i1BRho_zero fun _ _ _ _ => i1BZero_sound i1BE1_strip.1)
    (i1BRho_zero fun _ _ _ _ =>
      i1BZero_sound (i1BE1_strip.2 1 (Finset.mem_insert_self _ _))) h1
  exact i1BRho_mem i1BA_letters (fun l hl _ _ _ _ => i1BZero_sound (i1BA_strip l hl)) r0 r1 hA

end QED.ThreeLoopE

end
