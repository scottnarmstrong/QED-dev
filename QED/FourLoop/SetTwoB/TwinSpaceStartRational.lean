/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.FourLoop.SetTwoB.TwinSpaceStartConst
public import QED.Quadrature.ResidualDown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The start values at `s = 4/3`: the last step with rational numbers

`start_rational` gives `Sys.StartStatement` from rational enclosures of the integrals near the two
ends, of the integrals from `5/3` to `32` and of the seven functions at `t = s`, by inequalities
between rational numbers. `panel_step` is the passage through one panel.
-/

@[expose] public section

open Real Set MeasureTheory
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open QED.Quadrature.Residual hiding val Row

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-! ### The panels -/

/-- **One panel, from its right end to its left end**, for the sixteen functions and the forty
integrals. -/
theorem panel_step {b a wd n p g δ x y dn dd s c : ℕ} {A H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Quadrature.Residual.Row} {w : List ℕ} {e : ℝ} (hN : w.length = 56)
    (hl : 4 / 3 < mid A H s m - rad H s m)
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b a wd 0 n D P P R = true)
    (h2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R panelDen panelNum = true)
    (h3 : rateAll A H m δ x y w panelDen panelNum s = true)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true)
    (hc : (x / y * (2 * rad H s m) : ℝ) ≤ c) (he₀ : 0 ≤ e)
    (he : ∀ i, |wide 32 (mid A H s m + rad H s m) i -
      Quadrature.Residual.val a p (P.getD i nil) 1| ≤ (w.getD i 0 : ℝ) * e) (i : Fin 56) :
    |wide 32 (mid A H s m - rad H s m) i - Quadrature.Residual.val a p (P.getD i nil) (-1)| ≤
      (w.getD i 0 : ℝ) * (3 ^ c * (e + dn / dd * (2 * rad H s m))) :=
  panel_down hN (fun _ ht => wide_system (T := 32) (by norm_num [base]) (hl.trans_le ht.1))
    h0 h1 h2 h3 h4 hc he₀ he i

/-! ### The counterterm at infinity -/

/-- The coefficients of the counterterm at `s = 4/3`. -/
def headQ : Fin 40 → Fin 4 → ℚ :=
  ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![1, -(10 / 3), 0, 0],
    ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 2, 1, 2], ![0, 2, 1, -(10 / 3)],
    ![0, 2, 1, 10 / 3], 0, 0, 0, 0, 0, 0, 0, ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], 0, 0, 0,
    ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 2, 1, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], 0, 0,
    ![0, 2, 1, -(10 / 3)], ![0, 2, 1, 10 / 3], ![0, 0, 0, 1 / 2], 0, ![0, 0, 0, 1 / 2], 0, 0, 0, 0]

/-- A row of rational numbers as real numbers. -/
def castRow {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i => v i
/-- A matrix of rational numbers as real numbers. -/
def castRows {n p : ℕ} (M : Fin p → Fin n → ℚ) : Fin p → Fin n → ℝ := fun k => castRow (M k)

theorem castRow_cons {n : ℕ} (a : ℚ) (v : Fin n → ℚ) :
    castRow (Matrix.vecCons a v) = Matrix.vecCons (a : ℝ) (castRow v) := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i
theorem castRow_empty (v : Fin 0 → ℚ) : castRow v = ![] := Subsingleton.elim _ _
theorem castRow_zero {n : ℕ} : castRow (0 : Fin n → ℚ) = 0 := by funext i; simp [castRow]
theorem castRows_cons {n p : ℕ} (a : Fin n → ℚ) (M : Fin p → Fin n → ℚ) :
    castRows (Matrix.vecCons a M) = Matrix.vecCons (castRow a) (castRows M) := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i
theorem castRows_empty {n : ℕ} (M : Fin 0 → Fin n → ℚ) : castRows M = ![] :=
  Subsingleton.elim _ _

theorem headQ_eq (k : Fin 40) (i : Fin 4) : Forms.head k base i = (headQ k i : ℝ) := by
  have h₁ : base + 2 = 10 / 3 := by norm_num [base]
  change _ = castRows headQ k i
  rw [Forms.head, phi_base, h₁, headQ]
  simp only [castRows_cons, castRows_empty, castRow_cons, castRow_empty, castRow_zero,
    Rat.cast_zero, Rat.cast_one, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]

variable {l : Logs}

/-- The counterterm at `T = 32`. -/
def tailQ (l : Logs) (k : Fin 40) : ℚ := headQ k 0 * 32 + headQ k 1 * (5 * l.two) +
  headQ k 2 * (32 * (5 * l.two) - 32) + headQ k 3 * ((5 * l.two) ^ 2 / 2)

/-- The error of the counterterm. -/
def tailErr (l : Logs) (k : Fin 40) : ℚ :=
  (5 * |headQ k 1| + 160 * |headQ k 2| + 20 * |headQ k 3|) * l.errTwo

theorem tail_near (hl : l.Near) (k : Fin 40) : |tailAt 32 k - tailQ l k| ≤ (tailErr l k : ℝ) := by
  have h : log 32 = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; norm_num
  have h₁ := hl.two
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₃ : log 2 ≤ 7 / 10 := by linarith [log_two_lt_d9]
  set u := log 2 - (l.two : ℝ) with hu
  have h₄ : |log 2 + l.two| ≤ 8 / 5 := by
    have h₅ := abs_le.mp h₁
    have h₆ : (l.errTwo : ℝ) ≤ 1 / 10 := by
      have := (Rat.cast_le (K := ℝ)).mpr hl.small
      push_cast at this; exact this
    rw [abs_le]
    constructor <;> linarith [h₅.1, h₅.2]
  have e : tailAt 32 k - tailQ l k = (headQ k 1 : ℝ) * 5 * u + (headQ k 2 : ℝ) * 160 * u +
      (headQ k 3 : ℝ) * (25 / 2 * (log 2 + l.two)) * u := by
    rw [tailAt, tailQ, h]
    simp only [headQ_eq]
    push_cast
    rw [hu]; ring
  have b₁ (z : ℝ) : |z * u| ≤ |z| * l.errTwo := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  have b₂ : |(headQ k 3 : ℝ) * (25 / 2 * (log 2 + l.two))| ≤ |(headQ k 3 : ℝ)| * 20 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25 / 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (b₁ _) (b₁ _))
    ((b₁ _).trans (mul_le_mul_of_nonneg_right b₂ ((abs_nonneg _).trans h₁)))).trans (le_of_eq ?_))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
    abs_of_pos (by norm_num : (0 : ℝ) < 160), tailErr]
  push_cast
  ring

/-! ### The start values -/

/-- The approximate values of the fourteen functions at `t = s`. -/
def rimQ (l : Logs) (v : Fin 7 → ℚ) : Fin 14 → ℚ :=
  Fin.append (m := 7) (n := 7) v fun j => l.three * v j
/-- Their errors. -/
def rimE (l : Logs) (v δ : Fin 7 → ℚ) : Fin 14 → ℚ := Fin.append (m := 7) (n := 7) δ fun j =>
  2 * δ j + l.errThree * |v j|

/-- The approximate residue of form `k`. -/
def residueQ (l : Logs) (v : Fin 7 → ℚ) (k : Fin 40) : ℚ := ∑ j, residueRow k j * rimQ l v j
/-- Its error. -/
def residueE (l : Logs) (v δ : Fin 7 → ℚ) (k : Fin 40) : ℚ := ∑ j, |residueRow k j| * rimE l v δ j

/-- **The start values from rational enclosures of the pieces.** The two last hypotheses are
inequalities between rational numbers. -/
theorem start_rational (hl : l.Near) {n ν m μ f φ : Fin 40 → ℚ} {v δ : Fin 7 → ℚ} {c e : Fin 54 → ℚ}
    (h₁ : ∀ k, |(∫ x in 𝕀, nearRest (1 / 3) k x) - n k| ≤ ν k)
    (h₂ : ∀ k, |(∫ t in (5 / 3)..32, Tele.form k base t) - m k| ≤ μ k)
    (h₃ : ∀ k, |(∫ x in 𝕀, farRest 32 k x) - f k| ≤ φ k)
    (h₄ : ∀ j, |Edge.edge j base - v j| ≤ δ j)
    (t₁ : ∀ k : Fin 40, ν k + 2 * residueE l v δ k + l.errThree * |residueQ l v k| + μ k + φ k +
      tailErr l k + |n k - residueQ l v k * l.three + m k + f k - tailQ l k -
        c (Fin.castAdd 14 k)| ≤ e (Fin.castAdd 14 k))
    (t₂ : ∀ j : Fin 14, rimE l v δ j + |rimQ l v j - c (Fin.natAdd 40 j)| ≤ e (Fin.natAdd 40 j)) :
    Sys.StartStatement (fun i => (c i : ℝ)) fun i => (e i : ℝ) := by
  have hlog : log (1 / 3) = -log 3 := by rw [one_div, log_inv]
  have hL := hl.three
  have hL₂ := hl.log_three_le
  have hL₃ : |(l.three : ℝ)| + l.errThree ≤ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hl.coarse
    push_cast at this; exact this
  have hδ (j : Fin 7) : 0 ≤ (δ j : ℝ) := (abs_nonneg _).trans (h₄ j)
  have rim (j : Fin 14) : |Sys.rim base j - rimQ l v j| ≤ (rimE l v δ j : ℝ) := by
    have h := rim_near h₄ hL j
    revert h
    refine Fin.addCases (m := 7) (n := 7) (fun j => ?_) (fun j => ?_) j
    · simp only [rimQ, rimE, Fin.append_left]; exact id
    · simp only [rimQ, rimE, Fin.append_right]
      push_cast
      intro h
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hL₃ (hδ j)) le_rfl)
  have eb : base + 1 / 3 = 5 / 3 := by norm_num [base]
  refine start_statement (b := 1 / 3) (T := 32) (n := fun k => n k) (ν := fun k => ν k)
    (m := fun k => m k) (μ := fun k => μ k) (f := fun k => f k) (φ := fun k => φ k)
    (r := fun j => rimQ l v j) (ρ := fun j => rimE l v δ j) (by norm_num) (by norm_num [base]) h₁
    (fun k => by rw [eb]; exact h₂ k) h₃ rim (fun k => ?_) (fun j => ?_)
  · have k₁ := (Rat.cast_le (K := ℝ)).mpr (t₁ k)
    have k₂ := tail_near hl k
    have e₁ : ∑ j, |(residueRow k j : ℝ)| * (rimE l v δ j : ℝ) = (residueE l v δ k : ℝ) := by
      rw [residueE]; push_cast; rfl
    have e₂ : ∑ j, (residueRow k j : ℝ) * (rimQ l v j : ℝ) = (residueQ l v k : ℝ) := by
      rw [residueQ]; push_cast; rfl
    have p₁ : 0 ≤ (residueE l v δ k : ℝ) := by
      rw [← e₁]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (rim j))
    simp only [e₁, e₂]
    push_cast at k₁
    rw [hlog, abs_neg]
    have p₂ : (residueE l v δ k : ℝ) * |log 3| ≤ 2 * residueE l v δ k := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL₂ p₁
    have p₃ : |(residueQ l v k : ℝ) * (log 3 - l.three)| ≤ l.errThree * |(residueQ l v k : ℝ)| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
    set w := (n k : ℝ) - residueQ l v k * l.three + m k + f k - tailQ l k - c (Fin.castAdd 14 k)
    have p₄ : (n k : ℝ) + residueQ l v k * -log 3 + m k + (f k - tailAt 32 k) -
        c (Fin.castAdd 14 k) = w + -(residueQ l v k * (log 3 - l.three)) +
          -(tailAt 32 k - tailQ l k) := by ring
    rw [p₄]
    have p₅ := abs_add_three w (-(residueQ l v k * (log 3 - l.three))) (-(tailAt 32 k - tailQ l k))
    rw [abs_neg, abs_neg] at p₅
    linarith
  · have k₁ := (Rat.cast_le (K := ℝ)).mpr (t₂ j)
    push_cast at k₁
    exact k₁

/-- The integrals over the regular part from the functions at `t = 5/3`. -/
theorem middle {z e : ℝ} {k : Fin 40} (h : |wide 32 (5 / 3) (Fin.natAdd 16 k) - z| ≤ e) :
    |(∫ t in (5 / 3)..32, Tele.form k base t) - -z| ≤ e := by
  rw [wide_end] at h
  refine le_trans (le_of_eq ?_) h
  rw [← abs_neg]; congr 1; ring

end
end QED.ChainPilot.Twin.Space.Start
end
