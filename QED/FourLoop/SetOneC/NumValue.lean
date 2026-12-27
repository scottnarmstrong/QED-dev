/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumFinalCode
public import QED.FourLoop.SetOneC.NumFinalEnclosure
public import QED.FourLoop.SetOneC.NumOuterSystem
public import QED.FourLoop.SetOneC.NumPathEndValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the value from the results of the panels

* `partInt_eq`: the integrals `partInt polRow 1` and `partInt polPi 1` of the last panel are the
  integrals over `(0, 1)` in the formula of the coefficient.
* `last_panel`: the last panel `[63 / 64, 1)` with a rational error, from finite tests.
* `value_enclosure`: the coefficient up to `1 / 10 ^ N` from the results of the first panel, of the
  regular panels and of the last panel, and from inequalities between rational numbers.

The value `v`, the number `N` of decimals, the approximate solutions and the errors are parameters.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.Value

open _root_.QED.FourLoop.DressedLoop.Num.Path _root_.QED.FourLoop.DressedLoop.Num.Final
  _root_.QED.FourLoop.DressedLoop.Num.PathEnd

noncomputable section

/-! ### The integrals -/

/-- `partInt` at `x = 1` is the integral over `(0, 1)`. -/
theorem partInt_eq {G : ℝ → (Fin 15 → ℝ) → ℝ} (hG : IntegrableOn (integrand G) (Ioo 0 1)) :
    partInt G 1 = ∫ x in Ioo (0 : ℝ) 1, integrand G x := by
  have h : IntervalIntegrable (integrand G) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hG
  have h1 : IntervalIntegrable (integrand G) volume 0 (1 / 2) :=
    h.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable (integrand G) volume (1 / 2) 1 :=
    h.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (by norm_num))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rfl

/-- The enclosure of the coefficient from those of the two integrals up to `x = 1`. -/
theorem coefficient_of_partInt {v₁ v₂ δ₁ δ₂ : ℝ} (h1 : |partInt polRow 1 - v₁| ≤ δ₁)
    (h2 : |partInt polPi 1 - v₂| ≤ δ₂) :
    |coefficientIc - (v₁ + piValue * v₂)| ≤ δ₁ + 10 * δ₂ + |v₂| / 10 ^ 100 := by
  rw [partInt_eq integrable_polRow] at h1
  rw [partInt_eq integrable_polPi] at h2
  exact coefficient_le h1 h2

/-! ### The last panel -/

/-- **The last panel `[63 / 64, 1)` with rational errors.** All hypotheses are finite tests. The
natural number `c` bounds the exponent of the growth, and `hδ` bounds the error of the function of
index `i` by `δ i`. -/
theorem last_panel {b a wd n p g δ δ' x y dn dd s c : ℕ} {H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Row} {w : List ℕ} {d₁ : List ℤ} {G : List (List (List ℤ))}
    {e δ₁ δ₂ : ℚ}
    (h : endSystem d₁ G = true) (hw : w.length = 20) (hb : 64 * (2 * H * s) = m)
    (h0 : 0 < m ∧ 0 < y ∧ 0 < δ ∧ 0 < δ' ∧ 0 < s ∧ 0 < g ∧ 0 < dd ∧ 0 < H ∧ 0 < first d₁ ∧
      P.length = 4 * w.length ∧ noInh R = true)
    (h1 : rows b a wd 1 n D P P R = true)
    (h2 : matchAll b g 0 (2 * H * s) m D R (0 :: d₁) (levels 4 w.length d₁ G) = true)
    (h3 : rateAll 0 H m δ x y w (regDen d₁) (regNum w.length d₁ G) s = true)
    (h4 : lower b 1 δ' D = true)
    (h5 : errAll (n * m * dd) (dn * (2 ^ p * (2 * H.toNat * s * δ'))) R (levelWeights 4 w) = true)
    (h6 : ∀ i : Fin w.length, 2 * ∑ j : Fin w.length, |first (entry G i j)| * (w.getD j 0 : ℤ) ≤
      (first d₁ + 2 * first (entry G i i) + 2 * |first (entry G i i)|) * (w.getD i 0 : ℤ))
    (h7 : ∀ i : Fin w.length, (i : ℕ) = 15 ∨ (i : ℕ) = 16 →
      (∀ j : Fin w.length, first (entry G i j) = 0) ∧
        ∀ k ∈ Finset.range 4, k ≠ 0 → (P.getD (i + w.length * k) nil).len = 0 ∨
          coef a (P.getD (i + w.length * k) nil) 0 = 0)
    (hc : x ≤ c * (64 * y)) (he0 : 0 ≤ e)
    (hδ : let E : ℚ := e + (x / y * (3 ^ c * (e + 59 * (dn / dd) / 64)) + 59 * (dn / dd)) / 32
      (w.getD 15 0 : ℚ) * E ≤ δ₁ ∧ (w.getD 16 0 : ℚ) * E ≤ δ₂)
    (he : ∀ i : Fin 20, |secondFun (63 / 64) i - val a p (P.getD i nil) 1| ≤
      (w.getD i 0 : ℝ) * e) :
    |partInt polRow 1 - val a p (P.getD 15 nil) 0| ≤ δ₁ ∧
      |partInt polPi 1 - val a p (P.getD 16 nil) 0| ≤ δ₂ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast h0.1
  have hy' : (0 : ℝ) < y := by exact_mod_cast h0.2.1
  have hb' : (64 * (2 * H * s) : ℝ) = m := by exact_mod_cast hb
  have hr : (2 * H * s / m : ℝ) = 1 / 64 := by
    rw [div_eq_div_iff hm'.ne' (by norm_num)]
    linarith
  have hlt : 2 * H * s < m := by
    have : (0 : ℤ) < m := by exact_mod_cast h0.1
    omega
  have e1 : (1 - 2 * H * s / m : ℝ) = 63 / 64 := by rw [hr]; norm_num
  have key := integrals_one (e := (e : ℝ)) Outer.systemStatement h hw hlt h0 h1 h2 h3 h4 h5 h6 h7
    (by rw [e1]; exact he)
  simp only [hr] at key
  have he0' : (0 : ℝ) ≤ e := by exact_mod_cast he0
  have hexp : exp (x / y * (1 / 64) : ℝ) * (e + 59 * (dn / dd) * (1 / 64)) ≤
      3 ^ c * (e + 59 * (dn / dd) * (1 / 64)) := by
    refine exp_step ?_ (by positivity) le_rfl
    have : (x : ℝ) ≤ c * (64 * y) := by exact_mod_cast hc
    rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
    linarith
  have hE : (e + (x / y * (exp (x / y * (1 / 64)) * (e + 59 * (dn / dd) * (1 / 64))) +
      59 * (dn / dd)) * (2 * (1 / 64)) : ℝ) ≤
      ((e + (x / y * (3 ^ c * (e + 59 * (dn / dd) / 64)) + 59 * (dn / dd)) / 32 : ℚ) : ℝ) := by
    have h8 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ x / y)
    push_cast
    linarith
  have h9 : ((w.getD 15 0 : ℚ) : ℝ) *
      ((e + (x / y * (3 ^ c * (e + 59 * (dn / dd) / 64)) + 59 * (dn / dd)) / 32 : ℚ) : ℝ) ≤ δ₁ := by
    exact_mod_cast hδ.1
  have h10 : ((w.getD 16 0 : ℚ) : ℝ) *
      ((e + (x / y * (3 ^ c * (e + 59 * (dn / dd) / 64)) + 59 * (dn / dd)) / 32 : ℚ) : ℝ) ≤ δ₂ := by
    exact_mod_cast hδ.2
  rw [Rat.cast_natCast] at h9 h10
  exact ⟨(key.1.2.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))).trans h9,
    (key.2.2.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))).trans h10⟩

/-! ### The value -/

/-- **The coefficient of group I(c) up to `1 / 10 ^ N`, from the results of the panels.** The
hypotheses `h₁`, `h₂`, `h₃` are the results of the first panel, of the regular panels from
`x = 1 / 2` to `x = 63 / 64`, and of the last panel. The hypotheses `t₁`, `t₂`, `t₃` are
inequalities between rational numbers. In `t₂` both approximate solutions are taken at the end
`X = 1`, because the last panel is written in the variable `1 - x`. -/
theorem value_enclosure {N a₁ p₁ a₂ a₃ p₃ U V : ℕ} {P₁ P₂ P₃ : List Code} {w₁ w₂ w₃ : List ℕ}
    {a b c η : Fin 20 → ℚ} {e δ₁ δ₂ v : ℚ}
    -- the first panel
    (h₁ : ∀ j, |startFun j - (a j + b j * (2 * log 2) + c j * (7 * zeta3))| ≤ η j)
    (t₁ : ∀ i : Fin 20, changeErr (fun j => η j + (|b j| + |c j|) / 10 ^ 100) i +
      |change (fun j => a j + b j * logValue + c j * zetaValue) i -
        atNeg a₁ (P₁.getD i nil) / 2 ^ p₁| ≤ (w₁.getD i 0 : ℚ) * (U / 2 ^ p₁))
    -- the regular panels
    (h₂ : (∀ i : Fin 20, |secondFun (1 / 2) i - val a₁ p₁ (P₁.getD i nil) (-1)| ≤
        (w₁.getD i 0 : ℝ) * (U / 2 ^ p₁)) →
      ∀ i : Fin 20, |secondFun (63 / 64) i - val a₂ p₁ (P₂.getD i nil) 1| ≤
        (w₂.getD i 0 : ℝ) * (V / 2 ^ p₁))
    (t₂ : ∀ i : Fin 20, (w₂.getD i 0 : ℚ) * (V / 2 ^ p₁) +
      |(Final.atOne a₂ (P₂.getD i nil) / 2 ^ p₁ -
        Final.atOne a₃ (P₃.getD i nil) / 2 ^ p₃ : ℚ)| ≤
        (w₃.getD i 0 : ℚ) * e)
    -- the last panel
    (h₃ : (∀ i : Fin 20, |secondFun (63 / 64) i - val a₃ p₃ (P₃.getD i nil) 1| ≤
        (w₃.getD i 0 : ℝ) * e) →
      |partInt polRow 1 - val a₃ p₃ (P₃.getD 15 nil) 0| ≤ δ₁ ∧
        |partInt polPi 1 - val a₃ p₃ (P₃.getD 16 nil) 0| ≤ δ₂)
    (hl : 0 < (P₃.getD 15 nil).len ∧ 0 < (P₃.getD 16 nil).len)
    (t₃ : |coef a₃ (P₃.getD 15 nil) 0 / 2 ^ p₃ + piValue * (coef a₃ (P₃.getD 16 nil) 0 / 2 ^ p₃) -
        v| + (δ₁ + 10 * δ₂ + |(coef a₃ (P₃.getD 16 nil) 0 / 2 ^ p₃ : ℚ)| / 10 ^ 100) ≤
      1 / 10 ^ N) :
    |coefficientIc - v| ≤ 1 / 10 ^ N := by
  have s1 : ∀ i : Fin 20, |secondFun (1 / 2) i - val a₁ p₁ (P₁.getD i nil) (-1)| ≤
      (w₁.getD i 0 : ℝ) * (U / 2 ^ p₁) := fun i => by
    have := start_change (A := fun i => atNeg a₁ (P₁.getD i nil) / 2 ^ p₁)
      (w := fun i => (w₁.getD i 0 : ℚ)) (e := U / 2 ^ p₁) h₁ t₁ i
    push_cast at this
    rwa [val_neg_one]
  have s2 : ∀ i : Fin 20, |secondFun (63 / 64) i - val a₃ p₃ (P₃.getD i nil) 1| ≤
      (w₃.getD i 0 : ℝ) * e := fun i => by
    have h4 := h₂ s1 i
    have h5 : (w₂.getD i 0 : ℝ) * (V / 2 ^ p₁) + |(Final.atOne a₂ (P₂.getD i nil) / 2 ^ p₁ -
        Final.atOne a₃ (P₃.getD i nil) / 2 ^ p₃ : ℝ)| ≤ (w₃.getD i 0 : ℝ) * e := by
      have := (Rat.cast_le (K := ℝ)).mpr (t₂ i)
      push_cast at this
      exact this
    rw [← val_one, ← val_one] at h5
    exact (abs_sub_le _ _ _).trans ((add_le_add_left h4 _).trans h5)
  obtain ⟨h4, h5⟩ := h₃ s2
  have h6 := coefficient_of_partInt h4 h5
  rw [Final.val_zero _ _ _ hl.1, Final.val_zero _ _ _ hl.2] at h6
  have h7 : |(coef a₃ (P₃.getD 15 nil) 0 / 2 ^ p₃ +
      piValue * (coef a₃ (P₃.getD 16 nil) 0 / 2 ^ p₃) - v : ℝ)| +
      (δ₁ + 10 * δ₂ + |(coef a₃ (P₃.getD 16 nil) 0 / 2 ^ p₃ : ℝ)| / 10 ^ 100) ≤ 1 / 10 ^ N := by
    have := (Rat.cast_le (K := ℝ)).mpr t₃
    push_cast at this
    exact this
  linarith [abs_sub_le coefficientIc (coef a₃ (P₃.getD 15 nil) 0 / 2 ^ p₃ +
    piValue * (coef a₃ (P₃.getD 16 nil) 0 / 2 ^ p₃) : ℝ) v]

end

end QED.FourLoop.DressedLoop.Num.Value

end
