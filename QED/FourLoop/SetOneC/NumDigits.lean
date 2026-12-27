/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.GroupTheorem
public import QED.FourLoop.SetOneC.NumPanelChain
public import QED.FourLoop.SetOneC.NumPathOriginEnd
public import QED.FourLoop.SetOneC.NumValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Group I(c): the decimal digits of the coefficient

* `FirstData`, `FirstData.Tests`: the lists of numbers for the first panel `(0, 1 / 2]` and the
  finite tests on them. `FirstData.values` is the result at `x = 1 / 2`.
* `LastData`, `LastData.Tests`: the same for the last panel `[63 / 64, 1)`.
* `value_of_tests`: the enclosure of `coefficientIc` by a rational number. All its hypotheses are
  finite tests on the data and inequalities between rational numbers; the data of the five regular
  panels are already put in.
* `coefficient_near`: an enclosure of `coefficientIc` holds for every number that is the coefficient
  of the group.
-/

@[expose] public section

open Real QED.Polylog QED.Quadrature.ListPoly QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.Digits

open _root_.QED.FourLoop.DressedLoop.Num.Panel _root_.QED.FourLoop.DressedLoop.Num.Final
  _root_.QED.FourLoop.DressedLoop.Num.PathEnd

noncomputable section

/-! ### The first panel -/

/-- The numbers of the first panel. The three solutions belong to `1`, `2 log 2` and `7 ζ(3)`. The
fields with a prime belong to the two integrals, with the primitives `J` and `J'`. -/
structure FirstData where
  (b a wd n p g δ x y x₁ y₁ T s Λ m₁ : ℕ)
  H₁ : ℤ
  D : Code
  P : Fin 3 → List Code
  R : List Row
  w : List ℕ
  (b' wd' n' g' δ' x' y' s' m' : ℕ)
  H' : ℤ
  D' : Code
  (J J' : Fin 3 → Code)
  (ρ ρ' : Row)
  /-- A bound of the exponent of the growth. -/
  c : ℕ
  /-- The bounds of the errors at `x = 1 / 2`. -/
  η : Fin 20 → ℚ

namespace FirstData

variable (F : FirstData)

/-- The error of the functions on the first panel is at most this number times `x ^ 4`, times the
weights. -/
def err : ℚ :=
  3 ^ F.c * (11 / F.Λ * (F.n * F.T / 2 ^ F.p) * F.g / ((1 / 2) ^ 2 * 2 ^ 11 *
    (F.m₁ * F.δ / (F.m₁ ^ 10 * hd (tl Path.firstDen)))) / (1 / 2) ^ 4) / 10

/-- The error of an integral over the first panel, with the row `ρ`. -/
def intErr (ρ : Row) : ℚ :=
  (F.x' / F.y' * F.w.getD 0 0 * F.err + 11 / F.Λ * (F.n' * 2 ^ ρ.e / 2 ^ F.p) * F.g' /
    (1 / 2 * 2 ^ 17 * (F.m' * F.δ' / F.m' ^ 13)) / (1 / 2) ^ 4) / 2

/-- The coefficients of `1`, `2 log 2` and `7 ζ(3)` in the values at `x = 1 / 2`. -/
def coeff (σ : Fin 3) (j : Fin 20) : ℚ :=
  Path.endCoef F.a F.p F.Λ (F.P σ) (F.J σ) (F.J' σ) j

/-- The finite tests on the first panel. -/
structure Tests : Prop where
  length : F.w.length = 18
  side : (Nat.ble 1 2 && Nat.ble 1 F.m₁ && Nat.ble 1 F.y && Nat.ble 1 F.y₁ && Nat.ble 1 F.x₁ &&
    Nat.ble 1 F.δ && Nat.ble 1 F.s && Nat.ble 1 F.g && decide ((0 : ℤ) < 1) && decide (0 < F.H₁) &&
    decide (0 < hd (tl Path.firstDen)) && decide (2 * F.H₁ * F.s * (2 : ℕ) = 1 * F.m₁) &&
    noInh F.R) = true
  pos : 0 < F.Λ
  lengths : ∀ σ, (F.P σ).length = 18
  residual : ∀ σ, rows F.b F.a F.wd 5 F.n F.D (F.P σ) (F.P σ) F.R = true
  system : matchAll F.b F.g 0 1 2 F.D F.R Path.firstDen Path.firstNum = true
  rate : rateAll 0 F.H₁ F.m₁ F.δ F.x F.y F.w
    ((tl Path.firstDen).map (Int.mul (hd (tl Path.firstDen))))
    (rests (tl Path.firstDen) Path.firstNum) F.s = true
  size : errAll 1 F.T F.R F.w = true
  sign : signs F.x₁ F.y₁ (tl Path.firstDen) Path.firstNum F.w = true
  origin : Path.originTest F.a F.p F.Λ F.P = true
  side' : (Nat.ble 1 2 && Nat.ble 1 F.m' && Nat.ble 1 F.y' && Nat.ble 1 F.δ' && Nat.ble 1 F.s' &&
    Nat.ble 1 F.g' && decide ((0 : ℤ) < 1) && decide (0 < F.H') &&
    decide (2 * F.H' * F.s' * (2 : ℕ) = 1 * F.m') && Nat.beq F.ρ.f.len 0) = true
  residual₁ : ∀ σ, row F.b' F.a F.wd' 4 F.n' F.D' (F.P σ) (F.J σ) F.ρ = true
  system₁ : matchAll F.b' F.g' 0 1 2 F.D' [F.ρ] (Path.startDen ++ List.replicate 7 0)
    [Path.startNum.getD 0 []] = true
  rate₁ : rateAll 0 F.H' F.m' F.δ' F.x' F.y' F.w (Path.startDen.drop 4 ++ List.replicate 7 0)
    [Path.startNum.getD 0 []] F.s' = true
  noInh₂ : Nat.beq F.ρ'.f.len 0 = true
  residual₂ : ∀ σ, row F.b' F.a F.wd' 4 F.n' F.D' (F.P σ) (F.J' σ) F.ρ' = true
  system₂ : matchAll F.b' F.g' 0 1 2 F.D' [F.ρ'] (Path.startDen ++ List.replicate 7 0)
    [Path.startNum.getD 1 []] = true
  rate₂ : rateAll 0 F.H' F.m' F.δ' F.x' F.y' F.w (Path.startDen.drop 4 ++ List.replicate 7 0)
    [Path.startNum.getD 1 []] F.s' = true
  posY : 0 < F.y
  growth : F.x ≤ F.c * (2 * F.y)
  bound : ∀ j : Fin 20, (j : ℕ) < 18 → (F.w.getD j 0 : ℚ) * (F.err / 16) ≤ F.η j
  bound₁ : F.intErr F.ρ ≤ F.η 18
  bound₂ : F.intErr F.ρ' ≤ F.η 19

variable {F}

theorem err_le (h : F.Tests) :
    Path.originErr F.n F.p F.g F.T F.x F.y F.m₁ F.δ F.Λ ≤ (F.err : ℝ) := by
  have h0 : (0 : ℝ) ≤ hd (tl Path.firstDen) := by
    exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ hd (tl Path.firstDen))
  have h1 : exp (F.x / F.y * (1 / 2) : ℝ) * startErr 4 F.n F.p F.g F.T 11 (1 / 2) 2
      (F.m₁ * F.δ / (F.m₁ ^ 10 * hd (tl Path.firstDen))) (11 / F.Λ) ≤
      3 ^ F.c * startErr 4 F.n F.p F.g F.T 11 (1 / 2) 2
        (F.m₁ * F.δ / (F.m₁ ^ 10 * hd (tl Path.firstDen))) (11 / F.Λ) := by
    refine exp_step ?_ (by rw [startErr]; positivity) le_rfl
    have h2 : (0 : ℝ) < F.y := by exact_mod_cast h.posY
    have h3 : (F.x : ℝ) ≤ F.c * (2 * F.y) := by exact_mod_cast h.growth
    rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
    linarith
  rw [Path.originErr]
  refine (div_le_div_of_nonneg_right h1 (by norm_num)).trans (le_of_eq ?_)
  rw [startErr, err]
  push_cast
  rfl

/-- **The values at `x = 1 / 2`** from the tests on the first panel. -/
theorem values (h : F.Tests) (j : Fin 20) :
    |startFun j - (F.coeff 0 j + F.coeff 1 j * (2 * log 2) + F.coeff 2 j * (7 * zeta3))| ≤
      F.η j :=
  Path.first_panel_end h.length h.side h.pos h.lengths h.residual h.system h.rate h.size h.sign
    h.origin h.side' h.residual₁ h.system₁ h.rate₁ h.noInh₂ h.residual₂ h.system₂ h.rate₂
    (err_le h) (fun j hj => by exact_mod_cast h.bound j hj)
    (by
      have := (Rat.cast_le (K := ℝ)).mpr h.bound₁
      rw [intErr] at this
      push_cast at this
      rw [primErr]
      exact this)
    (by
      have := (Rat.cast_le (K := ℝ)).mpr h.bound₂
      rw [intErr] at this
      push_cast at this
      rw [primErr]
      exact this) j

end FirstData

/-! ### The last panel -/

/-- The numbers of the last panel, in the variable `1 - x`. The code of index `i + 20 k` belongs to
the function `i` and the power `k` of the logarithm. -/
structure LastData where
  (b a wd n p g δ δ' x y dn dd s c : ℕ)
  H : ℤ
  m : ℕ
  D : Code
  P : List Code
  R : List Row
  w : List ℕ
  d₁ : List ℤ
  G : List (List (List ℤ))
  /-- The error at `x = 63 / 64`, in units of the weights. -/
  e : ℚ
  /-- The errors of the two integrals. -/
  (δ₁ δ₂ : ℚ)

namespace LastData

variable (L : LastData)

/-- The error on the last panel, in units of the weights. -/
def err : ℚ :=
  L.e + (L.x / L.y * (3 ^ L.c * (L.e + 59 * (L.dn / L.dd) / 64)) + 59 * (L.dn / L.dd)) / 32

/-- The finite tests on the last panel. -/
structure Tests : Prop where
  system : endSystem L.d₁ L.G = true
  length : L.w.length = 20
  width : 64 * (2 * L.H * L.s) = L.m
  side : 0 < L.m ∧ 0 < L.y ∧ 0 < L.δ ∧ 0 < L.δ' ∧ 0 < L.s ∧ 0 < L.g ∧ 0 < L.dd ∧ 0 < L.H ∧
    0 < first L.d₁ ∧ L.P.length = 4 * L.w.length ∧ noInh L.R = true
  residual : rows L.b L.a L.wd 1 L.n L.D L.P L.P L.R = true
  equations : matchAll L.b L.g 0 (2 * L.H * L.s) L.m L.D L.R (0 :: L.d₁)
    (levels 4 L.w.length L.d₁ L.G) = true
  rate : rateAll 0 L.H L.m L.δ L.x L.y L.w (regDen L.d₁) (regNum L.w.length L.d₁ L.G) L.s = true
  lower : _root_.QED.Quadrature.Residual.lower L.b 1 L.δ' L.D = true
  size : errAll (L.n * L.m * L.dd) (L.dn * (2 ^ L.p * (2 * L.H.toNat * L.s * L.δ'))) L.R
    (levelWeights 4 L.w) = true
  residue : ∀ i : Fin L.w.length,
    2 * ∑ j : Fin L.w.length, |first (entry L.G i j)| * (L.w.getD j 0 : ℤ) ≤
      (first L.d₁ + 2 * first (entry L.G i i) + 2 * |first (entry L.G i i)|) * (L.w.getD i 0 : ℤ)
  pole : ∀ i : Fin L.w.length, (i : ℕ) = 15 ∨ (i : ℕ) = 16 →
    (∀ j : Fin L.w.length, first (entry L.G i j) = 0) ∧
      ∀ k ∈ Finset.range 4, k ≠ 0 → (L.P.getD (i + L.w.length * k) nil).len = 0 ∨
        coef L.a (L.P.getD (i + L.w.length * k) nil) 0 = 0
  growth : L.x ≤ L.c * (64 * L.y)
  nonneg : 0 ≤ L.e
  bound : (L.w.getD 15 0 : ℚ) * L.err ≤ L.δ₁ ∧ (L.w.getD 16 0 : ℚ) * L.err ≤ L.δ₂
  lengths : 0 < (L.P.getD 15 nil).len ∧ 0 < (L.P.getD 16 nil).len

/-- The value of the coefficient from the approximate solution on the last panel. -/
def value : ℚ :=
  coef L.a (L.P.getD 15 nil) 0 / 2 ^ L.p + piValue * (coef L.a (L.P.getD 16 nil) 0 / 2 ^ L.p)

/-- The error of `value`. -/
def valueErr : ℚ :=
  L.δ₁ + 10 * L.δ₂ + |(coef L.a (L.P.getD 16 nil) 0 / 2 ^ L.p : ℚ)| / 10 ^ 100

end LastData

/-! ### The value -/

/-- The error at `x = 1 / 2` on the side of the regular panels is large enough for the errors of the
first panel, of `log 2` and of `ζ(3)`, and for the difference of the approximate solutions. -/
def FirstData.Joins (F : FirstData) : Prop :=
  ∀ i : Fin 20, changeErr (fun j => F.η j + (|F.coeff 1 j| + |F.coeff 2 j|) / 10 ^ 100) i +
    |change (fun j => F.coeff 0 j + F.coeff 1 j * logValue + F.coeff 2 j * zetaValue) i -
      atNeg width (Panel1.sol.getD i nil) / 2 ^ prec| ≤
        (Panel1.wt.getD i 0 : ℚ) * (firstErr / 2 ^ prec)

/-- The same condition at `x = 63 / 64`, between the regular panels and the last panel. -/
def LastData.Joins (L : LastData) : Prop :=
  ∀ i : Fin 20, (Panel5.wt.getD i 0 : ℚ) * (finalErr / 2 ^ prec) +
    |(Final.atOne width (Panel5.sol.getD i nil) / 2 ^ prec -
      Final.atOne L.a (L.P.getD i nil) / 2 ^ L.p : ℚ)| ≤ (L.w.getD i 0 : ℚ) * L.e

/-- **The coefficient of group I(c) from finite tests.** All hypotheses are finite tests on lists of
integers and inequalities between rational numbers. -/
theorem value_of_tests {F : FirstData} {L : LastData} {N : ℕ} {v : ℚ} (hF : F.Tests) (hL : L.Tests)
    (t₁ : F.Joins) (t₂ : L.Joins) (t₃ : |L.value - v| + L.valueErr ≤ 1 / 10 ^ N) :
    |coefficientIc - v| ≤ 1 / 10 ^ N :=
  Value.value_enclosure (a := F.coeff 0) (b := F.coeff 1) (c := F.coeff 2) (η := F.η)
    (a₁ := width) (p₁ := prec) (a₂ := width) (a₃ := L.a) (p₃ := L.p) (U := firstErr)
    (V := finalErr) (P₁ := Panel1.sol) (P₂ := Panel5.sol) (P₃ := L.P) (w₁ := Panel1.wt)
    (w₂ := Panel5.wt) (w₃ := L.w) (e := L.e) (δ₁ := L.δ₁) (δ₂ := L.δ₂)
    (FirstData.values hF) t₁ regular_panels t₂
    (Value.last_panel hL.system hL.length hL.width hL.side hL.residual hL.equations hL.rate hL.lower
      hL.size hL.residue hL.pole hL.growth hL.nonneg hL.bound)
    hL.lengths t₃

/-! ### The coefficient of the group -/

/-- An enclosure of `coefficientIc` holds for every coefficient of group I(c). -/
theorem coefficient_near {A v δ : ℝ} (h : |coefficientIc - v| < δ)
    (hA : IsOrderNinePhotonShareLimit (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D σ => IsDressedVPShareOnShell P (electronFlavors P) D σ) A) : |A - v| < δ :=
  coefficient_Ic_iff.1 hA ▸ h

end

end QED.FourLoop.DressedLoop.Num.Digits

end
