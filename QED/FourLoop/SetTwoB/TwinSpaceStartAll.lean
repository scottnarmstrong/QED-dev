/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStartJoin
public import QED.FourLoop.SetTwoB.TwinStartRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The start values at `s = 4/3` from the data of the two ends

`FarEnd` and `NearEnd` collect the finite tests of the data at the two ends. All their inequalities
are between rational numbers. `start_values` gives `Sys.StartStatement` from both of them, from the
seven regular panels and from the inequalities of the passages and of the last step.
-/

@[expose] public section

open Real Set MeasureTheory
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open QED.Quadrature.RegularEnd.Check QED.Quadrature.RegularEnd.Check.Data
open QED.Quadrature.Residual (Code nil)

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-! ### The constants of an end as rational numbers -/

/-- The number `theta` of the data. -/
def thQ (d : Data) : ℚ := 2 / 2 ^ d.tL
/-- The decay rate of the remainder. -/
def muQ (d : Data) (σ : StartData) : ℚ :=
  d.k - d.r - d.p - ((σ.top : ℚ) - σ.lo) / 2 - 2 * thQ d
/-- The size of the remainder of the system. -/
def sizeQ (d : Data) : ℚ :=
  2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℚ)
/-- The error of the coordinates which comes from the remainder. -/
def kapQ (d : Data) (σ : StartData) : ℚ :=
  3 * sizeQ d * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / muQ d σ
/-- The size of the leading part of a row. -/
def leadM (d : Data) (ρ : RowData) : ℚ :=
  2 * ∑ k ∈ Finset.range ρ.K, k.factorial / thQ d ^ k * (ρ.C * 2 ^ ρ.tQ)
/-- The size of the remainder of a row. -/
def restN (d : Data) (ρ : RowData) : ℚ :=
  2 * ∑ k ∈ Finset.range ρ.K, k.factorial / thQ d ^ k *
    ((ρ.C * (1 / 2 ^ ρ.tE) + 0) + (ρ.C * 2 ^ ρ.tQ + (ρ.C * (1 / 2 ^ ρ.tE) + 0)) *
      (1 / 2 ^ d.tG) * (1 - 1 / 2 ^ d.tG)⁻¹)
/-- The size of the integrals of the leading part of a row. -/
def leadT (d : Data) (ρ : RowData) : ℚ :=
  ρ.C * 2 ^ ρ.tQ * ∑ k ∈ Finset.range ρ.K, ∑ s ∈ Finset.range (2 ^ d.sq),
    (1 / 2 ^ d.tL : ℚ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1))
/-- The error of the integral of a row. The influence of the errors of the start values is at most
`2 ^ (-t)`. -/
def rowErr (d : Data) (ρ : RowData) (σ : StartData) (t : ℕ) : ℚ :=
  (leadM d ρ + restN d ρ) * kapQ d σ / (muQ d σ - (ρ.pole / 2 + 2 * thQ d) + 1) +
    restN d ρ * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS + kapQ d σ) /
      (ρ.g - (ρ.rho - ((σ.lo : ℚ) - d.h) / 2 + 2 * thQ d) + 1) +
    kapQ d σ * leadT d ρ + 1 / 2 ^ t + ρ.C * (1 / 2 ^ σ.Q)

/-- The inequalities for one row. -/
def RowTest (d : Data) (ρ : RowData) (σ : StartData) (t : ℕ) (E : ℚ) : Prop :=
  ρ.g ≤ d.g ∧ 0 < muQ d σ ∧ sizeQ d ≤ muQ d σ ∧
    2 * ρ.rho + d.h ≤ 2 * ρ.g + σ.lo + ρ.pole ∧ ρ.pole / 2 + 2 * thQ d < muQ d σ + 1 ∧
      -1 < (ρ.g : ℚ) - (ρ.rho - ((σ.lo : ℚ) - d.h) / 2 + 2 * thQ d) ∧ rowErr d ρ σ t ≤ E

instance (d : Data) (ρ : RowData) (σ : StartData) (t : ℕ) (E : ℚ) :
    Decidable (RowTest d ρ σ t E) := by
  unfold RowTest; infer_instance

variable {d : Data} {ρ : RowData} {σ : StartData} {t : ℕ} {E : ℚ}

theorem thQ_eq (d : Data) : d.theta = (thQ d : ℝ) := by rw [theta, thQ]; push_cast; rfl

theorem muQ_eq (d : Data) (σ : StartData) :
    (muQ d σ : ℝ) = d.k - d.r - d.p - ((σ.top : ℝ) - σ.lo) / 2 - 2 * d.theta := by
  rw [muQ, thQ_eq]; push_cast; rfl

theorem sizeQ_eq (d : Data) : (sizeQ d : ℝ) =
    2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) := by
  rw [sizeQ]; push_cast; rfl

theorem kapQ_eq (d : Data) (σ : StartData) : (kapQ d σ : ℝ) =
    3 * sizeQ d * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / muQ d σ := by
  rw [kapQ]; push_cast; rfl

/-- The inequalities between rational numbers imply those of `Bounds`. -/
theorem RowTest.bounds (h : RowTest d ρ σ t E) : Bounds d ρ σ (muQ d σ) (kapQ d σ) (sizeQ d)
    (leadM d ρ) (restN d ρ) (leadT d ρ) (1 / 2 ^ t) E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine
    { order := h₁
      hM := le_of_eq ?_
      hN := le_of_eq ?_
      hμ := muQ_eq d σ
      hμ₀ := by exact_mod_cast h₂
      hH := (sizeQ_eq d).ge
      hH' := by exact_mod_cast h₃
      hκ := (kapQ_eq d σ).ge
      pole := h₄
      hq := ?_
      hν := ?_
      hT := le_of_eq ?_
      hE := ?_ }
  · rw [leadM, thQ_eq]; push_cast; rfl
  · rw [restN, thQ_eq]; push_cast; rfl
  · have := (Rat.cast_lt (K := ℝ)).mpr h₅
    push_cast at this; rwa [thQ_eq]
  · have := (Rat.cast_lt (K := ℝ)).mpr h₆
    push_cast at this; rwa [thQ_eq]
  · rw [leadT]; push_cast; rfl
  · have := (Rat.cast_le (K := ℝ)).mpr h₇
    rw [rowErr] at this
    push_cast at this; rwa [thQ_eq]

/-! ### The end at infinity -/

/-- The start data with the result `a`. -/
def withResult (σ : StartData) (a : List Num) : StartData := { σ with A := a }

/-- The error of the functions at `t = 32`, relative to the weights of `U`. -/
def startErr (d : Data) (σ : StartData) (B ε : ℚ) : ℚ :=
  (1 - 1 / 2 ^ d.tG)⁻¹ * (6 * B * sizeQ d / muQ d σ + ε)

/-- **The finite tests at infinity.** The number `B` bounds the coordinates, `ε` is the error of the
approximate coordinates, `A k` is the integral of form `k`, with the error `φ k`, and
`2 ^ (-t k)` bounds the influence of the errors of the start values on it. -/
structure FarEnd (l : Logs) (d : Data) (σ : StartData) (c : LeadData) (ρ : Fin 40 → RowData)
    (A : Fin 40 → List Num) (B ε : ℚ) (t : Fin 40 → ℕ) (φ : Fin 40 → ℚ) : Prop where
  number : d.n = 16
  one : d.r = 1
  passed : Passed d
  system : d.testSystem farDen farNum = true
  lead : PassedLead d c
  range : ∀ t < d.n, (eqn c t).1 < d.n
  order : c.T ≤ d.g
  exp_mu : 3 / 2 ≤ muQ d σ + ((σ.lo : ℚ) - d.h) / 2 - 2 * thQ d
  exp_T : 3 / 2 ≤ c.T + ((σ.lo : ℚ) - d.h) / 2 - 2 * thQ d
  exp_eq : ∀ t : Fin d.n, ((exEq d (eqn c t)).1 : ℚ) <
    farOrder (Fin.cast number ⟨_, range t t.2⟩)
  size : ∀ i, |(farGam number range i).1 + (farGam number range i).2 * l.two| +
    |(farGam number range i).2| * l.errTwo ≤ d.wn i * B
  size_nonneg : 0 ≤ B
  small : 6 * sizeQ d ≤ muQ d σ
  near : ∀ i : Fin d.n, |gamQ d σ i - ((farGam number range i).1 +
    (farGam number range i).2 * l.two)| + |(farGam number range i).2| * l.errTwo ≤ d.wn i * ε
  vector : ∀ i : Fin 16, d.vn i * startErr d σ B ε ≤ (nth 0 σ.del i : ℕ) / 2 ^ σ.P
  row : ∀ k, PassedRow d (ρ k)
  list : ∀ k : Fin 40, d.testList (ρ k) farDen (farRowNum k) = true
  rho : ∀ k, (ρ k).rho = 2
  start : ∀ k, d.testStart (ρ k) (withResult σ (A k)) = true
  value : ∀ k, d.testValue (ρ k) (withResult σ (A k)) = true
  error : ∀ k, d.testError (ρ k) (withResult σ (A k)) (t k) = true
  bound : ∀ k, RowTest d (ρ k) (withResult σ (A k)) (t k) (φ k)

variable {l : Logs} {c : LeadData} {ρ : Fin 40 → RowData} {A : Fin 40 → List Num} {B ε : ℚ}
  {t : Fin 40 → ℕ} {φ : Fin 40 → ℚ}

/-- The result of a row. -/
def resultQ (σ : StartData) (a : List Num) : ℚ := (nth zero a 0).z / 2 ^ σ.Q

/-- The functions at `t = 32`. -/
theorem FarEnd.functions (h : FarEnd l d σ c ρ A B ε t φ) (hl : l.Near) (i : Fin d.n) :
    |state 32 (Fin.cast h.number i) - zr d σ i| ≤ d.rv i * (startErr d σ B ε : ℝ) := by
  obtain ⟨-, -, hgs⟩ := good_start (h.start 0)
  have hμ₀ : (0 : ℝ) < muQ d σ := (h.bound 0).bounds.hμ₀
  have k₁ := (Rat.cast_le (K := ℝ)).mpr h.exp_mu
  have k₂ := (Rat.cast_le (K := ℝ)).mpr h.exp_T
  have k₃ := (Rat.cast_le (K := ℝ)).mpr h.small
  push_cast at k₁ k₂ k₃
  rw [← thQ_eq] at k₁ k₂
  have key := far_start hl h.number h.one h.passed h.system h.lead h.range
    (fun i hi => ⟨(hgs i hi).lo, (hgs i hi).top⟩) h.order (muQ_eq d σ) hμ₀ k₁ k₂ h.exp_eq h.size
    h.size_nonneg (sizeQ_eq d).ge k₃ h.near i
  refine key.trans (le_of_eq ?_)
  rw [startErr]; push_cast; rfl

/-- The integrals near infinity. -/
theorem FarEnd.integrals (h : FarEnd l d σ c ρ A B ε t φ) (hl : l.Near) (k : Fin 40) :
    |(∫ x in 𝕀, farRest 32 k x) - resultQ σ (A k)| ≤ φ k := by
  have key := far_value (σ := withResult σ (A k)) h.number h.one h.passed h.system (h.row k)
    (h.list k) (h.rho k) (h.start k) (h.value k) (fun j => ?_)
    (h.error k) (h.bound k).bounds
  · refine (le_of_eq ?_).trans key
    rw [resultQ]; push_cast; rfl
  · refine (h.functions hl j).trans ?_
    have k₁ := (Rat.cast_le (K := ℝ)).mpr (h.vector (Fin.cast h.number j))
    push_cast at k₁
    exact k₁

/-! ### The end at `t = s` -/

/-- **The finite tests at `t = s`.** The number `A k` is the integral of form `k`, with the error
`φ k`, and `2 ^ (-t k)` bounds the influence of the errors of the start values on it. -/
structure NearEnd (d : Data) (σ : StartData) (c : LeadData) (ρ : Fin 40 → RowData)
    (A : Fin 40 → List Num) (t : Fin 40 → ℕ) (φ : Fin 40 → ℚ) : Prop where
  number : d.n = 16
  zero : d.r = 0
  passed : Passed d
  system : d.testSystem nearDen nearNum = true
  pow : d.testPow c = true
  order : c.T ≤ d.g
  exp_mu : 5 / 2 ≤ muQ d σ + ((σ.lo : ℚ) - d.h) / 2 - 2 * thQ d
  exp_T : 5 / 2 ≤ c.T + ((σ.lo : ℚ) - d.h) / 2 - 2 * thQ d
  eqs : ∀ k : Fin 6, d.testEq (rimIndex k, d.h, 0) = true
  eq₀ : d.testEq (4, d.h + 4, 0) = true
  eq₁ : d.testEq (4, d.h + 4, 1) = true
  row : ∀ k, PassedRow d (ρ k)
  list : ∀ k : Fin 40, d.testList (ρ k) nearDen (fun j => nearNum (16 + k) j) = true
  rho : ∀ k, (ρ k).rho = 1
  start : ∀ k, d.testStart (ρ k) (withResult σ (A k)) = true
  value : ∀ k, d.testValue (ρ k) (withResult σ (A k)) = true
  error : ∀ k, d.testError (ρ k) (withResult σ (A k)) (t k) = true
  bound : ∀ k, RowTest d (ρ k) (withResult σ (A k)) (t k) (φ k)

/-- The approximate values of the seven functions at `t = s`. The first one is `1`. -/
def edgeQ (l : Logs) (d : Data) (c : LeadData) (σ : StartData) (j : Fin 7) : ℚ :=
  if j.1 = 0 then 1 else if h : j.1 < 6 then leadQ d c σ (rimIndex ⟨j, h⟩, d.h, 0) else
    9 * (leadQ d c σ (4, d.h + 4, 0) + l.three * leadQ d c σ (4, d.h + 4, 1))
/-- Their errors. -/
def edgeE (l : Logs) (d : Data) (c : LeadData) (σ : StartData) (j : Fin 7) : ℚ :=
  if j.1 = 0 then 0 else if h : j.1 < 6 then
    leadE d c (rimIndex ⟨j, h⟩, d.h, 0) * (1 / 2 ^ σ.tS + kapQ d σ) else
    9 * (leadE d c (4, d.h + 4, 0) * (1 / 2 ^ σ.tS + kapQ d σ) +
      2 * (leadE d c (4, d.h + 4, 1) * (1 / 2 ^ σ.tS + kapQ d σ)) +
        l.errThree * |leadQ d c σ (4, d.h + 4, 1)|)

/-- The statement about the functions at `t = 5/3` which the end `t = s` needs. -/
def Given (d : Data) (σ : StartData) (hn : d.n = 16) : Prop :=
  ∀ j : Fin d.n, |state (5 / 3) (Fin.cast hn j) - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P

/-- The seven functions at `t = s`. -/
theorem NearEnd.functions (h : NearEnd d σ c ρ A t φ) (hl : l.Near) (hz : Given d σ h.number)
    (j : Fin 7) : |Edge.edge j base - edgeQ l d c σ j| ≤ (edgeE l d c σ j : ℝ) := by
  have hb := (h.bound 0).bounds
  have k₁ := (Rat.cast_le (K := ℝ)).mpr h.exp_mu
  have k₂ := (Rat.cast_le (K := ℝ)).mpr h.exp_T
  push_cast at k₁ k₂
  rw [← thQ_eq] at k₁ k₂
  by_cases h₀ : j.1 = 0
  · have h₁ : j = 0 := Fin.ext h₀
    have e : Edge.edge 0 base = 1 := rfl
    rw [edgeQ, edgeE, ite_eq_left h₀, ite_eq_left h₀, h₁, e]
    simp
  rw [edgeQ, edgeE, ite_eq_right h₀, ite_eq_right h₀]
  by_cases hj : j.1 < 6
  · have key := near_edge h.number h.zero h.passed h.system (h.start 0) h.pow hz h.order hb.hμ
      hb.hμ₀ (le_trans (by norm_num) k₁) (le_trans (by norm_num) k₂) hb.hH hb.hH' hb.hκ
      ⟨j, hj⟩ (h.eqs ⟨j, hj⟩)
    rw [dite_eq_left hj, dite_eq_left hj]
    exact key
  · have key := near_last hl h.number h.zero h.passed h.system (h.start 0) h.pow hz h.order hb.hμ
      hb.hμ₀ k₁ k₂ hb.hH hb.hH' hb.hκ h.eq₀ h.eq₁
    have hj' : j = 6 := Fin.ext (by have := j.2; change j.1 = 6; omega)
    rw [dite_eq_right hj, dite_eq_right hj, hj']
    exact key

/-- The integrals near `t = s`. -/
theorem NearEnd.integrals (h : NearEnd d σ c ρ A t φ) (hz : Given d σ h.number) (k : Fin 40) :
    |(∫ x in 𝕀, nearRest (1 / 3) k x) - resultQ σ (A k)| ≤ φ k := by
  have key := near_value (σ := withResult σ (A k)) h.number h.zero h.passed h.system (h.row k)
    (h.list k) (h.rho k) (h.start k) (h.value k) hz (h.error k)
    (h.bound k).bounds
  refine (le_of_eq ?_).trans key
  rw [resultQ]; push_cast; rfl

/-! ### The start values -/

/-- The error at `t = 5/3`, relative to the weights, from the error `ε / 2 ^ 432` at `t = 32`. -/
def passErr (ε : ℚ) : ℚ := (146586230051742159 * ε + 199173011266392224054043) / 2 ^ 432

/-- **The start values at `s = 4/3`** from the data of the two ends. Every hypothesis is a finite
test or an inequality between rational numbers. The numbers `c` are the start values, the numbers
`e` their errors. -/
theorem start_values {d d' : Data} {σ σ' : StartData} {a a' : LeadData} {ρ ρ' : Fin 40 → RowData}
    {A A' : Fin 40 → List Num} {t t' : Fin 40 → ℕ} {φ φ' : Fin 40 → ℚ} {ε₀ : ℚ}
    {c e : Fin 54 → ℚ} (hl : l.Near)
    (far : FarEnd l d σ a ρ A B ε t φ) (near : NearEnd d' σ' a' ρ' A' t' φ') (hε₀ : 0 ≤ ε₀)
    (enter : ∀ i : Fin 16, |startQ σ i - endQ 440 432 Panel0.sol 1 i| +
      d.vn i * startErr d σ B ε ≤ Panel0.wt.getD i 0 * (ε₀ / 2 ^ 432))
    (enter' : ∀ k : Fin 40, |endQ 440 432 Panel0.sol 1 (16 + k)| ≤
      Panel0.wt.getD (16 + k) 0 * (ε₀ / 2 ^ 432))
    (leave : ∀ i : Fin 16, |endQ 440 432 Panel6.sol (-1) i - startQ σ' i| +
      Panel6.wt.getD i 0 * passErr ε₀ ≤ (nth 0 σ'.del i : ℕ) / 2 ^ σ'.P)
    (t₁ : ∀ k : Fin 40, φ' k + 2 * residueE l (edgeQ l d' a' σ') (edgeE l d' a' σ') k +
      l.errThree * |residueQ l (edgeQ l d' a' σ') k| +
        Panel6.wt.getD (16 + k) 0 * passErr ε₀ + φ k + tailErr l k +
          |resultQ σ' (A' k) - residueQ l (edgeQ l d' a' σ') k * l.three +
            -endQ 440 432 Panel6.sol (-1) (16 + k) + resultQ σ (A k) - tailQ l k -
              c (Fin.castAdd 14 k)| ≤ e (Fin.castAdd 14 k))
    (t₂ : ∀ j : Fin 14, rimE l (edgeQ l d' a' σ') (edgeE l d' a' σ') j +
      |rimQ l (edgeQ l d' a' σ') j - c (Fin.natAdd 40 j)| ≤ e (Fin.natAdd 40 j)) :
    Sys.StartStatement (fun i => (c i : ℝ)) fun i => (e i : ℝ) := by
  have h₁ := panel_enter far.number le_rfl (far.functions hl) enter enter'
  have h₂ := Chain.regular (ε := ε₀) (by exact_mod_cast hε₀) fun i =>
    (h₁ i).trans (le_of_eq (by push_cast; rfl))
  have he : ((146586230051742159 * ε₀ + 199173011266392224054043) / 2 ^ 432 : ℝ) ≤
      (passErr ε₀ : ℝ) := le_of_eq (by rw [passErr]; push_cast; rfl)
  have hz : Given d' σ' near.number := panel_leave near.number he h₂ leave
  exact start_rational hl (near.integrals hz) (panel_middle he h₂) (far.integrals hl)
    (near.functions hl hz) t₁ t₂

end
end QED.ChainPilot.Twin.Space.Start
end
