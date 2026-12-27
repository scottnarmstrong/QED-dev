/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassFubini
public import QED.FourLoop.SetOneD.ElectronSubtract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rows of the trace tables of the words without photons

The coefficients of the words without photons in the squared external momentum, after the sum over
the flavours, as combinations of the rows of the trace table: `noneCoeff_rows`. In every row the
masses of the flavours occur only in `flavourSum`.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {X : Params} {r : ℕ}

/-! ### The rows of the tables -/

/-- What is needed of a product `P` in the table of a word with `r` mass insertions and no
photon. -/
def BareRow (r : ℕ) (P : List (Fin 9 × Fin 9)) : Prop :=
  P.length ≤ 2 ∧ P.length ≤ r ∧ ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6

theorem short_single : ∀ l ∈ loopWords 0 1, ∀ q ∈ massTable l, q.2.length ≤ 1 := by
  decide +kernel

theorem bare_rows (hr : r = 1 ∨ r = 2) {l : List (Letter 0)} (hl : l ∈ loopWords 0 r) :
    ∀ q ∈ massTable l, BareRow r q.2 := by
  intro q hq
  rcases hr with rfl | rfl
  · obtain ⟨-, -, h⟩ := massTable_single l hl
    obtain ⟨h1, -, h2⟩ := h q hq
    exact ⟨h1, short_single l hl q hq, fun p hp =>
      ⟨(h2 p hp).1.trans (by norm_num), (h2 p hp).2.trans (by norm_num)⟩⟩
  · obtain ⟨-, -, h⟩ := massTable_double l hl
    obtain ⟨h1, -, h2⟩ := h q hq
    exact ⟨h1, h1, fun p hp =>
      ⟨(h2 p hp).1.trans (by norm_num), (h2 p hp).2.trans (by norm_num)⟩⟩

theorem massSum_congr {n : ℕ} {l : List (Letter n)} {F G : List (Fin 9 × Fin 9) → ℝ}
    (h : ∀ q ∈ massTable l, F q.2 = G q.2) : massSum l F = massSum l G := by
  unfold massSum
  exact congrArg _ (List.map_congr_left fun q hq => by rw [h q hq])

/-- A finite sum of combinations of the table is the combination of the sums. -/
theorem massSum_sum {n : ℕ} {ι : Type*} (s : Finset ι) (l : List (Letter n)) (a : ι → ℝ)
    (G : ι → List (Fin 9 × Fin 9) → ℝ) : ∑ f ∈ s, a f * massSum l (G f) =
      massSum l fun P => ∑ f ∈ s, a f * G f P := by
  unfold massSum
  induction massTable l with
  | nil => simp
  | cons q T ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun f _ => by ring

theorem massSum_mul {n : ℕ} (l : List (Letter n)) (a : ℝ) (G : List (Fin 9 × Fin 9) → ℝ) :
    a * massSum l G = massSum l fun P => a * G P := by
  simpa using massSum_sum {()} l (fun _ => a) fun _ => G

/-- Integrals of the combination of the table. -/
theorem massSum_integral {n : ℕ} {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (l : List (Letter n)) {F : List (Fin 9 × Fin 9) → A → ℝ}
    (h : ∀ q ∈ massTable l, Integrable (F q.2) μ) :
    Integrable (fun x => massSum l fun P => F P x) μ ∧
      ∫ x, massSum l (fun P => F P x) ∂μ = massSum l fun P => ∫ x, F P x ∂μ := by
  unfold massSum
  generalize massTable l = T at h ⊢
  induction T with
  | nil => simp
  | cons q T ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have h3 := (h q List.mem_cons_self).const_mul (q.1 : ℝ)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨h3.add h1, ?_⟩
    rw [integral_add h3 h1, h2, integral_const_mul]

/-! ### Means that depend only on the lines that occur -/

section Congr

variable {c c' : Fin 9 → Fin 9 → ℝ} {m m' : Fin 9 → ℝ}

theorem pairCoeff_congr {P : List (Fin 9 × Fin 9)} (h2 : P.length ≤ 2)
    (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6)
    (hc : ∀ i j : Fin 9, (i : ℕ) < 6 → (j : ℕ) < 6 → c i j = c' i j)
    (hm : ∀ i : Fin 9, (i : ℕ) < 6 → m i = m' i) : pairCoeff c m P = pairCoeff c' m' P := by
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨a, b⟩ := hP p (by simp)
    simp only [pairCoeff, hc _ _ a b, hm _ a, hm _ b]
  | [p, q] =>
    obtain ⟨a, b⟩ := hP p (by simp)
    obtain ⟨a', b'⟩ := hP q (by simp)
    simp only [pairCoeff, linkFree, linkMean, hc _ _ a b, hc _ _ a' b', hc _ _ a a', hc _ _ a b',
      hc _ _ b a', hc _ _ b b', hm _ a, hm _ b, hm _ a', hm _ b']
  | _ :: _ :: _ :: _ => simp at h2

/-- Scaling of the coefficients in the covariance. -/
theorem pairCoeff_smul {P : List (Fin 9 × Fin 9)} (h2 : P.length ≤ 2) {a : ℝ} (ha : a ≠ 0)
    (k : Fin 4) : pairCoeff (fun i j => a⁻¹ * c i j) m P k =
      a⁻¹ ^ P.length * a ^ (k : ℕ) * pairCoeff c m P k := by
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] =>
    fin_cases k <;> simp [pairCoeff]
    · ring
    · field_simp
  | [p, q] =>
    fin_cases k <;> simp [pairCoeff, linkFree, linkMean] <;> field_simp
  | _ :: _ :: _ :: _ => simp at h2

/-- For covariances and means of modulus at most one the coefficients are bounded, and there are
no more coefficients than pairs. -/
theorem pairCoeff_le {P : List (Fin 9 × Fin 9)} (h2 : P.length ≤ 2) (hc : ∀ i j, |c i j| ≤ 1)
    (hm : ∀ i j, |m i * m j| ≤ 1) (k : Fin 4) :
    |pairCoeff c m P k| ≤ 24 ∧ (P.length < k → pairCoeff c m P k = 0) := by
  have mul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] =>
    have h1 := abs_le.mp (hc p.1 p.2)
    have h3 := abs_le.mp (hm p.1 p.2)
    fin_cases k
    · exact ⟨abs_le.mpr (by change _ ≤ 4 * c p.1 p.2 ∧ 4 * c p.1 p.2 ≤ _; constructor <;> linarith),
        fun h => absurd h (by simp)⟩
    · exact ⟨(hm p.1 p.2).trans (by norm_num), fun h => absurd h (by simp)⟩
    · simp [pairCoeff]
    · simp [pairCoeff]
  | [p, q] =>
    fin_cases k
    · have h1 := abs_le.mp (mul (hc p.1 p.2) (hc q.1 q.2))
      have h3 := abs_le.mp (mul (hc p.1 q.1) (hc p.2 q.2))
      have h4 := abs_le.mp (mul (hc p.1 q.2) (hc p.2 q.1))
      refine ⟨?_, fun h => absurd h (by simp)⟩
      change |4 * c p.1 p.2 * (4 * c q.1 q.2) +
        4 * (c p.1 q.1 * c p.2 q.2 + c p.1 q.2 * c p.2 q.1)| ≤ 24
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h1 := abs_le.mp (mul (hc p.1 p.2) (hm q.1 q.2))
      have h3 := abs_le.mp (mul (hm p.1 p.2) (hc q.1 q.2))
      have h4 := abs_le.mp (mul (hc p.1 q.1) (hm p.2 q.2))
      have h5 := abs_le.mp (mul (hc p.1 q.2) (hm p.2 q.1))
      have h6 := abs_le.mp (mul (hc p.2 q.1) (hm p.1 q.2))
      have h7 := abs_le.mp (mul (hc p.2 q.2) (hm p.1 q.1))
      refine ⟨?_, fun h => absurd h (by simp)⟩
      change |4 * c p.1 p.2 * (m q.1 * m q.2) + m p.1 * m p.2 * (4 * c q.1 q.2) +
        (c p.1 q.1 * (m p.2 * m q.2) + c p.1 q.2 * (m p.2 * m q.1) +
          c p.2 q.1 * (m p.1 * m q.2) + c p.2 q.2 * (m p.1 * m q.1))| ≤ 24
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact ⟨(mul (hm p.1 p.2) (hm q.1 q.2)).trans (by norm_num), fun h => absurd h (by simp)⟩
    · simp [pairCoeff]
  | _ :: _ :: _ :: _ => simp at h2

theorem pairCoeff_meas {A : Type*} [MeasurableSpace A] {c : A → Fin 9 → Fin 9 → ℝ}
    {m : A → Fin 9 → ℝ} {P : List (Fin 9 × Fin 9)} (h2 : P.length ≤ 2)
    (hc : ∀ i j, Measurable fun x => c x i j) (hm : ∀ i, Measurable fun x => m x i) (k : Fin 4) :
    Measurable fun x => pairCoeff (c x) (m x) P k := by
  match P with
  | [] => exact measurable_const
  | [p] => fin_cases k <;> simp [pairCoeff] <;> fun_prop
  | [p, q] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean] <;> fun_prop
  | _ :: _ :: _ :: _ => simp at h2

end Congr

/-! ### The coefficients after the sum over the flavours -/

variable (l : List (Letter 0))

/-- The means of the lines of a word without photons. -/
def bareMean {m : ℕ} (hm : m ≤ 6) (α : Fin m → ℝ) (i : Fin 9) : ℝ :=
  carry l i - carried l α hm / total α

/-- The coefficients of one product, at covariance `1 / (2 s)`. -/
theorem coeff_bare {m : ℕ} (hm : m ≤ 6) (α : Fin m → ℝ) {P : List (Fin 9 × Fin 9)}
    (hP : BareRow r P) :
    pairCoeff (cov (massRow l) (massParam ![] α))
      (mean (massRow l) (massExt l) (massParam ![] α)) P =
      pairCoeff (fun _ _ => (total α)⁻¹ * (1 / 2)) (bareMean l hm α) P :=
  pairCoeff_congr hP.1 hP.2.2 (fun _ _ hi hj => cov_bare l α hm hi hj)
    fun _ hi => mean_bare l α hm hi

theorem total_smul {m : ℕ} (c : ℝ) (α : Fin m → ℝ) : total (fun i => c * α i) = c * total α := by
  rw [total, total, Finset.mul_sum]

theorem carried_smul {m : ℕ} (hm : m ≤ 6) (c : ℝ) (α : Fin m → ℝ) :
    carried l (fun i => c * α i) hm = c * carried l α hm := by
  simp only [carried, Finset.mul_sum, mul_assoc]

theorem bareMean_smul {m : ℕ} (hm : m ≤ 6) {c : ℝ} (hc : c ≠ 0) (α : Fin m → ℝ) :
    bareMean l hm (fun i => c * α i) = bareMean l hm α := by
  funext i
  rw [bareMean, bareMean, total_smul, carried_smul, mul_div_mul_left _ _ hc]

theorem massRate_smul {m : ℕ} (hm : m ≤ 6) {c : ℝ} (hc : c ≠ 0) (α : Fin m → ℝ) :
    massRate l ![] (fun i => c * α i) = c * massRate l ![] α := by
  rw [rate_bare l _ hm, rate_bare l _ hm, total_smul, carried_smul]
  field_simp

/-- The coefficients of one product after the sum over the flavours. -/
def rowCoeff (X : Params) (l : List (Letter 0)) (r : ℕ) (P : List (Fin 9 × Fin 9)) (k : Fin 4)
    (α : Fin (r + 2) → ℝ) : ℝ :=
  flavourSum X (r + 1 - P.length) (total α) * ((total α)⁻¹ ^ 2 *
    pairCoeff (cov (massRow l) (massParam ![] α))
      (mean (massRow l) (massExt l) (massParam ![] α)) P k)

theorem noneCoeff_rows (hX : Regulated X) (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r)
    (k : Fin 4) (α : Fin (r + 2) → ℝ) :
    noneCoeff X r l k α = (-1) ^ r / 3 * massSum l fun P => rowCoeff X l r P k α := by
  have hm : r + 2 ≤ 6 := by omega
  rw [noneCoeff]
  congr 1
  have e (f : Fields) : (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
      (massCoeff l ![] (fun i => relMass X f ^ 2 * α i) k / (relMass X f ^ 2) ^ (k : ℕ)) =
      (flavors X).coeff f * massSum l fun P => relMass X f ^ (2 * (r + 1 - P.length)) *
        Real.exp (-(relMass X f ^ 2 * total α)) * ((total α)⁻¹ ^ 2 *
          pairCoeff (cov (massRow l) (massParam ![] α))
            (mean (massRow l) (massExt l) (massParam ![] α)) P k) := by
    have hM : relMass X f ≠ 0 := (lt_of_lt_of_le one_pos (relMass_ge hX f)).ne'
    have hc : relMass X f ^ 2 ≠ 0 := pow_ne_zero 2 hM
    simp only [massCoeff]
    have h0 (A W D : ℝ) (G : List (Fin 9 × Fin 9) → ℝ) :
        A * (W * massSum l G / D) = massSum l fun P => A * (W * G P / D) := by
      rw [show A * (W * massSum l G / D) = A * W / D * massSum l G by ring, massSum_mul]
      exact massSum_congr fun q _ => by ring
    rw [h0, massSum_mul]
    refine massSum_congr fun q hq => ?_
    have hP := bare_rows hr hl q hq
    rw [gU_bare l _ hm, coeff_bare l hm _ hP, coeff_bare l hm _ hP, bareMean_smul l hm hc]
    change _ * (_ * Real.exp (-(total fun i => relMass X f ^ 2 * α i)) * _ / _) = _
    rw [total_smul]
    have h1 : (fun _ _ : Fin 9 => (relMass X f ^ 2 * total α)⁻¹ * (1 / 2)) =
        fun i j => (relMass X f ^ 2)⁻¹ * (fun _ _ => (total α)⁻¹ * (1 / 2)) i j := by
      funext _ _
      rw [mul_inv]
      ring
    rw [h1, pairCoeff_smul hP.1 hc]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hP.2.1
    have h2 : r + 1 - q.2.length = d + 1 := by omega
    have h3 : 2 * (r + 3) = 2 * (d + 1) + 2 * q.2.length + 4 := by omega
    rw [h2, h3, mul_inv, pow_add, pow_add, pow_mul _ 2 q.2.length, inv_pow _ q.2.length]
    field_simp
  simp only [e]
  rw [massSum_sum]
  refine massSum_congr fun q _ => ?_
  rw [rowCoeff, flavourSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
