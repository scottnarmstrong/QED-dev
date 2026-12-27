/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassRows
public import QED.FourLoop.SetOneD.TraceMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The words with one photon and one mass insertion: the integrals over the loop momenta

`schwinger_mass` writes the five electron denominators at any squared mass `c ≤ 1` as an integral
over their parameters. At `c = 1` it is `OnePhotonSchwinger`, proved in `onePhotonSchwinger`.
`row_photon` combines it with the Gaussian integral over the two loop momenta, for one product of
scalar products of lines.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open scoped Matrix

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The nine lines -/

variable (l : List (Letter 1)) {t : Fin 1 → ℝ} {α : Fin 5 → ℝ}

theorem open_second (k : List (Letter 1)) : openAt (k.map wide) 1 = 0 := by
  have : (k.map wide).count (.light (1 : Fin 2)) = 0 := by
    refine List.count_eq_zero.mpr fun hj => ?_
    obtain ⟨b, -, hb⟩ := List.mem_map.mp hj
    cases b with
    | light i => rw [Subsingleton.elim i 0] at hb; simp [wide] at hb
    | leg => simp [wide] at hb
    | mass => simp [wide] at hb
  simp [openAt, this]

theorem row_second {i : Fin 9} (hi : i ≠ 7) : massRow l i 2 = 0 := by
  have h7 : (i : ℕ) ≠ 7 := fun h => hi (Fin.ext h)
  simp only [massRow, lineRow, ← List.map_take, open_second]
  split_ifs <;> simp

theorem placed_one (z : Vec × (Fin 1 → Vec)) : placed z = ![z.1, z.2 0, 0] := by
  funext a
  fin_cases a <;> rfl

theorem massMom_photon (κ : ℝ) (z : Vec × (Fin 1 → Vec)) :
    massMom l κ z 6 = z.2 0 ∧ massMom l κ z 7 = 0 := by
  constructor <;> funext μ <;>
    simp [massMom, lineMom, massRow, massExt, lineRow, lineExt, placed_one, Fin.sum_univ_three]

theorem lineMom_photons (κ : ℝ) (ℓ : Fin 3 → Vec) :
    (∀ i ≠ 7, lineMom (massRow l) (massExt l) κ ℓ i = massMom l κ (ℓ 0, fun _ => ℓ 1) i) ∧
      lineMom (massRow l) (massExt l) κ ℓ 7 = ℓ 2 := by
  constructor
  · intro i hi
    funext μ
    simp only [massMom, lineMom, placed_one, Fin.sum_univ_three, row_second l hi]
    simp
  · funext μ
    simp [lineMom, massRow, massExt, lineRow, lineExt, Fin.sum_univ_three]

theorem sum_photon (t : Fin 1 → ℝ) (α : Fin 5 → ℝ) (g : Fin 9 → ℝ) :
    ∑ i, massParam t α i * g i =
      ∑ i, α i * g (Fin.castLE (by norm_num) i) + t 0 * g 6 + g 7 := by
  simp [Fin.sum_univ_succ, massParam, lineParam]
  ring_nf

theorem param_nonneg (ht : ∀ i, 0 < t i) (hα : ∀ i, 0 < α i) (i : Fin 9) :
    0 ≤ massParam t α i := by
  have h := sum_photon t α (Pi.single i 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rw [h]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => ?_) ?_) ?_ <;> split_ifs <;>
    first | exact (hα _).le | exact (ht _).le | exact zero_le_one | exact le_rfl

theorem param_first : massParam t α 0 = α 0 ∧ massParam t α 6 = t 0 ∧ massParam t α 7 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [massParam, lineParam]

theorem posDef_photon (ht : ∀ i, 0 < t i) (hα : ∀ i, 0 < α i) :
    (gMat (massRow l) (massParam t α)).PosDef := by
  have hβ := param_nonneg ht hα
  obtain ⟨p0, p6, p7⟩ := param_first (t := t) (α := α)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun a c => ?_)
    fun x hx => ?_
  · simp only [gMat, Matrix.of_apply, star_trivial, mul_comm]
  have e : star x ⬝ᵥ gMat (massRow l) (massParam t α) *ᵥ x =
      ∑ i, massParam t α i * (∑ a, (massRow l i a : ℝ) * x a) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, gMat, Matrix.of_apply, Fin.sum_univ_three,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have key : ∃ i, 0 < massParam t α i ∧ ∑ a, (massRow l i a : ℝ) * x a ≠ 0 := by
    by_cases h1 : x 1 = 0
    · by_cases h2 : x 2 = 0
      · refine ⟨0, p0 ▸ hα 0, ?_⟩
        have h0 : x 0 ≠ 0 := fun h0 => hx (by funext a; fin_cases a <;> assumption)
        simpa [massRow, lineRow, Fin.sum_univ_three, h1, h2] using h0
      · exact ⟨7, p7 ▸ one_pos, by simpa [massRow, lineRow, Fin.sum_univ_three] using h2⟩
    · exact ⟨6, p6 ▸ ht 0, by simpa [massRow, lineRow, Fin.sum_univ_three] using h1⟩
  obtain ⟨i, h1, h2⟩ := key
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hβ j) (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos h1 (by positivity)⟩

/-! ### The Gaussian integral -/

/-- The photon that does not occur is integrated out. -/
theorem bridge_one (G : Vec × (Fin 1 → Vec) → ℝ) :
    ∫ ℓ : Fin 3 → Vec, G (ℓ 0, fun _ => ℓ 1) * Real.exp (-dotE (ℓ 2) (ℓ 2)) =
      Real.pi ^ 2 * ∫ z, G z := by
  have h3 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Vec) 2
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => Vec) 0
  have e3 := h3.integral_comp' fun y : Vec × (Fin 2 → Vec) =>
    Real.exp (-(1 * dotE y.1 y.1)) * G (y.2 0, fun _ => y.2 1)
  have e2 := h2.integral_comp' G
  have a (ℓ : Fin 3 → Vec) : G (ℓ 0, fun _ => ℓ 1) * Real.exp (-dotE (ℓ 2) (ℓ 2)) =
      (fun y : Vec × (Fin 2 → Vec) => Real.exp (-(1 * dotE y.1 y.1)) * G (y.2 0, fun _ => y.2 1))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Vec) 2 ℓ) := by
    change _ = Real.exp (-(1 * dotE (ℓ 2) (ℓ 2))) * G (ℓ 0, fun _ => ℓ 1)
    rw [one_mul, mul_comm]
  have b (w : Fin 2 → Vec) : G (w 0, fun _ => w 1) =
      G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Vec) 0 w) := by
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    rfl
  simp only [a]
  rw [e3, Measure.volume_eq_prod, integral_prod_mul (fun v : Vec => Real.exp (-(1 * dotE v v)))
    fun w : Fin 2 → Vec => G (w 0, fun _ => w 1), (gauss_vec one_pos).2]
  simp only [b]
  rw [div_one]
  exact congrArg _ e2

/-- **The Gaussian mean of a product of scalar products of lines** over the two loop momenta. -/
theorem photon_gauss (ht : ∀ i, 0 < t i) (hα : ∀ i, 0 < α i) (κ : ℝ)
    {P : List (Fin 9 × Fin 9)} (h3 : P.length ≤ 3)
    (hP : ∀ p ∈ P, (p.1 : ℕ) < 5 ∧ (p.2 : ℕ) < 5) :
    ∫ z, pairProduct (massMom l κ z) P *
      Real.exp (-∑ i, massParam t α i * dotE (massMom l κ z i) (massMom l κ z i)) =
      Real.pi ^ 4 * ((gU (massRow l) (massParam t α))⁻¹ ^ 2 *
        Real.exp (-(κ ^ 2 * massRate l t α)) * pairMean (cov (massRow l) (massParam t α))
          (mean (massRow l) (massExt l) (massParam t α)) (κ ^ 2) P) := by
  have h := (gaussStatement (massRow l) (massExt l) _ (posDef_photon l ht hα) κ P h3).2
  have e (ℓ : Fin 3 → Vec) : pairProduct (lineMom (massRow l) (massExt l) κ ℓ) P *
      Real.exp (-∑ i, massParam t α i * dotE (lineMom (massRow l) (massExt l) κ ℓ i)
        (lineMom (massRow l) (massExt l) κ ℓ i)) =
      (fun z => pairProduct (massMom l κ z) P * Real.exp (-∑ i, massParam t α i *
        dotE (massMom l κ z i) (massMom l κ z i))) (ℓ 0, fun _ => ℓ 1) *
          Real.exp (-dotE (ℓ 2) (ℓ 2)) := by
    obtain ⟨h1, h7⟩ := lineMom_photons l κ ℓ
    have ne {i : Fin 9} (hi : (i : ℕ) < 5) : i ≠ 7 := fun h => by
      rw [h] at hi
      exact absurd hi (by decide)
    have hp : pairProduct (lineMom (massRow l) (massExt l) κ ℓ) P =
        pairProduct (massMom l κ (ℓ 0, fun _ => ℓ 1)) P := by
      unfold pairProduct
      refine congrArg _ (List.map_congr_left fun p hq => ?_)
      rw [h1 _ (ne (hP p hq).1), h1 _ (ne (hP p hq).2)]
    simp only
    rw [sum_photon t α fun i => dotE (lineMom (massRow l) (massExt l) κ ℓ i)
        (lineMom (massRow l) (massExt l) κ ℓ i),
      sum_photon t α fun i => dotE (massMom l κ (ℓ 0, fun _ => ℓ 1) i)
        (massMom l κ (ℓ 0, fun _ => ℓ 1) i), hp, h7, h1 6 (by decide),
      (massMom_photon l κ (ℓ 0, fun _ => ℓ 1)).2, mul_assoc, ← Real.exp_add]
    have hj (j : Fin 5) : lineMom (massRow l) (massExt l) κ ℓ (Fin.castLE (by norm_num) j) =
        massMom l κ (ℓ 0, fun _ => ℓ 1) (Fin.castLE (by norm_num) j) := h1 _ (ne j.2)
    simp only [hj]
    have h0 : dotE (0 : Vec) 0 = 0 := by simp [dotE]
    rw [h0]
    congr 2
    ring
  simp only [e] at h
  rw [bridge_one fun z => pairProduct (massMom l κ z) P * Real.exp (-∑ i, massParam t α i *
    dotE (massMom l κ z i) (massMom l κ z i))] at h
  have hp : Real.pi ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ hp (h.trans ?_)
  rw [massRate]
  ring

/-! ### The denominators -/

theorem massMom_cont (κ : ℝ) (i : Fin 9) : Continuous fun z => massMom l κ z i := by
  unfold massMom lineMom
  simp only [placed_one, Fin.sum_univ_three]
  refine continuous_pi fun μ => ?_
  simp only [Matrix.cons_val]
  fun_prop

theorem roots_photon (hl : l.length = 4) (κ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ z : Vec × (Fin 1 → Vec),
    ∏ i : Fin 5, (√(dotE (massMom l κ z (Fin.castLE (by norm_num) i))
      (massMom l κ z (Fin.castLE (by norm_num) i)) + 1))⁻¹ ≤ C * wordDecay z.1 z.2 l := by
  set k : Vec := ![0, κ, 0, 0]
  set K := 2 * (1 + ‖k‖) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K ^ 5, by positivity, fun z => ?_⟩
  have hline (j : ℕ) :
      (√(dotE (lineAfter z.1 k z.2 (l.take j)) (lineAfter z.1 k z.2 (l.take j)) + 1))⁻¹ ≤
        K * decay (z.1 + QuenchedLoop.carried z.2 (l.take j)) := by
    refine (root_le _).trans ?_
    have e : lineAfter z.1 k z.2 (l.take j) =
        z.1 + QuenchedLoop.carried z.2 (l.take j) + if Letter.leg ∈ l.take j then 0 else k := by
      rw [lineAfter, add_right_comm]
      rfl
    have h1 := decay_add_le (z.1 + QuenchedLoop.carried z.2 (l.take j))
      (if Letter.leg ∈ l.take j then 0 else k)
    have h2 : ‖(if Letter.leg ∈ l.take j then 0 else k : Vec)‖ ≤ ‖k‖ := by
      split_ifs
      · simp
      · exact le_rfl
    have h3 := decay_pos (z.1 + QuenchedLoop.carried z.2 (l.take j))
    rw [e, hK]
    nlinarith
  rw [wordDecay, hl, Finset.prod_range]
  have hc : K ^ 5 = ∏ _j : Fin 5, K := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) fun j _ => ?_
  rw [Trace.massMom_after le_rfl l κ z (j.2.trans (by norm_num))]
  exact hline j

theorem length_one : ∀ l ∈ loopWords 1 1, l.length = 4 := by decide +kernel

/-- **The five electron denominators at the squared mass `c` as an integral over their
parameters.** -/
theorem schwinger_mass {l : List (Letter 1)} (hl : l ∈ loopWords 1 1) (ht : ∀ i, 0 < t i) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (κ : ℝ) {N : Vec × (Fin 1 → Vec) → ℝ} (hN : Continuous N)
    (hNb : ∃ C, ∀ z, |N z| ≤ C * ∏ i : Fin 5, √(dotE (massMom l κ z (Fin.castLE (by norm_num) i))
      (massMom l κ z (Fin.castLE (by norm_num) i)) + 1)) :
    let f := fun z => Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) * (N z * ∏ i : Fin 5,
      (dotE (massMom l κ z (Fin.castLE (by norm_num) i))
        (massMom l κ z (Fin.castLE (by norm_num) i)) + c)⁻¹)
    let g := fun α : Fin 5 → ℝ => Real.exp (-(c * ∑ i, α i)) * ∫ z, N z *
      Real.exp (-∑ i, massParam t α i * dotE (massMom l κ z i) (massMom l κ z i))
    Integrable f ∧ IntegrableOn g (posT 5) ∧ ∫ z, f z = ∫ α in posT 5, g α := by
  intro f g
  obtain ⟨C, hC⟩ := hNb
  let D : Vec × (Fin 1 → Vec) → Fin 5 → ℝ := fun z j =>
    dotE (massMom l κ z (Fin.castLE (by norm_num) j)) (massMom l κ z (Fin.castLE (by norm_num) j))
  have hd0 (z j) : 0 ≤ D z j := dotE_nonneg _
  have hD (j : Fin 5) : Continuous fun z => D z j := by
    have := massMom_cont l κ (Fin.castLE (by norm_num) j)
    simp only [D]
    unfold dotE
    fun_prop
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left h
      (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by linarith [hd0 0 i]))
  let W : Vec × (Fin 1 → Vec) → ℝ := fun z => Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2)
  have hW : Continuous W := by
    simp only [W]
    fun_prop
  have hfc : Continuous f := hW.mul (hN.mul (continuous_finsetProd _ fun i _ =>
    ((hD i).add continuous_const).inv₀ fun z => (add_pos_of_nonneg_of_pos (hd0 z i) hc).ne'))
  have hf : Integrable f := by
    obtain ⟨A, hA, h1⟩ := roots_photon l (length_one l hl) κ
    obtain ⟨B, hB, b⟩ := photon_le (ht 0)
    obtain ⟨m1, m2⟩ := words_one l hl
    refine ((majorant m1 m2 (by norm_num)).const_mul (B * (C * (c⁻¹ ^ 5 * A)))).mono'
      hfc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have p0 : 0 ≤ ∏ i, (D z i + c)⁻¹ :=
      Finset.prod_nonneg fun i _ => (inv_pos.mpr (add_pos_of_nonneg_of_pos (hd0 z i) hc)).le
    have hroot (i : Fin 5) : √(D z i + 1) * (D z i + c)⁻¹ ≤ c⁻¹ * (√(D z i + 1))⁻¹ := by
      have h0 := hd0 z i
      have h3 : 0 < √(D z i + 1) := Real.sqrt_pos.mpr (by linarith)
      have h4 : √(D z i + 1) * √(D z i + 1) = D z i + 1 := Real.mul_self_sqrt (by linarith)
      rw [← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by linarith), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : |N z * ∏ i, (D z i + c)⁻¹| ≤ C * (c⁻¹ ^ 5 * (A * wordDecay z.1 z.2 l)) := by
      rw [abs_mul, abs_of_nonneg p0]
      refine (mul_le_mul_of_nonneg_right (hC z) p0).trans ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have h5 : c⁻¹ ^ 5 = ∏ _i : Fin 5, c⁻¹ := by simp
      refine (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Real.sqrt_nonneg _)
        (inv_pos.mpr (add_pos_of_nonneg_of_pos (hd0 z i) hc)).le) fun i _ => hroot i).trans ?_
      rw [Finset.prod_mul_distrib, ← h5]
      exact mul_le_mul_of_nonneg_left (h1 z) (by positivity)
    have h6 : W z ≤ B * ∏ i, decay (z.2 i) ^ 4 := by
      simp only [W, Fin.sum_univ_one, Fin.prod_univ_one]
      exact b _
    change ‖W z * (N z * ∏ i, (D z i + c)⁻¹)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul h6 h2 (abs_nonneg _) (mul_nonneg hB
      (Finset.prod_nonneg fun i _ => pow_nonneg (decay_pos _).le 4))).trans (le_of_eq ?_)
    ring
  have hs := schwinger_real (μ := volume) (N := fun z => W z * N z)
    (D := fun z j => D z j + c) (hW.mul hN).measurable
    (fun j => ((hD j).add continuous_const).measurable)
    (fun z j => add_pos_of_nonneg_of_pos (hd0 z j) hc)
    (hf.congr (ae_of_all _ fun z => (mul_assoc _ _ _).symm))
  have hg : (fun α : Fin 5 → ℝ => ∫ z, W z * N z * Real.exp (-∑ j, α j * (D z j + c))) = g := by
    funext α
    simp only [g]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [sum_photon t α fun i => dotE (massMom l κ z i) (massMom l κ z i),
      (massMom_photon l κ z).1, (massMom_photon l κ z).2]
    have h0 : dotE (0 : Vec) 0 = 0 := by simp [dotE]
    have e1 : W z * N z * Real.exp (-∑ j, α j * (D z j + c)) =
        N z * (W z * Real.exp (-∑ j, α j * (D z j + c))) := by ring
    have e2 (A B : ℝ) : Real.exp A * (N z * Real.exp B) = N z * Real.exp (A + B) := by
      rw [Real.exp_add]
      ring
    rw [e1, e2, h0]
    simp only [W]
    rw [← Real.exp_add]
    congr 2
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Fin.sum_univ_one, D, dotE_self]
    ring
  rw [hg] at hs
  refine ⟨hf, hs.1, ?_⟩
  rw [← hs.2]
  exact integral_congr_ae (ae_of_all _ fun z => (mul_assoc _ _ _).symm)

/-- **The five electron denominators of the words with one photon and one mass insertion as an
integral over their parameters.** -/
theorem onePhotonSchwinger : OnePhotonSchwinger := by
  intro l hl t ht κ N hN v hNb f g
  have hp (F : Fin 9 → ℝ) : ∏ i : Fin 9 with i < 5, F i =
      ∏ j : Fin 5, F (Fin.castLE (by norm_num) j) := by
    have h : (Finset.univ.filter fun i : Fin 9 => i < 5) =
        Finset.univ.map (Fin.castLEEmb (show 5 ≤ 9 by norm_num)) := by
      decide +kernel
    rw [h, Finset.prod_map]
    rfl
  have h := schwinger_mass hl ht one_pos le_rfl κ hN (by simpa only [hp] using hNb)
  simp only [one_mul] at h
  have hf : f = fun z => Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) * (N z * ∏ i : Fin 5,
      (dotE (massMom l κ z (Fin.castLE (by norm_num) i))
        (massMom l κ z (Fin.castLE (by norm_num) i)) + 1)⁻¹) := by
    funext z
    simp only [f, hp, v]
  rw [hf]
  exact h

end

end QED.FourLoop.QuenchedLoop.Electron
end
