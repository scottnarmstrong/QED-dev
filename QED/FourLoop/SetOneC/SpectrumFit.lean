/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumLorentz
public import QED.FourLoop.SetOneC.SpectrumDensity
public import QED.FourLoop.SetOneC.SpectrumExtract
public import QED.GradedProof.SE2Decomp

/-!
# Integrands with a spectral representation

`Fit` collects what is needed of the integrand of a graph, as a function of its line momenta: the
energy-first integral converges, it is covariant, and it is a sum of products of components of the
external momentum with spectral sums. The property passes to finite linear combinations, and it
holds for a word over a product of denominators (`fit_word`).
-/

@[expose] public section

open Complex MeasureTheory Filter Matrix
open QED.WickModel QED.PowerCounting QED.TwoLoop QED.GradedProof.X0
open QED.TwoLoop.Bridge (propDenom)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegrable_const_mul
  jointEnergyFirstIntegral_const_mul jointEnergyFirstIntegral_add)
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.Integration.LoopWick
open QED.ChainPilot.Dispersion
open QED.ChainPilot.Spectral (Scalar)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ} {ι : Type*} {μ₀ : ℝ}

/-- The matrix of a Lorentz transformation. -/
structure Lorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  metric : Λ * wickCovMetric * Λᵀ = wickCovMetric
  dot : ∀ p, Minkowski.dot (Λ *ᵥ p) (Λ *ᵥ p) = Minkowski.dot p p

/-- The properties of an integrand `f`, a function of the line momenta. The line `i` carries
`A i · ℓ + c i k`. -/
structure Fit (μ₀ : ℝ) (A : ι → Fin L → ℤ) (c : ι → ℝ)
    (f : ℝ → (ι → Fin 4 → ℝ) → ℂ) : Prop where
  regular : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : Fin 4 → ℝ, jointEnergyFirstIntegrable L fun ℓ =>
    f ε fun i => momentum (A i) (c i • k) ℓ
  moved : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ Λ, Lorentz Λ → ∀ k : Fin 4 → ℝ,
    jointEnergyFirstIntegrable L fun ℓ => f ε fun i => Λ *ᵥ momentum (A i) (c i • k) ℓ
  covariant : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ Λ, Lorentz Λ → ∀ k : Fin 4 → ℝ,
    jointEnergyFirstIntegral L (fun ℓ => f ε fun i => momentum (A i) (c i • (Λ *ᵥ k)) ℓ) =
      jointEnergyFirstIntegral L (fun ℓ => f ε fun i => Λ *ᵥ momentum (A i) (c i • k) ℓ)
  laurent : Laurent μ₀ fun ε k =>
    jointEnergyFirstIntegral L fun ℓ => f ε fun i => momentum (A i) (c i • k) ℓ

variable {A : ι → Fin L → ℤ} {c : ι → ℝ} {f g : ℝ → (ι → Fin 4 → ℝ) → ℂ}

theorem Fit.congr (h : Fit μ₀ A c f) (he : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ K, f ε K = g ε K) :
    Fit μ₀ A c g := by
  have he' : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → g ε = f ε := fun ε hε h1 => (funext (he ε hε h1)).symm
  refine ⟨fun ε hε h1 => ?_, fun ε hε h1 => ?_, fun ε hε h1 => ?_,
    h.laurent.congr fun ε hε h1 k => ?_⟩ <;> rw [he' ε hε h1]
  · exact h.regular ε hε h1
  · exact h.moved ε hε h1
  · exact h.covariant ε hε h1

theorem Fit.zero : Fit μ₀ A c fun _ _ => 0 := by
  have h0 : jointEnergyFirstIntegrable L fun _ => (0 : ℂ) := by
    constructor <;> simp
  refine ⟨fun _ _ _ _ => h0, fun _ _ _ _ _ _ => h0, fun _ _ _ _ _ _ => rfl, ?_⟩
  refine Laurent.zero.congr fun ε _ _ k => ?_
  simp [jointEnergyFirstIntegral]

theorem Fit.times (h : Fit μ₀ A c f) (z : ℂ) : Fit μ₀ A c fun ε K => z * f ε K := by
  refine ⟨fun ε hε h1 k => jointEnergyFirstIntegrable_const_mul z (h.regular ε hε h1 k),
    fun ε hε h1 Λ hΛ k => jointEnergyFirstIntegrable_const_mul z (h.moved ε hε h1 Λ hΛ k),
    fun ε hε h1 Λ hΛ k => ?_, (h.laurent.times z).congr fun ε hε h1 k => ?_⟩
  · rw [jointEnergyFirstIntegral_const_mul,
      jointEnergyFirstIntegral_const_mul, h.covariant ε hε h1 Λ hΛ]
  · rw [jointEnergyFirstIntegral_const_mul]

theorem Fit.add (h : Fit μ₀ A c f) (h' : Fit μ₀ A c g) :
    Fit μ₀ A c fun ε K => f ε K + g ε K := by
  refine ⟨fun ε hε h1 k => jointEnergyFirstIntegrable_add (h.regular ε hε h1 k)
      (h'.regular ε hε h1 k),
    fun ε hε h1 Λ hΛ k => jointEnergyFirstIntegrable_add (h.moved ε hε h1 Λ hΛ k)
      (h'.moved ε hε h1 Λ hΛ k),
    fun ε hε h1 Λ hΛ k => ?_, (h.laurent.add h'.laurent).congr fun ε hε h1 k => ?_⟩
  · rw [jointEnergyFirstIntegral_add (h.regular ε hε h1 _)
      (h'.regular ε hε h1 _), jointEnergyFirstIntegral_add
      (h.moved ε hε h1 Λ hΛ _) (h'.moved ε hε h1 Λ hΛ _), h.covariant ε hε h1 Λ hΛ,
      h'.covariant ε hε h1 Λ hΛ]
  · rw [jointEnergyFirstIntegral_add (h.regular ε hε h1 _)
      (h'.regular ε hε h1 _)]

theorem Fit.sum {κ : Type*} (S : Finset κ) (f : κ → ℝ → (ι → Fin 4 → ℝ) → ℂ)
    (h : ∀ i ∈ S, Fit μ₀ A c (f i)) : Fit μ₀ A c fun ε K => ∑ i ∈ S, f i ε K := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Fit.zero (μ₀ := μ₀) (A := A) (c := c)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Words -/

section Word

variable {a : Fin (m + 1) → Fin L → ℤ} {b M : Fin (m + 1) → ℝ} {τ : Word m}

/-- **The spectral form of a part with powers of the square.** Each power beyond half the number of
lines in `S` stays as a factor. -/
theorem part_power (h : Convergent a τ) (ht : Threshold a b) (h₀ : 0 ≤ μ₀)
    (hM : ∀ i, μ₀ ≤ M i) {S : Finset (Place m)} (hS : S ⊆ marked τ) (n j : ℕ)
    (hj : j ≤ n + (lines S).card / 2) :
    ∃ F : Scalar, Series μ₀ n F ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℝ,
      (s : ℂ) ^ j * part a b M τ S ε s = F ε s := by
  induction n generalizing j with
  | zero => exact part_series h ht h₀ hM hS (by omega)
  | succ n ih =>
    by_cases hj' : j ≤ n + (lines S).card / 2
    · obtain ⟨F, hF, he⟩ := ih j hj'
      exact ⟨F, hF.mono (Nat.le_succ n), he⟩
    · obtain ⟨F, hF, he⟩ := ih (j - 1) (by omega)
      refine ⟨_, hF.shift, fun ε hε h1 s => ?_⟩
      rw [← he ε hε h1, ← mul_assoc, ← pow_succ', show j - 1 + 1 = j by omega]

/-- At most as many letters as lines, up to the lines with a second letter. -/
theorem card_le_lines {n : ℕ} (hd : (Finset.univ.filter fun i => (τ i 1).isSome).card ≤ n)
    {S : Finset (Place m)} (hS : S ⊆ marked τ) : S.card ≤ (lines S).card + n := by
  classical
  have h0 : (S.filter fun p => p.2 = 0).card ≤ (lines S).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq he => ?_
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
    · exact Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have h1 : (S.filter fun p => ¬ p.2 = 0).card ≤ n := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_)
      fun p hp q hq he => ?_) hd
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hp
      have h4 := (Finset.mem_filter.mp (hS h2)).2
      have h5 : p.2 = 1 := by omega
      rw [h5] at h4
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
    · have h2 := (Finset.mem_filter.mp hp).2
      have h3 := (Finset.mem_filter.mp hq).2
      exact Prod.ext he (by omega)
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun p => p.2 = 0]
  exact Nat.add_le_add h0 h1

theorem letters_marked : (marked τ).card = ∑ i, deg τ i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  exact Finset.sum_congr rfl fun i _ => deg_eq τ i

/-- **A word over a product of denominators is a fitting integrand**, if at most four lines carry
two letters. -/
theorem fit_word {A : ι → Fin L → ℤ} {c : ι → ℝ} (π : Fin (m + 1) → ι)
    (h : Convergent (fun j => A (π j)) τ) (ht : Threshold (fun j => A (π j)) fun j => c (π j))
    (h₀ : 0 ≤ μ₀) (hM : ∀ i, μ₀ ≤ M i)
    (hd : (Finset.univ.filter fun i => (τ i 1).isSome).card ≤ 4) :
    Fit μ₀ A c fun ε K => ∏ j, (letters τ j (K (π j)) * (propDenom (M j) ε (K (π j)))⁻¹) := by
  have hsize : ∀ j, deg τ j ≤ 2 * [M j].length := fun j => by simpa using deg_le τ j
  have hdeg : ∑ i, deg τ i + 4 * L < 2 * (m + 1) := by
    rw [← letters_marked]
    exact h.degree
  have hreg : ∀ (ε : ℝ), 0 < ε → ∀ (N : Fin (m + 1) → (Fin 4 → ℝ) → ℂ),
      (∀ i, AffPoly (deg τ i) (N i)) → ∀ q : Fin (m + 1) → Fin 4 → ℝ,
      jointEnergyFirstIntegrable L fun ℓ => ∏ j, (N j (momentum (A (π j)) (q j) ℓ) *
        (propDenom (M j) ε (momentum (A (π j)) (q j) ℓ))⁻¹) := by
    intro ε hε N hN q
    have hw := width_pos hε q
    have h1 := (QED.PowerCounting.lines (fun j => A (π j)) q (fun j => [M j]) (deg τ) N hN hsize
      (by simpa using h.one) (by simpa using h.four) hε (half_pos hw) (half_lt_self hw) 1).regular
    simpa [dProd] using h1
  refine ⟨fun ε hε _ k => hreg ε hε _ (letters_poly τ) _, fun ε hε _ Λ hΛ k => ?_,
    fun ε hε _ Λ hΛ k => jef_lorentz h.pos h.span hΛ.metric hΛ.dot (letters_poly τ) (deg_le τ)
      hε hdeg h.one h.four k, ?_⟩
  · have h1 := hreg ε hε (fun j p => letters τ j (Λ *ᵥ p))
      (fun j => affPoly_matrix Λ (letters_poly τ j)) fun j => c (π j) • k
    simpa only [propDenom, hΛ.dot] using h1
  · have hl : ∀ x ∈ QED.Integration.ChengWu.openSimplex m,
        least (fun j => A (π j)) (fun j => c (π j)) x ≤ 1 := fun x hx =>
      (ht x hx).2.trans (by norm_num)
    refine ((Laurent.sum (marked τ).powerset (fun S ε k => (∏ p ∈ S, (k (index τ p) : ℂ)) *
      part (fun j => A (π j)) (fun j => c (π j)) M τ S ε (Minkowski.dot k k))
        fun S hS => ?_).times ((m.factorial : ℂ) * I ^ L)).congr fun ε hε _ k => ?_
    · have hS := Finset.mem_powerset.mp hS
      have hc := card_le_lines hd hS
      refine Laurent.monomial S (index τ) (fun ε hε h1 => ?_) (fun j hj => ?_) fun j hj => ?_
      · obtain ⟨F, hF, he⟩ := part_power (M := M) h ht h₀ hM hS 0 0 (Nat.zero_le _)
        have h2 : part (fun j => A (π j)) (fun j => c (π j)) M τ S ε = F ε := funext fun s => by
          rw [← he ε hε h1, pow_zero, one_mul]
        rw [h2]
        exact series_continuous hF hε h1
      · exact part_power h ht h₀ hM hS 2 j (by omega)
      · exact part_power h ht h₀ hM hS 1 j (by omega)
    · exact (word_value h hε hl k).symm

end Word

end

end QED.FourLoop.DressedLoop.Spectrum

end
