/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.HCLink
public import QED.LeptonProof.HMSplit
public import QED.TwoLoop.CountertermScaling
public import QED.Frozen.WickModel.IsPhotonOnShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set (b) with `n` heavy leptons: the loop measure as a combination of one-regulator-pair sets

The loop flavours of the electron, the `n` heavy leptons and all their regulators form a signed
measure on masses. A function that is a quadratic form of this measure (the set (b) vertex, with
the photon counterterm `δ₃ = Π(0)` itself linear in the measure) is a finite linear combination
of its values at parameter sets `Q` of the electron model, each with one regulator pair
(`sum_loopBil`). The measure is a combination of the atoms `t1Set P M X`
(`QED.Lepton.Proof.HM.sum_auxWeight_loop`), and the cross terms of two atoms `M ≠ M'` come from
the set `t1Set P M M'` by polarization. All these sets are admissible for the electron's chain
proof.
-/

@[expose] public section

open QED.WickModel (Params vacuumPolarizationLoop vacuumPolarizationFeynmanMass)
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.Lepton.Proof.HM (hMass hCoeff auxC₁ auxParams auxWeight)
open QED.ChainProof (chainFlavors ChainAdmissible)

namespace QED.TotalProof.LeptonB

/-! ### Loop functionals -/

section Functionals

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The quadratic form of the loop measure of the flavours `Φ` with kernel `H`. -/
def loopBil {F : Type} [Fintype F] (Φ : Flavors F) (H : ℝ → ℝ → E) : E :=
  ∑ f, ∑ g, (Φ.coeff f * Φ.coeff g) • H (Φ.mass f) (Φ.mass g)

/-- The loop measure of one parameter set, applied to `G`. -/
def nu (Q : Params) (G : ℝ → E) : E := ∑ i, Q.loopCoeff i • G (Q.mass i)

/-- The bilinear form of two parameter sets. -/
def cross (Q Q' : Params) (H : ℝ → ℝ → E) : E := nu Q fun M => nu Q' (H M)

theorem nu_add (Q : Params) (G G' : ℝ → E) :
    nu Q (fun M => G M + G' M) = nu Q G + nu Q G' := by
  simp only [nu, smul_add, Finset.sum_add_distrib]

theorem nu_smul (Q : Params) (r : ℝ) (G : ℝ → E) : nu Q (fun M => r • G M) = r • nu Q G := by
  simp only [nu, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem nu_sum {ι : Type*} (s : Finset ι) (Q : Params) (G : ι → ℝ → E) :
    nu Q (fun M => ∑ a ∈ s, G a M) = ∑ a ∈ s, nu Q (G a) := by
  simp only [nu, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem loopBil_chainFlavors (Q : Params) (H : ℝ → ℝ → E) :
    loopBil (chainFlavors Q) H = cross Q Q H := by
  simp only [loopBil, cross, nu, Finset.smul_sum, smul_smul]
  rfl

/-- **Polarization**: a set whose loop measure is `s μ_A + (1 - s) μ_B` gives the sum of the two
cross terms of `A` and `B`. -/
theorem cross_mix {Q A B : Params} {s : ℝ} (H : ℝ → ℝ → E)
    (h : ∀ G : ℝ → E, nu Q G = s • nu A G + (1 - s) • nu B G) :
    cross Q Q H = (s ^ 2) • cross A A H + (s * (1 - s)) • (cross A B H + cross B A H) +
      ((1 - s) ^ 2) • cross B B H := by
  have h1 : cross Q Q H = s • cross A Q H + (1 - s) • cross B Q H := h _
  have h2 : ∀ R : Params, cross R Q H = s • cross R A H + (1 - s) • cross R B H := by
    intro R
    have : (fun M => nu Q (H M)) = fun M => s • nu A (H M) + (1 - s) • nu B (H M) :=
      funext fun M => h _
    rw [cross, this, nu_add, nu_smul, nu_smul]
    rfl
  rw [h1, h2, h2]
  module

end Functionals

/-! ### The one-loop photon function at zero -/

/-- The contribution of one loop mass `M` to `Π_loop(0)`. -/
noncomputable def piZero (e M : ℝ) : ℝ :=
  e ^ 2 / (2 * Real.pi ^ 2) *
    ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (vacuumPolarizationFeynmanMass M 0 x)

theorem vacuumPolarizationLoop_zero_eq (Q : Params) :
    vacuumPolarizationLoop Q 0 = nu Q (piZero Q.e) := by
  have hi : ∀ M : ℝ, IntervalIntegrable
      (fun x : ℝ => x * (1 - x) * Real.log (vacuumPolarizationFeynmanMass M 0 x))
      MeasureTheory.volume 0 1 := by
    intro M
    have : (fun x : ℝ => x * (1 - x) * Real.log (vacuumPolarizationFeynmanMass M 0 x)) =
        fun x => x * (1 - x) * Real.log (M ^ 2) := by
      funext x
      simp [vacuumPolarizationFeynmanMass]
    rw [this]
    exact (by fun_prop : Continuous fun x : ℝ => x * (1 - x) * Real.log (M ^ 2)).intervalIntegrable
      0 1
  have e : (fun x : ℝ => x * (1 - x) *
      ∑ f, Q.loopCoeff f * Real.log (vacuumPolarizationFeynmanMass (Q.mass f) 0 x)) =
      fun x => ∑ f, Q.loopCoeff f *
        (x * (1 - x) * Real.log (vacuumPolarizationFeynmanMass (Q.mass f) 0 x)) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  unfold vacuumPolarizationLoop nu piZero
  rw [e, intervalIntegral.integral_finsetSum fun f _ => (hi _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-! ### The parameter sets with one regulator pair -/

/-- The set `P` with the regulator pair `(M, Y)`, its Pauli–Villars coefficients and the photon
counterterm `Π_loop(0)`. -/
noncomputable def t1Set (P : Params) (M Y : ℝ) : Params :=
  { P with
    M₁ := M, M₂ := Y, c₁ := auxC₁ P.m Y M, c₂ := -1 - auxC₁ P.m Y M,
    δ₃ := vacuumPolarizationLoop
      { P with M₁ := M, M₂ := Y, c₁ := auxC₁ P.m Y M, c₂ := -1 - auxC₁ P.m Y M } 0 }

theorem t1Set_δ₃ (P : Params) (M Y : ℝ) :
    (t1Set P M Y).δ₃ = nu (t1Set P M Y) (piZero P.e) :=
  vacuumPolarizationLoop_zero_eq (t1Set P M Y)

theorem nu_t1Set {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Params) (M Y : ℝ) (G : ℝ → E) :
    nu (t1Set P M Y) G = G P.m + auxC₁ P.m Y M • G M + (-1 - auxC₁ P.m Y M) • G Y := by
  simp only [nu, Fin.sum_univ_three, Params.loopCoeff, Params.mass, t1Set, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul]

theorem sq_ne_sq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) : a ^ 2 ≠ b ^ 2 :=
  fun hh => h ((sq_eq_sq₀ ha.le hb.le).1 hh)

/-- The set `t1Set P M Y` is admissible for the electron's chain proof. -/
theorem admissible_t1Set {P : Params} {M Y : ℝ} (hm : 0 < P.m) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (he : P.e ≠ 0) (hmγΛ : P.mγ < P.Λ) (hmγm : P.mγ < 2 * P.m) (hM : P.m < M) (hY : P.m < Y)
    (hne : M ≠ Y) : ChainAdmissible (t1Set P M Y) := by
  have hsq : M ^ 2 - Y ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (sq_ne_sq_of_pos (hm.trans hM) (hm.trans hY) hne)
  have h₁ : 1 + (t1Set P M Y).c₁ + (t1Set P M Y).c₂ = 0 := by
    simp only [t1Set]
    ring
  have h₂ : (t1Set P M Y).m ^ 2 + (t1Set P M Y).c₁ * (t1Set P M Y).M₁ ^ 2 +
      (t1Set P M Y).c₂ * (t1Set P M Y).M₂ ^ 2 = 0 := by
    simp only [t1Set, auxC₁]
    field_simp
    ring
  refine { hm := hm, hmγ := hmγ, hΛ := hΛ, hM₁ := hM, hM₂ := hY, hPV₁ := h₁, hPV₂ := h₂,
           he := he, hmγΛ := hmγΛ, hmγm := hmγm, photon := ?_ }
  exact (QED.TwoLoop.Scaling.isPhotonOnShell_iff (t1Set P M Y) hm hM hY h₁ h₂).2 rfl

/-- The weight of `t1Set P M X` in the loop measure of `t1Set P M Y`. -/
noncomputable def mixW (m X M Y : ℝ) : ℝ := auxC₁ m Y M / auxC₁ m X M

theorem auxC₁_ne_zero {m Y M : ℝ} (hY : Y ^ 2 ≠ m ^ 2) (hM : M ^ 2 ≠ Y ^ 2) :
    auxC₁ m Y M ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hY) (sub_ne_zero.mpr hM)

theorem mixW_ne_zero {m X M Y : ℝ} (hX : X ^ 2 ≠ m ^ 2) (hMX : M ^ 2 ≠ X ^ 2)
    (hY : Y ^ 2 ≠ m ^ 2) (hMY : M ^ 2 ≠ Y ^ 2) : mixW m X M Y ≠ 0 :=
  div_ne_zero (auxC₁_ne_zero hY hMY) (auxC₁_ne_zero hX hMX)

theorem one_sub_mixW_ne_zero {m X M Y : ℝ} (hX : X ^ 2 ≠ m ^ 2) (hMX : M ^ 2 ≠ X ^ 2)
    (hMm : M ^ 2 ≠ m ^ 2) (hMY : M ^ 2 ≠ Y ^ 2) (hXY : Y ^ 2 ≠ X ^ 2) :
    1 - mixW m X M Y ≠ 0 := by
  have h1 : X ^ 2 - m ^ 2 ≠ 0 := sub_ne_zero.mpr hX
  have h2 : M ^ 2 - X ^ 2 ≠ 0 := sub_ne_zero.mpr hMX
  have h3 : M ^ 2 - Y ^ 2 ≠ 0 := sub_ne_zero.mpr hMY
  have e : 1 - mixW m X M Y =
      (M ^ 2 - m ^ 2) * (X ^ 2 - Y ^ 2) / ((M ^ 2 - Y ^ 2) * (X ^ 2 - m ^ 2)) := by
    unfold mixW auxC₁
    field_simp
    ring
  rw [e]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hMm) (sub_ne_zero.mpr hXY.symm))
    (mul_ne_zero h3 h1)

/-- The loop measure of `t1Set P M Y` is a combination of those of `t1Set P M X` and
`t1Set P Y X`. -/
theorem nu_mix {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Params) {X M Y : ℝ}
    (hX : X ^ 2 ≠ P.m ^ 2) (hMX : M ^ 2 ≠ X ^ 2) (hYX : Y ^ 2 ≠ X ^ 2) (hMY : M ^ 2 ≠ Y ^ 2)
    (G : ℝ → E) :
    nu (t1Set P M Y) G = mixW P.m X M Y • nu (t1Set P M X) G +
      (1 - mixW P.m X M Y) • nu (t1Set P Y X) G := by
  have h1 : X ^ 2 - P.m ^ 2 ≠ 0 := sub_ne_zero.mpr hX
  have h2 : M ^ 2 - X ^ 2 ≠ 0 := sub_ne_zero.mpr hMX
  have h3 : Y ^ 2 - X ^ 2 ≠ 0 := sub_ne_zero.mpr hYX
  have h4 : M ^ 2 - Y ^ 2 ≠ 0 := sub_ne_zero.mpr hMY
  have eM : auxC₁ P.m Y M = mixW P.m X M Y * auxC₁ P.m X M := by
    unfold mixW
    rw [div_mul_cancel₀ _ (auxC₁_ne_zero hX hMX)]
  have eY : -1 - auxC₁ P.m Y M = (1 - mixW P.m X M Y) * auxC₁ P.m X Y := by
    unfold mixW auxC₁
    field_simp
    ring
  have eX : mixW P.m X M Y * (-1 - auxC₁ P.m X M) +
      (1 - mixW P.m X M Y) * (-1 - auxC₁ P.m X Y) = 0 := by
    linear_combination eM + eY
  simp only [nu_t1Set]
  rw [eY]
  nth_rw 1 [eM]
  have : (mixW P.m X M Y * (-1 - auxC₁ P.m X M) +
      (1 - mixW P.m X M Y) * (-1 - auxC₁ P.m X Y)) • G X = 0 := by rw [eX, zero_smul]
  linear_combination (norm := module) -this

/-! ### The atoms -/

variable {n : ℕ}

/-- The atoms of the loop measure: the two regulators of the electron, and each heavy lepton with
its two regulators. -/
abbrev Atom (n : ℕ) : Type := Fin 2 ⊕ Fin n × Fin 3

/-- The mass of an atom. -/
def atomMass (P : Params) (H : Fin n → HeavyLepton) : Atom n → ℝ :=
  Sum.elim (fun k => P.mass k.succ) fun x => hMass (H x.1) x.2

/-- The loop coefficient of an atom. -/
def atomCoeff (P : Params) (H : Fin n → HeavyLepton) : Atom n → ℝ :=
  Sum.elim (fun k => P.loopCoeff k.succ) fun x => hCoeff (H x.1) x.2

/-- An auxiliary mass above all the masses. -/
noncomputable def auxX (P : Params) (H : Fin n → HeavyLepton) : ℝ :=
  P.m + P.M₁ + P.M₂ + (∑ ℓ, ((H ℓ).m + (H ℓ).M₁ + (H ℓ).M₂)) + 1

/-- The weight of the atom `a`. -/
noncomputable def atomWeight (P : Params) (H : Fin n → HeavyLepton) (a : Atom n) : ℝ :=
  atomCoeff P H a * (atomMass P H a ^ 2 - auxX P H ^ 2) / (auxX P H ^ 2 - P.m ^ 2)

/-- The conditions on the electron model and the heavy leptons. -/
structure Base (P : Params) (H : Fin n → HeavyLepton) : Prop where
  hm : 0 < P.m
  hmγ : 0 < P.mγ
  hΛ : 0 < P.Λ
  he : P.e ≠ 0
  hmγΛ : P.mγ < P.Λ
  hmγm : P.mγ < 2 * P.m
  hM₁ : P.m < P.M₁
  hM₂ : P.m < P.M₂
  hPV₁ : 1 + P.c₁ + P.c₂ = 0
  hPV₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0
  hH : ∀ ℓ, P.m < (H ℓ).m
  hH₁ : ∀ ℓ, (H ℓ).m < (H ℓ).M₁
  hH₂ : ∀ ℓ, (H ℓ).m < (H ℓ).M₂
  hHPV₁ : ∀ ℓ, 1 + (H ℓ).c₁ + (H ℓ).c₂ = 0
  hHPV₂ : ∀ ℓ, (H ℓ).m ^ 2 + (H ℓ).c₁ * (H ℓ).M₁ ^ 2 + (H ℓ).c₂ * (H ℓ).M₂ ^ 2 = 0

section Atoms

variable {P : Params} {H : Fin n → HeavyLepton} (hB : Base P H)
include hB

theorem atomMass_gt (a : Atom n) : P.m < atomMass P H a := by
  rcases a with k | ⟨ℓ, j⟩
  · fin_cases k
    · exact hB.hM₁
    · exact hB.hM₂
  · fin_cases j
    · exact hB.hH ℓ
    · exact (hB.hH ℓ).trans (hB.hH₁ ℓ)
    · exact (hB.hH ℓ).trans (hB.hH₂ ℓ)

theorem lt_auxX : P.m < auxX P H ∧ P.M₁ < auxX P H ∧ P.M₂ < auxX P H ∧
    ∀ ℓ, (H ℓ).m < auxX P H ∧ (H ℓ).M₁ < auxX P H ∧ (H ℓ).M₂ < auxX P H := by
  have hm := hB.hm
  have h1 : 0 < P.M₁ := hm.trans hB.hM₁
  have h2 : 0 < P.M₂ := hm.trans hB.hM₂
  have hpos : ∀ ℓ, 0 < (H ℓ).m ∧ 0 < (H ℓ).M₁ ∧ 0 < (H ℓ).M₂ := fun ℓ =>
    have h := hm.trans (hB.hH ℓ)
    ⟨h, h.trans (hB.hH₁ ℓ), h.trans (hB.hH₂ ℓ)⟩
  have hterm : ∀ ℓ, 0 ≤ (H ℓ).m + (H ℓ).M₁ + (H ℓ).M₂ := fun ℓ => by
    obtain ⟨a, b, c⟩ := hpos ℓ
    positivity
  have hsum : 0 ≤ ∑ ℓ, ((H ℓ).m + (H ℓ).M₁ + (H ℓ).M₂) := Finset.sum_nonneg fun ℓ _ => hterm ℓ
  unfold auxX
  refine ⟨by linarith, by linarith, by linarith, fun ℓ => ?_⟩
  have hle : (H ℓ).m + (H ℓ).M₁ + (H ℓ).M₂ ≤ ∑ ℓ, ((H ℓ).m + (H ℓ).M₁ + (H ℓ).M₂) :=
    Finset.single_le_sum (f := fun ℓ => (H ℓ).m + (H ℓ).M₁ + (H ℓ).M₂) (fun i _ => hterm i)
      (Finset.mem_univ ℓ)
  obtain ⟨a, b, c⟩ := hpos ℓ
  exact ⟨by linarith, by linarith, by linarith⟩

theorem atomMass_lt_auxX (a : Atom n) : atomMass P H a < auxX P H := by
  obtain ⟨-, h1, h2, h⟩ := lt_auxX hB
  rcases a with k | ⟨ℓ, j⟩
  · fin_cases k
    · exact h1
    · exact h2
  · fin_cases j
    · exact (h ℓ).1
    · exact (h ℓ).2.1
    · exact (h ℓ).2.2

theorem auxX_sq_ne : auxX P H ^ 2 ≠ P.m ^ 2 :=
  have h := (lt_auxX hB).1
  sq_ne_sq_of_pos (hB.hm.trans h) hB.hm h.ne'

theorem atomMass_sq_ne_auxX (a : Atom n) : atomMass P H a ^ 2 ≠ auxX P H ^ 2 :=
  have h := hB.hm.trans (atomMass_gt hB a)
  have h' := atomMass_lt_auxX hB a
  sq_ne_sq_of_pos h (h.trans h') h'.ne

theorem atomMass_sq_ne_m (a : Atom n) : atomMass P H a ^ 2 ≠ P.m ^ 2 :=
  have h := atomMass_gt hB a
  sq_ne_sq_of_pos (hB.hm.trans h) hB.hm h.ne'

/-- **The loop measure of the multi-lepton flavours is the sum of the atoms.** -/
theorem sum_leptonFlavors_atoms {E : Type*} [AddCommGroup E] [Module ℝ E] (G : ℝ → E) :
    ∑ f, (leptonFlavors P H).coeff f • G ((leptonFlavors P H).mass f) =
      ∑ a, atomWeight P H a • nu (t1Set P (atomMass P H a) (auxX P H)) G := by
  set X := auxX P H with hXdef
  have hX : X ^ 2 ≠ P.m ^ 2 := auxX_sq_ne hB
  rw [QED.Lepton.Proof.HM.sum_leptonFlavors, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · set he : HeavyLepton := ⟨P.m, P.M₁, P.M₂, P.c₁, P.c₂⟩ with hhe
    have hXj : ∀ j, hMass he j ^ 2 ≠ X ^ 2 := by
      intro j
      fin_cases j
      · exact hX.symm
      · exact atomMass_sq_ne_auxX hB (.inl 0)
      · exact atomMass_sq_ne_auxX hB (.inl 1)
    have h := QED.Lepton.Proof.HM.sum_auxWeight_loop P (h := he) (X := X) hB.hPV₁ hB.hPV₂ hX
      hXj G
    have h0 : ∑ i, (auxParams P he X 0).loopCoeff i • G ((auxParams P he X 0).mass i) = 0 := by
      have e : auxC₁ P.m X P.m = -1 := by
        have h2 : P.m ^ 2 - X ^ 2 ≠ 0 := sub_ne_zero.mpr hX.symm
        unfold auxC₁
        rw [div_eq_iff h2]
        ring
      have e' : hMass he 0 = P.m := rfl
      simp only [Fin.sum_univ_three, Params.loopCoeff, Params.mass, auxParams, e', e,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      module
    rw [Fin.sum_univ_three (f := fun j => auxWeight P he X j •
      ∑ i, (auxParams P he X j).loopCoeff i • G ((auxParams P he X j).mass i)), h0, smul_zero,
      zero_add] at h
    exact (h.symm.trans (Fin.sum_univ_two (fun k : Fin 2 => atomWeight P H (.inl k) •
      nu (t1Set P (atomMass P H (.inl k)) X) G)).symm)
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    have h := QED.Lepton.Proof.HM.sum_auxWeight_loop P (h := H ℓ) (X := X) (hB.hHPV₁ ℓ)
      (hB.hHPV₂ ℓ) hX (fun j => atomMass_sq_ne_auxX hB (.inr (ℓ, j))) G
    exact h.symm

/-! ### The combination -/

/-- The index of the parameter sets. -/
abbrev Idx (n : ℕ) : Type := Atom n × Atom n × Fin 3

omit hB in
/-- The parameter sets: the two atoms, and the set mixing them when their masses differ. -/
noncomputable def setQ (P : Params) (H : Fin n → HeavyLepton) (i : Idx n) : Params :=
  ![t1Set P (atomMass P H i.1) (if atomMass P H i.1 = atomMass P H i.2.1 then auxX P H
      else atomMass P H i.2.1),
    t1Set P (atomMass P H i.1) (auxX P H),
    t1Set P (atomMass P H i.2.1) (auxX P H)] i.2.2

omit hB in
/-- The coefficients of the combination. -/
noncomputable def setLam (P : Params) (H : Fin n → HeavyLepton) (i : Idx n) : ℝ :=
  let s := mixW P.m (auxX P H) (atomMass P H i.1) (atomMass P H i.2.1)
  let t := atomWeight P H i.1 * atomWeight P H i.2.1
  if atomMass P H i.1 = atomMass P H i.2.1 then ![0, t, 0] i.2.2
  else t / (2 * s * (1 - s)) * ![1, -s ^ 2, -(1 - s) ^ 2] i.2.2

theorem admissible_setQ (i : Idx n) : ChainAdmissible (setQ P H i) := by
  have h := fun a => atomMass_gt hB a
  have hX := (lt_auxX hB).1
  have hne := fun a => (atomMass_lt_auxX hB a).ne
  have key : ∀ M Y, P.m < M → P.m < Y → M ≠ Y → ChainAdmissible (t1Set P M Y) := fun M Y =>
    admissible_t1Set hB.hm hB.hmγ hB.hΛ hB.he hB.hmγΛ hB.hmγm
  obtain ⟨a, b, k⟩ := i
  fin_cases k
  · change ChainAdmissible (t1Set P (atomMass P H a)
      (if atomMass P H a = atomMass P H b then auxX P H else atomMass P H b))
    split_ifs with hab
    · exact key _ _ (h a) hX (hne a)
    · exact key _ _ (h a) (h b) hab
  · exact key _ _ (h a) hX (hne a)
  · exact key _ _ (h b) hX (hne b)

/-- **The combination.** A quadratic form of the loop measure of the multi-lepton flavours is the
combination of its values at the sets `setQ`. -/
theorem sum_loopBil {E : Type*} [AddCommGroup E] [Module ℝ E] (K : ℝ → ℝ → E) :
    loopBil (leptonFlavors P H) K =
      ∑ i, setLam P H i • loopBil (chainFlavors (setQ P H i)) K := by
  set X := auxX P H with hXdef
  set t := atomWeight P H with ht
  set A : Atom n → Params := fun a => t1Set P (atomMass P H a) X with hA
  have hmeas : ∀ G : ℝ → E, ∑ f, (leptonFlavors P H).coeff f • G ((leptonFlavors P H).mass f) =
      ∑ a, t a • nu (A a) G := fun G => sum_leptonFlavors_atoms hB G
  have h1 : loopBil (leptonFlavors P H) K =
      ∑ a, ∑ b, (t a * t b) • cross (A a) (A b) K := by
    have e1 : loopBil (leptonFlavors P H) K =
        ∑ f, (leptonFlavors P H).coeff f • ∑ g, (leptonFlavors P H).coeff g •
          K ((leptonFlavors P H).mass f) ((leptonFlavors P H).mass g) := by
      simp only [loopBil, Finset.smul_sum, smul_smul]
    rw [e1, hmeas (fun M => ∑ g, (leptonFlavors P H).coeff g • K M ((leptonFlavors P H).mass g))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e2 : (fun M => ∑ g, (leptonFlavors P H).coeff g • K M ((leptonFlavors P H).mass g)) =
        fun M => ∑ b, t b • nu (A b) (K M) := funext fun M => hmeas (K M)
    rw [e2, nu_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [nu_smul, smul_smul]
    rfl
  have h2 : loopBil (leptonFlavors P H) K =
      ∑ a, ∑ b, (t a * t b) • ((1 / 2 : ℝ) • (cross (A a) (A b) K + cross (A b) (A a) K)) := by
    have hs : loopBil (leptonFlavors P H) K = ∑ a, ∑ b, (t a * t b) • cross (A b) (A a) K := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
    have e : loopBil (leptonFlavors P H) K = (1 / 2 : ℝ) •
        (loopBil (leptonFlavors P H) K + loopBil (leptonFlavors P H) K) := by module
    rw [e]
    nth_rw 1 [h1]
    rw [hs, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    module
  rw [h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_three]
  by_cases hab : atomMass P H a = atomMass P H b
  · have hAab : A b = A a := by simp only [hA, hab]
    have l0 : setLam P H (a, b, 0) = 0 := by simp [setLam, hab]
    have l1 : setLam P H (a, b, 1) = t a * t b := by simp [setLam, hab, ht]
    have l2 : setLam P H (a, b, 2) = 0 := by simp [setLam, hab]
    have q1 : setQ P H (a, b, 1) = A a := rfl
    rw [l0, l1, l2, q1, hAab, loopBil_chainFlavors (A a)]
    module
  · set s := mixW P.m X (atomMass P H a) (atomMass P H b) with hs
    have hX : X ^ 2 ≠ P.m ^ 2 := auxX_sq_ne hB
    have haX := atomMass_sq_ne_auxX hB a
    have hbX := atomMass_sq_ne_auxX hB b
    have hab2 : atomMass P H a ^ 2 ≠ atomMass P H b ^ 2 :=
      sq_ne_sq_of_pos (hB.hm.trans (atomMass_gt hB a)) (hB.hm.trans (atomMass_gt hB b)) hab
    have hs0 : s ≠ 0 := mixW_ne_zero hX haX (atomMass_sq_ne_m hB b) hab2
    have hs1 : 1 - s ≠ 0 := one_sub_mixW_ne_zero hX haX (atomMass_sq_ne_m hB a) hab2 hbX
    have l0 : setLam P H (a, b, 0) = t a * t b / (2 * s * (1 - s)) := by
      simp [setLam, hab, ← hXdef, ← ht, ← hs]
    have l1 : setLam P H (a, b, 1) = t a * t b / (2 * s * (1 - s)) * -s ^ 2 := by
      simp [setLam, hab, ← hXdef, ← ht, ← hs]
    have l2 : setLam P H (a, b, 2) = t a * t b / (2 * s * (1 - s)) * -(1 - s) ^ 2 := by
      simp [setLam, hab, ← hXdef, ← ht, ← hs]
    have q0 : setQ P H (a, b, 0) = t1Set P (atomMass P H a) (atomMass P H b) := by
      simp [setQ, hab]
    have q1 : setQ P H (a, b, 1) = A a := rfl
    have q2 : setQ P H (a, b, 2) = A b := rfl
    have hmix := cross_mix (Q := t1Set P (atomMass P H a) (atomMass P H b)) (A := A a) (B := A b)
      (s := s) K (fun G => nu_mix P hX haX hbX hab2 G)
    rw [l0, l1, l2, q0, q1, q2, loopBil_chainFlavors (t1Set P (atomMass P H a) (atomMass P H b)),
      loopBil_chainFlavors (A a), loopBil_chainFlavors (A b), hmix]
    have hc : t a * t b / (2 * s * (1 - s)) * (s * (1 - s)) = t a * t b * (1 / 2) := by
      field_simp
    rw [smul_smul (t a * t b), ← hc]
    module

end Atoms

end QED.TotalProof.LeptonB

end
