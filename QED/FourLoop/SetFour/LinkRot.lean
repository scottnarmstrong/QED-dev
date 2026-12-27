/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetALinkIntVRot

/-!
# Families of three-loop integrands with rotatable energies

`Turn a e F` says that the integrands `F λ` of a family are restrictions of functions of complex
momenta which are holomorphic while the loop energies are multiplied by a complex number near the
positive real axis, and which decay there like `∏ c, (1 + |a c · ℓ|) ^ (-e c)`, uniformly in `λ`.

* `Turn.mul`, `Turn.add`, `Turn.sum`, `Turn.mono`: these families form an algebra, graded by the
  exponents.
* `Turn.line`: a polynomial in the momentum of one line, divided by regulated denominators.
* `Turn.side`: a regulated denominator at a multiple `r λ` of the momentum of a line, with a mass
  that depends on `λ`.
* `Turn.integrable`, `Turn.superpose`: under the basis criterion the energy-first integral exists,
  and it can be exchanged with a finite measure on the parameters `λ`.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.GradedProof.X0
open QED.Integration.ThreeLoop QED.TwoLoop.JointIntegralInvariance
open QED.TwoLoop (jointEnergyFirstIntegrable jointEnergyFirstIntegral)

/-- Three complex four-vectors. -/
abbrev CLoops := Fin 3 → Fin 4 → ℂ

variable {Λ : Type*} [MeasurableSpace Λ] {m : ℕ} {a : Fin m → Fin 3 → ℤ} {e e' : Fin m → ℕ}

/-! ### The majorant -/

section majF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem majF_pos (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ) (ℓ : Fin 3 → E) : 0 < majF a e ℓ :=
  Finset.prod_pos fun _ _ => inv_pos.mpr (pow_pos (nu_pos _) _)

theorem majF_add (a : Fin m → Fin 3 → ℤ) (e e' : Fin m → ℕ) (ℓ : Fin 3 → E) :
    majF a (e + e') ℓ = majF a e ℓ * majF a e' ℓ := by
  simp only [majF, ← Finset.prod_mul_distrib, Pi.add_apply, pow_add, mul_inv]

theorem majF_anti (a : Fin m → Fin 3 → ℤ) (h : e ≤ e') (ℓ : Fin 3 → E) :
    majF a e' ℓ ≤ majF a e ℓ :=
  Finset.prod_le_prod₀ (fun _ _ => (inv_pos.mpr (pow_pos (nu_pos _) _)).le) fun x _ =>
    inv_anti₀ (pow_pos (nu_pos _) _) (pow_le_pow_right₀ (one_le_nu _) (h x))

theorem majF_zero (a : Fin m → Fin 3 → ℤ) (ℓ : Fin 3 → E) : majF a 0 ℓ = 1 := by
  simp [majF]

theorem majF_single (a : Fin m → Fin 3 → ℤ) (c : Fin m) (n : ℕ) (ℓ : Fin 3 → E) :
    majF a (Pi.single c n) ℓ = (nu (linF (a c) ℓ) ^ n)⁻¹ := by
  classical
  unfold majF
  rw [Fintype.prod_eq_single c fun x hx => by simp [Pi.single_eq_of_ne hx], Pi.single_eq_same]

end majF

/-! ### The class of families -/

/-- A family with a complex extension `G` that is holomorphic on the rotated energies of
`rotRect h` and bounded there by the majorant with exponents `e`. -/
structure Turned (h : ℝ) (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ) (F : Λ → (Fin 3 → Fin 4 → ℝ) → ℂ)
    (G : Λ → CLoops → ℂ) : Prop where
  real : ∀ l ℓ, G l (fun s => cv (ℓ s)) = F l ℓ
  meas : Measurable fun x : Λ × CLoops => G x.1 x.2
  diff : ∀ l v τ, ∀ z ∈ rotRect h, DifferentiableAt ℂ (G l) (rl z τ v)
  rect : ∀ v, ∃ K, 0 ≤ K ∧ ∀ l, ∀ z ∈ rotRect h, ∀ τ, ‖G l (rl z τ v)‖ ≤ K * majF a e τ
  rot : ∀ s, 0 < s → s ≤ h → ∃ K, 0 ≤ K ∧ ∀ l (ℓ : Fin 3 → Fin 4 → ℝ),
    ‖G l (rl (1 + s * I) (fun s => ℓ s 0) (fun s => Fin.tail (ℓ s)))‖ ≤ K * majF a e ℓ

/-- The families whose loop energies can be rotated by a small angle, with decay exponents `e`. -/
def Turn (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ) (F : Λ → (Fin 3 → Fin 4 → ℝ) → ℂ) : Prop :=
  ∃ h, 0 < h ∧ h ≤ 1 ∧ ∃ G, Turned h a e F G

theorem rotRect_mono {h h' : ℝ} (hh : h ≤ h') : rotRect h ⊆ rotRect h' :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hh⟩

variable {F F' : Λ → (Fin 3 → Fin 4 → ℝ) → ℂ}

theorem Turned.shrink {h h' : ℝ} (hh : h ≤ h') {G : Λ → CLoops → ℂ} (H : Turned h' a e F G) :
    Turned h a e F G where
  real := H.real
  meas := H.meas
  diff l v τ z hz := H.diff l v τ z (rotRect_mono hh hz)
  rect v := (H.rect v).imp fun _ hK => ⟨hK.1, fun l z hz => hK.2 l z (rotRect_mono hh hz)⟩
  rot s hs hsh := H.rot s hs (hsh.trans hh)

theorem Turn.mono (h : Turn a e' F) (he : e ≤ e') : Turn a e F := by
  obtain ⟨h, h0, h1, G, H⟩ := h
  refine ⟨h, h0, h1, G, H.real, H.meas, H.diff, fun v => ?_, fun s hs hsh => ?_⟩
  · obtain ⟨K, hK, hb⟩ := H.rect v
    exact ⟨K, hK, fun l z hz τ => (hb l z hz τ).trans
      (mul_le_mul_of_nonneg_left (majF_anti a he τ) hK)⟩
  · obtain ⟨K, hK, hb⟩ := H.rot s hs hsh
    exact ⟨K, hK, fun l ℓ => (hb l ℓ).trans (mul_le_mul_of_nonneg_left (majF_anti a he ℓ) hK)⟩

theorem Turn.mul (h : Turn a e F) (h' : Turn a e' F') :
    Turn a (e + e') fun l ℓ => F l ℓ * F' l ℓ := by
  obtain ⟨h₁, h0, h1, G, H⟩ := h
  obtain ⟨h₂, h0', h1', G', H'⟩ := h'
  replace H := H.shrink (min_le_left h₁ h₂)
  replace H' := H'.shrink (min_le_right h₁ h₂)
  have key {x y K K' p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ K * p) (h' : y ≤ K' * q) :
      x * y ≤ K * K' * (p * q) :=
    (mul_le_mul h h' hy (hx.trans h)).trans_eq (by ring)
  refine ⟨min h₁ h₂, lt_min h0 h0', (min_le_left _ _).trans h1, fun l w => G l w * G' l w,
    fun l ℓ => by rw [H.real, H'.real], H.meas.mul H'.meas,
    fun l v τ z hz => (H.diff l v τ z hz).mul (H'.diff l v τ z hz), fun v => ?_,
    fun s hs hsh => ?_⟩
  · obtain ⟨K, hK, hb⟩ := H.rect v
    obtain ⟨K', hK', hb'⟩ := H'.rect v
    refine ⟨K * K', mul_nonneg hK hK', fun l z hz τ => ?_⟩
    rw [norm_mul, majF_add]
    exact key (norm_nonneg _) (norm_nonneg _) (hb l z hz τ) (hb' l z hz τ)
  · obtain ⟨K, hK, hb⟩ := H.rot s hs hsh
    obtain ⟨K', hK', hb'⟩ := H'.rot s hs hsh
    refine ⟨K * K', mul_nonneg hK hK', fun l ℓ => ?_⟩
    rw [norm_mul, majF_add]
    exact key (norm_nonneg _) (norm_nonneg _) (hb l ℓ) (hb' l ℓ)

theorem Turn.add (h : Turn a e F) (h' : Turn a e F') : Turn a e fun l ℓ => F l ℓ + F' l ℓ := by
  obtain ⟨h₁, h0, h1, G, H⟩ := h
  obtain ⟨h₂, h0', h1', G', H'⟩ := h'
  replace H := H.shrink (min_le_left h₁ h₂)
  replace H' := H'.shrink (min_le_right h₁ h₂)
  refine ⟨min h₁ h₂, lt_min h0 h0', (min_le_left _ _).trans h1, fun l w => G l w + G' l w,
    fun l ℓ => by rw [H.real, H'.real], H.meas.add H'.meas,
    fun l v τ z hz => (H.diff l v τ z hz).add (H'.diff l v τ z hz), fun v => ?_,
    fun s hs hsh => ?_⟩
  · obtain ⟨K, hK, hb⟩ := H.rect v
    obtain ⟨K', hK', hb'⟩ := H'.rect v
    exact ⟨K + K', add_nonneg hK hK', fun l z hz τ => ((norm_add_le _ _).trans
      (add_le_add (hb l z hz τ) (hb' l z hz τ))).trans_eq (add_mul _ _ _).symm⟩
  · obtain ⟨K, hK, hb⟩ := H.rot s hs hsh
    obtain ⟨K', hK', hb'⟩ := H'.rot s hs hsh
    exact ⟨K + K', add_nonneg hK hK', fun l ℓ => ((norm_add_le _ _).trans
      (add_le_add (hb l ℓ) (hb' l ℓ))).trans_eq (add_mul _ _ _).symm⟩

/-- A bounded measurable weight. -/
theorem Turn.weight {w : Λ → ℂ} (hw : Measurable w) {B : ℝ} (hB : ∀ l, ‖w l‖ ≤ B) :
    Turn a 0 fun l _ => w l := by
  refine ⟨1, one_pos, le_rfl, fun l _ => w l, fun _ _ => rfl, hw.comp measurable_fst,
    fun _ _ _ _ _ => differentiableAt_const _, fun v => ?_, fun s _ _ => ?_⟩ <;>
  · refine ⟨max B 0, le_max_right _ _, ?_⟩
    intros
    rw [majF_zero, mul_one]
    exact (hB _).trans (le_max_left _ _)

theorem Turn.const (z : ℂ) : Turn a 0 fun (_ : Λ) _ => z :=
  Turn.weight measurable_const fun _ => le_rfl

theorem Turn.const_mul (z : ℂ) (h : Turn a e F) : Turn a e fun l ℓ => z * F l ℓ := by
  simpa using (Turn.const (Λ := Λ) (a := a) z).mul h

theorem Turn.zero : Turn a e fun (_ : Λ) _ => 0 := by
  obtain ⟨h, h0, h1, G, H⟩ := Turn.const (Λ := Λ) (a := a) 0
  refine ⟨h, h0, h1, fun _ _ => 0, fun _ _ => rfl, measurable_const,
    fun _ _ _ _ _ => differentiableAt_const _, fun v => ⟨0, le_rfl, ?_⟩,
    fun s _ _ => ⟨0, le_rfl, ?_⟩⟩ <;> simp

theorem Turn.sum {ι : Type*} (s : Finset ι) {F : ι → Λ → (Fin 3 → Fin 4 → ℝ) → ℂ}
    (h : ∀ i ∈ s, Turn a e (F i)) : Turn a e fun l ℓ => ∑ i ∈ s, F i l ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Turn.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Turn.prod {ι : Type*} (s : Finset ι) {F : ι → Λ → (Fin 3 → Fin 4 → ℝ) → ℂ}
    {e : ι → Fin m → ℕ} (h : ∀ i ∈ s, Turn a (e i) (F i)) :
    Turn a (∑ i ∈ s, e i) fun l ℓ => ∏ i ∈ s, F i l ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Turn.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Lines -/

theorem small_angle (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ y, 0 ≤ y → y ≤ h → y * x ^ 2 ≤ ε / 4 := by
  refine ⟨min 1 (ε / (4 * (1 + x ^ 2))), lt_min one_pos (by positivity), min_le_left _ _,
    fun y hy h => ?_⟩
  calc y * x ^ 2 ≤ (ε / (4 * (1 + x ^ 2))) * (1 + x ^ 2) :=
        mul_le_mul (h.trans (min_le_right _ _)) (by linarith) (sq_nonneg _) (by positivity)
    _ = ε / 4 := by field_simp

theorem measurable_dProdC (ε : ℝ) (ms : List ℝ) : Measurable (dProdC ε ms) := by
  induction ms with
  | nil =>
    have e : dProdC ε [] = fun _ => 1 := by funext w; simp [dProdC]
    rw [e]
    exact measurable_const
  | cons M ms ih =>
    have e : dProdC ε (M :: ms) = fun w => (denC M ε w)⁻¹ * dProdC ε ms w := by
      funext w; simp [dProdC]
    rw [e]
    exact ((differentiable_denC M ε).continuous.measurable.inv).mul ih

/-- A polynomial in the momentum of a line of the class `c`, divided by regulated denominators. -/
theorem Turn.line {d : ℕ} {N : (Fin 4 → ℝ) → ℂ} (hN : AffPoly d N) (ms : List ℝ)
    (hd : d ≤ 2 * ms.length) {r : Fin 3 → ℤ} {c : Fin m} (hr : r = a c ∨ r = -a c)
    (q : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Turn a (Pi.single c (2 * ms.length - d)) fun (_ : Λ) ℓ =>
      N (rowMom3 r q ℓ) * dProd ε ms (rowMom3 r q ℓ) := by
  obtain ⟨Nc, hNr, hNd, C, hC, hNb⟩ := AffPoly.exists_cx hN
  obtain ⟨h, h0, h1, hq⟩ := small_angle (q 0) hε
  have hfac (z τ v) : lc r q (rl z τ v) =
      mk (z * ((∑ s, (r s : ℝ) * τ s : ℝ) : ℂ) + ((q 0 : ℝ) : ℂ))
        (∑ s, (r s : ℝ) • v s + Fin.tail q) := lc_rl _ _ _ _ _
  have hnu {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : Fin 3 → E) :
      nu (linF (a c) ℓ) = nu (linF r ℓ) := by
    rcases hr with rfl | rfl
    · rfl
    · simp [nu, linF_neg]
  refine ⟨h, h0, h1, fun _ w => Nc (lc r q w) * dProdC ε ms (lc r q w), fun _ ℓ => by
    rw [lc_cv, hNr, dProdC_cv], ?_, fun _ v τ z hz => ?_, fun v => ?_, fun s hs hsh => ?_⟩
  · have hl : Measurable fun x : Λ × CLoops => lc r q x.2 :=
      (differentiable_lc r q).continuous.measurable.comp measurable_snd
    have hp : Measurable (dProdC ε ms) := by
      exact measurable_dProdC ε ms
    exact (hNd.continuous.measurable.comp hl).mul (hp.comp hl)
  · have hw := differentiable_lc r q (rl z τ v)
    refine ((hNd _).comp _ hw).mul ((differentiableAt_dProdC ε ms fun M => ?_).comp _ hw)
    rw [hfac]
    exact nz_rect hz hε (hq h h0.le le_rfl) _ _ rfl M
  · obtain ⟨K, hK, hb⟩ := norm_factor_rect hC hNb ms hd h1 hε (hq h h0.le le_rfl)
      (∑ s, (r s : ℝ) • v s + Fin.tail q)
    refine ⟨K, hK, fun _ z hz τ => ?_⟩
    rw [hfac, majF_single, hnu]
    refine (hb z hz _).trans (le_of_eq ?_)
    simp only [nu, linF_real, Real.norm_eq_abs]
  · obtain ⟨K, hK, hb⟩ := norm_factor_rot hC hNb ms hd hs (hsh.trans h1) hε (hq s hs.le hsh)
      (Fin.tail q)
    refine ⟨K, hK, fun _ ℓ => ?_⟩
    rw [hfac, majF_single, hnu]
    refine (hb _ (∑ s, (r s : ℝ) • Fin.tail (ℓ s))).trans (le_of_eq ?_)
    simp only [nu, linF_cons]

/-- **A side line**: a regulated denominator at the momentum `r λ` times the momentum of a line,
with the mass `M λ`. It is bounded, uniformly in `λ`. -/
theorem Turn.side {r M : Λ → ℝ} (hr : Measurable r) (hM : Measurable M) (hr1 : ∀ l, |r l| ≤ 1)
    {B : ℝ} (hB : ∀ l, |M l| ≤ B) (b : Fin 3 → ℤ) (q : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Turn a 0 fun l ℓ => (((r l ^ 2 * Minkowski.dot (rowMom3 b q ℓ) (rowMom3 b q ℓ) +
      M l ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹ := by
  obtain ⟨h, h0, h1, hq⟩ := small_angle (q 0) hε
  have hfac (z τ v) : lc b q (rl z τ v) =
      mk (z * ((∑ s, (b s : ℝ) * τ s : ℝ) : ℂ) + ((q 0 : ℝ) : ℂ))
        (∑ s, (b s : ℝ) • v s + Fin.tail q) := lc_rl _ _ _ _ _
  have hsc (l : Λ) (z τ v) : denC (M l) ε ((r l : ℂ) • lc b q (rl z τ v)) =
      denC (M l) ε (mk (z * ((r l * ∑ s, (b s : ℝ) * τ s : ℝ) : ℂ) + ((r l * q 0 : ℝ) : ℂ))
        (r l • (∑ s, (b s : ℝ) • v s + Fin.tail q))) := by
    rw [hfac]
    congr 1
    funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp only [Pi.smul_apply, mk_zero, smul_eq_mul]
      push_cast
      ring
    · simp [QED.ChainProof.RepsIntBB.mk]
  have hr2 (l : Λ) : r l ^ 2 ≤ 1 := by
    have := hr1 l
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  have hqs (l : Λ) (y : ℝ) (hy : 0 ≤ y) (hyh : y ≤ h) : y * (r l * q 0) ^ 2 ≤ ε / 4 := by
    refine le_trans ?_ (hq y hy hyh)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hr2 l)) hy
  refine ⟨h, h0, h1, fun l w => (denC (M l) ε ((r l : ℂ) • lc b q w))⁻¹, fun l ℓ => ?_, ?_,
    fun l v τ z hz => ?_, fun v => ?_, fun s hs hsh => ?_⟩
  · have e : (r l : ℂ) • lc b q (fun s => cv (ℓ s)) = cv (r l • rowMom3 b q ℓ) := by
      rw [lc_cv]
      funext μ
      simp [cv]
    rw [e, denC_cv]
    congr 4
    simp only [QED.Integration.TwoLoop.minkowski_dot_eq, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    ring
  · unfold denC
    have hl : Measurable fun x : Λ × CLoops => lc b q x.2 :=
      (differentiable_lc b q).continuous.measurable.comp measurable_snd
    have hr' : Measurable fun x : Λ × CLoops => (r x.1 : ℂ) :=
      measurable_ofReal.comp (hr.comp measurable_fst)
    have hM' : Measurable fun x : Λ × CLoops => (M x.1 : ℂ) :=
      measurable_ofReal.comp (hM.comp measurable_fst)
    have hd : Measurable fun w : Fin 4 → ℂ => dotC w w :=
      (differentiable_dotC).continuous.measurable
    exact (((hd.comp (hr'.smul hl)).add (hM'.pow_const 2)).sub measurable_const).inv
  · refine DifferentiableAt.inv ?_ ?_
    · exact ((differentiable_denC (M l) ε) _).comp _
        ((differentiable_lc b q _).const_smul (r l : ℂ))
    · rw [hsc]
      exact nz_rect hz hε (hqs l h h0.le le_rfl) _ (r l * ∑ s, (b s : ℝ) * τ s) rfl (M l)
  · set y := ∑ s, (b s : ℝ) • v s + Fin.tail q
    refine ⟨kRect (q 0) (sq3 y + B ^ 2) ε,
      (kRect_pos (add_nonneg (sq3_nonneg y) (sq_nonneg B)) hε).le, fun l z hz τ => ?_⟩
    rw [hsc, majF_zero, mul_one]
    have hY := add_nonneg (sq3_nonneg (r l • y)) (sq_nonneg (M l))
    refine (norm_inv_denC_rect hz hε (hqs l h h0.le le_rfl) (M l) (r l • y)
      (r l * ∑ s, (b s : ℝ) * τ s) rfl).trans ?_
    have h1t := sq_nonneg (r l * ∑ s, (b s : ℝ) * τ s)
    refine (div_le_self (kRect_pos hY hε).le (by linarith)).trans ?_
    have h3 : sq3 (r l • y) ≤ sq3 y := by
      have : sq3 (r l • y) = r l ^ 2 * sq3 y := by
        simp [sq3, mul_pow, Finset.mul_sum]
      rw [this]
      exact mul_le_of_le_one_left (sq3_nonneg y) (hr2 l)
    have h4 : (r l * q 0) ^ 2 ≤ q 0 ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (hr2 l)
    have h5 : M l ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB l) 2
    unfold kRect
    gcongr
  · refine ⟨3 * kRot s (q 0) ε, by have := kRot_pos (a := q 0) hs hε; positivity, fun l ℓ => ?_⟩
    rw [hsc, majF_zero, mul_one]
    refine (norm_inv_denC_rot hs hε (hqs l s hs.le hsh) (M l) _
      (r l * ∑ s, (b s : ℝ) * ℓ s 0) rfl).trans ?_
    have h1t := abs_nonneg (r l * ∑ s, (b s : ℝ) * ℓ s 0)
    have h2t := norm_nonneg (r l • (∑ s, (b s : ℝ) • Fin.tail (ℓ s) + Fin.tail q))
    refine (div_le_self (by have := kRot_pos (a := r l * q 0) hs hε; positivity)
      (one_le_pow₀ (by linarith))).trans ?_
    have h4 : (r l * q 0) ^ 2 ≤ q 0 ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (hr2 l)
    unfold kRot
    gcongr

/-! ### Integration -/

/-- The rotated integrand. -/
noncomputable def spun (s : ℝ) (G : CLoops → ℂ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  G (rl (1 + s * I) (fun s => ℓ s 0) (fun s => Fin.tail (ℓ s)))

theorem spun_join (s : ℝ) (G : CLoops → ℂ) (τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    spun s G (joinMomenta τ v) = G (rl (1 + s * I) τ v) := by
  simp [spun, joinMomenta]

theorem integral_join {K : (Fin 3 → Fin 4 → ℝ) → ℂ} (hK : Integrable K) :
    ∫ v : Fin 3 → Fin 3 → ℝ, ∫ τ, K (joinMomenta τ v) = ∫ ℓ, K ℓ := by
  have h2 := (measurePreserving_join.integrable_comp hK.aestronglyMeasurable).mpr hK
  rw [← measurePreserving_join.map_eq, integral_map measurePreserving_join.measurable.aemeasurable
    (by rw [measurePreserving_join.map_eq]; exact hK.aestronglyMeasurable)]
  exact (integral_prod _ h2).symm

theorem measurable_rl (z : ℂ) (v : Fin 3 → Fin 3 → ℝ) : Measurable fun τ => rl z τ v :=
  (continuous_rl_tau z v).measurable

section superpose

variable {G : Λ → CLoops → ℂ} {h s : ℝ}

theorem Turned.rotate (H : Turned h a e F G) (hh : 0 < h) (hc : BasisCrit a e 5) (hs : 0 < s)
    (hsh : s < h) (l : Λ) (v : Fin 3 → Fin 3 → ℝ) :
    ∫ τ, F l (joinMomenta τ v) = (1 + s * I) ^ 3 * ∫ τ, spun s (G l) (joinMomenta τ v) := by
  have hreal (τ : Fin 3 → ℝ) : F l (joinMomenta τ v) = G l (rl 1 τ v) := by
    rw [rl_one, ← H.real]
    rfl
  obtain ⟨K, _, hb⟩ := H.rect v
  simp only [hreal, spun_join]
  refine integral_eq_rotate (f := fun z τ => G l (rl z τ v))
    (fun z τ r _ => by simp only [rl_smul]) hh
    ((integrable_majF_real a e hc (by norm_num)).const_mul K) (hb l) (fun τ z hz =>
      DifferentiableAt.comp (g := G l) (f := fun w => rl w τ v) z (H.diff l v τ z hz)
        (differentiableAt_rl τ v z)) (fun z _ => ?_) hs hsh
  exact ((H.meas.comp (measurable_const.prodMk (measurable_rl z v))).aestronglyMeasurable)

theorem Turned.spun_meas (H : Turned h a e F G) (s : ℝ) :
    Measurable fun x : Λ × (Fin 3 → Fin 4 → ℝ) => spun s (G x.1) x.2 :=
  H.meas.comp (measurable_fst.prodMk ((continuous_rl _).measurable.comp measurable_snd))

theorem Turned.spun_integrable (H : Turned h a e F G) (hc : BasisCrit a e 5) (hs : 0 < s)
    (hsh : s < h) (ν : Measure Λ) [IsFiniteMeasure ν] :
    Integrable (fun x : Λ × (Fin 3 → Fin 4 → ℝ) => spun s (G x.1) x.2) (ν.prod volume) := by
  obtain ⟨K, _, hb⟩ := H.rot s hs hsh.le
  exact (((integrable_majF_four a e hc).const_mul K).comp_snd ν).mono'
    (H.spun_meas s).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hb x.1 x.2)

/-- **Superposition.** For a finite measure `ν` on the parameters, the integral of the family over
the parameters has an energy-first integral, which is the integral of the energy-first integrals. -/
theorem Turn.superpose (H : Turn a e F) (hc : BasisCrit a e 5) (ν : Measure Λ)
    [IsFiniteMeasure ν] :
    jointEnergyFirstIntegrable 3 (fun ℓ => ∫ l, F l ℓ ∂ν) ∧
    Integrable (fun l => jointEnergyFirstIntegral 3 (F l)) ν ∧
    jointEnergyFirstIntegral 3 (fun ℓ => ∫ l, F l ℓ ∂ν) =
      ∫ l, jointEnergyFirstIntegral 3 (F l) ∂ν := by
  obtain ⟨h, h0, h1, G, H⟩ := H
  set s := h / 2
  have hs : 0 < s := by positivity
  have hsh : s < h := by simp only [s]; linarith
  set c : ℂ := (1 + s * I) ^ 3
  have hi := H.spun_integrable hc hs hsh ν
  have hreal (l τ v) : F l (joinMomenta τ v) = G l (rl 1 τ v) := by
    rw [rl_one, ← H.real]
    rfl
  have fam (z : ℂ) (hz : z ∈ rotRect h) (v : Fin 3 → Fin 3 → ℝ) :
      Integrable (fun x : Λ × (Fin 3 → ℝ) => G x.1 (rl z x.2 v)) (ν.prod volume) := by
    obtain ⟨K, _, hb⟩ := H.rect v
    refine (((integrable_majF_real a e hc (by norm_num)).const_mul K).comp_snd ν).mono'
      (H.meas.comp (measurable_fst.prodMk
        ((measurable_rl z v).comp measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hb x.1 z hz x.2)
  have one := one_mem_rotRect h0.le
  have hz := one_add_mem_rotRect hs.le hsh.le
  set S : (Fin 3 → Fin 4 → ℝ) → ℂ := fun ℓ => ∫ l, spun s (G l) ℓ ∂ν
  have hS : Integrable S := hi.integral_prod_right
  have stage (v : Fin 3 → Fin 3 → ℝ) : ∫ τ, ∫ l, F l (joinMomenta τ v) ∂ν =
      c * ∫ τ, S (joinMomenta τ v) := by
    simp only [hreal, S, spun_join]
    rw [← integral_integral_swap (f := fun l τ => G l (rl 1 τ v)) (fam 1 one v),
      ← integral_integral_swap (f := fun l τ => G l (rl (1 + s * I) τ v)) (fam _ hz v),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
    have := H.rotate h0 hc hs hsh l v
    simpa only [hreal, spun_join] using this
  have single (l : Λ) (hl : Integrable (spun s (G l))) :
      jointEnergyFirstIntegral 3 (F l) = c * ∫ ℓ, spun s (G l) ℓ := by
    change ∫ v, ∫ τ, F l (joinMomenta τ v) = _
    simp only [H.rotate h0 hc hs hsh l]
    rw [integral_const_mul, integral_join hl]
  have hl (l : Λ) : Integrable (spun s (G l)) := by
    obtain ⟨K, _, hb⟩ := H.rot s hs hsh.le
    exact ((integrable_majF_four a e hc).const_mul K).mono'
      ((H.spun_meas s).comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb l))
  have hJ : (fun l => jointEnergyFirstIntegral 3 (F l)) = fun l => c * ∫ ℓ, spun s (G l) ℓ :=
    funext fun l => single l (hl l)
  refine ⟨⟨fun v => ?_, ?_⟩, ?_, ?_⟩
  · have := (fam 1 one v).integral_prod_right
    simp only [← hreal] at this
    exact this
  · have := (integrable_integral_join hS).const_mul c
    simp only [← stage] at this
    exact this
  · rw [hJ]
    exact hi.integral_prod_left.const_mul c
  · rw [hJ]
    change ∫ v, ∫ τ, ∫ l, F l (joinMomenta τ v) ∂ν = _
    simp only [stage]
    rw [integral_const_mul, integral_const_mul, integral_join hS]
    exact congrArg _ (integral_integral_swap (f := fun l ℓ => spun s (G l) ℓ) hi).symm

end superpose

/-- A family with the basis criterion has an energy-first integral at each parameter. -/
theorem Turn.integrable (H : Turn a e F) (hc : BasisCrit a e 5) (l : Λ) :
    jointEnergyFirstIntegrable 3 (F l) := by
  obtain ⟨h, h0, h1, G, H⟩ := H
  obtain ⟨K, hK, hb⟩ := H.rot (h / 2) (by positivity) (by linarith)
  have e1 : F l = fun ℓ => G l fun s => cv (ℓ s) := funext fun ℓ => (H.real l ℓ).symm
  rw [e1]
  refine jef_of_rot (G l) h0 (s := h / 2) (by positivity) (by linarith) (H.diff l)
    (integrable_majF_real a e hc (by norm_num))
    (fun v => (H.rect v).imp fun _ hK => hK.2 l) ((integrable_majF_four a e hc).const_mul K) (hb l)

end QED.FourLoop.Link

end
