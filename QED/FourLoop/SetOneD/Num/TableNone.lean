/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableInsert
public import QED.FourLoop.SetOneD.InnerWords
import QED.FourLoop.SetOneD.InnerClasses
import QED.FourLoop.SetOneD.InnerFubini
import QED.FourLoop.SetOneD.TraceMassRows
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The loops without photon in dimension four

The integrals over the parameters of the electron lines of a loop without photon and with one or
two mass insertions are written as integrals over one variable, the fraction of the lines that
carry the external momentum.

* `insertionsAtFour`: in dimension four these loops are the elementary integrals `insertOne` and
  `insertTwo`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.FourLoop.QuenchedLoop.Electron
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-! ### The total parameter and the fraction -/

/-- The map `(T, x) ↦ (T x, T (1 - x))`. -/
def turnMap (q : ℝ × ℝ) : ℝ × ℝ := (q.1 * q.2, q.1 * (1 - q.2))

/-- The derivative of `turnMap`. -/
def turnDeriv (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (q.1 • (-ContinuousLinearMap.snd ℝ ℝ ℝ) + (1 - q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem turnMap_deriv (q : ℝ × ℝ) : HasFDerivAt turnMap (turnDeriv q) q := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := q) (E := ℝ) (F := ℝ)
  have hw := hasFDerivAt_snd (𝕜 := ℝ) (p := q) (E := ℝ) (F := ℝ)
  exact (hx.mul hw).prodMk (hx.mul (hw.const_sub 1))

theorem turnDeriv_det (q : ℝ × ℝ) : (turnDeriv q).det = -q.1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, turnDeriv]
  ring

theorem turnMap_inj : InjOn turnMap (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
  rintro ⟨T, x⟩ hq ⟨T', x'⟩ - h
  simp only [turnMap, Prod.mk.injEq] at h
  have hT : (0 : ℝ) < T := hq.1
  have e : T = T' := by linarith [h.1, h.2]
  subst e
  exact Prod.ext rfl (mul_left_cancel₀ hT.ne' h.1)

theorem turnMap_image :
    turnMap '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨T, x⟩, ⟨hT, hx⟩, h⟩
    simp only [turnMap, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ mul_pos hT hx.1, h.2 ▸ mul_pos hT (sub_pos.2 hx.2)⟩
  · rintro ⟨ha, hb⟩
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    refine ⟨(a + b, a / (a + b)), ⟨add_pos ha hb, div_pos ha (add_pos ha hb), ?_⟩, ?_⟩
    · rw [div_lt_one (add_pos ha hb)]
      linarith
    · have : a + b ≠ 0 := (add_pos ha hb).ne'
      simp only [turnMap, Prod.mk.injEq]
      constructor <;> field_simp
      ring

/-- **Two lines**: the integral over the parameters of the line with and of the line without the
external momentum. -/
theorem two_lines {f : (Fin 2 → ℝ) → ℝ} {c : TurnCoeff} (hc : c.Cont) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ T, 0 < T → ∀ x ∈ Ioo (0 : ℝ) 1, T * f ![T * x, T * (1 - x)] = turnDens c z T x) :
    IntegrableOn f (posT 2) ∧ ∫ β in posT 2, f β = ∫ x in (0 : ℝ)..1, turnValue c z x := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hd : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivWithinAt turnMap (turnDeriv q) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) q :=
    fun q _ => (turnMap_deriv q).hasFDerivWithinAt
  set g : ℝ × ℝ → ℝ := fun p => f ![p.1, p.2] with hg
  have hpt : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      |(turnDeriv q).det| • g (turnMap q) = turnDens c z q.1 q.2 := fun q hq => by
    have hT : 0 < q.1 := hq.1
    rw [turnDeriv_det, abs_neg, abs_of_pos hT, smul_eq_mul]
    exact h _ hT _ hq.2
  have hi := turn_integrable hc hz
  have he := turn_double hc hz
  rw [Measure.prod_restrict] at hi he
  have i1 : IntegrableOn g (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rw [← turnMap_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd
      turnMap_inj]
    exact IntegrableOn.congr_fun hi (fun q hq => (hpt q hq).symm) hS
  have i2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p = ∫ x in (0 : ℝ)..1, turnValue c z x := by
    rw [← turnMap_image, integral_image_eq_integral_abs_det_fderiv_smul volume hS hd turnMap_inj,
      setIntegral_congr_fun hS hpt]
    exact he
  have mp := volume_preserving_finTwoArrow ℝ
  have e1 : posT 2 = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext β
    exact Fin.forall_fin_two
  have e2 : f = g ∘ MeasurableEquiv.finTwoArrow := by
    funext β
    simp only [hg, Function.comp]
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · rw [e1, e2]
    exact (mp.integrableOn_comp_preimage MeasurableEquiv.finTwoArrow.measurableEmbedding).2 i1
  · rw [← i2, e1]
    conv_lhs => rw [e2]
    exact mp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding g _

/-! ### Merged lines -/

/-- Three lines, one with the external momentum. -/
theorem merge_one {F : (Fin 2 → ℝ) → ℝ} (h : IntegrableOn (fun β => β 1 * F β) (posT 2)) :
    ∫ α in posT 3, F ![α 0, α 1 + α 2] = ∫ β in posT 2, β 1 * F β := by
  rw [← (merged_weight (j := 1) h 2).2]
  refine setIntegral_congr_fun (measurableSet_posT 3) fun α _ => ?_
  congr 1
  funext i
  fin_cases i <;> simp [merged]
  rfl

/-- Four lines, the first two with the external momentum. -/
theorem merge_mid {F : (Fin 2 → ℝ) → ℝ} (h : IntegrableOn (fun β => β 0 * (β 1 * F β)) (posT 2)) :
    ∫ α in posT 4, F ![α 0 + α 1, α 2 + α 3] = ∫ β in posT 2, β 0 * (β 1 * F β) := by
  obtain ⟨h1, h2⟩ := merged_weight (j := 0) h 1
  have e (α : Fin 3 → ℝ) : merged 1 0 α = ![α 0 + α 1, α 2] := by
    funext i
    fin_cases i <;> simp [merged]
  simp only [e, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
  obtain ⟨-, h3⟩ := merged_weight (j := 2) (f := fun α : Fin 3 → ℝ => F ![α 0 + α 1, α 2]) h1 3
  rw [← h2, ← h3]
  refine setIntegral_congr_fun (measurableSet_posT 4) fun α _ => ?_
  congr 1
  funext i
  fin_cases i <;> simp [merged] <;> rfl

/-- Four lines, the first with the external momentum. -/
theorem merge_end {F : (Fin 2 → ℝ) → ℝ}
    (h : IntegrableOn (fun β => β 1 * (β 1 * F β)) (posT 2)) :
    ∫ α in posT 4, F ![α 0, α 1 + (α 2 + α 3)] = 1 / 2 * ∫ β in posT 2, β 1 * (β 1 * F β) := by
  obtain ⟨h1, h2⟩ := merged_weight (j := 1) h 2
  have e (α : Fin 3 → ℝ) : merged 2 1 α = ![α 0, α 1 + α 2] := by
    funext i
    fin_cases i <;> simp [merged]
    rfl
  simp only [e, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
  have hw (k : Fin 3) (hk : k = 1 ∨ k = 2) :
      IntegrableOn (fun α : Fin 3 → ℝ => α k * F ![α 0, α 1 + α 2]) (posT 3) := by
    have hm : Measurable fun α : Fin 3 → ℝ => α k / (α 1 + α 2) := by fun_prop
    refine (h1.bdd_mul (c := 1) hm.aestronglyMeasurable ?_).congr ?_
    · filter_upwards [ae_restrict_mem (measurableSet_posT 3)] with α hα
      have a1 := hα 1
      have a2 := hα 2
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (hα k) (add_pos a1 a2)),
        div_le_one (add_pos a1 a2)]
      rcases hk with rfl | rfl <;> linarith
    · filter_upwards [ae_restrict_mem (measurableSet_posT 3)] with α hα
      have a1 := hα 1
      have a2 := hα 2
      field_simp
  have sw : ∫ α in posT 3, α 1 * F ![α 0, α 1 + α 2] =
      ∫ α in posT 3, α 2 * F ![α 0, α 1 + α 2] := by
    have mp := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 1 2)
    have hp : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 1 2)) ⁻¹' posT 3 =
        posT 3 := by
      ext α
      constructor
      · intro h i
        have := h (Equiv.swap 1 2 i)
        rwa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] at this
      · intro h i
        obtain ⟨j, rfl⟩ := (Equiv.swap (1 : Fin 3) 2).surjective i
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
        exact h j
    have hs := mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun α : Fin 3 → ℝ => α 1 * F ![α 0, α 1 + α 2]) (posT 3)
    rw [hp] at hs
    rw [← hs]
    refine setIntegral_congr_fun (measurableSet_posT 3) fun α _ => ?_
    have v (j : Fin 3) := Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) (Equiv.swap 1 2) α j
    have v0 := v 0
    have v1 := v 2
    have v2 := v 1
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at v0
    rw [Equiv.swap_apply_right] at v1
    rw [Equiv.swap_apply_left] at v2
    simp only [MeasurableEquiv.coe_piCongrLeft, v0, v1, v2]
    rw [add_comm (α 2)]
  have two : ∫ α in posT 3, (α 1 + α 2) * F ![α 0, α 1 + α 2] =
      2 * ∫ α in posT 3, α 2 * F ![α 0, α 1 + α 2] := by
    rw [two_mul]
    nth_rewrite 1 [← sw]
    rw [← integral_add (hw 1 (.inl rfl)) (hw 2 (.inr rfl))]
    simp only [add_mul]
  rw [← h2, two]
  obtain ⟨-, h3⟩ := merged_weight (j := 2) (f := fun α : Fin 3 → ℝ => F ![α 0, α 1 + α 2])
    (hw 2 (.inr rfl)) 3
  rw [← h3, ← mul_assoc]
  norm_num
  refine setIntegral_congr_fun (measurableSet_posT 4) fun α _ => ?_
  congr 1
  funext i
  fin_cases i <;> simp [merged]
  rfl

/-! ### The words without photon -/

/-- The density of a loop without photon, from its coefficients as functions of the inverse `i` of
the total parameter and of the fraction `x`. -/
def noneDens (q : ℝ → ℝ → Fin 4 → ℝ) (z : ℝ) (β : Fin 2 → ℝ) : ℝ :=
  let i := (β 0 + β 1)⁻¹
  expRest (β 0 - β 0 ^ 2 / (β 0 + β 1))
    (fun k => i ^ 2 * Real.exp (-(β 0 + β 1)) * q i (β 0 * i) k) z

/-- The coefficients of the loop with one insertion. -/
def noneOne (_ x : ℝ) : Fin 4 → ℝ := ![4, -4 * x, 0, 0]

/-- The coefficients of the loop with two insertions after the external vertex. -/
def noneEnd (i x : ℝ) : Fin 4 → ℝ :=
  ![4 - 12 * i - 12 * i ^ 2, -6 * x * (x + 1) - 6 * x * (2 * x - 1) * i, 2 * x ^ 3 * (1 - x), 0]

/-- The coefficients of the loop with the external vertex between the two insertions. -/
def noneMid (i x : ℝ) : Fin 4 → ℝ :=
  ![4 + 24 * i ^ 2, -4 + (24 * x ^ 2 - 24 * x + 8) * i, 4 * x ^ 2 * (1 - x) ^ 2, 0]

/-- The external vertex in a word without photon. -/
abbrev bareLeg : Letter 0 := .leg

/-- The mass insertion in a word without photon. -/
abbrev bareMass : Letter 0 := .mass

private theorem massSum_congr {l : List (Letter 0)} {F G : List (Fin 9 × Fin 9) → ℝ}
    (h : ∀ q ∈ massTable l, F q.2 = G q.2) : massSum l F = massSum l G := by
  unfold massSum
  congr 1
  exact List.map_congr_left fun q hq => by rw [h q hq]

/-- The density of a word, in the total parameter and the fraction. -/
private theorem word_dens {r : ℕ} (hr : r = 1 ∨ r = 2) {l : List (Letter 0)}
    (hl : l ∈ loopWords 0 r) {q : ℝ → ℝ → Fin 4 → ℝ} {z : ℝ} (α : Fin (r + 2) → ℝ)
    {β : Fin 2 → ℝ} (ht : total α = β 0 + β 1)
    (hm : r + 2 ≤ 6) (hc : Electron.carried l α hm = β 0)
    (h : ∀ i k, massSum l (fun P => pairCoeff (fun _ _ => i * (1 / 2))
      (fun j => carry l j - β 0 * i) P k) = q i (β 0 * i) k) :
    expRest (massRate l ![] α) (massCoeff l ![] α) z = noneDens q z β := by
  rw [noneDens, rate_bare l α hm, hc, ht]
  congr 1
  funext k
  rw [← h]
  simp only [massCoeff, gU_bare l α hm, ht]
  rw [show ∑ i, α i = β 0 + β 1 from ht]
  congr 1
  refine massSum_congr fun p hp => ?_
  rw [coeff_bare l hm α (bare_rows hr hl p hp), ht]
  congr 1
  funext j
  rw [bareMean, hc, ht, div_eq_mul_inv]

private theorem table_one : massTable [bareLeg, bareMass] =
    [(4, []), (2, [(0, 1)]), (2, [(0, 2)]), (-4, [(1, 2)])] := by
  decide +kernel

private theorem table_end : massTable [bareLeg, bareMass, bareMass] =
    [(4, []), (2, [(0, 1)]), (2, [(0, 2)]), (2, [(0, 3)]), (-4, [(1, 2)]), (-4, [(1, 3)]),
      (-4, [(2, 3)]), (-2, [(0, 1), (2, 3)]), (2, [(0, 2), (1, 3)]), (-2, [(0, 3), (1, 2)])] := by
  decide +kernel

private theorem table_mid : massTable [bareMass, bareLeg, bareMass] =
    [(4, []), (-4, [(0, 1)]), (2, [(0, 2)]), (2, [(0, 3)]), (2, [(1, 2)]), (2, [(1, 3)]),
      (-4, [(2, 3)]), (4, [(0, 1), (2, 3)]), (0, [(0, 2), (1, 3)]), (0, [(0, 3), (1, 2)])] := by
  decide +kernel

private theorem carry_eq (l : List (Letter 0)) (v : Fin 4 → ℤ) (i : Fin 4)
    (h : ∀ i : Fin 4, massExt l (Fin.castLE (by norm_num) i) = v i) :
    carry l (Fin.castLE (by norm_num) i) = v i := by
  rw [carry, h]

private theorem carry_end (l : List (Letter 0))
    (hl : l = [bareLeg, bareMass] ∨ l = [bareLeg, bareMass, bareMass]) :
    carry l 0 = 1 ∧ carry l 1 = 0 ∧ carry l 2 = 0 ∧ carry l 3 = 0 := by
  have h : ∀ i : Fin 4, massExt l (Fin.castLE (by norm_num) i) = ![1, 0, 0, 0] i := by
    rcases hl with rfl | rfl <;> decide +kernel
  have e := fun i => carry_eq l _ i h
  exact ⟨by simpa using e 0, by simpa using e 1, by simpa using e 2, by simpa using e 3⟩

private theorem carry_mid : carry [bareMass, bareLeg, bareMass] 0 = 1 ∧
    carry [bareMass, bareLeg, bareMass] 1 = 1 ∧
    carry [bareMass, bareLeg, bareMass] 2 = 0 ∧ carry [bareMass, bareLeg, bareMass] 3 = 0 := by
  have h : ∀ i : Fin 4, massExt [bareMass, bareLeg, bareMass] (Fin.castLE (by norm_num) i) =
      ![1, 1, 0, 0] i := by
    decide +kernel
  have e := fun i => carry_eq _ _ i h
  exact ⟨by simpa using e 0, by simpa using e 1, by simpa using e 2, by simpa using e 3⟩

private theorem dens_one (z : ℝ) (α : Fin 3 → ℝ) :
    expRest (massRate [bareLeg, bareMass] ![] α) (massCoeff [bareLeg, bareMass] ![] α) z =
      noneDens noneOne z ![α 0, α 1 + α 2] := by
  obtain ⟨c0, c1, c2, -⟩ := carry_end _ (.inl rfl)
  refine word_dens (r := 1) (.inl rfl) (by decide +kernel) α ?_ (by norm_num) ?_ fun i k => ?_
  · change ∑ i : Fin 3, α i = _
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change ∑ i : Fin 3, α i * carry _ (Fin.castLE (by norm_num) i) = _
    rw [Fin.sum_univ_three]
    change α 0 * carry _ 0 + α 1 * carry _ 1 + α 2 * carry _ 2 = _
    rw [c0, c1, c2, Matrix.cons_val_zero]
    ring
  · simp only [massSum, table_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.cons_val_zero, noneOne]
    fin_cases k <;> simp [pairCoeff, c0, c1, c2] <;> ring

private theorem dens_end (z : ℝ) (α : Fin 4 → ℝ) :
    expRest (massRate [bareLeg, bareMass, bareMass] ![] α)
      (massCoeff [bareLeg, bareMass, bareMass] ![] α) z =
      noneDens noneEnd z ![α 0, α 1 + (α 2 + α 3)] := by
  obtain ⟨c0, c1, c2, c3⟩ := carry_end _ (.inr rfl)
  refine word_dens (r := 2) (.inr rfl) (by decide +kernel) α ?_ (by norm_num) ?_ fun i k => ?_
  · change ∑ i : Fin 4, α i = _
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change ∑ i : Fin 4, α i * carry _ (Fin.castLE (by norm_num) i) = _
    rw [Fin.sum_univ_four]
    change α 0 * carry _ 0 + α 1 * carry _ 1 + α 2 * carry _ 2 + α 3 * carry _ 3 = _
    rw [c0, c1, c2, c3, Matrix.cons_val_zero]
    ring
  · simp only [massSum, table_end, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.cons_val_zero, noneEnd]
    fin_cases k <;> simp [pairCoeff, linkFree, linkMean, c0, c1, c2, c3] <;> ring

private theorem dens_mid (z : ℝ) (α : Fin 4 → ℝ) :
    expRest (massRate [bareMass, bareLeg, bareMass] ![] α)
      (massCoeff [bareMass, bareLeg, bareMass] ![] α) z =
      noneDens noneMid z ![α 0 + α 1, α 2 + α 3] := by
  obtain ⟨c0, c1, c2, c3⟩ := carry_mid
  refine word_dens (r := 2) (.inr rfl) (by decide +kernel) α ?_ (by norm_num) ?_ fun i k => ?_
  · change ∑ i : Fin 4, α i = _
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change ∑ i : Fin 4, α i * carry _ (Fin.castLE (by norm_num) i) = _
    rw [Fin.sum_univ_four]
    change α 0 * carry _ 0 + α 1 * carry _ 1 + α 2 * carry _ 2 + α 3 * carry _ 3 = _
    rw [c0, c1, c2, c3, Matrix.cons_val_zero]
    ring
  · simp only [massSum, table_mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.cons_val_zero, noneMid]
    fin_cases k <;> simp [pairCoeff, linkFree, linkMean, c0, c1, c2, c3] <;> ring

/-! ### The integrals over the total parameter -/

/-- The density with one insertion, with the weight of its merged lines. -/
def turnOne (z : ℝ) : TurnCoeff where
  p _ := 0
  p' x := 4 * (1 - x)
  p'' _ := 0
  r _ := 0
  r' x := -4 * z * x * (1 - x)
  u _ := 0

/-- The density with two insertions after the external vertex, with the weight of its lines. -/
def turnEnd (z : ℝ) : TurnCoeff where
  p x := 4 * (1 - x) ^ 2
  p' x := -12 * (1 - x) ^ 2
  p'' x := -12 * (1 - x) ^ 2
  r x := -6 * z * x * (x + 1) * (1 - x) ^ 2
  r' x := -6 * z * x * (2 * x - 1) * (1 - x) ^ 2
  u x := 2 * z ^ 2 * x ^ 3 * (1 - x) ^ 3

/-- The density with the external vertex between the insertions, with the weight of its lines. -/
def turnMid (z : ℝ) : TurnCoeff where
  p x := 4 * x * (1 - x)
  p' _ := 0
  p'' x := 24 * x * (1 - x)
  r x := -4 * z * x * (1 - x)
  r' x := z * (24 * x ^ 2 - 24 * x + 8) * x * (1 - x)
  u x := 4 * z ^ 2 * x ^ 3 * (1 - x) ^ 3

theorem turnOne_cont (z : ℝ) : (turnOne z).Cont := by
  constructor <;> simp only [turnOne] <;> fun_prop

theorem turnEnd_cont (z : ℝ) : (turnEnd z).Cont := by
  constructor <;> simp only [turnEnd] <;> fun_prop

theorem turnMid_cont (z : ℝ) : (turnMid z).Cont := by
  constructor <;> simp only [turnMid] <;> fun_prop

private theorem noneDens_turn (q : ℝ → ℝ → Fin 4 → ℝ) (z : ℝ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    noneDens q z ![T * x, T * (1 - x)] = expRest (T * (x * (1 - x)))
      (fun k => T⁻¹ ^ 2 * Real.exp (-T) * q T⁻¹ x k) z := by
  have e : T * x + T * (1 - x) = T := by ring
  have h1 : T * x * T⁻¹ = x := by field_simp
  have h2 : T * x - (T * x) ^ 2 / T = T * (x * (1 - x)) := by
    field_simp
  simp only [noneDens, Matrix.cons_val_zero, Matrix.cons_val_one, e, h1, h2]

private theorem rate_turn (z T x : ℝ) : z * (T * (x * (1 - x))) = T * turnRate z x := by
  rw [turnRate]
  ring

/-- The loop with one insertion. -/
theorem loop_one {z : ℝ} (hz : 0 ≤ z) :
    loopRest (m := 3) massCoeff [bareLeg, bareMass] ![] z =
      ∫ x in (0 : ℝ)..1, turnValue (turnOne z) z x := by
  obtain ⟨h1, h2⟩ := two_lines (f := fun β => β 1 * noneDens noneOne z β) (turnOne_cont z) hz
    fun T hT x hx => by
      simp only [noneDens_turn _ z hT, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [expRest, noneOne, rate_turn, turnDens, turnOne, Matrix.cons_val]
      field_simp
      ring
  rw [← h2, ← merge_one h1, loopRest]
  simp only [dens_one]

/-- The loop with two insertions after the external vertex. -/
theorem loop_end {z : ℝ} (hz : 0 ≤ z) :
    loopRest (m := 4) massCoeff [bareLeg, bareMass, bareMass] ![] z =
    1 / 2 * ∫ x in (0 : ℝ)..1, turnValue (turnEnd z) z x := by
  obtain ⟨h1, h2⟩ := two_lines (f := fun β => β 1 * (β 1 * noneDens noneEnd z β)) (turnEnd_cont z)
    hz fun T hT x hx => by
      simp only [noneDens_turn _ z hT, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [expRest, noneEnd, rate_turn, turnDens, turnEnd, Matrix.cons_val]
      field_simp
      ring
  rw [← h2, ← merge_end h1, loopRest]
  simp only [dens_end]

/-- The loop with the external vertex between the insertions. -/
theorem loop_mid {z : ℝ} (hz : 0 ≤ z) :
    loopRest (m := 4) massCoeff [bareMass, bareLeg, bareMass] ![] z =
    ∫ x in (0 : ℝ)..1, turnValue (turnMid z) z x := by
  obtain ⟨h1, h2⟩ := two_lines (f := fun β => β 0 * (β 1 * noneDens noneMid z β)) (turnMid_cont z)
    hz fun T hT x hx => by
      simp only [noneDens_turn _ z hT, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [expRest, noneMid, rate_turn, turnDens, turnMid, Matrix.cons_val]
      field_simp
      ring
  rw [← h2, ← merge_mid h1, loopRest]
  simp only [dens_mid]

/-! ### The remaining integral -/

/-- `1 + z x (1 - x)` is positive. -/
private theorem line_pos {z x : ℝ} (hz : 0 < z) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < 1 + turnRate z x := by
  have := turnRate_nonneg hz.le hx
  linarith

private theorem line_deriv (z x : ℝ) :
    HasDerivAt (fun x => 1 + turnRate z x) (z * (1 - 2 * x)) x := by
  have h := (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).const_mul z).const_add 1
  exact h.congr_deriv (by ring)

private theorem interval_value {f g H : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (f x - g x) x)
    (h0 : H 0 = 0) (h1 : H 1 = 0) : ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have i1 : IntervalIntegrable f volume 0 1 := (hu ▸ hf).intervalIntegrable
  have i2 : IntervalIntegrable g volume 0 1 := (hu ▸ hg).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (hu ▸ h) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, h0, h1] at this
  linarith

private theorem turnValue_cont {c : TurnCoeff} (hc : c.Cont) {z : ℝ} (hz : 0 < z) :
    ContinuousOn (turnValue c z) (Icc 0 1) := by
  obtain ⟨p, p', p'', r, r', u⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have ha : Continuous (turnRate z) := by
    unfold turnRate
    fun_prop
  change ContinuousOn (fun x => turnValue _ z x) _
  simp only [turnValue]
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, 1 + turnRate z x ≠ 0 := fun x hx => (line_pos hz hx).ne'
  have hsq : ∀ x ∈ Icc (0 : ℝ) 1, (1 + turnRate z x) ^ 2 ≠ 0 :=
    fun x hx => pow_ne_zero 2 (hne x hx)
  fun_prop (disch := assumption)

private theorem rational_cont {z : ℝ} (hz : 0 < z) (a b d : ℝ) :
    ContinuousOn (fun x => x * (1 - x) *
    (a * (1 / (1 + turnRate z x) ^ 2) + b * (1 / (1 + turnRate z x)) + d)) (Icc 0 1) := by
  have ha : Continuous (turnRate z) := by
    unfold turnRate
    fun_prop
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, 1 + turnRate z x ≠ 0 := fun x hx => (line_pos hz hx).ne'
  have hsq : ∀ x ∈ Icc (0 : ℝ) 1, (1 + turnRate z x) ^ 2 ≠ 0 :=
    fun x hx => pow_ne_zero 2 (hne x hx)
  fun_prop (disch := assumption)

private theorem value_one {z : ℝ} (hz : 0 < z) :
    ∫ x in (0 : ℝ)..1, -(2 / 3) * turnValue (turnOne z) z x = ∫ x in (0 : ℝ)..1, 4 * z *
      (x * (1 - x) * (0 * (1 / (1 + turnRate z x) ^ 2) + 1 * (1 / (1 + turnRate z x)) + -1)) := by
  refine interval_value (H := fun x => (-4 * Real.log (1 + turnRate z x) - 2 * turnRate z x ^ 2 +
    4 * turnRate z x) / (3 * z)) (continuousOn_const.mul (turnValue_cont (turnOne_cont z) hz))
    (continuousOn_const.mul (rational_cont hz _ _ _)) (fun x hx => ?_) (by simp [turnRate])
    (by simp [turnRate])
  have hp := line_pos hz hx
  have h1 := line_deriv z x
  have h2 : HasDerivAt (turnRate z) (z * (1 - 2 * x)) x := by
    simpa using h1.sub_const 1
  refine ((((h1.log hp.ne').const_mul (-4)).sub ((h2.pow 2).const_mul 2)).add
    (h2.const_mul 4)).div_const (3 * z) |>.congr_deriv ?_
  simp only [turnValue, turnOne]
  unfold turnRate at hp ⊢
  have hn : 1 + z * x * (1 - x) ≠ 0 := by
    rw [mul_assoc]
    exact hp.ne'
  have hn' := hp.ne'
  field_simp
  ring

private theorem value_two {z : ℝ} (hz : 0 < z) :
    ∫ x in (0 : ℝ)..1, 1 / 3 * (turnValue (turnEnd z) z x + turnValue (turnMid z) z x) =
      ∫ x in (0 : ℝ)..1, -4 * z * (x * (1 - x) *
        (1 * (1 / (1 + turnRate z x) ^ 2) + -(1 / 2) * (1 / (1 + turnRate z x)) + -(1 / 2))) := by
  let P : ℝ → ℝ := fun x => 18 * x ^ 7 * z ^ 3 - 67 * x ^ 6 * z ^ 3 + 93 * x ^ 5 * z ^ 3 -
    12 * x ^ 5 * z ^ 2 - 57 * x ^ 4 * z ^ 3 + 33 * x ^ 4 * z ^ 2 + 13 * x ^ 3 * z ^ 3 -
    30 * x ^ 3 * z ^ 2 + 9 * x * z ^ 2 + 9 * z + 6
  have hP1 : P 1 = 9 * z + 6 := by
    simp only [P]
    ring
  refine interval_value (H := fun x => 2 * (2 * z * (x * (1 - x) ^ 2) - 1) / z *
    Real.log (1 + turnRate z x) + (9 * z + 6 - P x / (1 + turnRate z x)) / (3 * z))
    (continuousOn_const.mul ((turnValue_cont (turnEnd_cont z) hz).add
      (turnValue_cont (turnMid_cont z) hz)))
    (continuousOn_const.mul (rational_cont hz _ _ _)) (fun x hx => ?_) (by simp [turnRate, P])
    (by simp [hP1, turnRate])
  have hp := line_pos hz hx
  have h1 := line_deriv z x
  have pw (n : ℕ) := hasDerivAt_pow n x
  have hP : HasDerivAt P (126 * x ^ 6 * z ^ 3 - 402 * x ^ 5 * z ^ 3 + 465 * x ^ 4 * z ^ 3 -
      60 * x ^ 4 * z ^ 2 - 228 * x ^ 3 * z ^ 3 + 132 * x ^ 3 * z ^ 2 + 39 * x ^ 2 * z ^ 3 -
      90 * x ^ 2 * z ^ 2 + 9 * z ^ 2) x := by
    have h := ((((((((((((pw 7).const_mul 18).mul_const (z ^ 3)).sub
      (((pw 6).const_mul 67).mul_const (z ^ 3))).add (((pw 5).const_mul 93).mul_const (z ^ 3))).sub
      (((pw 5).const_mul 12).mul_const (z ^ 2))).sub (((pw 4).const_mul 57).mul_const (z ^ 3))).add
      (((pw 4).const_mul 33).mul_const (z ^ 2))).add (((pw 3).const_mul 13).mul_const (z ^ 3))).sub
      (((pw 3).const_mul 30).mul_const (z ^ 2))).add
      (((hasDerivAt_id' x).const_mul 9).mul_const (z ^ 2))).add_const (9 * z)).add_const 6
    exact h.congr_deriv (by push_cast; ring)
  have hQ : HasDerivAt (fun x : ℝ => x * (1 - x) ^ 2) ((1 - x) ^ 2 - 2 * x * (1 - x)) x := by
    have h := (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_sub 1).pow 2)
    exact h.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
  have k1 := (((hQ.const_mul (2 * z)).sub_const 1).const_mul 2).div_const z
  have k2 := ((hP.div h1 hp.ne').const_sub (9 * z + 6)).div_const (3 * z)
  refine ((k1.mul (h1.log hp.ne')).add k2).congr_deriv ?_
  simp only [turnValue, turnEnd, turnMid, P]
  generalize Real.log (1 + turnRate z x) = L
  unfold turnRate at hp ⊢
  have hn : 1 + z * x * (1 - x) ≠ 0 := by
    rw [mul_assoc]
    exact hp.ne'
  have hn' := hp.ne'
  field_simp
  ring

/-- **The loops without photon in dimension four** are the elementary integrals of the mass
insertions. -/
theorem insertionsAtFour : InsertionsAtFour := by
  intro s hs
  have cast (x : ℝ) : 1 + x * (1 - x) * s = 1 + turnRate s x := by
    rw [turnRate]
    ring
  have pw1 {x : ℝ} : (1 + turnRate s x) ^ ((4 : ℝ) / 2 - 3) = 1 / (1 + turnRate s x) := by
    rw [show (4 : ℝ) / 2 - 3 = -1 by norm_num, Real.rpow_neg_one, one_div]
  have pw2 {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) :
      (1 + turnRate s x) ^ ((4 : ℝ) / 2 - 4) = 1 / (1 + turnRate s x) ^ 2 := by
    rw [uIcc_of_le zero_le_one] at hx
    rw [show (4 : ℝ) / 2 - 4 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (line_pos hs hx).le,
      Real.rpow_natCast, one_div]
  constructor
  · rw [Electron.nonePart_one hs, loop_one hs.le, insertOne]
    have h := value_one hs
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have e : ∫ x in (0 : ℝ)..1, x * (1 - x) * ((1 + x * (1 - x) * s) ^ ((4 : ℝ) / 2 - 3) - 1) =
        ∫ x in (0 : ℝ)..1, x * (1 - x) * (0 * (1 / (1 + turnRate s x) ^ 2) +
          1 * (1 / (1 + turnRate s x)) + -1) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [cast, pw1]
      ring
    rw [e]
    have k : ∀ A B : ℝ, -(2 / 3) * A = 4 * s * B →
        4 * (4 - 1) / 3 * B = -1 / 3 * (2 * A) / s := fun A B h => by
      field_simp
      linarith
    exact k _ _ h
  · rw [Electron.nonePart_two hs]
    beta_reduce
    rw [loop_end hs.le, loop_mid hs.le, insertTwo]
    have h := value_two hs
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add] at h
    · have e : ∫ x in (0 : ℝ)..1, x * (1 - x) * ((3 - 4 / 2) *
          (1 + x * (1 - x) * s) ^ ((4 : ℝ) / 2 - 4) - 1 / 2 *
            (1 + x * (1 - x) * s) ^ ((4 : ℝ) / 2 - 3) - (5 - 4) / 2) =
          ∫ x in (0 : ℝ)..1, x * (1 - x) * (1 * (1 / (1 + turnRate s x) ^ 2) +
            -(1 / 2) * (1 / (1 + turnRate s x)) + -(1 / 2)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        simp only [cast, pw1, pw2 hx]
        ring
      rw [e]
      have k : ∀ A B C : ℝ, 1 / 3 * (A + B) = -4 * s * C →
          -(4 * (4 - 1) / 3) * C = 1 / 3 * (2 * (1 / 2 * A) + B) / s := fun A B C h => by
        field_simp
        linarith
      exact k _ _ _ h
    · exact ((uIcc_of_le (zero_le_one' ℝ)) ▸ turnValue_cont (turnEnd_cont s) hs).intervalIntegrable
    · exact ((uIcc_of_le (zero_le_one' ℝ)) ▸ turnValue_cont (turnMid_cont s) hs).intervalIntegrable

end

end QED.FourLoop.QuenchedLoop.Num
end
