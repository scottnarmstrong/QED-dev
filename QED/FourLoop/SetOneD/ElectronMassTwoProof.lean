/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassTwo
import QED.ChainProof.SetECrossDeduce
import QED.ChainProof.SetELowY2
import QED.FourLoop.SetOneD.ElectronMassSharp
import QED.ThreeLoopE.SetECtDensCont
import QED.ThreeLoopE.SetECtDensOne
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The remainder of the two-loop mass term is dominated

`massTwoStatement` proves `MassTwoStatement`: the remainder `massTwoRest` is `1 / 128` times the
electron integrals of the two dominated densities `Y2a`, `Y2b`, summed over the two orders of the
photons. The electron integrals of the single terms of the densities are known for dimensions
`d > 4`; the identity follows in the limit `d → 4`.

`massTwoRest_bound` is the resulting majorant, uniform in the ratio of the photon parameters.
-/

public section

open MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.OneFix QED.ChainProof.SetECrossMaj
open QED.ThreeLoopE.SetEPC (pMaj pMaj₁)

namespace QED.FourLoop.QuenchedLoop.Electron

private theorem tendsto_dim : Tendsto (fun d : ℝ => (d : ℂ)) (𝓝[>] 4) (𝓝 4) := by
  have := (Complex.continuous_ofReal.tendsto 4).mono_left (nhdsWithin_le_nhds (s := Ioi 4))
  simpa using this

/-! ### Real values -/

section Real

private noncomputable abbrev realC : Subfield ℂ := Complex.ofRealHom.fieldRange

private theorem mem_realC {z : ℂ} : z ∈ realC ↔ z.im = 0 :=
  ⟨by rintro ⟨r, rfl⟩; exact Complex.ofReal_im r,
    fun h => ⟨z.re, Complex.ext (by simp) (by simp [h])⟩⟩

private theorem evM_mem {x : ℕ → ℂ} (hx : ∀ i, x i ∈ realC) : ∀ m, ThmR.evM m x ∈ realC := by
  intro m
  induction m generalizing x with
  | nil => exact one_mem _
  | cons k m ih => exact mul_mem (pow_mem (hx 0) k) (ih fun i => hx (i + 1))

private theorem ev_mem {x : ℕ → ℂ} (hx : ∀ i, x i ∈ realC) (p : ThmR.Poly) :
    ThmR.ev p x ∈ realC :=
  list_sum_mem fun z hz => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hz
    exact mul_mem (intCast_mem _ _) (evM_mem hx _)

private theorem evC_mem {d : ℂ} (hd : d ∈ realC) : ∀ c, ThmR.evC c d ∈ realC
  | [] => zero_mem _
  | _ :: c => add_mem (intCast_mem _ _) (mul_mem hd (evC_mem hd c))

/-- A term of the data is real if its determinant is positive. -/
private theorem letter_im {S : ThmR.Data} {X : ThmR.Term} {n : ℕ} {α : Fin n → ℝ} {d U : ℝ}
    (hU : 0 < U) (h : ThmR.ev (S.p X.u) (ThmR.ext α) = U) : (S.letter X d α).im = 0 := by
  have hx : ∀ i, ThmR.ext α i ∈ realC := fun i => by
    unfold ThmR.ext
    split
    · exact ⟨_, rfl⟩
    · exact one_mem _
  have hd : (d : ℂ) ∈ realC := ⟨d, rfl⟩
  rw [← mem_realC, ThmR.Data.letter, ThmR.Data.tval, h]
  refine mul_mem (prod_mem fun i _ => pow_mem (⟨α _, rfl⟩ : ((α _ : ℝ) : ℂ) ∈ realC) _)
    (mul_mem (mul_mem (list_sum_mem fun z hz => ?_) ?_) ?_)
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hz
    refine mul_mem (evC_mem hd _) (list_prod_mem fun z hz => ?_)
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
    exact pow_mem (div_mem (ev_mem hx _) (ev_mem hx _)) _
  · refine ⟨U ^ (-d / 2), ?_⟩
    rw [Complex.ofRealHom_eq_coe, Complex.ofReal_cpow hU.le]
    push_cast
    rfl
  · have h1 : -(X.ex.map fun e => ThmR.ev (S.p e.1) (ThmR.ext α) /
        ThmR.ev (S.p e.2) (ThmR.ext α)).sum ∈ realC := neg_mem (list_sum_mem fun z hz => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hz
      exact div_mem (ev_mem hx _) (ev_mem hx _))
    obtain ⟨r, hr⟩ := h1
    exact ⟨Real.exp r, by rw [← hr]; simp⟩

private theorem integral_im {n : ℕ} {f : (Fin n → ℝ) → ℂ} (h : ∀ x ∈ orth (Fin n), (f x).im = 0) :
    (∫ x in orth (Fin n), f x).im = 0 := by
  rw [setIntegral_congr_fun measurableSet_orth fun x hx =>
    (Complex.ext (by simp) (by simp [h x hx]) : f x = ((f x).re : ℂ)), integral_complex_ofReal]
  exact Complex.ofReal_im _

private theorem im_of_tendsto {f : ℂ → ℂ} (h : Tendsto f (𝓝 4) (𝓝 (f 4)))
    (h0 : ∀ d : ℝ, 4 < d → (f d).im = 0) : (f 4).im = 0 := by
  refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (h.comp tendsto_dim))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (h0 d hd).symm

private theorem pair_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 2) : 0 < ![a, b] i := by
  fin_cases i <;> assumption

/-- The unsubtracted two-loop mass density is real at four dimensions. -/
private theorem ctS₂_im {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (ctS₂ 4 a b).im = 0 := by
  have hA := im_of_tendsto (tendsto_ctTwoA 1 (SetECert.f2aS0Target ++ ctF2aS0Rem) ha hb)
    fun d hd => by
      have h := (y2a0_val hd (pair_pos ha hb)).2
      have h' := congrArg Complex.im h
      have hl : ∀ y ∈ orth (Fin 3), (ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 0) d
          (Fin.append ![a, b] y)).im = 0 := fun y hy =>
        letter_im (X := ThmR.Y2a.data.tm 0) (Engine.loopU_pos ha hb (mem_orth.1 hy))
          (Engine.y2aP_U d a b y)
      rw [integral_im hl] at h'
      simpa using h'.symm
  have hB := im_of_tendsto (tendsto_ctTwoB 2 1 (SetECert.f2bS0Target ++ F2bBare.s0Completion)
    ha hb) fun d hd => by
      have h := (y2b0_val hd (pair_pos ha hb)).2
      have h' := congrArg Complex.im h
      have hl : ∀ y ∈ orth (Fin 2), (ThmR.Y2b.data.letter (ThmR.Y2b.data.tm 0) d
          (Fin.append ![a, b] y)).im = 0 := fun y hy =>
        letter_im (X := ThmR.Y2b.data.tm 0) (Engine.loopU_pos ha hb (mem_orth.1 hy))
          (Engine.y2bP_U d a b y)
      rw [integral_im hl] at h'
      simpa using h'.symm
  rw [ctS₂, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.add_im, hA, hB]
  norm_num

end Real

/-! ### The limit of the tables -/

private theorem continuousAt_dens (S : ThmR.Data) {n : ℕ} (α : Fin n → ℝ) :
    ContinuousAt (fun d : ℂ => S.dens d α) 4 := by
  have hC (c : List ℤ) : Continuous fun d : ℂ => ThmR.evC c d := by
    induction c with
    | nil => exact continuous_const
    | cons k c ih => exact continuous_const.add (continuous_id.mul ih)
  have hs {ι : Type} (L : List ι) {f : ι → ℂ → ℂ} (h : ∀ i, ContinuousAt (f i) 4) :
      ContinuousAt (fun d => (L.map fun i => f i d).sum) 4 := by
    induction L with
    | nil => exact continuousAt_const
    | cons i L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (h i).add ih
  refine continuousAt_const.mul (hs S.terms fun X => ?_)
  refine ((hs X.num fun m => (hC _).continuousAt.mul continuousAt_const).mul ?_).mul
    continuousAt_const
  exact ContinuousAt.const_cpow (by fun_prop) (.inr (by norm_num))

private theorem tendsto_table (S : ThmR.Data) {q : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (h : ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 4 → ∀ α : Fin (2 + q) → ℝ, (∀ i, 0 < α i) →
      ‖S.dens d α‖ ≤ K * pMaj δ α) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ᶠ d : ℝ in 𝓝[>] 4, IntegrableOn (fun y : Fin q → ℝ => S.dens d (Fin.append ![a, b] y))
      (orth (Fin q))) ∧
    Tendsto (fun d : ℝ => ∫ y in orth (Fin q), S.dens d (Fin.append ![a, b] y)) (𝓝[>] 4)
      (𝓝 (∫ y in orth (Fin q), S.dens 4 (Fin.append ![a, b] y))) := by
  have hi : IntegrableOn (pMaj (n := q) δ) (orth (Fin q)) := by
    rw [show orth (Fin q) = {α | ∀ i, 0 < α i} from Set.ext fun _ => mem_orth]
    exact SetEPC.integrableOn_pMaj hδ
  have hp (y : Fin q → ℝ) (hy : y ∈ orth (Fin q)) (i : Fin (2 + q)) :
      0 < (Fin.append ![a, b] y : Fin (2 + q) → ℝ) i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact pair_pos ha hb j
    · rw [Fin.append_right]
      exact mem_orth.1 hy j
  have hb' (d : ℂ) (hd : ‖d - 4‖ ≤ 1 / 4) : ∀ᵐ y ∂volume.restrict (orth (Fin q)),
      ‖S.dens d (Fin.append ![a, b] y)‖ ≤ K * (pMaj₁ δ a * pMaj₁ δ b) * pMaj δ y := by
    refine (ae_restrict_iff' measurableSet_orth).2 (.of_forall fun y hy => ?_)
    refine (h d hd _ (hp y hy)).trans (le_of_eq ?_)
    simp only [pMaj, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hm (d : ℂ) : AEStronglyMeasurable (fun y : Fin q → ℝ => S.dens d (Fin.append ![a, b] y))
      (volume.restrict (orth (Fin q))) := by
    refine ((measurable_dens S d).comp (measurable_pi_iff.2 fun i => ?_)).aestronglyMeasurable
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact measurable_const
    · simp only [Fin.append_right]
      exact measurable_pi_apply j
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 4, ‖(d : ℂ) - 4‖ ≤ 1 / 4 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (4 : ℝ) < 4 + 1 / 4 by norm_num))] with d (h1 : 4 < d) h2
    have h3 : d < 4 + 1 / 4 := h2
    rw [show (d : ℂ) - 4 = ((d - 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hg := hi.const_mul (K * (pMaj₁ δ a * pMaj₁ δ b))
  refine ⟨hd.mono fun d hd => hg.mono' (hm d) (hb' d hd),
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun d => hm d)
      (hd.mono fun d hd => hb' d hd) hg (.of_forall fun y => ?_)⟩
  exact (continuousAt_dens S _).tendsto.comp tendsto_dim

/-! ### The limits of the functions of one photon -/

private theorem tendsto_m1 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℝ => cx m1Fix d a) (𝓝[>] 4) (𝓝 (2 * ((ctS₁ 4 a).re : ℂ))) := by
  have h := (((tendsto_ctOne 1 (SetECert.f1aS0Target ++ ctF1aS0Rem) ha).div_const 2).comp
    tendsto_dim).const_mul 2
  have e : ((ctS₁ 4 a).re : ℂ) = ctS₁ 4 a := by
    have := ctS₁_eq (d := 4) four_pos ha
    rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at this
    rw [this, Complex.ofReal_re]
  rw [e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 4 < d)
  change 2 * ctS₁ d a = _
  rw [ctS₁_eq (by linarith) ha, cx, Complex.ofReal_re]
  push_cast
  ring

private theorem tendsto_s1 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℝ => cx s1Fix d a) (𝓝[>] 4) (𝓝 (2 * ((ctS₁' 4 a).re : ℂ))) := by
  have h := (((tendsto_ctOne 2 SetECert.f1aS1Target ha).div_const 2).comp tendsto_dim).const_mul 2
  have e : ((ctS₁' 4 a).re : ℂ) = ctS₁' 4 a := by
    have := ctS₁'_eq (d := 4) ha
    rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at this
    rw [this, Complex.ofReal_re]
  rw [e]
  refine h.congr fun d => ?_
  change 2 * ctS₁' d a = _
  rw [ctS₁'_eq ha, cx, Complex.ofReal_re]
  push_cast
  ring

private theorem tendsto_sh {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℝ => cx expSh d a) (𝓝[>] 4) (𝓝 ((Real.exp (-a) / a : ℝ) : ℂ)) := by
  have h : Continuous fun d : ℝ => a ^ (1 - d / 2) * Real.exp (-a) :=
    (Continuous.rpow continuous_const (by fun_prop) fun _ => .inl ha.ne').mul continuous_const
  have h1 := (Complex.continuous_ofReal.comp h).tendsto 4 |>.mono_left
    (nhdsWithin_le_nhds (s := Ioi 4))
  have e : a ^ (1 - (4 : ℝ) / 2) * Real.exp (-a) = Real.exp (-a) / a := by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    ring
  simp only [Function.comp_apply, e] at h1
  exact h1

/-! ### The identity -/

/-- The value of the tables for one order of the photons. -/
private theorem massTables_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    massTables a b = ((-4 * (ctS₂ 4 a b).re + 4 * (ctS₁' 4 a).re * (ctS₁ 4 b).re -
      12 * (Real.exp (-a) / a) * (ctS₁ 4 b).re - 12 * (Real.exp (-a) / a) * (Real.exp (-b) / b) +
        Real.exp (-(a + b)) * (crossedValue a b + rainbowValue a b) : ℝ) : ℂ) := by
  obtain ⟨K, -, hK⟩ := ThmR.Y2a.dominated
  obtain ⟨L, -, hL⟩ := ThmR.Y2b.dominated
  obtain ⟨iA, tA⟩ := tendsto_table ThmR.Y2a.data (q := 3) (by norm_num) hK ha hb
  obtain ⟨iB, tB⟩ := tendsto_table ThmR.Y2b.data (q := 2) (by norm_num) hL ha hb
  refine tendsto_nhds_unique (tA.add tB) ?_
  have hd := tendsto_dim
  have c4 : (4 : ℂ) ≠ 0 := by norm_num
  have mA := tendsto_m1 ha
  have mB := tendsto_m1 hb
  have sA := tendsto_s1 ha
  have eA := tendsto_sh ha
  have eB := tendsto_sh hb
  have k1 := (((hd.sub_const 2).const_mul 4).div hd c4)
  have k2 := (((hd.sub_const 1).const_mul 128).div (hd.pow 2) (pow_ne_zero 2 c4))
  have k3 := ((hd.const_mul 4).div (hd.sub_const 2) (by norm_num))
  have k4 := (((hd.sub_const 1).const_mul 64).div (hd.pow 2) (pow_ne_zero 2 c4))
  have vA := (((((((tendsto_ctTwoA 1 (SetECert.f2aS0Target ++ ctF2aS0Rem) ha hb).comp
    hd).const_mul (-2)).add (k1.mul (mA.mul eB))).add (k1.mul (eA.mul mB))).sub
      (k2.mul (eA.mul eB))).add (tendsto_crossed ha hb))
  have vB := ((((((((tendsto_ctTwoB 2 1 (SetECert.f2bS0Target ++ F2bBare.s0Completion) ha hb).comp
    hd).const_mul (-2)).add (sA.mul mB)).sub (k1.mul (mA.mul eB))).sub (k3.mul (eA.mul mB))).add
      (k4.mul (eA.mul eB))).add (tendsto_rainbow ha hb))
  have e2 : ((ctS₂ 4 a b).re : ℂ) = ctS₂ 4 a b :=
    Complex.ext (by simp) (by simp [ctS₂_im ha hb])
  have h := vA.add vB
  refine (h.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (4 : ℝ) < 5 by norm_num)), iA, iB] with d (h4 : 4 < d) h5 jA jB
    have wA := valY2a h4 h5 (pair_pos ha hb) jA
    have wB := valY2b h4 h5 (pair_pos ha hb) jB
    simp only [partInt, Matrix.cons_val_zero, Matrix.cons_val_one] at wA wB
    rw [wA, wB]
    rfl
  · push_cast
    rw [e2, ctS₂]
    ring

/-- **The remainder of the two-loop mass term** is `1 / 128` times the electron integrals of the
two dominated densities, summed over the two orders of the photons. -/
theorem massTwoStatement : MassTwoStatement := by
  intro a b ha hb
  rw [massTables_eq ha hb, massTables_eq hb ha, ← Complex.ofReal_add,
    show (128 : ℂ) = ((128 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
  congr 1
  have h := massRatio_eq ha hb
  have h' : crossedValue a b + rainbowValue a b + (crossedValue b a + rainbowValue b a) =
      8 * (12 - 16 * massRatio (a / b)) / (a * b) := by rw [← h]; ring
  have e : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [add_comm b a]
  have h2 : ∀ x y z w E : ℝ, (x + E * (crossedValue a b + rainbowValue a b) +
      (y + E * (crossedValue b a + rainbowValue b a))) =
        x + y + E * (8 * (12 - 16 * massRatio (a / b)) / (a * b)) := fun x y z w E => by
    rw [← h']; ring
  rw [h2 _ _ 0 0, e, massTwoRest, massTwoPole, e, massRest, massRest, massLead, massLead, massOne,
    massOne, massTwo, massTwo]
  field_simp
  ring

/-- **The majorant of the remainder of the two-loop mass term**, uniform in the ratio of the
photon parameters. -/
theorem massTwoRest_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    |massTwoRest a b| ≤ K * logMajor (1 / 36) a * logMajor (1 / 36) b :=
  massTwoRest_le massTwoStatement

end QED.FourLoop.QuenchedLoop.Electron

end
