/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDens
import QED.ChainProof.SetERegCont

/-!
# The counterterm density: measurability and continuity at `d = 4`

* `measurable_ctDens`: `ctDens d` is measurable.
* `tendsto_ctDens`: at fixed positive photon parameters `ctDens` is continuous at `d = 4`, and
  `tendsto_ctDens_irrNearNeg` is the same for `d = 4 - 2 ε` along `irrNearNeg`.
-/

public section

open Complex Filter Topology MeasureTheory
open QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom QED.ThreeLoopE.SetECert

namespace QED.ThreeLoopE

/-! ### Continuity in the dimension -/

private theorem tendsto_ctInt {q : ℕ} (hq : 3 + q ≤ 9) {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    (h : RcLines (3 + q) L e) (ν : List ℤ) (T : LinComb) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    Tendsto (fun d => eInt (q := q) (ctInt L e ν T d) a) (𝓝 4)
      (𝓝 (eInt (q := q) (ctInt L e ν T 4) a)) :=
  tendsto_eInt hq h (fun i => (ν.getD i 0 - 1).toNat) (ctNum L e ν T) (f := ctInt L e ν T)
    (fun _ _ _ => rfl) ha

private theorem mem3 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ![x, y, z] ∈ orth (Fin 3) := mem_orth.2 fun i => by fin_cases i <;> assumption

theorem tendsto_ctOne (m : ℤ) (T : LinComb) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d => ctOne m T d x) (𝓝 4) (𝓝 (ctOne m T 4 x)) :=
  (tendsto_ctInt (by decide) (by decide) _ _ (mem3 hx one_pos one_pos)).const_mul _

theorem tendsto_ctTwoA (m : ℤ) (T : LinComb) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun d => ctTwoA m T d x y) (𝓝 4) (𝓝 (ctTwoA m T 4 x y)) :=
  (tendsto_ctInt (by decide) (by decide) _ _ (mem3 hx hy one_pos)).const_mul _

theorem tendsto_ctTwoB (m m' : ℤ) (T : LinComb) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun d => ctTwoB m m' T d x y) (𝓝 4) (𝓝 (ctTwoB m m' T 4 x y)) :=
  (tendsto_ctInt (by decide) (by decide) _ _ (mem3 hx hy one_pos)).const_mul _

/-- **The counterterm density is continuous at `d = 4`** at fixed positive photon parameters. -/
theorem tendsto_ctDens {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    Tendsto (fun d => ctDens d a) (𝓝 4) (𝓝 (ctDens 4 a)) := by
  have h := mem_orth.1 ha
  have h1 (m T i) := tendsto_ctOne m T (h i)
  have h2 (m T i j) := tendsto_ctTwoA m T (h i) (h j)
  have h3 (m m' T i j) := tendsto_ctTwoB m m' T (h i) (h j)
  have f1 (i) : Tendsto (fun d => ctF₁ d (a i)) _ (𝓝 (ctF₁ 4 (a i))) := (h1 _ _ i).div_const _
  have f1' (i) : Tendsto (fun d => ctF₁' d (a i)) _ (𝓝 (ctF₁' 4 (a i))) := (h1 _ _ i).div_const _
  have s1 (i) : Tendsto (fun d => ctS₁ d (a i)) _ (𝓝 (ctS₁ 4 (a i))) := (h1 _ _ i).div_const _
  have s1' (i) : Tendsto (fun d => ctS₁' d (a i)) _ (𝓝 (ctS₁' 4 (a i))) := (h1 _ _ i).div_const _
  have f2 (i j) : Tendsto (fun d => ctF₂ d (a i) (a j)) _ (𝓝 (ctF₂ 4 (a i) (a j))) :=
    ((h2 _ _ i j).add (h3 _ _ _ i j)).div_const _
  have s2 (i j) : Tendsto (fun d => ctS₂ d (a i) (a j)) _ (𝓝 (ctS₂ 4 (a i) (a j))) :=
    ((h2 _ _ i j).add (h3 _ _ _ i j)).div_const _
  have v0 (i) : Tendsto (fun d => ctV0One d (a i)) _ (𝓝 (ctV0One 4 (a i))) := h1 _ _ i
  have v1 (i) : Tendsto (fun d => ctV1One d (a i)) _ (𝓝 (ctV1One 4 (a i))) := h1 _ _ i
  have v2 (i) : Tendsto (fun d => ctV2One d (a i)) _ (𝓝 (ctV2One 4 (a i))) := h1 _ _ i
  have w0 (i j) : Tendsto (fun d => ctV0Two d (a i) (a j)) _ (𝓝 (ctV0Two 4 (a i) (a j))) :=
    (h2 _ _ i j).add (h3 _ _ _ i j)
  have w1 (i j) : Tendsto (fun d => ctV1Two d (a i) (a j)) _ (𝓝 (ctV1Two 4 (a i) (a j))) :=
    (h2 _ _ i j).add (h3 _ _ _ i j)
  exact (((((((((s1 0).mul (w1 1 2)).neg.sub ((f1 0).mul (w0 1 2))).sub ((f2 0 1).mul (v0 2))).sub
    ((s2 0 1).mul (v1 2))).add (((s1 0).mul (s1' 1)).mul (v1 2))).add
    (((s1 0).mul (s1 1)).mul (v2 2))).add (((f1 0).mul (s1 1)).mul (v1 2))).add
    ((((f1 0).mul (f1 1)).add ((s1 0).mul (f1' 1))).mul (v0 2)))

/-- **The counterterm density tends to its value at `d = 4`** for `d = 4 - 2 ε` along
`irrNearNeg`. -/
theorem tendsto_ctDens_irrNearNeg : ∀ a ∈ orth (Fin 3),
    Tendsto (fun ε : ℂ => ctDens (4 - 2 * ε) a) irrNearNeg (𝓝 (ctDens 4 a)) := fun a ha => by
  have h : Tendsto (fun ε : ℂ => 4 - 2 * ε) (𝓝 0) (𝓝 (4 - 2 * 0)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0
  rw [mul_zero, sub_zero] at h
  exact (tendsto_ctDens ha).comp (h.mono_left (irrNearNeg_le.trans nhdsWithin_le_nhds))

/-! ### Measurability -/

private theorem measurable_extT {n : ℕ} : Measurable (extT : (Fin n → ℝ) → Fin 9 → ℝ) := by
  refine Measurable.of_eval fun i => ?_
  unfold extT
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

private theorem measurable_gMat (L : Fin 9 → Fin 3 → ℤ) (a b : Fin 3) :
    Measurable fun β : Fin 9 → ℝ => gMat L β a b := by
  simp only [gMat, Matrix.of_apply]; fun_prop

private theorem measurable_adj (L : Fin 9 → Fin 3 → ℤ) (a b : Fin 3) :
    Measurable fun β : Fin 9 → ℝ => (gMat L β).adjugate a b := by
  have h := measurable_gMat L
  simp only [Matrix.adjugate_fin_three]
  fin_cases a <;> fin_cases b <;> simp <;> fun_prop

private theorem measurable_num (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (a : Fin 3) :
    Measurable fun β : Fin 9 → ℝ => (gMat L β).adjugate.mulVec (gVec L e β) a := by
  have h := measurable_adj L
  simp only [Matrix.mulVec, dotProduct, gVec]; fun_prop

private theorem measurable_gGauss (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (d : ℂ) :
    Measurable (gGauss L e d) := by
  have h1 : Measurable (gU L) := continuous_gU.measurable
  have h2 : Measurable (gF L e) := by
    have h := measurable_num L e
    have h' (a : Fin 3) : Measurable fun β : Fin 9 → ℝ => gVec L e β a := by
      unfold gVec; fun_prop
    unfold gF
    simp only [dotProduct]
    fun_prop
  unfold gGauss; fun_prop

private theorem measurable_gPt (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (d : ℂ) :
    Measurable (gPt L e d) := by
  have h1 : Measurable (gU L) := continuous_gU.measurable
  have h2 := measurable_num L e
  have h3 := measurable_adj L
  refine Measurable.of_eval fun i => ?_
  fin_cases i <;> simp [gPt, gS, gC] <;> fun_prop

private theorem measurable_ctInt {n : ℕ} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (ν : List ℤ)
    (T : LinComb) (d : ℂ) : Measurable (ctInt (n := n) L e ν T d) := by
  have h1 := (measurable_gGauss L e d).comp (measurable_extT (n := n))
  have h2 := (measurable_gPt L e d).comp (measurable_extT (n := n))
  have h3 : Measurable fun y : Fin 10 → ℂ => MvPolynomial.aeval y (ctNum L e ν T) := by
    have : Continuous fun y : Fin 10 → ℂ => MvPolynomial.aeval y (ctNum L e ν T) := by
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      fun_prop
    exact this.measurable
  exact ((Finset.measurable_fun_prod _ fun i _ => by fun_prop).mul h1).mul (h3.comp h2)

private theorem measurable_eInt {q : ℕ} {f : (Fin (3 + q) → ℝ) → ℂ} (hf : Measurable f) :
    Measurable (eInt f) := by
  have h : Measurable fun p : (Fin 3 → ℝ) × (Fin q → ℝ) => Fin.append p.1 p.2 := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  exact ((hf.comp h).stronglyMeasurable.integral_prod_right' (ν := volume.restrict _)).measurable

private theorem measurable_vec3 {X : Type*} [MeasurableSpace X] {f g h : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => ![f x, g x, h x] :=
  Measurable.of_eval fun i => by fin_cases i <;> assumption

@[fun_prop]
theorem measurable_ctOne (m : ℤ) (T : LinComb) (d : ℂ) : Measurable (ctOne m T d) :=
  ((measurable_eInt (measurable_ctInt _ _ _ _ _)).comp
    (measurable_vec3 measurable_id measurable_const measurable_const)).const_mul _

theorem measurable_ctTwoA (m : ℤ) (T : LinComb) (d : ℂ) :
    Measurable fun p : ℝ × ℝ => ctTwoA m T d p.1 p.2 :=
  ((measurable_eInt (measurable_ctInt _ _ _ _ _)).comp
    (measurable_vec3 measurable_fst measurable_snd measurable_const)).const_mul _

theorem measurable_ctTwoB (m m' : ℤ) (T : LinComb) (d : ℂ) :
    Measurable fun p : ℝ × ℝ => ctTwoB m m' T d p.1 p.2 :=
  ((measurable_eInt (measurable_ctInt _ _ _ _ _)).comp
    (measurable_vec3 measurable_fst measurable_snd measurable_const)).const_mul _

/-- **The counterterm density is measurable.** -/
theorem measurable_ctDens (d : ℂ) : Measurable (ctDens d) := by
  have p (i j : Fin 3) : Measurable fun a : Fin 3 → ℝ => (a i, a j) := by fun_prop
  have h2 (m T i j) := (measurable_ctTwoA m T d).comp (p i j)
  have h3 (m m' T i j) := (measurable_ctTwoB m m' T d).comp (p i j)
  simp only [Function.comp_def] at h2 h3
  unfold ctDens ctF₂ ctS₂ ctV0Two ctV1Two ctF₁ ctS₁ ctF₁' ctS₁' ctV0One ctV1One ctV2One
  fun_prop

end QED.ThreeLoopE

end
