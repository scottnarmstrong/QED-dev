module

public import QED.FourLoop.MuonTau.VertexStrip
public import QED.FourLoop.MuonTau.VertexBlocks

/-! # Real finite quadrature rules for the signed vertex groups -/

@[expose] public section

open Set Finset Complex MeasureTheory QED.Quadrature.Strip

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The real trapezoid summand for an ordered vertex product. -/
def vertexProductNode (c : VertexProduct) (j : ℤ) : ℝ :=
  let x := logistic ((j:ℝ)/11)
  (1/11)*x*(1-x)*vertexProduct c x

def vertexProductGrid (c : VertexProduct) : ℝ :=
  ∑ j ∈ Finset.Icc (-638:ℤ) 748, vertexProductNode c j

private theorem vertexProductGrid_cast (c : VertexProduct) :
    Complex.ofReal (vertexProductGrid c) = finiteRule (stripVertexProduct c) (1/11) 638 748 := by
  rw [finiteRule_eq]
  unfold vertexProductGrid
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (1/11:ℂ)*(j:ℂ)=(((j:ℝ)/11:ℝ):ℂ) by push_cast; ring, stripVertexProduct_real]
  unfold vertexProductNode
  push_cast
  ring

theorem vertexProductGrid_error {c : VertexProduct} (hc : c.Valid) :
    |vertexProductGrid c - (∫ x in (0:ℝ)..1, vertexProduct c x)| ≤ 2e-20 := by
  have h := vertex_rule_error hc
  rw [← vertexProductGrid_cast,← ofReal_sub,norm_real,Real.norm_eq_abs] at h
  exact h

private theorem vertexProduct_integrable {c : VertexProduct} (hc : c.Valid) :
    IntervalIntegrable (vertexProduct c) volume 0 1 := by
  have h := (vertexProduct_stripBound hc).integrable_line (y := 0) (by norm_num)
  have hi : Integrable (fun p:ℝ => Complex.ofReal (logistic p*(1-logistic p)*vertexProduct c (logistic p))) := by
    refine h.congr ?_
    filter_upwards [] with p
    simp only [ofReal_zero,zero_mul,add_zero,stripVertexProduct_real]
  have hi' := Integrable.iff_ofReal.mpr hi
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := univ) MeasurableSet.univ (fun p _ => (hasDerivAt_logistic p).hasDerivWithinAt)
    logistic_injective.injOn (vertexProduct c)
  rw [image_univ,logistic_range,integrableOn_univ] at hchange
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,hchange]
  refine hi'.congr ?_
  filter_upwards [] with p
  have hp := logistic_mem p
  rw [abs_of_nonneg (mul_nonneg hp.1.le (by linarith [hp.2])),smul_eq_mul]
  rfl

/-- The signed finite rule for II(a). -/
def singleIIaGrid (y : ℝ) : ℝ := vertexProductGrid (.Q y)

/-- The signed finite rule for II(c), one heavy species. -/
def singleIIcGrid (y : ℝ) : ℝ := 2*vertexProductGrid (.PP 1 y)+vertexProductGrid (.PP y y)

/-- The signed finite rule for II(c), both heavy species. -/
def mixedIIcGrid (y z : ℝ) : ℝ := 2*vertexProductGrid (.PP y z)

theorem singleIIaGrid_error {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |singleIIaGrid y-singleIIa y| ≤ 2e-20 := vertexProductGrid_error (c := .Q y) hy

private theorem singleIIc_split {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    singleIIc y = 2*(∫ x in (0:ℝ)..1, vertexProduct (.PP 1 y) x) +
      (∫ x in (0:ℝ)..1, vertexProduct (.PP y y) x) := by
  have h1 : (1:ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((vertexProduct_integrable (c := .PP 1 y) ⟨h1,hy⟩).const_mul 2)
      (vertexProduct_integrable (c := .PP y y) ⟨hy,hy⟩)]
  exact intervalIntegral.integral_congr fun x hx => by unfold vertexProduct; ring

theorem singleIIcGrid_error {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |singleIIcGrid y-singleIIc y| ≤ 6e-20 := by
  have h1 : (1:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have ha := abs_le.mp (vertexProductGrid_error (c := .PP 1 y) ⟨h1,hy⟩)
  have hb := abs_le.mp (vertexProductGrid_error (c := .PP y y) ⟨hy,hy⟩)
  rw [singleIIcGrid,singleIIc_split hy,abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem mixedIIcGrid_error {y z : ℝ} (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    |mixedIIcGrid y z-mixedIIc y z| ≤ 4e-20 := by
  have h := abs_le.mp (vertexProductGrid_error (c := .PP y z) ⟨hy,hz⟩)
  have he : mixedIIc y z = 2*(∫ x in (0:ℝ)..1,vertexProduct (.PP y z) x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x hx => by unfold vertexProduct; ring
  rw [mixedIIcGrid,he,abs_le]
  constructor <;> linarith [h.1,h.2]

/-- The stored real vertex sum agrees with the corresponding signed finite rule. -/
theorem vertexRealGrid_eq (high : Bool) (c : VertexColumn) :
    vertexRealGrid high c =
      match c with
      | .aMu => singleIIaGrid (muCorner high)
      | .aTau => singleIIaGrid (tauCorner high)
      | .cMu => singleIIcGrid (muCorner high)
      | .cTau => singleIIcGrid (tauCorner high)
      | .cMixed => mixedIIcGrid (muCorner high) (tauCorner high) := by
  cases c <;> simp only [vertexRealGrid, singleIIaGrid,singleIIcGrid,mixedIIcGrid,vertexProductGrid]
  · apply Finset.sum_congr rfl
    intro j hj
    unfold vertexRealNode vertexProductNode vertexProduct
    dsimp only
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    unfold vertexRealNode vertexProductNode vertexProduct
    dsimp only
    ring
  · rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold vertexRealNode vertexProductNode vertexProduct
    dsimp only
    ring
  · rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold vertexRealNode vertexProductNode vertexProduct
    dsimp only
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold vertexRealNode vertexProductNode vertexProduct
    dsimp only
    ring

end
end QED.FourLoop.MuonTau
end
