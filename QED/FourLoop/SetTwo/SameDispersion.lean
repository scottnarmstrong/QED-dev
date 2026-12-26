/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameFubini

/-!
# An unconditional two-mass dispersion theorem for the massive vertex kernel
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

def dispersion (s t : ℝ) := ∫ v, kernel s t v ∂ν
def euclidean (s t x : ℝ) := setCLambda x * (bubble s x * bubble t x)

theorem outer (hs : 0 < s) (ht : 0 < t) {v : ℝ × ℝ}
    (h : v.1 ∈ Ioo (0:ℝ) 1 ∧ v.2 ∈ Ioo (0:ℝ) 1) :
    (∫ x, joint s t x v ∂μ) = kernel s t v := by
  rw [kernel,divided_eq (mul_pos hs (setCKSpecMass_pos h.1)) (mul_pos ht (setCKSpecMass_pos h.2)),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [joint,line,triple]
  ring

theorem kernel_int (hs : 1 ≤ s) (ht : 1 ≤ t) : Integrable (kernel s t) ν :=
  (absolute hs ht).integral_prod_right.congr (ae_square.mono fun _ hv =>
    outer (zero_lt_one.trans_le hs) (zero_lt_one.trans_le ht) hv)

theorem product_int (hs : 1 ≤ s) (ht : 1 ≤ t) : Integrable (euclidean s t) μ :=
  (absolute hs ht).integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx => inner (zero_lt_one.trans_le hs) (zero_lt_one.trans_le ht) hx)

theorem formula (hs : 1 ≤ s) (ht : 1 ≤ t) :
    dispersion s t = ∫ x, euclidean s t x ∂μ := by
  have ha := zero_lt_one.trans_le hs
  have hb := zero_lt_one.trans_le ht
  calc
    _ = ∫ v, ∫ x, joint s t x v ∂μ ∂ν :=
      integral_congr_ae (ae_square.mono fun _ hv => (outer ha hb hv).symm)
    _ = ∫ x, ∫ v, joint s t x v ∂ν ∂μ := (integral_integral_swap (absolute hs ht)).symm
    _ = _ := integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ hx => inner ha hb hx)

theorem unit_eq : dispersion 1 1 = value := by
  rw [formula le_rfl le_rfl,← scalar_formula.2]
  simp only [euclidean,bubble,div_one,scalar,setCDeltaAlpha,setCKQ,sq]

/-- For each argument the input to the divided difference is the sum over
the massive two-loop vertex units from the three-loop project. The two
spectral variables multiply its divided difference by separate weights. -/
theorem double_spectrum :
    Integrable (kernel 1 1) ν ∧
    (∫ v, kernel 1 1 v ∂ν) = value ∧
    -0.07345215351888869 < (∫ v, kernel 1 1 v ∂ν) ∧
    (∫ v, kernel 1 1 v ∂ν) < -0.07345215351888816 :=
  ⟨kernel_int le_rfl le_rfl, unit_eq, enclosure.1.trans_eq unit_eq.symm, unit_eq.trans_lt enclosure.2⟩

end
end QED.ChainPilot.Same
end
