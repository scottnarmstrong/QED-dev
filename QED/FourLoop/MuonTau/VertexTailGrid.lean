module

public import QED.FourLoop.MuonTau.VertexGridPacked
public import QED.TotalProof.LeptonNumKernel
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Vertex endpoint intervals from the regularized real kernel bound -/

@[expose] public section

open QED.Numerics QED.TotalProof.VPNum Set

namespace QED.FourLoop.MuonTau

/-- The endpoint approximation uses the exact constant term and a rigorous remainder. -/
def vertexTailRadius (d : IbNodeData) : GridInterval :=
  21*(2+Interval.ofFrac d.j.natAbs 11)*d.w/d.x.sq

/-- The symmetric interval with radius given by the outward upper endpoint. -/
def symmetric (I : GridInterval) : GridInterval := ⟨-I.hi,I.hi,I.ok⟩

theorem symmetric_mem {I : GridInterval} {x r : ℝ} (hr : r ∈ I) (h : |x| ≤ r) :
    x ∈ symmetric I := by
  intro hOK
  have hr' := (hr hOK).2
  obtain ⟨hl,hh⟩ := abs_le.mp h
  constructor
  · change ((-I.hi:ℤ):ℝ)/gridScale ≤ x
    push_cast
    rw [neg_div]
    linarith
  · exact hh.trans hr'

def vertexTail (d : IbNodeData) : GridInterval :=
  (-(Interval.ofRat (23/18))) - 2*d.w*gridPackedP d.s d.e + symmetric (vertexTailRadius d)

private theorem logistic_log_bound (p : ℝ) : -Real.log (1-logistic p) ≤ 1+|p| := by
  rw [logistic_one_sub,one_div,Real.log_inv,neg_neg,Real.log_le_iff_le_exp (by positivity),Real.exp_add]
  have he := Real.exp_le_exp.mpr (le_abs_self p)
  have h1 : 1 ≤ Real.exp |p| := by simpa using Real.exp_le_exp.mpr (abs_nonneg p)
  nlinarith [Real.exp_one_gt_two, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr Real.exp_one_gt_two.le)]

/-- This enclosure is valid at every photon node; it is inexpensive near the tails. -/
theorem vertexTail_mem {d : IbNodeData} (h : d.Valid) :
    vertexWeight (logistic ((d.j:ℝ)/11)) ∈ vertexTail d := by
  obtain ⟨hph,he,hm,ht,hm',ht',hp⟩ := h
  have hpe := (List.cons.inj hp).1
  let p := (d.j:ℝ)/11
  let x := logistic p
  let w := 1-x
  have hx := logistic_mem p
  have hw : w ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hxm : 0 < x := hx.1
  have hw0 : 0 < 1-x := hw.1
  have hsp : 0 < x^2/(1-x) := by positivity
  have hh := gridPhoton_mem d.j
  rw [hph] at hh
  obtain ⟨hX,hW,hS⟩ := hh
  have hP := gridPackedP_mem hsp hS he hpe
  have hJ : |p| ∈ (Interval.ofFrac (S := gridScale) d.j.natAbs 11) := by
    have h := Interval.mem_ofFrac (S := gridScale) (d.j.natAbs:ℤ) 11
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11)]
    have ha : (d.j.natAbs:ℝ) = |(d.j:ℝ)| := by
      have h := congrArg (fun n:ℤ => (n:ℝ)) (Int.natCast_natAbs d.j)
      simpa only [Int.cast_natCast,Int.cast_abs] using h
    simpa only [Int.cast_natCast,ha,Nat.cast_ofNat] using h
  have hRad : 21*(2+|p|)*w/x^2 ∈ vertexTailRadius d := by
    unfold vertexTailRadius
    interval_mem
  have hk := abs_kernM_le hw
  have hlog := logistic_log_bound p
  have hwpos : 0 < w := hw.1
  have hK : |w/x^2*kernM w| ≤ 21*(2+|p|)*w/x^2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ w/x^2)]
    have hh : |kernM w| ≤ 21*(2+|p|) := by linarith
    calc _ ≤ w/x^2*(21*(2+|p|)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have hRem := symmetric_mem hRad hK
  have hV : -(23/18:ℝ) - 2*w*ThreeLoop.piHatTwo (x^2/(1-x)) + w/x^2*kernM w ∈ vertexTail d := by
    unfold vertexTail
    interval_mem
  convert hV using 1
  unfold vertexWeight kernM
  change ThreeLoop.kappaFour x - 2*(1-x)*ThreeLoop.piHatTwo (x^2/(1-x)) = _
  rw [show 1-w=x by ring]
  have hwne : w ≠ 0 := hwpos.ne'
  have hxne : x ≠ 0 := hxm.ne'
  field_simp [hwne,hxne,hw0.ne']
  ring

end QED.FourLoop.MuonTau
end
