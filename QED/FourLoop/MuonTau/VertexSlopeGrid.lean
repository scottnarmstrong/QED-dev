module

public import QED.FourLoop.MuonTau.VertexSlope

/-! # Signed finite differences of the projected vertex sums -/

@[expose] public section

open QED.Numerics Set Finset

namespace QED.FourLoop.MuonTau

inductive SlopeKind where
  | Q | single | mixed

/-- The actual normalized finite difference at one outer node. -/
noncomputable def slopeRealNode (kind : SlopeKind) (mu : Bool) (a b other : ℝ) (j : ℤ) : ℝ :=
  let x := logistic ((j:ℝ)/11)
  let s := x^2/(1-x)
  let w := (1/11)*x*(1-x)*vertexWeight x
  let lo := (massCorner mu false:ℝ)
  let hi := (massCorner mu true:ℝ)
  match kind with
  | .Q => w*massSlope true s lo hi a b
  | .single => w*massSlope false s lo hi a b*(2*bubble 1 x+bubble a x+bubble b x)
  | .mixed => w*2*massSlope false s lo hi a b*bubble other x

/-- Outward enclosure of the normalized divided difference throughout the rectangle. -/
def slopeIntervalNode (kind : SlopeKind) (mu : Bool) (v : VertexNodeData) : GridInterval :=
  let d := v.d
  let w := (Interval.ofRat (1/11))*d.x*d.w*v.lam
  match kind with
  | .Q => w*massSlopeInterval d true mu
  | .single => w*massSlopeInterval d false mu*(2*gridPackedP d.s d.e+insertionSpan d false mu+insertionSpan d false mu)
  | .mixed => w*2*massSlopeInterval d false mu*insertionSpan d false (!mu)

theorem slopeIntervalNode_mem {v : VertexNodeData} (h : v.Valid) (kind : SlopeKind) (mu : Bool)
    {a b other : ℝ} (ha : (massCorner mu false:ℝ) ≤ a) (hab : a < b) (hb : b ≤ (massCorner mu true:ℝ))
    (ho : other ∈ Icc (massCorner (!mu) false:ℝ) (massCorner (!mu) true:ℝ)) :
    slopeRealNode kind mu a b other v.d.j ∈ slopeIntervalNode kind mu v := by
  let d := v.d
  obtain ⟨hd,hl⟩ := h
  have hd' : d.Valid := hd
  obtain ⟨hph,he,hm,ht,hm',ht',hp⟩ := hd'
  have hpe := (List.cons.inj hp).1
  let x := logistic ((d.j:ℝ)/11)
  let s := x^2/(1-x)
  have hx := logistic_mem ((d.j:ℝ)/11)
  have hsp : 0 < s := by
    have h1 : 0 < x := hx.1
    have h2 : 0 < 1-x := by linarith [hx.2]
    positivity
  have hh := gridPhoton_mem d.j
  rw [hph] at hh
  obtain ⟨hX,hW,hS⟩ := hh
  have hP := gridPackedP_mem hsp hS he hpe
  have hP' : bubble 1 x ∈ gridPackedP d.s d.e := by simpa [bubble,s] using hP
  have hW' : (1/11:ℝ)*x*(1-x)*vertexWeight x ∈ (Interval.ofRat (1/11))*d.x*d.w*v.lam := by interval_mem
  have hA := massSlopeInterval_mem hd true mu ha hab hb
  have hB := massSlopeInterval_mem hd false mu ha hab hb
  have hC : bubble a x ∈ insertionSpan d false mu :=
    insertionSpan_mem hd false mu ⟨ha,hab.le.trans hb⟩
  have hD : bubble b x ∈ insertionSpan d false mu :=
    insertionSpan_mem hd false mu ⟨ha.trans hab.le,hb⟩
  have hE : bubble other x ∈ insertionSpan d false (!mu) :=
    insertionSpan_mem hd false (!mu) ho
  cases kind
  · exact Interval.mem_mul hW' hA
  · exact Interval.mem_mul (Interval.mem_mul hW' hB)
      (Interval.mem_add (Interval.mem_add (Interval.mem_mul (Interval.mem_ofNat 2) hP') hC) hD)
  · exact Interval.mem_mul (Interval.mem_mul (Interval.mem_mul hW' (Interval.mem_ofNat 2)) hB) hE

/-- The finite quadrature column whose active mass is being varied. -/
noncomputable def varyingGrid (kind : SlopeKind) (a other : ℝ) : ℝ :=
  match kind with
  | .Q => singleIIaGrid a
  | .single => singleIIcGrid a
  | .mixed => mixedIIcGrid a other

/-- The exact positive scaling factor of the normalized difference. -/
noncomputable def slopeDelta (mu : Bool) (a b : ℝ) : ℝ :=
  (b^2-a^2)/(massCorner mu true:ℝ)^2

theorem varyingGrid_difference (kind : SlopeKind) (mu : Bool) {a b other : ℝ}
    (ha : (massCorner mu false:ℝ) ≤ a) (hab : a < b) (hb : b ≤ (massCorner mu true:ℝ)) :
    varyingGrid kind b other-varyingGrid kind a other =
      slopeDelta mu a b * (∑ j ∈ Finset.Icc (-638:ℤ) 748, slopeRealNode kind mu a b other j) := by
  have hlo : 0 < (massCorner mu false:ℝ) := by cases mu <;> norm_num [massCorner,muCorner,tauCorner]
  have ha0 := hlo.trans_le ha
  have hb0 := ha0.trans hab
  have hhi := hb0.trans_le hb
  have hd : slopeDelta mu a b ≠ 0 := by
    unfold slopeDelta
    have h : 0 < b^2-a^2 := by nlinarith
    exact (show 0 < (b^2-a^2)/(massCorner mu true:ℝ)^2 by positivity).ne'
  have he : (b^2-a^2)/(massCorner mu true:ℝ)^2 ≠ 0 := hd
  cases kind
  · unfold varyingGrid singleIIaGrid vertexProductGrid
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold vertexProductNode vertexProduct slopeRealNode massSlope slopeDelta insertion polarization
    dsimp only
    generalize logistic ((j:ℝ)/11) = x
    generalize x^2/(1-x) = t
    generalize ThreeLoop.piHatFour (a^2*t) = A
    generalize ThreeLoop.piHatFour (b^2*t) = B
    generalize (b^2-a^2)/(massCorner mu true:ℝ)^2 = δ at *
    field_simp [he]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    try ring
  · unfold varyingGrid singleIIcGrid vertexProductGrid
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold vertexProductNode vertexProduct slopeRealNode massSlope slopeDelta insertion bubble
    dsimp only
    generalize logistic ((j:ℝ)/11) = x
    generalize x^2/(1-x) = t
    generalize ThreeLoop.piHatTwo (a^2*t) = A
    generalize ThreeLoop.piHatTwo (b^2*t) = B
    generalize (b^2-a^2)/(massCorner mu true:ℝ)^2 = δ at *
    field_simp [he]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    try ring
  · unfold varyingGrid mixedIIcGrid vertexProductGrid
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold vertexProductNode vertexProduct slopeRealNode massSlope slopeDelta insertion bubble
    dsimp only
    generalize logistic ((j:ℝ)/11) = x
    generalize x^2/(1-x) = t
    generalize ThreeLoop.piHatTwo (a^2*t) = A
    generalize ThreeLoop.piHatTwo (b^2*t) = B
    generalize (b^2-a^2)/(massCorner mu true:ℝ)^2 = δ at *
    field_simp [he]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    try ring

/-- The mixed grid is symmetric in its two masses. -/
theorem mixedIIcGrid_comm (a b : ℝ) : mixedIIcGrid a b = mixedIIcGrid b a := by
  unfold mixedIIcGrid vertexProductGrid
  apply congrArg (fun t:ℝ => 2*t)
  apply Finset.sum_congr rfl
  intro j hj
  unfold vertexProductNode vertexProduct
  dsimp only
  ring

end QED.FourLoop.MuonTau
end
