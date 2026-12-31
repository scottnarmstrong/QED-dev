module

public import QED.FourLoop.MuonTau.VertexTailGrid
public import QED.FourLoop.MuonTau.IbBlocks

/-! # Checked interval data for the signed vertex integrals -/

@[expose] public section

open QED.Numerics Set Finset

namespace QED.FourLoop.MuonTau

structure VertexNodeData where
  d : IbNodeData
  lam : GridInterval

def VertexNodeData.Valid (v : VertexNodeData) : Prop :=
  v.d.Valid ∧ vertexWeight (logistic ((v.d.j:ℝ)/11)) ∈ v.lam

/-- The five nonzero signed vertex columns. -/
inductive VertexColumn where
  | aMu | aTau | cMu | cTau | cMixed

/-- The projected real summand, including the step. -/
noncomputable def vertexRealNode (high : Bool) (c : VertexColumn) (j : ℤ) : ℝ :=
  let x := logistic ((j:ℝ)/11)
  let y := (muCorner high:ℝ)
  let z := (tauCorner high:ℝ)
  let w := (1/11)*x*(1-x)*vertexWeight x
  let p := bubble 1 x
  let m := bubble y x
  let t := bubble z x
  match c with
  | .aMu => w*polarization y x
  | .aTau => w*polarization z x
  | .cMu => w*m*(2*p+m)
  | .cTau => w*t*(2*p+t)
  | .cMixed => w*2*m*t

/-- The same projected node evaluated with outward fixed-point intervals. -/
def vertexIntervalNode (high : Bool) (c : VertexColumn) (v : VertexNodeData) : GridInterval :=
  let d := v.d
  let M := massArgument d.s (muCorner high)
  let T := massArgument d.s (tauCorner high)
  let md := if high then d.mh else d.ml
  let td := if high then d.th else d.tl
  let w := (Interval.ofRat (1/11))*d.x*d.w*v.lam
  let p := gridPackedP d.s d.e
  let m := gridPackedP M md
  let t := gridPackedP T td
  match c with
  | .aMu => w*gridPackedQ M md
  | .aTau => w*gridPackedQ T td
  | .cMu => w*m*(2*p+m)
  | .cTau => w*t*(2*p+t)
  | .cMixed => w*2*m*t
theorem vertexIntervalNode_mem {v : VertexNodeData} (h : v.Valid) (high : Bool) (c : VertexColumn) :
    vertexRealNode high c v.d.j ∈ vertexIntervalNode high c v := by
  let d := v.d
  obtain ⟨hd,hl⟩ := h
  have hd' : d.Valid := hd
  obtain ⟨hph,he,hm,ht,hm',ht',hp⟩ := hd'
  have hpe := (List.cons.inj hp).1
  have hpm := (List.cons.inj (List.cons.inj hp).2).1
  have hpt := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
  have hpm' := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).2).1
  have hpt' := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).2).2).1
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
  have hM : (muCorner high:ℝ)^2*s ∈ massArgument d.s (muCorner high) := Interval.mem_mul (Interval.mem_sq (Interval.mem_ofRat _)) hS
  have hT : (tauCorner high:ℝ)^2*s ∈ massArgument d.s (tauCorner high) := Interval.mem_mul (Interval.mem_sq (Interval.mem_ofRat _)) hS
  have hMp : 0 < (muCorner high:ℝ)^2*s := by cases high <;> norm_num [muCorner] <;> positivity
  have hTp : 0 < (tauCorner high:ℝ)^2*s := by cases high <;> norm_num [tauCorner] <;> positivity
  have hMC : checkDatum (massArgument d.s (muCorner high)) (if high then d.mh else d.ml).u = true := by
    cases high
    · exact hm
    · exact hm'
  have hTC : checkDatum (massArgument d.s (tauCorner high)) (if high then d.th else d.tl).u = true := by
    cases high
    · exact ht
    · exact ht'
  have hMP : packedSum (if high then d.mh else d.ml).u = (if high then d.mh else d.ml).value := by cases high <;> assumption
  have hTP : packedSum (if high then d.th else d.tl).u = (if high then d.th else d.tl).value := by cases high <;> assumption
  have hB := gridPackedP_mem hMp hM hMC hMP
  have hC := gridPackedQ_mem hMp hM hMC hMP
  have hD := gridPackedP_mem hTp hT hTC hTP
  have hE := gridPackedQ_mem hTp hT hTC hTP
  have hW' : (1/11:ℝ)*x*(1-x)*vertexWeight x ∈ (Interval.ofRat (1/11))*d.x*d.w*v.lam := by interval_mem
  have hP' : bubble 1 x ∈ gridPackedP d.s d.e := by simpa [bubble,s] using hP
  cases c
  · exact Interval.mem_mul hW' hC
  · exact Interval.mem_mul hW' hE
  · exact Interval.mem_mul (Interval.mem_mul hW' hB) (Interval.mem_add (Interval.mem_mul (Interval.mem_ofNat 2) hP') hB)
  · exact Interval.mem_mul (Interval.mem_mul hW' hD) (Interval.mem_add (Interval.mem_mul (Interval.mem_ofNat 2) hP') hD)
  · exact Interval.mem_mul (Interval.mem_mul (Interval.mem_mul hW' (Interval.mem_ofNat 2)) hB) hD

end QED.FourLoop.MuonTau
end
