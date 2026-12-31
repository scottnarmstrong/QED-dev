module

public import QED.FourLoop.MuonTau.IbGrid

/-! # The vertex weight on the same certified photon grid -/

@[expose] public section

open QED.Numerics Set

namespace QED.FourLoop.MuonTau

/-- Vertex enclosure with the electron subtraction evaluated by its certified spectral sum. -/
def vertexGridPacked (d : IbNodeData) (F : GridInterval) : GridInterval :=
  (2-d.x)/(d.x*(d.x-1))*(2*F)-2*d.w*gridPackedP d.s d.e

/-- The vertex arithmetic is sound when the stored photon and vertex inputs are certified. -/
theorem vertexGridPacked_mem {d : IbNodeData} (h : d.Valid) {F : GridInterval}
    (hF : gridFFour d.x d.w = F) :
    vertexWeight (logistic ((d.j:ℝ)/11)) ∈ vertexGridPacked d F := by
  obtain ⟨hph,he,hm,ht,hm',ht',hp⟩ := h
  have hpe := (List.cons.inj hp).1
  let x := logistic ((d.j:ℝ)/11)
  have hx := logistic_mem ((d.j:ℝ)/11)
  have hh := gridPhoton_mem d.j
  rw [hph] at hh
  obtain ⟨hX,hW,hS⟩ := hh
  have hsp : 0 < x^2/(1-x) := by
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1-x := by linarith [hx.2]
    positivity
  have hP := gridPackedP_mem hsp hS he hpe
  have hFF := gridFFour_mem hX hW hx
  rw [hF] at hFF
  unfold vertexGridPacked vertexWeight ThreeLoop.kappaFour
  exact Interval.mem_sub (Interval.mem_mul
    (Interval.mem_div (Interval.mem_sub (Interval.mem_ofNat 2) hX)
      (Interval.mem_mul hX (Interval.mem_sub hX Interval.mem_one)))
    (Interval.mem_mul (Interval.mem_ofNat 2) hFF))
    (Interval.mem_mul (Interval.mem_mul (Interval.mem_ofNat 2) hW) hP)

end QED.FourLoop.MuonTau
end
