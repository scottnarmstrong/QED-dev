module

public import QED.FourLoop.MuonTau.InnerQuadrature
public import QED.FourLoop.MuonTau.SpectralTreeData

/-! # Real error of the complete packed two-loop spectral sum -/

@[expose] public section

open Set QED.Numerics

namespace QED.FourLoop.MuonTau

namespace SpectralTree

/-- Add the per-leaf error charges in the first lane. -/
theorem first_error {t : SpectralTree} {u : ℕ} {f : ℤ → ℝ} {ε : ℝ}
    (h : t.All (fun j a q _ => |f j - ((q * (packedScale*packedScale/(a+u)) : ℕ) : ℝ) /
      (packedScale:ℝ)^2| ≤ ε)) :
    |t.realSum f - (t.first u : ℝ) / (packedScale:ℝ)^2| ≤ t.size * ε := by
  induction t with
  | leaf j a p q => simpa [All,realSum,first,size] using h
  | branch l r hl hr =>
    have hh : l.All _ ∧ r.All _ := h
    simp only [realSum,first,size,Nat.cast_add]
    rw [add_div,add_mul,show l.realSum f + r.realSum f -
      ((l.first u:ℝ)/(packedScale:ℝ)^2 + (r.first u:ℝ)/(packedScale:ℝ)^2) =
        (l.realSum f - (l.first u:ℝ)/(packedScale:ℝ)^2) +
        (r.realSum f - (r.first u:ℝ)/(packedScale:ℝ)^2) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hl hh.1) (hr hh.2))


/-- The per-leaf error follows from the checked enclosures and positive threshold. -/
theorem second_leaf_errors {t : SpectralTree} (hc : t.check = true) (hv : t.Valid)
    {u : ℝ} {U : ℕ} (hu : 0 ≤ u) (eu : |u - (U:ℝ)/packedScale| ≤ (spectralEps:ℝ)) :
    t.All (fun j a _ q => |innerQNode u j - ((q*(packedScale*packedScale/(a+U)) : ℕ):ℝ) /
      (packedScale:ℝ)^2| ≤ 2*(spectralEps:ℝ)) := by
  induction t with
  | leaf j a p q =>
    have hV : packedScale ≤ a ∧ p ≤ packedScale ∧ q ≤ packedScale := hv
    have hC : checkSpectralNode j a p q = true := hc
    obtain ⟨ea, ep, eq⟩ := checkSpectralNode_sound hC
    let v := logistic ((j:ℝ)/7)
    have hmem := logistic_mem ((j:ℝ)/7)
    have hden : 0 < (1-v)*(1+v) := mul_pos (by linarith [hmem.2]) (by linarith [hmem.1])
    have hden' : (1-v)*(1+v) ≤ 1 := by nlinarith [sq_nonneg v]
    have ha : 4 ≤ 4/((1-v)*(1+v)) := by
      rw [le_div_iff₀ hden]
      linarith
    have hε : (spectralEps:ℝ) ≤ 1 := by norm_num [spectralEps]
    have hA : 3 ≤ (a:ℝ)/packedScale := by
      have h := (abs_le.mp ea).2
      change 4/((1-v)*(1+v)) - (a:ℝ)/packedScale ≤ (spectralEps:ℝ) at h
      linarith
    have hscale : 1/(packedScale:ℝ) ≤ (spectralEps:ℝ) := by norm_num [packedScale,spectralEps]
    exact packed_leaf_error (by linarith : 3 ≤ 4/((1-v)*(1+v))) hA hu hV.2.2 hscale ea eu eq
  | branch l r hl hr =>
    have hV : l.Valid ∧ r.Valid := hv
    have hC : l.check = true ∧ r.check = true := by simpa only [check, Bool.and_eq_true] using hc
    exact ⟨hl hC.1 hV.1,hr hC.2 hV.2⟩


/-- The per-leaf error follows from the checked enclosures and positive threshold. -/
theorem first_leaf_errors {t : SpectralTree} (hc : t.check = true) (hv : t.Valid)
    {u : ℝ} {U : ℕ} (hu : 0 ≤ u) (eu : |u - (U:ℝ)/packedScale| ≤ (spectralEps:ℝ)) :
    t.All (fun j a q _ => |innerPNode u j - ((q*(packedScale*packedScale/(a+U)) : ℕ):ℝ) /
      (packedScale:ℝ)^2| ≤ 2*(spectralEps:ℝ)) := by
  induction t with
  | leaf j a p q =>
    have hV : packedScale ≤ a ∧ p ≤ packedScale ∧ q ≤ packedScale := hv
    have hC : checkSpectralNode j a p q = true := hc
    obtain ⟨ea, ep, eq⟩ := checkSpectralNode_sound hC
    let v := logistic ((j:ℝ)/7)
    have hmem := logistic_mem ((j:ℝ)/7)
    have hden : 0 < (1-v)*(1+v) := mul_pos (by linarith [hmem.2]) (by linarith [hmem.1])
    have hden' : (1-v)*(1+v) ≤ 1 := by nlinarith [sq_nonneg v]
    have ha : 4 ≤ 4/((1-v)*(1+v)) := by
      rw [le_div_iff₀ hden]
      linarith
    have hε : (spectralEps:ℝ) ≤ 1 := by norm_num [spectralEps]
    have hA : 3 ≤ (a:ℝ)/packedScale := by
      have h := (abs_le.mp ea).2
      change 4/((1-v)*(1+v)) - (a:ℝ)/packedScale ≤ (spectralEps:ℝ) at h
      linarith
    have hscale : 1/(packedScale:ℝ) ≤ (spectralEps:ℝ) := by norm_num [packedScale,spectralEps]
    exact packed_leaf_error (by linarith : 3 ≤ 4/((1-v)*(1+v))) hA hu hV.2.1 hscale ea eu (by convert ep using 1 <;> ring)
  | branch l r hl hr =>
    have hV : l.Valid ∧ r.Valid := hv
    have hC : l.check = true ∧ r.check = true := by simpa only [check, Bool.and_eq_true] using hc
    exact ⟨hl hC.1 hV.1,hr hC.2 hV.2⟩

end SpectralTree

private theorem spectralTree_indices : spectralTree.indices =
    (List.range 757).map (fun n : ℕ => (n:ℤ)-252) := by decide +kernel

private theorem spectralTree_realSum (f : ℤ → ℝ) :
    spectralTree.realSum f = ∑ j ∈ Finset.Icc (-252:ℤ) 504, f j := by
  rw [SpectralTree.realSum_eq, spectralTree_indices]
  have hm : Function.Injective (fun n : ℕ => (n:ℤ)-252) := by
    intro a b h
    change (a:ℤ)-252 = (b:ℤ)-252 at h
    omega
  have hn : ((List.range 757).map (fun n : ℕ => (n:ℤ)-252)).Nodup :=
    (List.nodup_range).map hm
  rw [← List.sum_toFinset _ hn]
  apply congrArg (fun s : Finset ℤ => ∑ j ∈ s, f j)
  ext j
  simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · intro h
    exact ⟨(j+252).toNat, by omega, by omega⟩

/-- The packed integer result encloses the normalized real two-loop insertion to 2.1e-23. -/
theorem packedQ_error {u : ℝ} {U : ℕ} (hu : 0 < u)
    (eu : |u - (U:ℝ)/packedScale| ≤ (spectralEps:ℝ)) :
    |ThreeLoop.piHatFour u / u - ((packedSum U / packedLane : ℕ):ℝ)/(packedScale:ℝ)^2| ≤ 21e-24 := by
  rw [← spectralTree_packed, SpectralTree.div_eq_second spectralTree_valid spectralTree_no_carry]
  have h := spectralTree.second_error (SpectralTree.second_leaf_errors spectralTree_check spectralTree_valid hu.le eu)
  rw [spectralTree_realSum] at h
  change |innerQRule u - (spectralTree.second U:ℝ)/(packedScale:ℝ)^2| ≤ _ at h
  have hs : spectralTree.size = 757 := by decide +kernel
  rw [hs] at h
  have h' := innerQRule_error hu
  rw [abs_sub_comm] at h'
  have e : ThreeLoop.piHatFour u/u - (spectralTree.second U:ℝ)/(packedScale:ℝ)^2 =
      (ThreeLoop.piHatFour u/u - innerQRule u) +
      (innerQRule u - (spectralTree.second U:ℝ)/(packedScale:ℝ)^2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hε : (757:ℝ)*(2*(spectralEps:ℝ)) ≤ 1e-24 := by norm_num [spectralEps]
  linarith


/-- The packed integer result encloses the normalized real one-loop insertion to 2.1e-23. -/
theorem packedP_error {u : ℝ} {U : ℕ} (hu : 0 < u)
    (eu : |u - (U:ℝ)/packedScale| ≤ (spectralEps:ℝ)) :
    |ThreeLoop.piHatTwo u / u - ((packedSum U % packedLane : ℕ):ℝ)/(packedScale:ℝ)^2| ≤ 21e-24 := by
  rw [← spectralTree_packed, SpectralTree.mod_eq_first spectralTree_valid spectralTree_no_carry]
  have h := spectralTree.first_error (SpectralTree.first_leaf_errors spectralTree_check spectralTree_valid hu.le eu)
  rw [spectralTree_realSum] at h
  change |innerPRule u - (spectralTree.first U:ℝ)/(packedScale:ℝ)^2| ≤ _ at h
  have hs : spectralTree.size = 757 := by decide +kernel
  rw [hs] at h
  have h' := innerPRule_error hu
  rw [abs_sub_comm] at h'
  have e : ThreeLoop.piHatTwo u/u - (spectralTree.first U:ℝ)/(packedScale:ℝ)^2 =
      (ThreeLoop.piHatTwo u/u - innerPRule u) +
      (innerPRule u - (spectralTree.first U:ℝ)/(packedScale:ℝ)^2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hε : (757:ℝ)*(2*(spectralEps:ℝ)) ≤ 1e-24 := by norm_num [spectralEps]
  linarith

end QED.FourLoop.MuonTau
end
