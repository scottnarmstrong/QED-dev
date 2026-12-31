module

public import QED.FourLoop.MuonTau.VertexMassDifference
public import QED.FourLoop.MuonTau.VertexRule

/-! # Certified finite-difference intervals across the full mass rectangle -/

@[expose] public section

open QED.Numerics Set QED.TotalProof.LeptonInt

namespace QED.FourLoop.MuonTau

noncomputable def insertion (twoLoop : Bool) (u : ℝ) : ℝ :=
  if twoLoop then ThreeLoop.piHatFour u else ThreeLoop.piHatTwo u

theorem insertion_nonneg (twoLoop : Bool) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ insertion twoLoop u := by
  cases twoLoop
  · exact piHatTwo_nonneg hu
  · exact piHatFour_nonneg hu

theorem insertion_mono (twoLoop : Bool) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    insertion twoLoop u ≤ insertion twoLoop v := by
  cases twoLoop
  · exact piHatTwo_mono hu h
  · exact piHatFour_mono hu h

theorem insertion_difference (twoLoop : Bool) {b c : ℝ} (hb : 0 < b) (hc : b ≤ c) :
    (c-b)*(4/(4+c))*insertion twoLoop b/b ≤ insertion twoLoop c-insertion twoLoop b ∧
    insertion twoLoop c-insertion twoLoop b ≤ (c-b)*insertion twoLoop c/c := by
  cases twoLoop
  · exact piHatTwo_difference hb hc
  · exact piHatFour_difference hb hc

/-- The normalized divided difference in the squared mass ratio. -/
noncomputable def massSlope (twoLoop : Bool) (s lo hi a b : ℝ) : ℝ :=
  (insertion twoLoop (b^2*s)-insertion twoLoop (a^2*s))/((b^2-a^2)/hi^2)

/-- A uniform lower and upper bound from the spectral threshold and endpoint insertions. -/
theorem massSlope_bounds (twoLoop : Bool) {s lo hi a b : ℝ} (hs : 0 < s) (hlo : 0 < lo)
    (ha : lo ≤ a) (hab : a < b) (hb : b ≤ hi) :
    4/(4+hi^2*s)*insertion twoLoop (lo^2*s) ≤ massSlope twoLoop s lo hi a b ∧
    massSlope twoLoop s lo hi a b ≤ hi^2/lo^2*insertion twoLoop (hi^2*s) := by
  have ha0 := hlo.trans_le ha
  have hb0 := ha0.trans hab
  have hhi := hb0.trans_le hb
  have hsqa : lo^2 ≤ a^2 := by nlinarith
  have hsqb : a^2 < b^2 := by nlinarith
  have hsqh : b^2 ≤ hi^2 := by nlinarith
  have hsqp : lo^2 ≤ b^2 := hsqa.trans hsqb.le
  have hsqa' : a^2 ≤ hi^2 := hsqb.le.trans hsqh
  have hδ : 0 < (b^2-a^2)/hi^2 := by positivity
  have hD := insertion_difference twoLoop (by positivity : 0 < a^2*s) (by gcongr : a^2*s ≤ b^2*s)
  have hL := insertion_mono twoLoop (by positivity : 0 ≤ lo^2*s) (by gcongr : lo^2*s ≤ a^2*s)
  have hU := insertion_mono twoLoop (by positivity : 0 ≤ b^2*s) (by gcongr : b^2*s ≤ hi^2*s)
  have hN := insertion_nonneg twoLoop (by positivity : 0 ≤ lo^2*s)
  have hNa := hN.trans hL
  have hN' := insertion_nonneg twoLoop (by positivity : 0 ≤ b^2*s)
  have hRat : 1 ≤ hi^2/a^2 := (le_div_iff₀ (by positivity)).2 (by simpa using hsqa')
  have hRat' : hi^2/b^2 ≤ hi^2/lo^2 := by gcongr
  have hR : 4/(4+hi^2*s) ≤ 4/(4+b^2*s) := by gcongr
  unfold massSlope
  constructor
  · have hl : 4/(4+hi^2*s)*insertion twoLoop (lo^2*s) ≤
      (hi^2/a^2)*(4/(4+b^2*s))*insertion twoLoop (a^2*s) := by
        calc
          _ ≤ 1*(4/(4+b^2*s))*insertion twoLoop (a^2*s) := by rw [one_mul]; gcongr
          _ ≤ _ := by gcongr
    have h := (div_le_div_of_nonneg_right hD.1 hδ.le)
    have he : (b^2*s-a^2*s)*(4/(4+b^2*s))*insertion twoLoop (a^2*s)/(a^2*s)/((b^2-a^2)/hi^2) =
        hi^2/a^2*(4/(4+b^2*s))*insertion twoLoop (a^2*s) := by
      field_simp
    rw [he] at h
    exact hl.trans h
  · have h := div_le_div_of_nonneg_right hD.2 hδ.le
    have he : (b^2*s-a^2*s)*insertion twoLoop (b^2*s)/(b^2*s)/((b^2-a^2)/hi^2) =
        hi^2/b^2*insertion twoLoop (b^2*s) := by
      field_simp
    rw [he] at h
    exact h.trans (by gcongr)

def massCorner (mu high : Bool) : ℚ := if mu then muCorner high else tauCorner high

def packedCorner (d : IbNodeData) (mu high : Bool) : PackedAt :=
  if mu then (if high then d.mh else d.ml) else (if high then d.th else d.tl)

def insertionInterval (d : IbNodeData) (twoLoop mu high : Bool) : GridInterval :=
  let I := massArgument d.s (massCorner mu high)
  let D := packedCorner d mu high
  if twoLoop then gridPackedQ I D else gridPackedP I D

theorem insertionInterval_mem {d : IbNodeData} (hd : d.Valid) (twoLoop mu high : Bool) :
    insertion twoLoop ((massCorner mu high:ℝ)^2*(logistic ((d.j:ℝ)/11)^2/(1-logistic ((d.j:ℝ)/11)))) ∈
      insertionInterval d twoLoop mu high := by
  obtain ⟨hph,he,hm,ht,hm',ht',hp⟩ := hd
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
  have hM : (massCorner mu high:ℝ)^2*s ∈ massArgument d.s (massCorner mu high) :=
    Interval.mem_mul (Interval.mem_sq (Interval.mem_ofRat _)) hS
  have hMp : 0 < (massCorner mu high:ℝ)^2*s := by cases mu <;> cases high <;> norm_num [massCorner,muCorner,tauCorner] <;> positivity
  have hMC : checkDatum (massArgument d.s (massCorner mu high)) (packedCorner d mu high).u = true := by
    cases mu
    · cases high
      · exact ht
      · exact ht'
    · cases high
      · exact hm
      · exact hm'
  have hMP : packedSum (packedCorner d mu high).u = (packedCorner d mu high).value := by
    cases mu
    · cases high
      · exact hpt
      · exact hpt'
    · cases high
      · exact hpm
      · exact hpm'
  cases twoLoop
  · exact gridPackedP_mem hMp hM hMC hMP
  · exact gridPackedQ_mem hMp hM hMC hMP

/-- The span of outward endpoint intervals contains every number between them. -/
theorem span_mem {I J : GridInterval} {lo hi x : ℝ} (hl : lo ∈ I) (hh : hi ∈ J)
    (h1 : lo ≤ x) (h2 : x ≤ hi) : x ∈ Interval.span I J := by
  intro hOK
  have h : I.ok = true ∧ J.ok = true := by simpa [Interval.span,Bool.and_eq_true] using hOK
  exact ⟨(hl h.1).1.trans h1,h2.trans (hh h.2).2⟩

def insertionSpan (d : IbNodeData) (twoLoop mu : Bool) : GridInterval :=
  Interval.span (insertionInterval d twoLoop mu false) (insertionInterval d twoLoop mu true)

def massSlopeInterval (d : IbNodeData) (twoLoop mu : Bool) : GridInterval :=
  let l := insertionInterval d twoLoop mu false
  let h := insertionInterval d twoLoop mu true
  Interval.span (4/(4+massArgument d.s (massCorner mu true))*l)
    ((Interval.ofRat (massCorner mu true)).sq/(Interval.ofRat (massCorner mu false)).sq*h)

theorem massSlopeInterval_mem {d : IbNodeData} (hd : d.Valid) (twoLoop mu : Bool)
    {a b : ℝ} (ha : (massCorner mu false:ℝ) ≤ a) (hab : a < b) (hb : b ≤ (massCorner mu true:ℝ)) :
    massSlope twoLoop (logistic ((d.j:ℝ)/11)^2/(1-logistic ((d.j:ℝ)/11)))
      (massCorner mu false) (massCorner mu true) a b ∈ massSlopeInterval d twoLoop mu := by
  have hlo : 0 < (massCorner mu false:ℝ) := by cases mu <;> norm_num [massCorner,muCorner,tauCorner]
  let x := logistic ((d.j:ℝ)/11)
  let s := x^2/(1-x)
  have hx := logistic_mem ((d.j:ℝ)/11)
  have hs : 0 < s := by
    have h1 : 0 < x := hx.1
    have h2 : 0 < 1-x := by linarith [hx.2]
    positivity
  have h := massSlope_bounds twoLoop hs hlo ha hab hb
  have hL := insertionInterval_mem hd twoLoop mu false
  have hH := insertionInterval_mem hd twoLoop mu true
  have hh := gridPhoton_mem d.j
  rw [hd.1] at hh
  have hS := hh.2.2
  have hM : (massCorner mu true:ℝ)^2*s ∈ massArgument d.s (massCorner mu true) :=
    Interval.mem_mul (Interval.mem_sq (Interval.mem_ofRat _)) hS
  have h1 : 4/(4+(massCorner mu true:ℝ)^2*s)*insertion twoLoop ((massCorner mu false:ℝ)^2*s) ∈
      4/(4+massArgument d.s (massCorner mu true))*insertionInterval d twoLoop mu false := by interval_mem
  have h2 : (massCorner mu true:ℝ)^2/(massCorner mu false:ℝ)^2*insertion twoLoop ((massCorner mu true:ℝ)^2*s) ∈
      (Interval.ofRat (massCorner mu true)).sq/(Interval.ofRat (massCorner mu false)).sq*insertionInterval d twoLoop mu true := by interval_mem
  exact span_mem h1 h2 h.1 h.2

theorem insertionSpan_mem {d : IbNodeData} (hd : d.Valid) (twoLoop mu : Bool)
    {a : ℝ} (ha : a ∈ Icc (massCorner mu false:ℝ) (massCorner mu true:ℝ)) :
    insertion twoLoop (a^2*(logistic ((d.j:ℝ)/11)^2/(1-logistic ((d.j:ℝ)/11)))) ∈ insertionSpan d twoLoop mu := by
  have hlo : 0 < (massCorner mu false:ℝ) := by cases mu <;> norm_num [massCorner,muCorner,tauCorner]
  let x := logistic ((d.j:ℝ)/11)
  let s := x^2/(1-x)
  have hx := logistic_mem ((d.j:ℝ)/11)
  have hs : 0 < s := by
    have h1 : 0 < x := hx.1
    have h2 : 0 < 1-x := by linarith [hx.2]
    positivity
  have ha0 := hlo.le.trans ha.1
  exact span_mem (insertionInterval_mem hd twoLoop mu false) (insertionInterval_mem hd twoLoop mu true)
    (insertion_mono twoLoop (by positivity) (by gcongr; exact ha.1))
    (insertion_mono twoLoop (by positivity) (by gcongr; exact ha.2))

end QED.FourLoop.MuonTau
end
