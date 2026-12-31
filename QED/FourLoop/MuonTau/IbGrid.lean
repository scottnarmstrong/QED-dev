module

public import QED.FourLoop.MuonTau.SpectralRuleSound
public import QED.FourLoop.MuonTau.IbRule

/-! # Fixed-point intervals for the I(b) finite rule -/

@[expose] public section

open QED.Numerics Finset Set

namespace QED.FourLoop.MuonTau

/-- Fixed-point padding for the certified normalized inner error. -/
def innerPadding : GridInterval := ⟨-281563966528794539091054524962322768677066682232440260932194790318157044631544486512839360261504971981490669021916207067928831539051, 281563966528794539091054524962322768677066682232440260932194790318157044631544486512839360261504971981490669021916207067928831539051, true⟩

theorem innerPadding_mem {x : ℝ} (h : |x| ≤ 21e-24) : x ∈ innerPadding := by
  have hD : (21e-24:ℝ) ≤ (281563966528794539091054524962322768677066682232440260932194790318157044631544486512839360261504971981490669021916207067928831539051:ℝ) / gridScale := by norm_num [gridScale]
  obtain ⟨hl,hh⟩ := abs_le.mp h
  intro hok
  constructor
  · change ((-281563966528794539091054524962322768677066682232440260932194790318157044631544486512839360261504971981490669021916207067928831539051:ℤ):ℝ)/gridScale ≤ x
    push_cast
    rw [neg_div]
    linarith
  · change ((281563966528794539091054524962322768677066682232440260932194790318157044631544486512839360261504971981490669021916207067928831539051:ℤ):ℝ)/gridScale ≥ x
    push_cast
    linarith

/-- Convert one integer lane into an interval with its proved inner-rule charge. -/
def gridLane (n : ℕ) : GridInterval :=
  Interval.ofFrac n (packedScale^2) + innerPadding

theorem gridLane_mem {x : ℝ} {n : ℕ}
    (h : |x - (n:ℝ)/(packedScale:ℝ)^2| ≤ 21e-24) : x ∈ gridLane n := by
  have hn : (n:ℝ)/(packedScale:ℝ)^2 ∈ (Interval.ofFrac (S := gridScale) n (packedScale^2)) := by
    have h := Interval.mem_ofFrac (S := gridScale) (n:ℤ) (packedScale^2)
    push_cast at h
    exact h
  have hh := Interval.mem_add hn (innerPadding_mem h)
  rw [show (n:ℝ)/(packedScale:ℝ)^2 + (x - (n:ℝ)/(packedScale:ℝ)^2) = x by ring] at hh
  exact hh

/-- The integer squared argument and packed numerator at one node. -/
structure PackedAt where
  u : ℕ
  value : ℕ

/-- The actual insertion enclosures are obtained from the checked packed lanes. -/
def gridPackedP (I : GridInterval) (d : PackedAt) : GridInterval :=
  I * gridLane (d.value % packedLane)
def gridPackedQ (I : GridInterval) (d : PackedAt) : GridInterval :=
  I * gridLane (d.value / packedLane)

theorem gridPackedP_mem {I : GridInterval} {d : PackedAt} {u : ℝ}
    (hu : 0 < u) (hI : u ∈ I) (hc : checkDatum I d.u = true) (hp : packedSum d.u = d.value) :
    ThreeLoop.piHatTwo u ∈ gridPackedP I d := by
  have h := packedP_error hu (checkDatum_sound hI hc)
  rw [hp] at h
  have hh := Interval.mem_mul hI (gridLane_mem h)
  rw [show u*(ThreeLoop.piHatTwo u/u) = ThreeLoop.piHatTwo u by field_simp] at hh
  exact hh

theorem gridPackedQ_mem {I : GridInterval} {d : PackedAt} {u : ℝ}
    (hu : 0 < u) (hI : u ∈ I) (hc : checkDatum I d.u = true) (hp : packedSum d.u = d.value) :
    ThreeLoop.piHatFour u ∈ gridPackedQ I d := by
  have h := packedQ_error hu (checkDatum_sound hI hc)
  rw [hp] at h
  have hh := Interval.mem_mul hI (gridLane_mem h)
  rw [show u*(ThreeLoop.piHatFour u/u) = ThreeLoop.piHatFour u by field_simp] at hh
  exact hh

/-- Input for one outer node and the three species at both rectangle corners. -/
structure IbNodeData where
  j : ℤ
  x : GridInterval
  w : GridInterval
  s : GridInterval
  e : PackedAt
  ml : PackedAt
  tl : PackedAt
  mh : PackedAt
  th : PackedAt

def muCorner (high : Bool) : ℚ := if high then 0.00483633181 else 0.00483633159
def tauCorner (high : Bool) : ℚ := if high then 0.000287604 else 0.000287566

def massArgument (S : GridInterval) (y : ℚ) : GridInterval := (Interval.ofRat y).sq*S

/-- The stored photon node and all five arguments have certified input enclosures. -/
def IbNodeData.Valid (d : IbNodeData) : Prop :=
  gridPhoton d.j = (d.x,d.w,d.s) ∧
  checkDatum d.s d.e.u = true ∧
  checkDatum (massArgument d.s (muCorner false)) d.ml.u = true ∧
  checkDatum (massArgument d.s (tauCorner false)) d.tl.u = true ∧
  checkDatum (massArgument d.s (muCorner true)) d.mh.u = true ∧
  checkDatum (massArgument d.s (tauCorner true)) d.th.u = true ∧
  [packedSum d.e.u,packedSum d.ml.u,packedSum d.tl.u,packedSum d.mh.u,packedSum d.th.u] =
  [d.e.value,d.ml.value,d.tl.value,d.mh.value,d.th.value]

/-- The three I(b) columns. -/
inductive IbColumn where
  | muon | tau | mixed

/-- One projected finite quadrature node with exact real insertions. -/
noncomputable def ibRealNode (high : Bool) (c : IbColumn) (j : ℤ) : ℝ :=
  let x := logistic ((j:ℝ)/11)
  let y := (muCorner high:ℝ)
  let z := (tauCorner high:ℝ)
  match c with
  | .muon => 2*(pairNode 1 y j + pairNode y 1 j + pairNode y y j)
  | .tau => 2*(pairNode 1 z j + pairNode z 1 j + pairNode z z j)
  | .mixed => 2*(pairNode y z j + pairNode z y j)

/-- Outward interval of the projected finite quadrature node. -/
def ibIntervalNode (high : Bool) (c : IbColumn) (d : IbNodeData) : GridInterval :=
  let M := massArgument d.s (muCorner high)
  let T := massArgument d.s (tauCorner high)
  let md := if high then d.mh else d.ml
  let td := if high then d.th else d.tl
  let p := gridPackedP d.s d.e
  let q := gridPackedQ d.s d.e
  let m := gridPackedP M md
  let b := gridPackedQ M md
  let t := gridPackedP T td
  let r := gridPackedQ T td
  let w := (Interval.ofRat (1/11))*d.x*d.w*d.w*2
  match c with
  | .muon => w*(p*b+m*q+m*b)
  | .tau => w*(p*r+t*q+t*r)
  | .mixed => w*(m*r+t*b)

private theorem massArgument_mem {s : ℝ} {S : GridInterval} (hs : s ∈ S) (y : ℚ) :
    (y:ℝ)^2*s ∈ massArgument S y := Interval.mem_mul (Interval.mem_sq (Interval.mem_ofRat y)) hs

private theorem ibIntervalNode_mem' (d : IbNodeData) (high : Bool) (h : d.Valid)
    (c : IbColumn) : ibRealNode high c d.j ∈ ibIntervalNode high c d := by
  obtain ⟨hph,he,hm,ht,hm',ht',hp⟩ := h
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
  have hQ := gridPackedQ_mem hsp hS he hpe
  have hM : (muCorner high:ℝ)^2*s ∈ massArgument d.s (muCorner high) := massArgument_mem hS _
  have hT : (tauCorner high:ℝ)^2*s ∈ massArgument d.s (tauCorner high) := massArgument_mem hS _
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
  have hW' : (1/11:ℝ)*x*(1-x)*(1-x)*2 ∈ (Interval.ofRat (1/11))*d.x*d.w*d.w*2 := by interval_mem
  let p := ThreeLoop.piHatTwo s
  let q := ThreeLoop.piHatFour s
  let m := ThreeLoop.piHatTwo ((muCorner high:ℝ)^2*s)
  let b := ThreeLoop.piHatFour ((muCorner high:ℝ)^2*s)
  let t := ThreeLoop.piHatTwo ((tauCorner high:ℝ)^2*s)
  let r := ThreeLoop.piHatFour ((tauCorner high:ℝ)^2*s)
  cases c
  · have h' : (1/11:ℝ)*x*(1-x)*(1-x)*2*(p*b+m*q+m*b) ∈ ibIntervalNode high .muon d := by
      unfold ibIntervalNode
      dsimp only
      exact Interval.mem_mul hW' (Interval.mem_add (Interval.mem_add (Interval.mem_mul hP hC) (Interval.mem_mul hB hQ)) (Interval.mem_mul hB hC))
    convert h' using 1
    unfold ibRealNode pairNode p q m b s x bubble polarization
    dsimp only
    try simp only [one_pow, one_mul]
    ring
  · have h' : (1/11:ℝ)*x*(1-x)*(1-x)*2*(p*r+t*q+t*r) ∈ ibIntervalNode high .tau d := by
      unfold ibIntervalNode
      dsimp only
      exact Interval.mem_mul hW' (Interval.mem_add (Interval.mem_add (Interval.mem_mul hP hE) (Interval.mem_mul hD hQ)) (Interval.mem_mul hD hE))
    convert h' using 1
    unfold ibRealNode pairNode p q t r s x bubble polarization
    dsimp only
    try simp only [one_pow, one_mul]
    ring
  · have h' : (1/11:ℝ)*x*(1-x)*(1-x)*2*(m*r+t*b) ∈ ibIntervalNode high .mixed d := by
      unfold ibIntervalNode
      dsimp only
      exact Interval.mem_mul hW' (Interval.mem_add (Interval.mem_mul hB hE) (Interval.mem_mul hD hC))
    convert h' using 1
    unfold ibRealNode pairNode m b t r s x bubble polarization
    dsimp only
    try simp only [one_pow, one_mul]
    ring

theorem ibIntervalNode_mem {d : IbNodeData} (h : d.Valid) (high : Bool) (c : IbColumn) :
    ibRealNode high c d.j ∈ ibIntervalNode high c d := ibIntervalNode_mem' d high h c

end QED.FourLoop.MuonTau
end
