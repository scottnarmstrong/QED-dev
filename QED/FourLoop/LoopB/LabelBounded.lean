/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelHeads
public import QED.FourLoop.LoopB.LabelHeadSet
public import QED.FourLoop.LoopB.LabelHigher

/-!
# Relations between labels that are bounded at `d = 4`

`SysCert.Ok.vanishes` and `OrdCert.Ok.vanishes` ask that the labels pass the test
`Families.convLab`. The proofs only use that the integrals of these labels are bounded near
`d = 4`. Here the hypothesis is this property, so that any test of convergence can be used. The
conclusions are the same.

* `BoundedLab`: the integral of a label is bounded near `d = 4`, locally uniformly in the mass;
* `BoundedLab.of_convLab`: this holds for a label which passes `Families.convLab`;
* `SysTab.Bounded`: the shared tables have passed all tests, and the labels are bounded;
* `SysCert.Ok.vanishes_of_bounded`, `SysCert.Ok.vanishes_off_of_bounded`,
  `OrdCert.Ok.vanishes_of_bounded`: **the form of a certificate tends to zero** for `d → 4`.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.NumberB

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open Filter Topology Asymptotics
open QED.DimReg.GaussCert (Chg)
open QED.FourLoop.Passage (evp continuous_evp)
open QED.FourLoop.SetThree.Num (toFour toFour_dims toFour_pos irr_of_dims)
open QED.FourLoop.LoopB.Families (sys zeroLab convLab tabFree tabFree_all moves_free prob slopeSide
  labsOk labsOk_sound OpFree Lab fitsAt_of zeroLab_eq partsFree_of movesGood_free)
open QED.FourLoop.LoopB.Passage

/-- **The integral of the label `L` is bounded near `d = 4`**, locally uniformly in `x > 0`. -/
def BoundedLab (L : ℕ) : Prop :=
  ∀ x₀ : ℝ, 0 < x₀ → (fun p : ℝ × ℝ => lab p.1 p.2 L) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ)

theorem BoundedLab.of_convLab {L : ℕ} (h : convLab L = true) : BoundedLab L := fun x₀ h0 => by
  have h1 := isBigO_convLab h h0
  simp only [pow_zero] at h1
  exact h1.trans (isBigO_of_le _ (g := fun _ => (1 : ℝ)) (by simp))

section Limit

variable {B : QED.Algebra.RowCert.Box} {k : ℕ}

/-- **The sum of the blocks, divided by `(d - 4) ^ k`, tends to zero**, if it is reduced to zero
modulo `(d - 4) ^ (k + 1)` and the labels of the remainder are bounded. -/
theorem tendsto_blocks_of_bounded {tab : QED.Algebra.RowCert.Tab} {l : List (ℕ × Side)}
    (red : ReducesAt B (sys tab) (k + 1) (fun L => BoundedLab L) (fun _ => l) 1)
    (hA : tab.All (OpFree B)) (labs : labsOk l = true) {x₀ : ℝ} (h0 : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ => (l.map fun b =>
      ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k * valS b.2 p).sum) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
  obtain ⟨f, h1, h2⟩ := red Lab (fitsAt_of (hA.imp fun _ _ h => h.1))
    fun _ _ b hb u hu => labsOk_sound labs hb hu
  have h3 : (fun p : ℝ × ℝ => f.sum fun L q => ev (p.2 : ℂ) ((p.1 : ℂ) - 4) q *
      lab p.1 p.2 L) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ) := by
    simp only [Finsupp.sum]
    refine IsBigO.fun_sum fun L hL => ?_
    have h4 : Tendsto (fun p : ℝ × ℝ => ev (p.2 : ℂ) ((p.1 : ℂ) - 4) (f L)) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (ev (x₀ : ℂ) 0 (f L))) := by
      have h5 : Continuous fun q : ℂ × ℂ => ev q.1 q.2 (f L) := continuous_ev _
      exact (h5.tendsto (x₀, 0)).comp ((((Complex.continuous_ofReal.tendsto x₀).comp
        tendsto_snd).prodMk_nhds (tendsto_y x₀)))
    have h7 := (h4.isBigO_one (F := ℝ)).mul (h1 L hL x₀ h0)
    simpa using h7
  have h5 : Tendsto (fun p : ℝ × ℝ => (((p.1 : ℂ) - 4) * f.sum fun L q =>
      ev (p.2 : ℂ) ((p.1 : ℂ) - 4) q * lab p.1 p.2 L).re) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    have h6 : (fun p : ℝ × ℝ => (p.1 : ℂ) - 4) =o[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_y x₀)
    have h6 := h6.mul_isBigO h3
    simp only [mul_one] at h6
    have h7 := (Complex.continuous_re.tendsto 0).comp ((isLittleO_one_iff ℝ).1 h6)
    rwa [Complex.zero_re] at h7
  refine h5.congr' ?_
  filter_upwards [toFour_dims.prod_mk (lt_mem_nhds h0), toFour_pos x₀] with p hp hy
  have h6 := h2 (lab p.1 p.2) (p.2 : ℂ) ((p.1 : ℂ) - 4)
    (Tab.sound (hA.imp fun _ _ h => h.2.2 _ _ (irr_of_dims hp.1) (zero_lt_four.trans hp.1.1) hp.2)
      fun L hL hz => zeroLab_eq (irr_of_dims hp.1) (zero_lt_four.trans hp.1.1) hp.2 hL hz)
  rw [Finset.sum_range_one] at h6
  have e1 : ((p.1 : ℂ) - 4) = ((p.1 - 4 : ℝ) : ℂ) := by push_cast; ring
  have h7 : (sidesVal B (lab p.1 p.2) (p.2 : ℂ) ((p.1 : ℂ) - 4) l).re =
      (l.map fun b => ev p.2 (p.1 - 4) (B.pol b.1) * valS b.2 p).sum := by
    clear h2 h6 red labs h1 h3 h5
    induction l with
    | nil => simp [sidesVal]
    | cons b l ih =>
      rw [List.map_cons, List.sum_cons, ← ih, sidesVal, List.map_cons, List.sum_cons,
        Complex.add_re, sidesVal]
      congr 1
      rw [e1, ev_real, Complex.re_ofReal_mul, ← e1]
      rfl
  have h8 : (l.map fun b => ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k * valS b.2 p).sum =
      (l.map fun b => ev p.2 (p.1 - 4) (B.pol b.1) * valS b.2 p).sum / (p.1 - 4) ^ k := by
    rw [div_eq_inv_mul, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun b _ => by ring)
  rw [h8, ← h7, h6, eq_div_iff (pow_ne_zero k hy.ne'), pow_succ, mul_assoc, e1,
    ← Complex.ofReal_pow]
  simp only [Complex.re_ofReal_mul]
  ring

variable {K N : ℕ} [NeZero K] {label : Fin K → ℕ}

/-- The value of a function which is bounded. -/
theorem isBigO_written {i : ℕ} (hi : i < K) (h : ∀ j, BoundedLab (label j)) {x₀ : ℝ}
    (h0 : 0 < x₀) : valS (written N label i) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ) := by
  have h1 : written N label i = one (label (Fin.ofNat K i)) := by
    rw [written, Nat.blt_eq.mpr hi, Bool.cond_true]
  refine (isBigO_of_le _ fun p => ?_).trans (h (Fin.ofNat K i) x₀ h0)
  rw [valS, h1, sideVal_one, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-- The value of a function is its column. -/
theorem valS_fun {i : ℕ} (hi : i < K) (p : ℝ × ℝ) :
    valS (written N label i) p = extVal (fun j => one (label j)) N p.1 p.2 i := by
  have h2 : Fin.ofNat K i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [written, Nat.blt_eq.mpr hi, Bool.cond_true, h2,
    show extVal (fun j => one (label j)) N p.1 p.2 i = _ from
      extVal_fun (N := N) (fun j => one (label j)) p.1 p.2 ⟨i, hi⟩, fam, pow_zero, div_one]
  rfl

/-- The value of the own block, a derivative or the empty combination, with its multiplier. -/
theorem valS_own (hN : N ≤ K) {b : ℕ} (hb : K ≤ b ∧ b ≤ K + N) (l : List ℤ) (p : ℝ × ℝ) :
    evp l p.2 * valS (written N label b) p = Form.sum (fun l => evp l p.2)
      (extVal (fun j => one (label j)) N p.1 p.2)
      (bif Nat.beq b (K + N) then [] else [(b, l)]) := by
  have h5 : Nat.blt b K = false := by
    rw [Bool.eq_false_iff]
    exact fun h => absurd (Nat.blt_eq.mp h) (not_lt.2 hb.1)
  cases hb' : Nat.beq b (K + N) with
  | true =>
    have h6 : Nat.blt (K + N) (K + N) = false := by
      rw [Bool.eq_false_iff]
      exact fun h => absurd (Nat.blt_eq.mp h) (lt_irrefl _)
    rw [written, h5, Nat.eq_of_beq_eq_true hb', Bool.cond_false, h6, Bool.cond_false]
    simp [Form.sum, valS, sideVal]
  | false =>
    have h6 : b < K + N := lt_of_le_of_ne hb.2 fun e => by simp [e] at hb'
    have hK := hb.1
    have h7 : written N label b = slopeSide (one (label (Fin.castLE hN ⟨b - K, by omega⟩))) := by
      rw [written, h5, Nat.blt_eq.mpr h6, Bool.cond_false, Bool.cond_true]
      congr 3
      exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h8 := extVal_slope (fun j => one (label j)) hN p.1 p.2 ⟨b - K, by omega⟩
    have h9 : K + (b - K) = b := by omega
    simp only [h9] at h8
    simp only [Bool.cond_false, Form.sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, h8, h7]
    rfl

/-- **The blocks as a form at `d = 4`**: `b` is the own block, and `v` are functions, which are
bounded. -/
theorem form_of_blocks (hN : N ≤ K) {b : ℕ × ℕ} {v : List (ℕ × ℕ)} {x₀ : ℝ}
    (h : Tendsto (fun p : ℝ × ℝ => (((b :: v).map fun b => (b.2, written N label b.1)).map fun b =>
      ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k * valS b.2 p).sum) (toFour ×ˢ 𝓝 x₀) (𝓝 0))
    (own : K ≤ b.1 ∧ b.1 ≤ K + N) (fns : ∀ c ∈ v, c.1 < K)
    (low : ∀ c ∈ b :: v, lowOk B k c.2 = true) (bdd : ∀ j, BoundedLab (label j)) (h0 : 0 < x₀)
    (lead : evp (coefL B b.2 k) x₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => Form.sum (fun l => evp l p.2)
      (extVal (fun j => one (label j)) N p.1 p.2)
        ((bif Nat.beq b.1 (K + N) then [] else [(b.1, coefL B b.2 k)]) ++
          v.map fun c => (c.1, coefL B c.2 k))) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
  rw [List.map_cons] at h
  have h2 := tendsto_form h (fun c hc => by
      rw [← List.map_cons (f := fun b : ℕ × ℕ => (b.2, written N label b.1))] at hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      exact low a ha) (fun c hc => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      exact isBigO_written (fns a ha) bdd h0) lead
  refine h2.congr fun p => ?_
  have h3 := valS_own (label := label) hN own (coefL B b.2 k) p
  rw [List.map_cons, List.sum_cons, h3]
  simp only [Form.sum]
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  refine congrArg _ ?_
  exact congrArg List.sum (List.map_congr_left fun c hc => by simp [valS_fun (fns c hc) p])

end Limit

variable {K N : ℕ} [NeZero K] {label : Fin K → ℕ} {t : SysTab} {u : ℕ → Bool} {bad : Finset ℝ}

/-- **The shared tables have passed all tests**, and the integrals of the functions are bounded near
`d = 4`, and so are those of the labels that pass the test `u`. -/
structure SysTab.Bounded (N : ℕ) (label : Fin K → ℕ) (t : SysTab) (u : ℕ → Bool) : Prop where
  le : N ≤ K
  conv : ∀ L, u L = true → BoundedLab L
  labels : ∀ j, BoundedLab (label j)
  tab : ∃ ns, t.Ok N label ns
  moves : ∃ ms : List Chg, (∀ m ∈ ms, prob.ChgOk m) ∧ t.mv.ok 14 8 true ms = true

theorem SysTab.Ready.bounded (h : t.Ready N label u) : t.Bounded N label u :=
  ⟨h.le, fun L hL => .of_convLab (h.conv L hL), fun j => .of_convLab (h.labels j), h.tab, h.moves⟩

/-! ### Certificates with one order -/

variable {c : SysCert}

/-- **The certificate proves a reduction** of its blocks, and the labels of the remainder pass the
test `u`. -/
theorem SysCert.Ok.reducesAt {ns : List SysRows} (hc : c.Ok N label t u) (ht : t.Ok N label ns)
    {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m) (mvs : t.mv.ok 14 8 true ms = true) :
    ReducesAt t.P.free (sys (tabFree (t.mv.tab 56))) 1 (fun L => u L = true)
      (fun _ => ((c.b, c.r.g₀) :: c.v).map fun b => (b.2, written N label b.1)) 1 := by
  obtain ⟨h3, h4, h5, -⟩ := ht.boxes
  have hB := Nat.eq_of_beq_eq_true ht.count
  have h1 := hc.nums
  simp only [SysCert.numsOk, Bool.and_eq_true] at h1
  obtain ⟨h1, h6, h7, -⟩ := h1
  have h1 : c.b < firstNull K N := Nat.blt_eq.mp h1
  have h6 (b : ℕ × ℕ) (hb : b ∈ c.v) : b.1 < K := Nat.blt_eq.mp (List.all_eq_true.1 h6 b hb)
  have h7 (b : ℕ × ℕ) (hb : b ∈ c.r.w) : firstNull K N ≤ b.1 ∧ b.1 < t.nB := by
    have h := List.all_eq_true.1 h7 b hb
    rw [Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1, Nat.blt_eq.mp h.2⟩
  have hK : K < firstNull K N := by rw [firstNull]; omega
  exact (hc.rows.tests h3).reducesIn_drop (v := (c.b, c.r.g₀) :: c.v) (w := c.r.w)
    (l := fun _ => ((c.b, c.r.g₀) :: c.v).map fun b => (b.2, written N label b.1))
    ht.shared ht.sides.1 (fun b hb => by
      rw [List.cons_append, List.mem_cons, List.mem_append] at hb
      obtain rfl | hb | hb := hb
      · exact h1.trans_le (by omega)
      · exact ((h6 b hb).trans hK).trans_le (by omega)
      · exact (h7 b hb).2) (fun _ => h4) partsFree_of (movesGood_free chg mvs h5 h4)
    (List.map_congr_left fun b hb => by
      rw [SysTab.side_written]
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact (h6 b hb).trans hK)
    fun b hb => ht.null chg mvs (h7 b hb).1 (h7 b hb).2

/-- The form of a certificate tends to zero, if the multiplier of its own block has no zero. -/
theorem SysCert.Ok.vanishes_lead (hc : c.Ok N label t u) (h : t.Bounded N label u)
    (own : K ≤ c.b ∧ c.b ≤ K + N)
    (lead : ∀ x : ℝ, 0 < x → x ∉ bad → evp (coefL t.P.free c.r.g₀ 0) x ≠ 0) :
    (c.full K N t).Vanishes bad (extVal (fun j => one (label j)) N) := by
  obtain ⟨ns, ht⟩ := h.tab
  obtain ⟨ms, chg, mvs⟩ := h.moves
  have h1 := hc.nums
  simp only [SysCert.numsOk, Bool.and_eq_true] at h1
  obtain ⟨-, h6, -, h8⟩ := h1
  have fns (b : ℕ × ℕ) (hb : b ∈ c.v) : b.1 < K := Nat.blt_eq.mp (List.all_eq_true.1 h6 b hb)
  have red : ReducesAt t.P.free (sys (tabFree (t.mv.tab 56))) (0 + 1) (fun L => BoundedLab L)
      (fun _ => ((c.b, c.r.g₀) :: c.v).map fun b => (b.2, written N label b.1)) 1 := fun G hF hG =>
    let ⟨f, h1, h2⟩ := hc.reducesAt ht chg mvs G hF hG
    ⟨f, fun L hL => h.conv L (h1 L hL), h2⟩
  have hA : (tabFree (t.mv.tab 56)).All (OpFree t.P.free) :=
    tabFree_all (P := t.P.free) ht.boxes.2.1 (moves_free chg ht.boxes.2.1 mvs)
  have labs : labsOk (((c.b, c.r.g₀) :: c.v).map fun b => (b.2, written N label b.1)) = true := by
    refine Eq.trans (congrArg labsOk ?_) h8
    rw [Passage.Cert.blocks, blocksOf, List.map_cons]
    refine congrArg (List.cons _) (List.ext_getElem (by simp [SysCert.pieces, Pieces.cert])
      fun i hi hi' => ?_)
    rw [List.length_map] at hi
    rw [List.getElem_ofFn, List.getElem_map, written,
      Nat.blt_eq.mpr (fns _ (List.getElem_mem hi)), Bool.cond_true]
    rfl
  intro x₀ h0 hx
  have h2 := form_of_blocks h.le (tendsto_blocks_of_bounded red hA labs h0) own fns
    (fun _ _ => rfl) h.labels h0 (lead x₀ h0 hx)
  refine h2.congr fun p => ?_
  rw [SysCert.full, SysCert.form]
  cases Nat.beq c.b (K + N) <;> rfl

/-- **The form of a certificate tends to zero** for `d → 4`: the conclusion of
`SysCert.Ok.vanishes` for labels that are bounded. -/
theorem SysCert.Ok.vanishes_of_bounded (hc : c.Ok N label t u) (h : t.Bounded N label u)
    (hh : c.headOk K N t = true) :
    (c.full K N t).Vanishes bad (extVal (fun j => one (label j)) N) := by
  simp only [SysCert.headOk, Bool.and_eq_true] at hh
  exact hc.vanishes_lead h ⟨Nat.le_of_ble_eq_true hh.1, Nat.le_of_ble_eq_true hh.2.1⟩
    fun x hx _ => evp_ne_of_pos hh.2.2 hx

/-- **The form of a certificate tends to zero** for `d → 4`, outside a set with the zeros of the
multiplier of its own block: the conclusion of `SysCert.Ok.vanishes_off` for labels that are
bounded. -/
theorem SysCert.Ok.vanishes_off_of_bounded (hc : c.Ok N label t u) (h : t.Bounded N label u)
    (hh : c.headAny K N t = true) (hb : c.headBad t ⊆ bad) :
    (c.full K N t).Vanishes bad (extVal (fun j => one (label j)) N) := by
  simp only [SysCert.headAny, Bool.and_eq_true] at hh
  exact hc.vanishes_lead h ⟨Nat.le_of_ble_eq_true hh.1, Nat.le_of_ble_eq_true hh.2.1⟩
    fun x _ hx => SysCert.head_ne hb (by simpa using hh.2.2) hx

/-! ### Certificates with several orders -/

variable {q : OrdCert}

/-- **The relation holds at `d = 4`**: the form `OrdCert.form` of a certificate which passes the
tests tends to zero for `d → 4`, for every mass. By `SysTab.Bounded` all `K` functions are
bounded. -/
theorem OrdCert.Ok.vanishes_of_bounded (hc : q.Ok N label t u) (h : t.Bounded N label u) :
    (q.form K N t).Vanishes bad (extVal (fun j => one (label j)) N) := by
  obtain ⟨ns, ht⟩ := h.tab
  obtain ⟨ms, chg, mvs⟩ := h.moves
  have nm := hc.numbers
  have red : ReducesAt (t.mulBox q.n) (sys (tabFree (t.mv.tab 56))) (q.k + 1)
      (fun L => BoundedLab L)
      (fun _ => q.blocks.map fun b => (b.2, written N label b.1)) 1 := fun G hF hG =>
    let ⟨f, h1, h2⟩ := hc.reducesAt ht chg mvs G hF hG
    ⟨f, fun L hL => h.conv L (h1 L hL), h2⟩
  have hA : (tabFree (t.mv.tab 56)).All (OpFree (t.mulBox q.n)) :=
    tabFree_all (P := t.mulBox q.n) ht.boxes.2.1 (moves_free chg ht.boxes.2.1 mvs)
  intro x₀ h0 hx
  have h1 := form_of_blocks h.le (tendsto_blocks_of_bounded red hA nm.labs h0) nm.own nm.fns
    (nm.low_all ht) h.labels h0 (evp_ne_of_pos nm.pos h0)
  refine h1.congr fun p => ?_
  have h3 := sum_filter_zero p.2 (extVal (fun j => one (label j)) N p.1 p.2)
    (q.c.v.map fun b => (b.1, coefL (t.mulBox q.n) b.2 q.k))
  simp only [Form.sum, OrdCert.form, List.map_append, List.sum_append] at h3 ⊢
  rw [h3]

end QED.FourLoop.LoopB.NumberB

end
