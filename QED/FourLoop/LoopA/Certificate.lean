/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.ConvergentLabels
public import QED.FourLoop.LoopA.Tables
public import QED.FourLoop.LoopB.LabelHigher
public import QED.FourLoop.LoopB.PiecesConv

/-!
# Certificates by labels for the two families

A certificate has the form of `OrdCert` in `QED.FourLoop.LoopB`: multipliers with the orders from
`-k` to `n - k` in `d - 4`, for relations of integration by parts, for moves, and for blocks. The
relations and the blocks have shared tables of the type `SysTab`. Here the blocks are

* the functions `one (label i)` for `i < K`,
* `M` further combinations `X 0`, …, `X (M - 1)` with the numbers `K`, …, `K + M - 1`. They are the
  derivatives of the functions, or the parts of a target.

There are no null combinations. A coefficient of a block has at most the first order in `d - 4`. A
combination `S + (d - 4) S'` with an `S'` of the first order is written as two blocks, and the
multiplier of `S'` has to be `d - 4` times the multiplier of `S`: these blocks stand in the list
`r.w` of the certificate.

* `SysTab.Ok`: the tests of the shared tables, `SysTab.Ready`: they are ready for the certificates;
* `OrdCert.Ok`: the tests of one certificate;
* `OrdCert.Ok.tendsto`: **the relation at `d = 4`** near a value `T` where the first multiplier is
  not zero;
* `OrdCert.Ok.limit`: the relation for one `T`, with the limits `labVal` of the functions;
* `OrdCert.Ok.deriv_eq`: the equation for the derivative of a function.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopA.Families

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage
  QED.FourLoop.LoopB.NumberB
open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open Filter Topology Asymptotics
open QED.DimReg.GaussCert (Chg)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.Passage (evp continuous_evp)
open QED.FourLoop.SetThree.Num (toFour toFour_dims toFour_pos irr_of_dims)

/-! ### The shared tables -/

section Tables

variable {K : ℕ} [NeZero K] (label : Fin K → ℕ) (X : ℕ → Side) (M : ℕ)

/-- **The blocks**: the `K` functions, and then the combinations `X i`. -/
def written (i : ℕ) : Side :=
  bif Nat.blt i K then one (label (Fin.ofNat K i)) else X (i - K)

/-- The test of one block. -/
def SysTab.writtenOk (t : SysTab) (i : ℕ) : Bool :=
  blockSrcOk t.P (fun x => t.T.at t.dT 2048 x) (fun o => t.L.at t.dL (2 ^ t.dS / 2) o) t.nR i
      (written label X i) &&
    (written label X i).all fun u => u.2.all fun v => Nat.ble v.2.1 1

/-- **The tests of the shared tables.** -/
structure SysTab.Ok (t : SysTab) : Prop where
  box : t.boxOk = true
  shared : SharedTests partsFree t.mv true t.T t.dT t.L t.dL t.dS t.nT t.nR t.nB t.nO
  written : allFrom (SysTab.writtenOk label X t) 0 (K + M) = true
  count : Nat.beq (K + M) t.nB = true

/-- **The shared tables have passed all tests**, the integrals of the functions converge, and so do
those of the labels that pass the test `u`. -/
structure SysTab.Ready (t : SysTab) (u : ℕ → Bool) : Prop where
  conv : ∀ L, u L = true → convLab L = true
  labels : ∀ j, convLab (label j) = true
  tab : SysTab.Ok label X M t
  moves : ∃ ms : List Chg, (∀ m ∈ ms, prob.ChgOk m) ∧ t.mv.ok 14 2 true ms = true

variable {label X M} {t : SysTab}

theorem SysTab.Ok.boxes (ht : SysTab.Ok label X M t) :
    t.P.E = 2 ∧ t.P.D + 1 ≤ t.P.S ∧ t.P.ok = true ∧ capOk t.P t.c t.M = true := by
  have h := ht.box
  simp only [SysTab.boxOk, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.le_of_ble_eq_true h.2.1, h.2.2⟩

theorem SysTab.Ok.sumBox_ok (ht : SysTab.Ok label X M t) (n : ℕ) : (t.sumBox n).ok = true :=
  Box.withE_ok ht.boxes.2.2.1 (by omega)

/-- The blocks of the shared tables in the box of the sums. The tests do not depend on the number
of orders. -/
theorem SysTab.Ok.sides (ht : SysTab.Ok label X M t) (n : ℕ) :
    SidesAre (t.sumBox n) t.T t.dT t.L t.dL t.dS t.nR t.nB (Families.written label X) := by
  have hB := Nat.eq_of_beq_eq_true ht.count
  have hw (i : ℕ) (hi : i < t.nB) := allFrom_get ht.written i (Nat.zero_le i) (by omega)
  refine ⟨fun i hi => ?_, fun i hi u hu v hv => ?_⟩
  · have := hw i hi
    rw [SysTab.writtenOk, Bool.and_eq_true] at this
    exact blockIs_of_src (ht.sumBox_ok n) this.1
  · have := hw i hi
    rw [SysTab.writtenOk, Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 this.2 u hu) v hv)

end Tables

/-! ### The limit -/

section Limit

variable {B : QED.Algebra.RowCert.Box} {k : ℕ}

/-- The value of the block `s`. -/
def valS (s : Side) (p : ℝ × ℝ) : ℝ := (sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4) s).re

/-- **The sum of the blocks, divided by `(d - 4) ^ k`, tends to zero**, if it is reduced to zero
modulo `(d - 4) ^ (k + 1)` and the labels of the remainder converge. -/
theorem tendsto_blocks {tab : QED.Algebra.RowCert.Tab} {l : List (ℕ × Side)}
    (red : ReducesAt B (sys tab) (k + 1) (fun L => convLab L = true) (fun _ => l) 1)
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
    have h6 := isBigO_convLab (h1 L hL) h0
    simp only [pow_zero] at h6
    have h7 := (h4.isBigO_one (F := ℝ)).mul
      (h6.trans (isBigO_of_le _ (g := fun _ => (1 : ℝ)) (by simp)))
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

/-- **The relation between the blocks with the coefficients at `d = 4`.** The blocks of the list
`l` are bounded near `d = 4`. The own block `f` need not be bounded. -/
theorem tendsto_form {g : ℕ} {f : ℝ × ℝ → ℝ} {l : List (ℕ × Side)} {x₀ : ℝ}
    (h : Tendsto (fun p : ℝ × ℝ =>
      ev p.2 (p.1 - 4) (B.pol g) / (p.1 - 4) ^ k * f p + (l.map fun b =>
        ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k * valS b.2 p).sum) (toFour ×ˢ 𝓝 x₀) (𝓝 0))
    (low₀ : lowOk B k g = true) (low : ∀ c ∈ l, lowOk B k c.1 = true)
    (bdd : ∀ c ∈ l, valS c.2 =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ))
    (lead : evp (coefL B g k) x₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => evp (coefL B g k) p.2 * f p +
      (l.map fun b => evp (coefL B b.1 k) p.2 * valS b.2 p).sum)
      (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
  have cont (c : ℕ) : Tendsto (fun p : ℝ × ℝ => evp (coefL B c k) p.2) (toFour ×ˢ 𝓝 x₀)
      (𝓝 (evp (coefL B c k) x₀)) := ((continuous_evp _).tendsto x₀).comp tendsto_snd
  -- the bounded blocks
  have h1 : ∀ l : List (ℕ × Side), (∀ c ∈ l, lowOk B k c.1 = true) →
      (∀ c ∈ l, valS c.2 =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ)) →
      Tendsto (fun p : ℝ × ℝ => (l.map fun b => evp (coefL B b.1 k) p.2 * valS b.2 p).sum -
        (l.map fun b => ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k * valS b.2 p).sum)
          (toFour ×ˢ 𝓝 x₀) (𝓝 0) ∧
      (fun p : ℝ × ℝ => (l.map fun b => evp (coefL B b.1 k) p.2 * valS b.2 p).sum)
        =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ) := by
    intro l
    induction l with
    | nil => exact fun _ _ => ⟨by simp, by simpa using isBigO_zero (E' := ℝ) (fun _ => (1 : ℝ)) _⟩
    | cons c l ih =>
      intro low bdd
      obtain ⟨h2, h3⟩ := ih (fun c hc => low c (List.mem_cons_of_mem _ hc))
        fun c hc => bdd c (List.mem_cons_of_mem _ hc)
      have h4 := bdd c List.mem_cons_self
      have h5 := (cont c.1).sub (tendsto_quot (low c List.mem_cons_self) x₀)
      rw [sub_self] at h5
      have h6 := ((isLittleO_one_iff ℝ).2 h5).mul_isBigO h4
      simp only [mul_one] at h6
      constructor
      · have h7 := ((isLittleO_one_iff ℝ).1 h6).add h2
        rw [add_zero] at h7
        refine h7.congr fun p => ?_
        simp only [List.map_cons, List.sum_cons]
        ring
      · have h7 := ((cont c.1).isBigO_one (F := ℝ)).mul h4
        simp only [mul_one] at h7
        simpa only [List.map_cons, List.sum_cons] using h7.add h3
  obtain ⟨h2, h3⟩ := h1 l low bdd
  have h4 := tendsto_quot low₀ x₀
  -- the own block
  have h5 : Tendsto (fun p : ℝ × ℝ => evp (coefL B g k) p.2 /
      (ev p.2 (p.1 - 4) (B.pol g) / (p.1 - 4) ^ k)) (toFour ×ˢ 𝓝 x₀) (𝓝 1) := by
    have := (cont g).div h4 lead
    rwa [div_self lead] at this
  have h6 := h5.mul (h.add h2)
  rw [add_zero, mul_zero] at h6
  have h7 : Tendsto (fun p : ℝ × ℝ => 1 - evp (coefL B g k) p.2 /
      (ev p.2 (p.1 - 4) (B.pol g) / (p.1 - 4) ^ k)) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h5
    rwa [sub_self] at this
  have h8 := ((isLittleO_one_iff ℝ).2 h7).mul_isBigO h3
  simp only [mul_one] at h8
  have h9 := h6.add ((isLittleO_one_iff ℝ).1 h8)
  rw [add_zero] at h9
  refine h9.congr' ?_
  filter_upwards [h4.eventually_ne lead] with p hp
  have e (c Q s T T' : ℝ) (hQ : Q ≠ 0) :
      c / Q * (Q * s + T' + (T - T')) + (1 - c / Q) * T = c * s + T := by
    field_simp
    ring
  exact e _ _ _ _ _ hp

/-- The second multiplier is `d - 4` times the first one. -/
def shiftOk (B : QED.Algebra.RowCert.Box) (g g' : ℕ) : Bool :=
  zeroL (coefL B g' 0) && (zeroL (coefL B g (B.E - 1)) &&
    (List.range (B.E - 1)).all fun j => decide (coefL B g' (j + 1) = coefL B g j))

theorem ev_shift {g g' : ℕ} (h : shiftOk B g g' = true) (hE : 0 < B.E) (x y : ℝ) :
    ev x y (B.pol g') = y * ev x y (B.pol g) := by
  simp only [shiftOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hE
  rw [zero_add] at he
  rw [he, Nat.add_sub_cancel] at h2 h3
  rw [ev_pol, ev_pol, he, Finset.sum_range_succ', Finset.sum_range_succ, evp_of_zeroL h1,
    evp_of_zeroL h2, zero_mul, zero_mul, add_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [of_decide_eq_true (List.all_eq_true.1 h3 j (List.mem_range.2 (Finset.mem_range.1 hj)))]
  ring

end Limit

/-! ### The tests of a certificate -/

variable {K : ℕ} [NeZero K] {label : Fin K → ℕ} {X : ℕ → Side} {M : ℕ} {t : SysTab}
  {u : ℕ → Bool}

/-- The blocks of a certificate with their multipliers: the own block, the functions, and the
further parts of the own combination. -/
def OrdCert.all (q : OrdCert) : List (ℕ × ℕ) := (q.c.b, q.c.r.g₀) :: (q.c.v ++ q.c.r.w)

/-- The test of the rows: each row belongs to its template, and the weights add up to `Wt`. -/
def OrdCert.rowsOk (t : SysTab) (q : OrdCert) : Bool :=
  rowsPart ((t.sumBox q.n).cfgTo (q.n + 1))
    (infsAt partsFree t.mv q.c.r.n t.nO fun o => t.L.at t.dL (2 ^ t.dS / 2) o)
    q.c.r.rows q.c.r.R q.c.r.d 0 0 q.c.r.Wt

/-- The test of the rows for the blocks, and of their number. -/
def OrdCert.blocksOk (t : SysTab) (q : OrdCert) : Bool :=
  Nat.ble q.c.r.rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) q.c.r.d)) &&
    (Nat.beq q.c.r.rows (Nat.add q.c.r.n (OrdCert.all q).length) &&
      blocksAt ((t.sumBox q.n).cfgTo (q.n + 1))
        (fun j => q.c.r.R.at q.c.r.dR (2 ^ q.c.r.d / 2) j) t.nR (OrdCert.all q) q.c.r.n)

/-- **The test of the labels**: the sum of a label vanishes identically in `d`, or the label passes
the test `u` and the sum is a multiple of `(d - 4) ^ (k + 1)`. -/
def OrdCert.labelsOk (t : SysTab) (u : ℕ → Bool) (q : OrdCert) : Bool :=
  checkBy (act (t.sumBox q.n).cfg q.c.r.R q.c.r.dR (2 ^ q.c.r.d / 2) t.T t.dT)
      (zeroBy (t.sumBox q.n).cfg.isZ ((t.sumBox q.n).withE (q.k + 1)).cfg.isZ (zeroR u))
      (zeroR zeroLab) ((q.c.r.rows + 1) * 2 ^ 20) q.c.r.A q.c.r.top q.c.r.Wt q.c.r.ls &&
    cutsOk (t.sumBox q.n) q.c.r.A [(q.c.r.top, q.c.r.Wt)] q.c.r.Wt

/-- The numbers of the blocks: the own blocks are combinations `X i`, and the others are functions.
No multiplier of a block has a pole, and the labels belong to the two families. -/
def OrdCert.numsOk (label : Fin K → ℕ) (X : ℕ → Side) (M : ℕ) (t : SysTab) (q : OrdCert) : Bool :=
  Nat.ble q.k q.n && ((Nat.ble K q.c.b && Nat.blt q.c.b (K + M)) &&
    (q.c.r.w.all (fun b => (Nat.ble K b.1 && Nat.blt b.1 (K + M)) &&
        shiftOk (t.mulBox q.n) q.c.r.g₀ b.2) &&
      (q.c.v.all (fun b => Nat.blt b.1 K) &&
        ((lowOk (t.mulBox q.n) q.k q.c.r.g₀ &&
            q.c.v.all fun b => lowSame (t.mulBox q.n) q.k b.2 q.c.r.g₀) &&
          labsOk ((OrdCert.all q).map fun b => (b.2, written label X b.1))))))

/-- **The certificate passes its tests.** The labels of the functions are `label`. -/
structure OrdCert.Ok (label : Fin K → ℕ) (X : ℕ → Side) (M : ℕ) (t : SysTab) (u : ℕ → Bool)
    (q : OrdCert) : Prop where
  nums : OrdCert.numsOk label X M t q = true
  rows : OrdCert.rowsOk t q = true
  blocks : OrdCert.blocksOk t q = true
  labels : OrdCert.labelsOk t u q = true

/-! ### The meaning -/

variable {q : OrdCert}

/-- What the test of the numbers gives. -/
structure OrdCert.Nums (label : Fin K → ℕ) (X : ℕ → Side) (M : ℕ) (t : SysTab) (q : OrdCert) :
    Prop where
  le : q.k ≤ q.n
  own : K ≤ q.c.b ∧ q.c.b < K + M
  more : ∀ b ∈ q.c.r.w, (K ≤ b.1 ∧ b.1 < K + M) ∧ shiftOk (t.mulBox q.n) q.c.r.g₀ b.2 = true
  fns : ∀ b ∈ q.c.v, b.1 < K
  low : lowOk (t.mulBox q.n) q.k q.c.r.g₀ = true ∧
    ∀ b ∈ q.c.v, lowSame (t.mulBox q.n) q.k b.2 q.c.r.g₀ = true
  labs : labsOk ((OrdCert.all q).map fun b => (b.2, written label X b.1)) = true

theorem OrdCert.Ok.numbers (h : OrdCert.Ok label X M t u q) : OrdCert.Nums label X M t q := by
  have h1 := h.nums
  simp only [OrdCert.numsOk, Bool.and_eq_true] at h1
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, ⟨h6, h8⟩, h7⟩ := h1
  refine ⟨Nat.le_of_ble_eq_true h1, ⟨Nat.le_of_ble_eq_true h2, Nat.blt_eq.mp h3⟩, fun b hb => ?_,
    fun b hb => Nat.blt_eq.mp (List.all_eq_true.1 h5 b hb), ⟨h6, List.all_eq_true.1 h8⟩, h7⟩
  have h9 := List.all_eq_true.1 h4 b hb
  simp only [Bool.and_eq_true] at h9
  exact ⟨⟨Nat.le_of_ble_eq_true h9.1.1, Nat.blt_eq.mp h9.1.2⟩, h9.2⟩

/-- **The certificate proves a reduction modulo `(d - 4) ^ (k + 1)`.** -/
theorem OrdCert.Ok.reducesAt (h : OrdCert.Ok label X M t u q) (ht : SysTab.Ok label X M t)
    {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m) (mvs : t.mv.ok 14 2 true ms = true) :
    ReducesAt (t.mulBox q.n) (sys (tabFree (t.mv.tab 56))) (q.k + 1) (fun L => u L = true)
      (fun _ => (OrdCert.all q).map fun b => (b.2, written label X b.1)) 1 := by
  have nm := h.numbers
  have box := ht.sumBox_ok q.n
  have h4 : (t.sumBox q.n).D + 1 ≤ (t.sumBox q.n).S := ht.boxes.2.1
  have hB := Nat.eq_of_beq_eq_true ht.count
  have room : ∀ b ∈ OrdCert.all q, b.1 < t.nB := fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hB ▸ nm.own.2
    · rcases List.mem_append.1 hb with hb | hb
      · have := nm.fns b hb
        omega
      · exact hB ▸ (nm.more b hb).1.2
  have hl : (List.range 1).flatMap (fun _ => (OrdCert.all q).map fun b =>
      (b.2, written label X b.1)) = (OrdCert.all q).map fun b => (b.2, written label X b.1) := by
    rw [List.range_one, List.flatMap_singleton]
  have hs := ht.sides q.n
  have deg : degOk ((List.range 1).flatMap
      fun _ => (OrdCert.all q).map fun b => (b.2, written label X b.1)) = true := by
    rw [hl, degOk, List.all_eq_true]
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    refine List.all_eq_true.2 fun w hw => List.all_eq_true.2 fun z hz => Nat.ble_eq_true_of_le ?_
    exact hs.deg b.1 (room b hb) w hw z hz
  have hr := h.blocks
  simp only [OrdCert.blocksOk, Bool.and_eq_true] at hr
  obtain ⟨r1, r2⟩ := rows_of_part (part_of_rowsPart _ h.rows) hr.1
  have h7 := h.labels
  rw [OrdCert.labelsOk, Bool.and_eq_true] at h7
  have pieces : PiecesOf (fun A B W ls => checkBy
      (act (t.sumBox q.n).cfg q.c.r.R q.c.r.dR (2 ^ q.c.r.d / 2) t.T t.dT)
        (zeroBy (t.sumBox q.n).cfg.isZ ((t.sumBox q.n).withE (q.k + 1)).cfg.isZ (zeroR u))
          (zeroR zeroLab) ((q.c.r.rows + 1) * 2 ^ 20) A B W ls = true) q.c.r.A
            [(q.c.r.top, q.c.r.Wt)] := ⟨⟨q.c.r.ls, h7.1⟩, trivial⟩
  obtain ⟨-, k, b, W, ls, run, start, stop, total⟩ := pieces.exists_run h7.2
  have hE : (t.sumBox q.n).E = q.n + 1 + 1 := rfl
  have hk := nm.le
  exact reducesAt_of_blocks box (IsMul.norm_to box (by omega) (by omega))
    (labelTestAt_orders box hE (by omega) (by omega) deg u) (fun _ => h4) partsFree_of
    (movesGood_free chg mvs box h4) ht.shared.noTerm hl (Nat.eq_of_beq_eq_true hr.2.1) r1 r2 hr.2.2
    ht.shared.terms ht.shared.srcs (fun i hi => hs.is i hi) room run start stop total

/-- **The value of the own combination**: the block `b`, and `d - 4` times the further blocks. -/
def OrdCert.own (K : ℕ) (X : ℕ → Side) (q : OrdCert) (p : ℝ × ℝ) : ℝ :=
  valS (X (q.c.b - K)) p + (p.1 - 4) * (q.c.r.w.map fun b => valS (X (b.1 - K)) p).sum

/-- The multiplier of the own combination at `d = 4`, a polynomial in `T`. -/
def OrdCert.lead (t : SysTab) (q : OrdCert) : List ℤ := coefL (t.mulBox q.n) q.c.r.g₀ q.k

/-- The multipliers of the functions at `d = 4`, polynomials in `T`. -/
def OrdCert.coefs (t : SysTab) (q : OrdCert) : List (ℕ × List ℤ) :=
  q.c.v.map fun b => (b.1, coefL (t.mulBox q.n) b.2 q.k)

/-- **The relation holds at `d = 4`**, near each `T > 0` where the multiplier of the own
combination is not zero. -/
theorem OrdCert.Ok.tendsto (hc : OrdCert.Ok label X M t u q) (h : SysTab.Ready label X M t u)
    {x₀ : ℝ} (h0 : 0 < x₀) (lead : evp (OrdCert.lead t q) x₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => evp (OrdCert.lead t q) p.2 * OrdCert.own K X q p +
      ((OrdCert.coefs t q).map fun f => evp f.2 p.2 *
        (lab p.1 p.2 (label (Fin.ofNat K f.1))).re).sum) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
  have ht := h.tab
  obtain ⟨ms, chg, mvs⟩ := h.moves
  have nm := hc.numbers
  have red : ReducesAt (t.mulBox q.n) (sys (tabFree (t.mv.tab 56))) (q.k + 1)
      (fun L => convLab L = true)
      (fun _ => (OrdCert.all q).map fun b => (b.2, written label X b.1)) 1 := fun G hF hG =>
    let ⟨f, h1, h2⟩ := hc.reducesAt ht chg mvs G hF hG
    ⟨f, fun L hL => h.conv L (h1 L hL), h2⟩
  have hA : (tabFree (t.mv.tab 56)).All (OpFree (t.mulBox q.n)) :=
    tabFree_all (P := t.mulBox q.n) ht.boxes.2.1 (moves_free chg ht.boxes.2.1 mvs)
  have fn (b : ℕ × ℕ) (hb : b ∈ q.c.v) (p : ℝ × ℝ) : valS (written label X b.1) p =
      (lab p.1 p.2 (label (Fin.ofNat K b.1))).re := by
    rw [written, Nat.blt_eq.mpr (nm.fns b hb), Bool.cond_true, valS, sideVal_one]
  have own (b : ℕ) (hb : K ≤ b) : written label X b = X (b - K) := by
    have h5 : Nat.blt b K = false := by
      rw [Bool.eq_false_iff]
      exact fun h => absurd (Nat.blt_eq.mp h) (not_lt.2 hb)
    rw [written, h5, Bool.cond_false]
  have h1 := tendsto_blocks red hA nm.labs h0
  have h2 : Tendsto (fun p : ℝ × ℝ =>
      ev p.2 (p.1 - 4) ((t.mulBox q.n).pol q.c.r.g₀) / (p.1 - 4) ^ q.k * OrdCert.own K X q p +
        ((q.c.v.map fun b => (b.2, written label X b.1)).map fun b =>
          ev p.2 (p.1 - 4) ((t.mulBox q.n).pol b.1) / (p.1 - 4) ^ q.k * valS b.2 p).sum)
      (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    refine h1.congr fun p => ?_
    have h3 : ((q.c.r.w.map fun b => (b.2, written label X b.1)).map fun b =>
        ev p.2 (p.1 - 4) ((t.mulBox q.n).pol b.1) / (p.1 - 4) ^ q.k * valS b.2 p).sum =
        ev p.2 (p.1 - 4) ((t.mulBox q.n).pol q.c.r.g₀) / (p.1 - 4) ^ q.k *
          ((p.1 - 4) * (q.c.r.w.map fun b => valS (X (b.1 - K)) p).sum) := by
      rw [← mul_assoc, ← List.sum_map_mul_left, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
      obtain ⟨h4, h5⟩ := nm.more b hb
      simp only [Function.comp_apply]
      rw [own b.1 h4.1, ev_shift h5 (Nat.succ_pos _)]
      ring
    rw [OrdCert.all, List.map_cons, List.map_cons, List.sum_cons, List.map_append,
      List.map_append, List.sum_append, h3, own q.c.b nm.own.1, OrdCert.own]
    ring
  have h3 := tendsto_form h2 nm.low.1 (fun c hc => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact lowOk_congr (Box.withE_ok (ht.sumBox_ok q.n) (by omega)) (nm.low.2 b hb) nm.low.1)
    (fun c hc => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      have h3 := isBigO_convLab (h.labels (Fin.ofNat K b.1)) h0
      simp only [pow_zero] at h3
      refine (isBigO_of_le _ fun p => ?_).trans (h3.trans (isBigO_of_le _ (g := fun _ => (1 : ℝ))
        (by simp)))
      rw [fn b hb p]
      exact Complex.abs_re_le_norm _) lead
  refine h3.congr fun p => ?_
  rw [OrdCert.coefs, List.map_map, List.map_map]
  exact congrArg _ (congrArg List.sum (List.map_congr_left fun b hb => by simp [fn b hb p]))

/-- **The relation at `d = 4` for one `T`**: the own combination, multiplied by its polynomial,
tends to the negative sum of the functions with their coefficients. -/
theorem OrdCert.Ok.limit (hc : OrdCert.Ok label X M t u q) (h : SysTab.Ready label X M t u)
    {T : ℝ} (h0 : 0 < T) (lead : evp (OrdCert.lead t q) T ≠ 0) :
    Tendsto (fun d : ℝ => evp (OrdCert.lead t q) T * OrdCert.own K X q (d, T)) toFour
      (𝓝 (-((OrdCert.coefs t q).map fun f => evp f.2 T *
        labVal T (label (Fin.ofNat K f.1))).sum)) := by
  have h1 := (hc.tendsto h h0 lead).comp
    ((tendsto_id.prodMk tendsto_const_nhds : Tendsto (fun d : ℝ => (d, T)) toFour _))
  have h2 : ∀ l : List (ℕ × List ℤ), Tendsto (fun d : ℝ => (l.map fun f => evp f.2 T *
      (lab d T (label (Fin.ofNat K f.1))).re).sum) toFour (𝓝 (l.map fun f => evp f.2 T *
        labVal T (label (Fin.ofNat K f.1))).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons f l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((tendsto_lab (h.labels _) h0).const_mul _).add ih
  have h3 := h1.sub (h2 (OrdCert.coefs t q))
  rw [zero_sub] at h3
  refine h3.congr fun d => ?_
  simp only [Function.comp_apply, id_eq]
  ring

/-- **The equation for the derivative of a function**, at each `T > 0` where the first multiplier
is not zero. -/
theorem OrdCert.Ok.deriv_eq (hc : OrdCert.Ok label X M t u q) (h : SysTab.Ready label X M t u)
    {κ : ℕ} (hX : X (q.c.b - K) = slopeSide (one κ)) (hw : q.c.r.w = []) (hκ : convLab κ = true)
    (hs : seedsOk (one κ) = true) {T : ℝ} (h0 : 0 < T) (lead : evp (OrdCert.lead t q) T ≠ 0) :
    evp (OrdCert.lead t q) T * deriv (fun t => labVal t κ) T =
      -((OrdCert.coefs t q).map fun f => evp f.2 T * labVal T (label (Fin.ofNat K f.1))).sum := by
  refine tendsto_nhds_unique ?_ (hc.limit h h0 lead)
  refine ((tendsto_slope hκ hs h0).const_mul _).congr fun d => ?_
  rw [OrdCert.own, hX, hw, List.map_nil, List.sum_nil, mul_zero, add_zero]
  rfl

end QED.FourLoop.LoopA.Families

end

end
