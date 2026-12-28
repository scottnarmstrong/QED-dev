/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelAt
public import QED.FourLoop.LoopB.LabelDerived

/-!
# Certificates with several orders in `d - 4` and with poles

The multipliers of these certificates are `∑ j ≤ n, m_j(x) (d - 4) ^ (j - k)`, with polynomials
`m_j` in `x` and with small numbers `n` and `k ≤ n` that belong to the certificate. The relations
hold for `d ≠ 4`, so negative powers of `d - 4` can be used. The certificate has the numbers of the
polynomials `∑ m_j(x) (d - 4) ^ j`; all sums are therefore multiplied by `(d - 4) ^ k`.

* For a label that diverges at `d = 4`, the sum of all rows has to vanish identically in `d`.
* For a label that converges, the orders up to `k` have to vanish. Higher orders may stay.
* The multipliers of the functions, and of the derivative on the left side, must not have a pole:
  their orders below `k` vanish. The order `k` is the coefficient at `d = 4`.

The functions are rows of the certificate, so the coefficient of a function is part of the sum for
its label. The case `n = 1`, `k = 0` contains the certificates of `SysCert.OkExact`.

* `OrdCert`, `OrdCert.Ok`: the certificates and their tests, over the shared tables `SysTab`;
* `OrdCert.form`: the relation at `d = 4`;
* `OrdCert.Ok.vanishes`: **the relation holds at `d = 4`**, for every mass.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Families

open Finset
open QED.Algebra.RowCert hiding Tab
open QED.Algebra.CompactCert (force force_eq rec_eq)
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Move moveAt shiftDigs Chg)
open QED.Algebra.RowCert (Tab)

variable {P : QED.Algebra.RowCert.Box} {fr : Bool} {p : PTab} {t : MTab} {look : ℕ → Term}
  {src : ℕ → Src} {zero : ℕ → Bool} {nT nR nB nO : ℕ}

/-- **With these tests the certificate proves a reduction** modulo `(d - 4) ^ ρ`, for multipliers
with any number of orders. The hypotheses are those of `reducesBy_of_blocks`. -/
theorem reducesAt_of_blocks {T₀ : Tab} {ρ : ℕ} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    (box : P.ok = true) {B : QED.Algebra.RowCert.Box} {c : Cfg}
    (mul : ∀ g, IsMul P (c.norm g) (B.pol g)) {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop}
    (test : LabelTestAt P B ρ ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) l m R20 isZ D)
    (free : fr = true → P.D + 1 ≤ P.S)
    (parts : p.Of T₀) (moves : MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr N Wt : ℕ}
    {T : BT Term} {dT : B32 (B8 Term)}
    (noTerm : ∀ i, blockAt i dT = .none) {L : BT Src} {dL : B32 (B8 Src)} {d' : ℕ}
    {n : ℕ} {s : ℕ → Side} {v : List (ℕ × ℕ)}
    (hv : (List.range m).flatMap l = v.map fun b => (b.2, s b.1)) (count : N = n + v.length)
    (rows : ∀ j < N, ByLabel.RowGood c (infsAt p t n nO fun o => L.at dL (2 ^ d' / 2) o) j
      (R.at dR tr j))
    (weight : ∑ j ∈ range N, (infsAt p t n nO (fun o => L.at dL (2 ^ d' / 2) o)
      (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (blocks : blocksAt c (R.at dR tr) nR v n = true)
    (terms : ByLabel.termsOk T nT = true)
    (srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR nB L d' nO = true)
    (sides : ∀ i < nB, BlockIs P (fun x => T.at dT 2048 x) (fun o => L.at dL (2 ^ d' / 2) o)
      nR i (s i)) (room : ∀ b ∈ v, b.1 < nB)
    -- the labels
    {K : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (run : ∀ i < K, ByLabel.checkBy (ByLabel.act P.cfg R dR tr T dT) isZ
      (ByLabel.zeroR zero) ((N + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b K < R20 + 2 ^ 64) (total : Wt ≤ ∑ i ∈ range K, W i) :
    ReducesAt B ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) ρ D l m := by
  set S := (Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14) with hS
  set src : ℕ → Src := fun o => L.at dL (2 ^ d' / 2) o with hsrc
  set look : ℕ → Term := fun x => T.at dT 2048 x with hlook
  obtain ⟨s1, s2⟩ := srcsOk_sound dL srcs
  have hlen : ((List.range m).flatMap l).length = v.length := by rw [hv, List.length_map]
  have hinf {o : ℕ} (ho : o < nO) : infsAt p t n nO src o = (src o).infAt p t n := by
    have h : Nat.blt o nO = true := Nat.ble_eq_true_of_le ho
    rw [infsAt, rec_eq, ite_eq_left h]
  have hinf' {o : ℕ} (ho : ¬ o < nO) : infsAt p t n nO src o = .nil := by
    have h : ¬ Nat.blt o nO = true := fun h => ho (Nat.le_of_ble_eq_true h)
    rw [infsAt, rec_eq, ite_eq_right h]
  -- the relations and the blocks
  have key : ∀ o < nO, IsTpl P look o (src o).q (src o).n ((src o).infAt p t n).img
        ((src o).infAt p t n).ws (fun κ => ∃ j, ((src o).infAt p t n).ok κ j = true)
        ((src o).F S s) ∧
      ∀ κ j, ((src o).infAt p t n).ok κ j = true → κ < 2 ^ 62 ∧
        ((src o).infAt p t n).img κ < 2 ^ 62 ∧
          (j < n → ∃ r, S.ok r κ = true ∧ (src o).F S s κ = relF S r κ) := by
    intro o ho
    obtain ⟨-, h1⟩ := s1 o ho
    change (match src o with
      | .nil => False
      | .ip r q n c w => ∃ ok tm, partAt p r = .mk ok tm ∧
          partOk fr (16 ^ 14) look o q n c w tm = true
      | .mv j q n => o < 2 ^ 20 ∧ ∃ M l, moveAt t j = .mk M l ∧
          l.run look ((2 ^ 20 - o) * R0) (16 ^ 14) M.F (q + n) q = true
      | .bk i _ _ _ => o = nR + i ∧ i < nB) at h1
    cases hx : src o with
    | nil => rw [hx] at h1; exact absurd h1 id
    | ip r q n' c w =>
      rw [hx] at h1
      obtain ⟨ok, tm, h2, h3⟩ := h1
      exact srcSpec_ip (n := n) (i₀ := 0) box free parts h2 h3
    | mv j q n' =>
      rw [hx] at h1
      obtain ⟨h2, M, l', h3, h4⟩ := h1
      exact srcSpec_mv (p := p) (n := n) (i₀ := 0) moves h2 h3 h4
    | bk i q n' w =>
      rw [hx] at h1
      obtain ⟨rfl, h2⟩ := h1
      obtain ⟨q', n'', w', e, h3⟩ := sides i h2
      obtain ⟨-, rfl, rfl, rfl⟩ := Src.bk.inj (hx.symm.trans e)
      have hk {κ j : ℕ} (h : ((Src.bk i q n' w).infAt p t n).ok κ j = true) : κ = 0 ∧ n ≤ j := by
        obtain ⟨h5, h6⟩ := of_cif h
        exact ⟨Nat.eq_of_beq_eq_true h5, Nat.le_of_ble_eq_true h6⟩
      refine ⟨isTpl_mono h3 fun κ ⟨_, hκ⟩ => (hk hκ).1, fun κ j hκ => ⟨?_, ?_, fun hj => ?_⟩⟩
      · rw [(hk hκ).1]
        norm_num
      · exact (by norm_num : (0 : ℕ) < 2 ^ 62)
      · exact absurd (hk hκ).2 (not_le.2 hj)
  refine reducesAt_of_label_blocks (nO := nO) (q := fun o => (src o).q) (k := fun o => (src o).n)
    (F := fun o => (src o).F S s) (u := fun i => nR + (v.getD i (0, 0)).1) mul test
    (by rw [hlen]; exact count) rows weight (fun i hi => ?_)
    (ByLabel.termsOk_sound noTerm terms) (fun o ho => ⟨(s1 o ho).1, ?_⟩) s2 ?_ ?_ ?_ run start stop
    total
  · have hi' : i < v.length := hlen ▸ hi
    obtain ⟨h1, h2⟩ := blocksAt_sound blocks i hi'
    refine ⟨by rw [h1, List.getD_eq_getElem _ _ hi'], ?_⟩
    rw [← h2]
    simp only [hv, List.getElem_map]
  · rw [hinf ho]
    exact (key o ho).1
  · intro o κ j h
    by_cases ho : o < nO
    · rw [hinf ho] at h ⊢
      exact ⟨ho, ((key o ho).2 κ j h).1, ((key o ho).2 κ j h).2.1⟩
    · rw [hinf' ho] at h
      exact absurd h Bool.false_ne_true
  · intro o κ j hj h
    by_cases ho : o < nO
    · rw [hinf ho] at h
      exact ((key o ho).2 κ j h).2.2 hj
    · rw [hinf' ho] at h
      exact absurd h Bool.false_ne_true
  · intro i hi κ _
    have hi' : i < v.length := hlen ▸ hi
    obtain ⟨q, n', w, h3, -⟩ := sides _ (room _ (List.getElem_mem hi'))
    have h4 : ((List.range m).flatMap l)[i] = (v[i].2, s v[i].1) := by
      simp only [hv, List.getElem_map]
    rw [List.getD_eq_getElem _ _ hi', h3, Src.F, h4]
    exact (blockF_single B _ _).symm

end QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumberB

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open Filter Topology Asymptotics
open QED.DimReg.GaussCert (Chg)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.Passage (evp continuous_evp)
open QED.FourLoop.SetThree.Num (toFour toFour_dims toFour_pos irr_of_dims)
open QED.FourLoop.LoopB.Families (sys zeroLab convLab infsAt partsFree partsFree_of tabFree
  tabFree_all moves_free movesGood_free prob slopeSide labsOk labsOk_sound reducesAt_of_blocks
  OpFree Lab fitsAt_of zeroLab_eq)
open QED.FourLoop.LoopB.Passage

/-! ### The limit -/

section Limit

variable {B : QED.Algebra.RowCert.Box} {k : ℕ}

/-- The orders below `k` of a multiplier are zero. -/
def lowOk (B : QED.Algebra.RowCert.Box) (k g : ℕ) : Bool :=
  (List.range k).all fun j => zeroL (coefL B g j)

/-- Two multipliers have the same orders below `k`. This test is one comparison of numbers. -/
def lowSame (B : QED.Algebra.RowCert.Box) (k g g' : ℕ) : Bool :=
  Nat.beq (g / T64 % 2 ^ (B.W * B.S * k)) (g' / T64 % 2 ^ (B.W * B.S * k))

theorem digit_congr (hB : B.ok = true) {g g' i j : ℕ} (h : lowSame B k g g' = true) (hi : i < B.D)
    (hj : j < k) : B.digit g i j = B.digit g' i j := by
  obtain ⟨-, hH, -, -, hS, -⟩ := B.dims hB
  have h1 : B.W * i + B.W * B.S * j + B.H ≤ B.W * B.S * k := by
    have a1 : B.W * (i + 1) ≤ B.W * B.S := Nat.mul_le_mul_left _ (by omega)
    have a2 : B.W * B.S * (j + 1) ≤ B.W * B.S * k := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at a1 a2
    omega
  have e (n : ℕ) : n / 2 ^ (B.W * i + B.W * B.S * j) % 2 ^ B.H =
      n % 2 ^ (B.W * B.S * k) / 2 ^ (B.W * i + B.W * B.S * j) % 2 ^ B.H := by
    refine Nat.eq_of_testBit_eq fun b => ?_
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hb : b < B.H
    · have : B.W * i + B.W * B.S * j + b < B.W * B.S * k := by omega
      simp [hb, this, Nat.add_comm b]
    · simp [hb]
  rw [Box.digit, Box.digit, e (g / T64), Nat.eq_of_beq_eq_true h, ← e]

theorem lowOk_congr (hB : B.ok = true) {g g' : ℕ} (h : lowSame B k g g' = true)
    (h' : lowOk B k g' = true) : lowOk B k g = true := by
  refine List.all_eq_true.2 fun j hj => ?_
  have : coefL B g j = coefL B g' j := by
    rw [coefL, coefL]
    congr 1
    exact List.map_congr_left fun i hi =>
      digit_congr hB h (List.mem_range.1 hi) (List.mem_range.1 hj)
  rw [this]
  exact List.all_eq_true.1 h' j hj

/-- A multiplier whose orders below `k` vanish, divided by `(d - 4) ^ k`. -/
theorem tendsto_quot {g : ℕ} (h : lowOk B k g = true) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ev p.2 (p.1 - 4) (B.pol g) / (p.1 - 4) ^ k) (toFour ×ˢ 𝓝 x₀)
      (𝓝 (evp (coefL B g k) x₀)) := by
  have low (j : ℕ) (hj : j < k) (x : ℝ) : evp (coefL B g j) x = 0 :=
    evp_of_zeroL (List.all_eq_true.1 h j (List.mem_range.2 hj)) x
  let F : ℝ × ℝ → ℝ := fun q => ∑ t ∈ Finset.range B.E,
    if t < k then 0 else evp (coefL B g t) q.2 * (q.1 - 4) ^ (t - k)
  have hF : Continuous F := continuous_finsetSum _ fun t _ => by
    split_ifs
    · exact continuous_const
    · exact ((continuous_evp _).comp continuous_snd).mul
        ((continuous_fst.sub continuous_const).pow _)
  have h0 : F (4, x₀) = evp (coefL B g k) x₀ := by
    by_cases hk : k < B.E
    · refine (Finset.sum_eq_single k (fun t _ ht => ?_)
        fun h => absurd (Finset.mem_range.2 hk) h).trans ?_
      · split_ifs with h1
        · rfl
        · rw [sub_self, zero_pow (by omega), mul_zero]
      · rw [ite_eq_right (lt_irrefl k), Nat.sub_self, pow_zero, mul_one]
    · rw [coefL_of_le (not_lt.1 hk)]
      refine (Finset.sum_eq_zero fun t ht => ite_eq_left ?_).trans (by simp)
      have := Finset.mem_range.1 ht
      omega
  rw [← h0]
  refine ((hF.tendsto (4, x₀)).mono_left ?_).congr' ?_
  · rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds le_rfl
  · filter_upwards [toFour_pos x₀] with p hp
    rw [ev_pol, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h1
    · rw [low t h1, zero_mul, zero_div]
    · have h2 : (p.1 - 4) ^ t = (p.1 - 4) ^ (t - k) * (p.1 - 4) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (not_lt.1 h1)]
      rw [h2, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero k hp.ne')]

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
`l` are bounded near `d = 4`. The own block `b` need not be bounded. -/
theorem tendsto_form {b : ℕ × Side} {l : List (ℕ × Side)} {x₀ : ℝ}
    (h : Tendsto (fun p : ℝ × ℝ => ((b :: l).map fun b =>
      ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k * valS b.2 p).sum) (toFour ×ˢ 𝓝 x₀) (𝓝 0))
    (low : ∀ c ∈ b :: l, lowOk B k c.1 = true)
    (bdd : ∀ c ∈ l, valS c.2 =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ))
    (lead : evp (coefL B b.1 k) x₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => ((b :: l).map fun b => evp (coefL B b.1 k) p.2 * valS b.2 p).sum)
      (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
  have cont (c : ℕ × Side) : Tendsto (fun p : ℝ × ℝ => evp (coefL B c.1 k) p.2) (toFour ×ˢ 𝓝 x₀)
      (𝓝 (evp (coefL B c.1 k) x₀)) := ((continuous_evp _).tendsto x₀).comp tendsto_snd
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
      have h5 := (cont c).sub (tendsto_quot (low c List.mem_cons_self) x₀)
      rw [sub_self] at h5
      have h6 := ((isLittleO_one_iff ℝ).2 h5).mul_isBigO h4
      simp only [mul_one] at h6
      constructor
      · have h7 := ((isLittleO_one_iff ℝ).1 h6).add h2
        rw [add_zero] at h7
        refine h7.congr fun p => ?_
        simp only [List.map_cons, List.sum_cons]
        ring
      · have h7 := ((cont c).isBigO_one (F := ℝ)).mul h4
        simp only [mul_one] at h7
        simpa only [List.map_cons, List.sum_cons] using h7.add h3
  obtain ⟨h2, h3⟩ := h1 l (fun c hc => low c (List.mem_cons_of_mem _ hc)) bdd
  have h4 := tendsto_quot (low b List.mem_cons_self) x₀
  -- the own block
  have h5 : Tendsto (fun p : ℝ × ℝ => evp (coefL B b.1 k) p.2 /
      (ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k)) (toFour ×ˢ 𝓝 x₀) (𝓝 1) := by
    have := (cont b).div h4 lead
    rwa [div_self lead] at this
  have h6 := h5.mul (h.add h2)
  rw [add_zero, mul_zero] at h6
  have h7 : Tendsto (fun p : ℝ × ℝ => 1 - evp (coefL B b.1 k) p.2 /
      (ev p.2 (p.1 - 4) (B.pol b.1) / (p.1 - 4) ^ k)) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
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
  simp only [List.map_cons, List.sum_cons]
  exact e _ _ _ _ _ hp

end Limit

variable {K N : ℕ} [NeZero K] {label : Fin K → ℕ} {t : SysTab} {u : ℕ → Bool} {bad : Finset ℝ}
  {ns : List SysRows}

/-! ### The tests -/

/-- **A certificate with `n + 1` orders and poles up to the order `k`.** The number of a multiplier
stands for `∑ j ≤ n, m_j(x) (d - 4) ^ j`, and the multiplier itself is this sum divided by
`(d - 4) ^ k`. -/
structure OrdCert where
  n : ℕ
  k : ℕ
  c : SysCert

/-- The box of the sums, with `n + 2` orders in `d - 4`. -/
def SysTab.sumBox (t : SysTab) (n : ℕ) : QED.Algebra.RowCert.Box := t.P.withE (n + 2)

/-- The box of the multipliers, with `n + 1` orders in `d - 4`. -/
def SysTab.mulBox (t : SysTab) (n : ℕ) : QED.Algebra.RowCert.Box := (t.sumBox n).withE (n + 1)

/-- The blocks of a certificate: the own block and the functions, with their multipliers. -/
def OrdCert.blocks (q : OrdCert) : List (ℕ × ℕ) := (q.c.b, q.c.r.g₀) :: q.c.v

/-- The test of the rows: each row belongs to its template, and the weights add up to `Wt`. -/
def OrdCert.rowsOk (t : SysTab) (q : OrdCert) : Bool :=
  rowsPart ((t.sumBox q.n).cfgTo (q.n + 1))
    (infsAt partsFree t.mv q.c.r.n t.nO fun o => t.L.at t.dL (2 ^ t.dS / 2) o)
    q.c.r.rows q.c.r.R q.c.r.d 0 0 q.c.r.Wt

/-- The test of the rows for the blocks, and of their number. -/
def OrdCert.blocksOk (t : SysTab) (q : OrdCert) : Bool :=
  Nat.ble q.c.r.rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) q.c.r.d)) &&
    (Nat.beq q.c.r.rows (Nat.add q.c.r.n q.blocks.length) &&
      blocksAt ((t.sumBox q.n).cfgTo (q.n + 1))
        (fun j => q.c.r.R.at q.c.r.dR (2 ^ q.c.r.d / 2) j) t.nR q.blocks q.c.r.n)

/-- **The test of the labels**: the sum of a label vanishes identically in `d`, or the label passes
the test `u` and the sum is a multiple of `(d - 4) ^ (k + 1)`. -/
def OrdCert.labelsOk (t : SysTab) (u : ℕ → Bool) (q : OrdCert) : Bool :=
  checkBy (act (t.sumBox q.n).cfg q.c.r.R q.c.r.dR (2 ^ q.c.r.d / 2) t.T t.dT)
      (zeroBy (t.sumBox q.n).cfg.isZ ((t.sumBox q.n).withE (q.k + 1)).cfg.isZ (zeroR u))
      (zeroR zeroLab) ((q.c.r.rows + 1) * 2 ^ 20) q.c.r.A q.c.r.top q.c.r.Wt q.c.r.ls &&
    cutsOk (t.sumBox q.n) q.c.r.A [(q.c.r.top, q.c.r.Wt)] q.c.r.Wt

/-- The numbers of the blocks: the own block is a derivative or the empty combination, and there
are no null combinations. At `d = 4` the first multiplier has no negative coefficient, and no
multiplier of a block has a pole. The labels belong to the eight families. -/
def OrdCert.numsOk (N : ℕ) (label : Fin K → ℕ) (t : SysTab) (q : OrdCert) : Bool :=
  Nat.ble q.k q.n && ((Nat.ble K q.c.b && Nat.ble q.c.b (K + N)) &&
    (q.c.r.w.isEmpty && (posOk (coefL (t.mulBox q.n) q.c.r.g₀ q.k) &&
      (q.c.v.all (fun b => Nat.blt b.1 K) &&
        ((lowOk (t.mulBox q.n) q.k q.c.r.g₀ &&
            q.c.v.all fun b => lowSame (t.mulBox q.n) q.k b.2 q.c.r.g₀) &&
          labsOk (q.blocks.map fun b => (b.2, written N label b.1)))))))

/-- **The certificate passes its tests.** The labels of the functions are `label`. -/
structure OrdCert.Ok (N : ℕ) (label : Fin K → ℕ) (t : SysTab) (u : ℕ → Bool) (q : OrdCert) :
    Prop where
  nums : q.numsOk N label t = true
  rows : q.rowsOk t = true
  blocks : q.blocksOk t = true
  labels : q.labelsOk t u = true

/-- **The relation at `d = 4`**: the functions with their coefficients of the order `k` and, with
the column `K + i`, the derivative of the function `i`, if it is the own block. A function is left
out only if all coefficients of its polynomial in `x` are zero. -/
def OrdCert.form (K N : ℕ) (t : SysTab) (q : OrdCert) : Form :=
  (bif Nat.beq q.c.b (K + N) then [] else [(q.c.b, coefL (t.mulBox q.n) q.c.r.g₀ q.k)]) ++
    (q.c.v.map fun b => (b.1, coefL (t.mulBox q.n) b.2 q.k)).filter fun f => !zeroL f.2

/-! ### The meaning -/

theorem SysTab.Ok.sumBox_ok (ht : t.Ok N label ns) (n : ℕ) : (t.sumBox n).ok = true :=
  Box.withE_ok ht.boxes.2.2.1 (by omega)

/-- The blocks of the shared tables in the box of the sums. The tests do not depend on the number
of orders. -/
theorem SysTab.Ok.sides_sumBox (ht : t.Ok N label ns) (n : ℕ) :
    SidesAre (t.sumBox n) t.T t.dT t.L t.dL t.dS t.nR t.nB (t.side N label) := by
  have hB := Nat.eq_of_beq_eq_true ht.count
  have hw (i : ℕ) (hi : i < firstNull K N) := allFrom_get ht.written i (Nat.zero_le i) (by omega)
  refine (sidesAre_of (P := t.sumBox n) (c := t.c) (M := t.M) (ht.sumBox_ok n) ht.boxes.2.2.2
    (fun i hi => ?_) (fun i hi u hu v hv => ?_) fun i hi h => ?_).1
  · have := hw i hi
    rw [SysTab.writtenOk, Bool.and_eq_true] at this
    exact this.1
  · have := hw i hi
    rw [SysTab.writtenOk, Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 this.2 u hu) v hv)
  · exact allFrom_get ht.terms i h (by omega)

variable {q : OrdCert}

/-- What the test of the numbers gives. -/
structure OrdCert.Nums (N : ℕ) (label : Fin K → ℕ) (t : SysTab) (q : OrdCert) : Prop where
  le : q.k ≤ q.n
  own : K ≤ q.c.b ∧ q.c.b ≤ K + N
  pos : posOk (coefL (t.mulBox q.n) q.c.r.g₀ q.k) = true
  fns : ∀ b ∈ q.c.v, b.1 < K
  low : lowOk (t.mulBox q.n) q.k q.c.r.g₀ = true ∧
    ∀ b ∈ q.c.v, lowSame (t.mulBox q.n) q.k b.2 q.c.r.g₀ = true
  labs : labsOk (q.blocks.map fun b => (b.2, written N label b.1)) = true

theorem OrdCert.Ok.numbers (h : q.Ok N label t u) : q.Nums N label t := by
  have h1 := h.nums
  simp only [OrdCert.numsOk, Bool.and_eq_true] at h1
  obtain ⟨h1, ⟨h2, h3⟩, -, h4, h5, ⟨h6, h8⟩, h7⟩ := h1
  exact ⟨Nat.le_of_ble_eq_true h1, ⟨Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩, h4,
    fun b hb => Nat.blt_eq.mp (List.all_eq_true.1 h5 b hb), ⟨h6, List.all_eq_true.1 h8⟩, h7⟩

theorem OrdCert.Nums.low_all (h : q.Nums N label t) (ht : t.Ok N label ns) :
    ∀ b ∈ q.blocks, lowOk (t.mulBox q.n) q.k b.2 = true := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact h.low.1
  · exact lowOk_congr (Box.withE_ok (ht.sumBox_ok q.n) (by omega)) (h.low.2 b hb) h.low.1

/-- **The certificate proves a reduction modulo `(d - 4) ^ (k + 1)`.** -/
theorem OrdCert.Ok.reducesAt (h : q.Ok N label t u) (ht : t.Ok N label ns) {ms : List Chg}
    (chg : ∀ m ∈ ms, prob.ChgOk m) (mvs : t.mv.ok 14 8 true ms = true) :
    ReducesAt (t.mulBox q.n) (sys (tabFree (t.mv.tab 56))) (q.k + 1) (fun L => u L = true)
      (fun _ => q.blocks.map fun b => (b.2, written N label b.1)) 1 := by
  have nm := h.numbers
  have box := ht.sumBox_ok q.n
  have h4 : (t.sumBox q.n).D + 1 ≤ (t.sumBox q.n).S := ht.boxes.2.1
  have hB := Nat.eq_of_beq_eq_true ht.count
  have h1 (b : ℕ × ℕ) (hb : b ∈ q.blocks) : b.1 < firstNull K N := by
    rw [firstNull]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Nat.lt_succ_of_le nm.own.2
    · have := nm.fns b hb
      omega
  have hl : (List.range 1).flatMap (fun _ => q.blocks.map fun b => (b.2, written N label b.1)) =
      q.blocks.map fun b => (b.2, t.side N label b.1) := by
    rw [List.range_one, List.flatMap_singleton]
    exact List.map_congr_left fun b hb => by rw [SysTab.side_written (h1 b hb)]
  have room : ∀ b ∈ q.blocks, b.1 < t.nB := fun b hb => (h1 b hb).trans_le (by omega)
  have hs := ht.sides_sumBox q.n
  have deg : degOk ((List.range 1).flatMap
      fun _ => q.blocks.map fun b => (b.2, written N label b.1)) = true := by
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

/-- The columns whose polynomials are zero do not change the value of a form. -/
theorem sum_filter_zero (x : ℝ) (V : ℕ → ℝ) (f : Form) :
    Form.sum (fun l => evp l x) V (f.filter fun q => !zeroL q.2) =
      Form.sum (fun l => evp l x) V f := by
  induction f with
  | nil => rfl
  | cons q f ih =>
    simp only [Form.sum] at ih ⊢
    cases h : zeroL q.2 with
    | true => simp [h, ih, evp_of_zeroL h]
    | false => simp [h, ih]

/-- **The relation holds at `d = 4`**: the form `OrdCert.form` of a certificate which passes the
tests tends to zero for `d → 4`, for every mass. By `SysTab.Ready` all `K` functions converge. -/
theorem OrdCert.Ok.vanishes (hc : q.Ok N label t u) (h : t.Ready N label u) :
    (q.form K N t).Vanishes bad (extVal (fun j => one (label j)) N) := by
  obtain ⟨ns, ht⟩ := h.tab
  obtain ⟨ms, chg, mvs⟩ := h.moves
  have nm := hc.numbers
  have red : ReducesAt (t.mulBox q.n) (sys (tabFree (t.mv.tab 56))) (q.k + 1)
      (fun L => convLab L = true)
      (fun _ => q.blocks.map fun b => (b.2, written N label b.1)) 1 := fun G hF hG =>
    let ⟨f, h1, h2⟩ := hc.reducesAt ht chg mvs G hF hG
    ⟨f, fun L hL => h.conv L (h1 L hL), h2⟩
  have hA : (tabFree (t.mv.tab 56)).All (OpFree (t.mulBox q.n)) :=
    tabFree_all (P := t.mulBox q.n) ht.boxes.2.1 (moves_free chg ht.boxes.2.1 mvs)
  -- the values of the blocks
  have fn (b : ℕ × ℕ) (hb : b ∈ q.c.v) (p : ℝ × ℝ) : valS (written N label b.1) p =
      extVal (fun j => one (label j)) N p.1 p.2 b.1 := by
    have h1 := nm.fns b hb
    have h2 : Fin.ofNat K b.1 = ⟨b.1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
    rw [written, Nat.blt_eq.mpr h1, Bool.cond_true, h2,
      show extVal (fun j => one (label j)) N p.1 p.2 b.1 = _ from
        extVal_fun (N := N) (fun j => one (label j)) p.1 p.2 ⟨b.1, h1⟩, fam, pow_zero, div_one]
    rfl
  have own (p : ℝ × ℝ) : evp (coefL (t.mulBox q.n) q.c.r.g₀ q.k) p.2 *
      valS (written N label q.c.b) p = Form.sum (fun l => evp l p.2)
        (extVal (fun j => one (label j)) N p.1 p.2)
          (bif Nat.beq q.c.b (K + N) then []
            else [(q.c.b, coefL (t.mulBox q.n) q.c.r.g₀ q.k)]) := by
    have h5 : Nat.blt q.c.b K = false := by
      rw [Bool.eq_false_iff]
      exact fun h => absurd (Nat.blt_eq.mp h) (not_lt.2 nm.own.1)
    cases hb : Nat.beq q.c.b (K + N) with
    | true =>
      have h6 : Nat.blt (K + N) (K + N) = false := by
        rw [Bool.eq_false_iff]
        exact fun h => absurd (Nat.blt_eq.mp h) (lt_irrefl _)
      rw [written, h5, Nat.eq_of_beq_eq_true hb, Bool.cond_false, h6, Bool.cond_false]
      simp [Form.sum, valS, sideVal]
    | false =>
      have h6 : q.c.b < K + N := lt_of_le_of_ne nm.own.2 fun e => by simp [e] at hb
      have hN := h.le
      have hK := nm.own.1
      have h7 : written N label q.c.b =
          slopeSide (one (label (Fin.castLE h.le ⟨q.c.b - K, by omega⟩))) := by
        rw [written, h5, Nat.blt_eq.mpr h6, Bool.cond_false, Bool.cond_true]
        congr 3
        exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h8 := extVal_slope (fun j => one (label j)) h.le p.1 p.2 ⟨q.c.b - K, by omega⟩
      have h9 : K + (q.c.b - K) = q.c.b := by omega
      simp only [h9] at h8
      simp only [Bool.cond_false, Form.sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, h8, h7]
      rfl
  intro x₀ h0 hx
  have h1 := tendsto_blocks red hA nm.labs h0
  rw [OrdCert.blocks, List.map_cons] at h1
  have h2 := tendsto_form h1 (fun c hc => by
      rw [← List.map_cons (f := fun b : ℕ × ℕ => (b.2, written N label b.1))] at hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact nm.low_all ht b hb) (fun c hc => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      have h3 := isBigO_conv (S := fun j => one (label j)) (k := fun _ => 0)
        (i := ⟨b.1, nm.fns b hb⟩) rfl (fun u hu => Families.convLab_spec (by
          obtain rfl := List.mem_singleton.1 hu
          exact h.labels _)) h0
      refine h3.congr_left fun p => ?_
      rw [fn b hb p]
      exact (extVal_fun (N := N) (fun j => one (label j)) p.1 p.2 ⟨b.1, nm.fns b hb⟩).symm)
    (evp_ne_of_pos nm.pos h0)
  refine h2.congr fun p => ?_
  have h3 := sum_filter_zero p.2 (extVal (fun j => one (label j)) N p.1 p.2)
    (q.c.v.map fun b => (b.1, coefL (t.mulBox q.n) b.2 q.k))
  rw [List.map_cons, List.sum_cons, own p, OrdCert.form]
  simp only [Form.sum] at h3 ⊢
  rw [List.map_append, List.sum_append, h3, List.map_map, List.map_map]
  refine congrArg _ ?_
  exact congrArg List.sum (List.map_congr_left fun b hb => by simp [fn b hb p])

end QED.FourLoop.LoopB.NumberB

end
