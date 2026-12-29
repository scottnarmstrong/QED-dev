/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLayouts
public import QED.FourLoop.LineTrace.PackedPrograms

/-! # Changes of the layout

* `Mv.at`: the new key as a function of the full old key: the sum of the moved fields;
* `relay_spec`: **the new register is the old one with each key `k` replaced by `Mv.at l k`**;
  nothing else changes, and the claims about the digits stay right;
* `runL_spec`, `testL_exact`: runs and tests of programs with such changes. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL Reg KB Env Mv LP)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

/-- **The new key.** -/
def newKey : Mv → ℕ → ℕ
  | .nil, _ => 0
  | .up m s tl, k => (k &&& m) * 2 ^ s + newKey tl k
  | .dn m s tl, k => (k &&& m) / 2 ^ s + newKey tl k

/-- What the test of the masks says. -/
def Safe : Mv → Prop
  | .nil => True
  | .up m _ tl => m < 2 ^ PackedTest.K ∧ Safe tl
  | .dn m s tl => m < 2 ^ PackedTest.K ∧ (∃ q, m = q * 2 ^ s) ∧ Safe tl

theorem shift_zero {a n : ℕ} (h : Nat.beq (Nat.shiftRight a n) 0 = true) : a < 2 ^ n := by
  rw [Nat.beq_eq] at h
  change a >>> n = 0 at h
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h
  exact h.resolve_left (by positivity)

theorem safe_spec {l : Mv} (h : l.safe = true) : Safe l := by
  induction l with
  | nil => trivial
  | up m s tl ih =>
    obtain ⟨h1, h⟩ := cif_true h
    exact ⟨shift_zero h1, ih h⟩
  | dn m s tl ih =>
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨h2, h⟩ := cif_true h
    rw [Nat.beq_eq] at h2
    change (m >>> s) <<< s = m at h2
    rw [Nat.shiftLeft_eq] at h2
    exact ⟨shift_zero h1, ⟨_, h2.symm⟩, ih h⟩

theorem top_up (m s : ℕ) (tl : Mv) : (Mv.up m s tl).top = tl.top + m * 2 ^ s := by
  change tl.top + m <<< s = _
  rw [Nat.shiftLeft_eq]
theorem top_dn (m s : ℕ) (tl : Mv) : (Mv.dn m s tl).top = tl.top + m / 2 ^ s := by
  change tl.top + m >>> s = _
  rw [Nat.shiftRight_eq_div_pow]

theorem newKey_le (l : Mv) (k : ℕ) : newKey l k ≤ l.top := by
  induction l with
  | nil => exact Nat.zero_le _
  | up m s tl ih =>
    rw [newKey, top_up, add_comm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ Nat.and_le_right)
  | dn m s tl ih =>
    rw [newKey, top_dn, add_comm]
    exact Nat.add_le_add ih (Nat.div_le_div_right Nat.and_le_right)

/-! ### One field -/

/-- Lanes `f i * 2 ^ V`. -/
theorem fields {N n y m : ℕ} (hn : n ≤ N) (hm : m < 2 ^ PackedTest.K) (i : ℕ) :
    lane (y &&& ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * (m <<< PackedTest.V))) i =
      if i < n then (key (lane y i) &&& m) * 2 ^ PackedTest.V else 0 := by
  have hw : m * 2 ^ PackedTest.V < 2 ^ PackedTest.w := by
    have := mk_lt (k := m) (v := 0) hm (by positivity)
    rwa [add_zero] at this
  rw [Nat.shiftLeft_eq, lane, digit_land]
  change lane y i &&& lane _ i = _
  rw [lane_const hw]
  by_cases h : i < n
  · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h, and_shift]; rfl
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h, Nat.and_zero]

/-- A field that moves up. -/
theorem lane_up {n x s : ℕ} {f : ℕ → ℕ} (hx : ∀ i, lane x i = if i < n then f i *
    2 ^ PackedTest.V else 0)
    (hf : ∀ i, f i * 2 ^ s < 2 ^ PackedTest.K) (i : ℕ) : lane (x <<< s) i = if i < n then f i *
        2 ^ s * 2 ^ PackedTest.V else 0 := by
  have e (i : ℕ) : lane x i * 2 ^ s = if i < n then f i * 2 ^ s * 2 ^ PackedTest.V else 0 := by
    rw [hx]; split_ifs
    · ring
    · exact zero_mul _
  rw [Nat.shiftLeft_eq, lane, digit_mul w_pos fun i => ?_]
  · exact e i
  · change lane x i * _ < _
    rw [e]; split_ifs
    · have := mk_lt (k := f i * 2 ^ s) (v := 0) (hf i) (by positivity)
      rwa [add_zero] at this
    · positivity

/-- A field that moves down. -/
theorem lane_down {n x s : ℕ} {f : ℕ → ℕ} (hx : ∀ i, lane x i = if i < n then f i * 2 ^ s *
    2 ^ PackedTest.V else 0)
    (hf : ∀ i, f i * 2 ^ s < 2 ^ PackedTest.K) (i : ℕ) : lane (x >>> s) i = if i < n then f i *
        2 ^ PackedTest.V else 0 := by
  let g (i : ℕ) : ℕ := if i < n then f i * 2 ^ PackedTest.V else 0
  have hg (i : ℕ) : g i < 2 ^ PackedTest.w := by
    have h1 : f i < 2 ^ PackedTest.K := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt (hf i)
    have h2 := mk_lt (k := f i) (v := 0) h1 (by positivity)
    rw [add_zero] at h2
    change (if i < n then _ else _) < _
    split_ifs
    · exact h2
    · positivity
  have hp (i : ℕ) : lane (pack PackedTest.w n g) i = g i := by
    rw [lane, digit_pack _ _ _ fun i _ => hg i]
    split_ifs with h
    · rfl
    · exact (ite_eq_right h).symm
  have h1 : x = pack PackedTest.w n g <<< s := by
    refine lanes_ext fun i => ?_
    rw [lane_up (n := n) (f := f) (fun i => (hp i)) hf, hx]
  rw [h1, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity), hp]

/-! ### All fields -/

/-- The lanes `z` have the keys `A i` and the values `v i`. -/
def Rec (n : ℕ) (A v : ℕ → ℕ) (z : ℕ) : Prop := ∀ i, lane z i = if i < n then A i *
    2 ^ PackedTest.V + v i else 0

theorem Rec.add {n z x : ℕ} {A B v : ℕ → ℕ} (hz : Rec n A v z) (hx : ∀ i, lane x i = if i <
    n then B i * 2 ^ PackedTest.V else 0)
    (hv : ∀ i, v i < 2 ^ PackedTest.V) (h : ∀ i, A i + B i < 2 ^ PackedTest.K) : Rec n
        (fun i => A i + B i) v (z + x) := by
  have e (i : ℕ) : lane z i + lane x i = if i < n then (A i + B i) * 2 ^ PackedTest.V +
      v i else 0 := by
    rw [hz, hx]; split_ifs
    · ring
    · rfl
  intro i
  rw [lane, digit_add w_pos fun i => ?_]
  · exact e i
  · change lane z i + lane x i < _
    rw [e]; split_ifs
    · exact mk_lt (h i) (hv i)
    · positivity

theorem moved_spec {N n y : ℕ} (hn : n ≤ N) {l : Mv} (hl : Safe l) {z : ℕ} {A v : ℕ → ℕ}
    {k : ℕ → Bool}
    (hz : Rec n A v z) (hv : ∀ i, v i < 2 ^ PackedTest.V) (hA : ∀ i, A i + l.top < 2 ^ PackedTest.K)
    (h : PackedTest.moved (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) y l z k = true) :
    ∃ z', k z' = true ∧ Rec n (fun i => A i + newKey l (key (lane y i))) v z' := by
  induction l generalizing z A with
  | nil => exact ⟨z, h, hz⟩
  | up m s tl ih =>
    have h : PackedTest.moved (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) y tl
      (z + (y &&& ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * (m <<< PackedTest.V)))
          <<< s) k = true := h
    have hb (i : ℕ) : (key (lane y i) &&& m) * 2 ^ s ≤ m * 2 ^ s :=
        Nat.mul_le_mul_right _ Nat.and_le_right
    have hA' (i : ℕ) : A i + (tl.top + m * 2 ^ s) < 2 ^ PackedTest.K := by rw [← top_up]; exact hA i
    have h1 := lane_up (fields (y := y) hn hl.1) (s := s) fun i => by
      have := hb i
      have := hA' i
      omega
    obtain ⟨z', h2, h3⟩ := ih hl.2 (hz.add h1 hv fun i => by have := hb i; have := hA' i; omega)
      (fun i => by have := hb i; have := hA' i; omega) h
    refine ⟨z', h2, fun i => ?_⟩
    rw [h3 i]
    simp only [newKey, add_assoc]
  | dn m s tl ih =>
    have h : PackedTest.moved (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) y tl
      (z + (y &&& ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * (m <<< PackedTest.V)))
          >>> s) k = true := h
    obtain ⟨hm, ⟨q, rfl⟩, hl⟩ := hl
    have hd (k : ℕ) : (k &&& q * 2 ^ s) = (k / 2 ^ s &&& q) * 2 ^ s := and_shift _ _ _
    have he (k : ℕ) : (k &&& q * 2 ^ s) / 2 ^ s = k / 2 ^ s &&& q := by
      rw [hd, Nat.mul_div_cancel _ (by positivity)]
    have hb (i : ℕ) : (key (lane y i) / 2 ^ s &&& q) ≤ q := Nat.and_le_right
    have hA' (i : ℕ) : A i + (tl.top + q) < 2 ^ PackedTest.K := by
      have := hA i
      rwa [top_dn, Nat.mul_div_cancel _ (by positivity)] at this
    have h1 := lane_down (n := n) (f := fun i => key (lane y i) / 2 ^ s &&& q) (s := s)
      (fun i => by rw [fields hn hm, hd]) fun i => (Nat.mul_le_mul_right _ (hb i)).trans_lt hm
    obtain ⟨z', h2, h3⟩ := ih hl (hz.add h1 hv fun i => by have := hb i; have := hA' i; omega)
      (fun i => by have := hb i; have := hA' i; omega) h
    refine ⟨z', h2, fun i => ?_⟩
    rw [h3 i]
    simp only [newKey, he, add_assoc]

/-! ### Registers -/

/-- The state with the new keys. -/
noncomputable def layout (l : Mv) (f : St) : St := f.mapDomain (newKey l)

/-- **The register in the new layout.** -/
theorem relay_spec {N B d : ℕ} {l : Mv} {t : Blk} {k : KB} (ht : StOk N B d t)
    (h : PackedTest.relay N l t k = true) :
    ∃ a, k a = true ∧ StOk N B d a ∧ st a = layout l (st t) := by
  obtain ⟨h1, h⟩ := cif_true h
  obtain ⟨h2, h⟩ := cif_true h
  have hl := safe_spec h1
  have htop : l.top < 2 ^ PackedTest.K := (shift_zero h2).trans_le (Nat.pow_le_pow_right two_pos
      (Nat.sub_le _ _))
  clear h1 h2
  suffices H : ∀ acc : Blk, StOk N B d acc → Blk.rec (motive := fun _ => Blk → KB → Bool)
      (fun acc k => k acc)
      (fun c n x _ ih acc k => PackedTest.cif (Nat.ble n N)
          (PackedTest.cif (Nat.beq (Nat.shiftRight c 35) 0)
        (PackedTest.go (PackedTest.moved (Nat.land (PackedTest.low (PackedTest.len n))
            (PackedTest.U N)) (Nat.add x
            (Nat.mul (Nat.land (PackedTest.low (PackedTest.len n)) (PackedTest.U N))
          (Nat.shiftLeft c (Nat.add PackedTest.E PackedTest.V)))) l
              (Nat.land x (Nat.mul (Nat.land (PackedTest.low (PackedTest.len n)) (PackedTest.U N))
              (PackedTest.low PackedTest.V)))
          fun z => ih (.cons 0 n z acc) k)) false) false) t acc k = true →
      ∃ a, k a = true ∧ StOk N B d a ∧ st a = layout l (st t) + st acc by
    obtain ⟨a, h3, h4, h5⟩ := H .nil trivial h
    exact ⟨a, h3, h4, by rw [h5, st, add_zero]⟩
  clear * - ht hl htop
  induction t with
  | nil => exact fun acc ha h => ⟨acc, h, ha, by rw [st, layout, Finsupp.mapDomain_zero, zero_add]⟩
  | cons c n x tl ih =>
    intro acc ha h
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨h2, h⟩ := cif_true h
    have hn := Nat.le_of_ble_eq_true h1
    have hc : c < 2 ^ 35 := shift_zero h2
    have hxn := ht.1.lt
    have h35 : c * 2 ^ PackedTest.E < 2 ^ PackedTest.K := by
      calc c * 2 ^ PackedTest.E < 2 ^ 35 * 2 ^ PackedTest.E := Nat.mul_lt_mul_of_pos_right hc
               (by positivity)
        _ = 2 ^ (PackedTest.E + 35) := by rw [pow_add, mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right two_pos (code_room.trans (Nat.sub_le _ _))
    have hk (i : ℕ) : key (lane x i) + c * 2 ^ PackedTest.E < 2 ^ PackedTest.K := by
      rw [add_of_land (ht.1.head i)]
      exact Nat.or_lt_two_pow (key_lt (digit_lt x i)) h35
    have hy := move_up hn hxn (fun i _ => hk i) h35
    have h : PackedTest.moved (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) (x +
        (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (c <<< (PackedTest.E + PackedTest.V))) l
      (x &&& ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * PackedTest.low PackedTest.V))
          _ = true := h
    have e0 : c <<< (PackedTest.E + PackedTest.V) = c * 2 ^ PackedTest.E * 2 ^ PackedTest.V := by
      rw [Nat.shiftLeft_eq, pow_add, mul_assoc]
    rw [e0] at h
    have hz : Rec n (fun _ => 0) (fun i => value (lane x i)) (x &&&
        ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * PackedTest.low PackedTest.V)) :=
        by
      intro i
      have hV : 2 ^ PackedTest.V - 1 < 2 ^ PackedTest.w := by
        have := Nat.pow_le_pow_right (n := 2) two_pos (show PackedTest.V ≤
            PackedTest.w by rw [w_eq]; omega)
        have : 0 < 2 ^ PackedTest.V := by positivity
        omega
      rw [low_eq PackedTest.V, lane, digit_land]
      change lane x i &&& lane _ i = _
      rw [lane_const hV]
      by_cases hi : i < n
      · rw [ite_eq_left ⟨hi, by omega⟩, ite_eq_left hi, Nat.and_two_pow_sub_one_eq_mod, zero_mul,
            zero_add]
        rfl
      · rw [ite_eq_right (fun h' => hi h'.1), ite_eq_right hi, Nat.and_zero]
    obtain ⟨z, h3, h4⟩ := moved_spec hn hl hz (fun i => value_lt _) (fun i => by rwa [zero_add]) h
    simp only [zero_add] at h4
    have hzv (i : ℕ) : value (lane z i) = value (lane x i) := by
      rw [h4]; split_ifs with hi
      · exact value_mk (value_lt _)
      · rw [lane, (lt_iff_lanes w_pos).mp hxn i (by omega)]
    have hzn : z < 2 ^ (PackedTest.w * n) := (lt_iff_lanes w_pos).mpr fun i hi => by
      change lane z i = 0
      rw [h4, ite_eq_right (by omega)]
    have hzo : Ok N B d 0 n z := by
      refine ⟨⟨hzn, fun i => by rw [zero_mul, Nat.and_zero]⟩,
        hzn.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hn)), fun i => ?_⟩
      rw [pv_congr (hzv i)]
      exact ht.1.dig i
    obtain ⟨a, h5, h6, h7⟩ := ih ht.2 (.cons 0 n z acc) ⟨hzo, ha⟩ h3
    refine ⟨a, h5, h6, ?_⟩
    have hs : arr (0 * 2 ^ PackedTest.E) z = layout l (arr (c * 2 ^ PackedTest.E) x) := by
      rw [layout, arr, arr, laneSum_eq (rec1_zero _) hzn, laneSum_eq (rec1_zero _) hxn,
        ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [Finsupp.mapDomain.addMonoidHom_apply, rec1, rec1, Finsupp.mapDomain_single,
          pv_congr (hzv i), h4 i,
        ite_eq_left hi, key_mk (value_lt _), zero_mul, add_zero]
      have h8 := hy.key i hi
      rw [add_zero] at h8
      beta_reduce
      rw [h8]
    rw [h7, st, st, hs, layout, layout, layout, Finsupp.mapDomain_add]
    abel

/-! ### Programs -/

/-- The registers after a program. -/
noncomputable def valsL (act : Act) : LP → List St → List St
  | .nil, L => L
  | .rel i l tl, L => valsL act tl (layout l (L.getD i 0) :: L)
  | .st g _ _ _ s _ tl, L => valsL act tl (sval act g L s :: L)
def LPAll (I : PackedTest.Ins → Prop) : LP → Prop
  | .nil => True
  | .rel _ _ tl => LPAll I tl
  | .st _ _ _ _ s _ tl => SumAll I s ∧ LPAll I tl

variable {act : Act} {I : PackedTest.Ins → Prop} {N : ℕ}

theorem runL_spec (hB : Block act I) (hN : N ≤ 2 ^ PackedTest.K) {l : LP} (hl : LPAll I l) {e : Env}
    (he : EnvOk N e)
    {k : Env → Bool} (H : PackedTest.runL N l e k = true) : ∃ r, k r = true ∧ EnvOk N r ∧ sts r =
        valsL act l (sts e) := by
  induction l generalizing e with
  | nil => exact ⟨e, H, he, rfl⟩
  | rel i l tl ih =>
    have H : e.get i (fun b D t => PackedTest.relay N l t fun t => PackedTest.runL N tl
        (.cons b D t e) k) = true := H
    obtain ⟨b, D, t, h1, h2⟩ := get_spec H
    obtain ⟨h3, h4, h5⟩ := he.at h1
    obtain ⟨a, h6, h7, h8⟩ := relay_spec h5 h2
    obtain ⟨r, h9, h10, h11⟩ := ih hl (e := .cons b D a e) ⟨⟨h3, h4, h7⟩, he⟩ h6
    refine ⟨r, h9, h10, ?_⟩
    rw [h11, sts, h8, valsL, h1.sts]
  | st g b D R s h tl ih =>
    have H : PackedTest.step N g b D R s h e (fun t => PackedTest.runL N tl (.cons b D t e) k) =
        true := H
    obtain ⟨a, h1, h2, h3⟩ := step_spec hB hN he hl.1 H
    obtain ⟨r, h4, h5, h6⟩ := ih hl.2 h2 h1
    refine ⟨r, h4, h5, ?_⟩
    rw [h6, sts, h3, valsL]

/-- The test of the instructions. -/
theorem okL_spec {l : LP} (h : PackedTest.okL l = true) : LPAll InsOk l := by
  induction l with
  | nil => trivial
  | rel i l tl ih => exact ih h
  | st g b D R s h' tl ih =>
    obtain ⟨h1, h2⟩ := cif_true h
    exact ⟨okS_spec h1, ih h2⟩

/-- **The test of a part of a program with changes of the layout.** -/
theorem testL_exact (hB : Block act I) (hN : N ≤ 2 ^ PackedTest.K) {l : LP} (hl : LPAll I l)
    {e : Env} (he : EnvFrom e)
    {z : PackedTest.End} (H : PackedTest.testT N l e z = true) : Holds N (valsL act l (sts e)) z :=
        by
  obtain ⟨h1, h2⟩ := cif_true H
  have he' : EnvOk N e := envOk_of_at fun i b D t h => by
    obtain ⟨a1, a2, M, a3⟩ := he.at h
    exact ⟨a1, a2, a3.change (small_spec h1 h)⟩
  obtain ⟨r, h4, h5, h6⟩ := runL_spec hB hN hl he' h2
  rw [← h6]
  clear H h2 h6
  induction z with
  | last i b D t => have h7 := ends_spec h4; exact ⟨h5.at h7, h7.sts⟩
  | cons i b D t tl ih =>
    obtain ⟨h7, h8⟩ := cif_true h4
    have h7 := ends_spec h7
    exact ⟨⟨h5.at h7, h7.sts⟩, ih h8⟩

end QED.FourLoop.LineTrace.PackedSound
