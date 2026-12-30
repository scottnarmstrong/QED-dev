/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.LongMoveSegments
public import QED.FourLoop.GroupV.Relations.MoveLabelBounds

/-!
# The rows of a move with many terms

A record whose segments are a template of `LongMoveSegments` has rows with the value zero
(`LongMoveOk.rowSum_eq_zero`), and its labels are in range (`LongMoveOk.labOk`). The proofs are
those of `move_row` and `move_labOk`; only the numbers of the segments are arbitrary here.
`RecordOk` is the test of a record in the tables that allow such moves.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations

open MoveRowProof

/-- **What Lean checks for a record of moves with many terms**: a change of the momenta between two
hosts of the table, the map of the labels, the template and the powers. -/
def LongMoveOk (fam : List ℕ) (c : ℕ) (a : Dat) : Prop :=
  ∃ (m : Chg) (w f1 f0 gb : ℕ) (grp : List (ℕ × ℕ × ℕ)) (gs : List (ℕ × List LnM)),
    (m.k < 17 ∧ m.k' < 17 ∧ prob.ChgOk m ∧ fam.getD f1 0 = m.k ∧ fam.getD f0 0 = m.k') ∧
      a.im = imF a.st gb grp ∧ LongTemplateOk m w f0 gb grp a.st gs a.s ∧ seedM m w f1 c a = true

/-! ### The places of a record -/

section Places

variable {T : Tr} {c : ℕ} {m : Chg} {w f1 f0 gb : ℕ} {grp : List (ℕ × ℕ × ℕ)}
  {gs : List (ℕ × List LnM)}

/-- The packed images of the labels. The map does not depend on the segments. -/
private theorem images_eq (hc : c < NC) (s : Seed m w f1 c (dat T c)) (hm : prob.ChgOk m)
    (him : (dat T c).im = imF (dat T c).st gb grp)
    (h : LongTemplateOk m w f0 gb grp (dat T c).st gs (dat T c).s) (hst : 0 < (dat T c).st) :
    (dat T c).im (dat T c).U = pack (192 * (dat T c).st) 32 (imageRow s f0 gb) := by
  rw [him]
  let a : Dat := { dat T c with s := [] }
  let s' : Seed m w f1 c a := ⟨s.n_le, s.f_lt, s.c6_zero, s.d_zero, s.value, s.u_eq, s.value_lt,
    s.line_lower, s.nonline⟩
  exact image_sound s' h.labels hm hc hst

private theorem segment_eq (h : LongTemplateOk m w f0 gb grp (dat T c).st gs (dat T c).s) {g : ℕ}
    (hg : g < gs.length) (hg' : g < (dat T c).s.length) :
    (dat T c).s[g] = encM (dat T c).st gs[g].1 gs[g].2 := by
  rw [List.getElem_of_eq h.segs, List.getElem_map]

/-- The content of a lane that belongs to a term of an active row. -/
private theorem active_value (hc : c < NC) (s : Seed m w f1 c (dat T c)) (hm : prob.ChgOk m)
    (hK : (prob.sec m.k).K = 14)
    (h : LongTemplateOk m w f0 gb grp (dat T c).st gs (dat T c).s) {g : ℕ} (hg : g < gs.length)
    {r : ℕ} (hr : r < 32) (hn : r < (dat T c).n) {t : ℕ} (ht : t < gs[g].2.length) :
    let u := gs[g].2[t]
    let x := laneValue gs[g].1 (dat T c).n gs[g].2 (ownRow s) (imageRow s f0 gb) r t
    x < 2 ^ 191 ∧ x % 2 ^ 16 = u.c ∧ x / 2 ^ 16 % 2 ^ 117 =
      labelWord (shifted (if u.own then s.value r else m.dig (packedLabel m.k (s.value r))) u.sh)
        (if u.own then f1 else f0) ∧ x.testBit 190 = u.neg := by
  simp only [laneValue, getD_eq_getElem _ _ _ ht, ownRow, imageRow, ite_eq_left hn]
  have ho := h.lanes _ (List.getElem_mem hg) _ (List.getElem_mem ht)
  have hz := h.lane_nonneg _ (List.getElem_mem hg) t ht
  have hj := rowId_lt c r hc hr
  have hslot : gs[g].1 + t < 2 ^ 11 := by
    have := (h.lane_count _ (List.getElem_mem hg)).2
    omega
  cases hu : gs[g].2[t].own <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact active_lane ho (fun i _ => m.dig_lt _ i)
      (fun i _ => by
        have := (shift_bounds ho i).1
        have := dig_lower hm hK s h.labels.order hn i
        omega) h.labels.fam hj hslot hz
  · exact active_lane ho (s.value_lt r) (fun i _ => by rw [ownShift_zero ho hu]; omega)
      s.f_lt hj hslot hz

/-- The content of a lane of a row that is not used. -/
private theorem unused_value (s : Seed m w f1 c (dat T c))
    (h : LongTemplateOk m w f0 gb grp (dat T c).st gs (dat T c).s) (J : ℕ) (l : List LnM) {r : ℕ}
    (hn : ¬ r < (dat T c).n) (t : ℕ) :
    let x := laneValue J (dat T c).n l (ownRow s) (imageRow s f0 gb) r t
    x < 2 ^ 191 ∧ x % 2 ^ 16 = 0 := by
  have hgb := inactive_lane (v := rawByte gb) (fun _ _ => Nat.mod_lt _ (by decide)) h.labels.fam
  rw [← h.labels.gb_eq] at hgb
  simp only [laneValue, ite_eq_right hn, ownRow, imageRow, add_zero]
  split
  · exact ⟨by positivity, Nat.zero_mod _⟩
  · exact hgb

private theorem place_word (hc : c < NC) (s : Seed m w f1 c (dat T c)) (hm : prob.ChgOk m)
    (hK : (prob.sec m.k).K = 14) (him : (dat T c).im = imF (dat T c).st gb grp)
    (h : LongTemplateOk m w f0 gb grp (dat T c).st gs (dat T c).s) {g : ℕ} (hg : g < gs.length)
    {r : ℕ} (hr : r < 32) {t : ℕ} (ht : t < (dat T c).st) :
    (Pl.mk c g r t).x T = if t < gs[g].2.length then
      laneValue gs[g].1 (dat T c).n gs[g].2 (ownRow s) (imageRow s f0 gb) r t else 0 := by
  have hst : 0 < (dat T c).st := Nat.zero_lt_of_lt ht
  have hg' : g < (dat T c).s.length := by rw [h.segs, List.length_map]; exact hg
  have hX : (dat T c).U = pack (192 * (dat T c).st) 32 (ownRow s) := by
    rw [s.u_eq, pack_pad _ _ 32 _ s.n_le]
    rfl
  have hmem := List.getElem_mem hg
  have hcells := cells_pack hg' (segment_eq h hg hg') hst s.n_le ⟨s.c6_zero, s.d_zero⟩ hX
    (images_eq hc s hm him h hst)
    (fun i hi => by rw [getD_eq_getElem _ _ _ hi]; exact h.lane_nonneg _ hmem i hi)
    (h.lane_count _ hmem).1 (fun i hi => by
      have hslot := (h.lane_count _ hmem).2
      have := laneConst_bound (h.lanes _ hmem _ (List.getElem_mem hi)) (by omega)
        (h.lane_nonneg _ hmem i hi)
      rw [getD_eq_getElem _ _ _ hi]
      exact this.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
  apply place_value hcells ht (h.lane_count _ hmem).1 hr
  intro r' hr' t' ht'
  by_cases hn : r' < (dat T c).n
  · exact (active_value hc s hm hK h hg hr' hn ht').1
  · exact (unused_value s h _ _ hn t').1

/-- A place without a term has the coefficient zero. -/
private theorem co_unused (hc : c < NC) (s : Seed m w f1 c (dat T c)) (hm : prob.ChgOk m)
    (hK : (prob.sec m.k).K = 14) (him : (dat T c).im = imF (dat T c).st gb grp)
    (h : LongTemplateOk m w f0 gb grp (dat T c).st gs (dat T c).s) {g : ℕ} (hg : g < gs.length)
    {r : ℕ} (hr : r < 32) {t : ℕ} (ht : t < (dat T c).st)
    (hn : ¬ (t < gs[g].2.length ∧ r < (dat T c).n)) : (Pl.mk c g r t).co T = 0 := by
  rw [Pl.co, place_word hc s hm hK him h hg hr ht]
  split
  · next ht' => exact (unused_value s h _ _ (fun hr' => hn ⟨ht', hr'⟩) t).2
  · exact Nat.zero_mod _

/-- The coefficient, the sign and the label of a term. -/
private theorem read_term (hc : c < NC) (s : Seed m w f1 c (dat T c)) (hm : prob.ChgOk m)
    (hK : (prob.sec m.k).K = 14) (him : (dat T c).im = imF (dat T c).st gb grp)
    (h : LongTemplateOk m w f0 gb grp (dat T c).st gs (dat T c).s) {g : ℕ} (hg : g < gs.length)
    {r : ℕ} (hr : r < 32) (hn : r < (dat T c).n) {t : ℕ} (ht : t < gs[g].2.length) :
    let u := gs[g].2[t]
    let p := Pl.mk c g r t
    p.co T = u.c ∧ p.neg T = u.neg ∧ p.lab T =
      labelWord (shifted (if u.own then s.value r else m.dig (packedLabel m.k (s.value r))) u.sh)
        (if u.own then f1 else f0) := by
  have hx := place_word hc s hm hK him h hg hr
    (ht.trans_le (h.lane_count _ (List.getElem_mem hg)).1)
  rw [ite_eq_left ht] at hx
  have hv := active_value hc s hm hK h hg hr hn ht
  dsimp only at hv ⊢
  rw [Pl.co, Pl.neg, Pl.lab, hx]
  exact ⟨hv.2.1, hv.2.2.2, hv.2.2.1⟩

end Places

/-! ### The sum of a row -/

private theorem sum_entries {α : Type*} {R : Type*} [AddCommMonoid R] (l : List α) (d : α)
    (f : α → R) : (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  have h := zipIdx_sum l d (fun u => f u.1)
  change ((l.zipIdx.map (f ∘ Prod.fst)).sum) = _ at h
  rwa [← List.map_map, List.zipIdx_map_fst] at h

/-- The sum of a row is the sum of `F` over the terms of the template, if each term has the value
`F` and the other places have the coefficient zero. -/
private theorem rowSum_eq {T : Tr} {V : ℕ → ℂ} {e : ℂ} {c r : ℕ} {gs : List (ℕ × List LnM)}
    (hc : c < NC) (hr : r < 32) (hs : (dat T c).s = gs.map fun u => encM (stOf T c) u.1 u.2)
    (hlen : ∀ u ∈ gs, u.2.length ≤ stOf T c) (F : LnM → ℂ)
    (hused : ∀ g (hg : g < gs.length) t (ht : t < gs[g].2.length),
      ((Pl.mk c g r t).sc T : ℂ) * V ((Pl.mk c g r t).lab T) = F gs[g].2[t])
    (hrest : ∀ g (hg : g < gs.length) t, t < stOf T c → gs[g].2.length ≤ t →
      (Pl.mk c g r t).co T = 0) :
    rowSum T V e c r = ((gs.map Prod.snd).flatten.map F).sum := by
  let E : ℕ × ℕ ↪ Pl := ⟨fun x => ⟨c, x.1, r, x.2⟩, by
    rintro ⟨g, t⟩ ⟨g', t'⟩ h
    simp only [Pl.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2⟩
  have hlen' : (dat T c).s.length = gs.length := by rw [hs, List.length_map]
  have hset : (allPl T).filter (fun p => p.c = c ∧ p.r = r) =
      (range gs.length ×ˢ range (stOf T c)).map E := by
    ext ⟨c', g', r', t'⟩
    simp only [mem_filter, mem_allPl, Finset.mem_map, mem_product, mem_range]
    constructor
    · rintro ⟨⟨_, hg, _, ht⟩, rfl, rfl⟩
      exact ⟨(g', t'), ⟨hlen' ▸ hg, ht⟩, rfl⟩
    · rintro ⟨⟨g, t⟩, ⟨hg, ht⟩, heq⟩
      change Pl.mk c g r t = Pl.mk c' g' r' t' at heq
      simp only [Pl.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨⟨hc, hlen'.symm ▸ hg, hr, ht⟩, rfl, rfl⟩
  have hnotE (g : ℕ) (hg : g < gs.length) : segE T c g = false := by
    rw [segE, isE, nth_eq_getElem _ _ _ _ (hlen'.symm ▸ hg), List.getElem_of_eq hs,
      List.getElem_map]
    rfl
  rw [rowSum, hset, Finset.sum_map, Finset.sum_product, ← List.flatMap_def, sum_flatMap_map,
    sum_entries _ (0, [])]
  apply sum_congr rfl
  intro g hg
  have hg' := mem_range.1 hg
  rw [getD_eq_getElem _ _ _ hg']
  trans ∑ t ∈ range gs[g].2.length, ((Pl.mk c g r t).sc T : ℂ) *
      (if segE T c g = true then -e else 1) * V ((Pl.mk c g r t).lab T)
  · symm
    apply sum_subset
    · intro t ht
      exact mem_range.2 ((mem_range.1 ht).trans_le (hlen _ (List.getElem_mem hg')))
    · intro t ht hnt
      have hp := hrest g hg' t (mem_range.1 ht) (by simpa using hnt)
      change ((Pl.mk c g r t).sc T : ℂ) * _ * _ = 0
      simp [Pl.sc, hp]
  · rw [sum_entries _ default]
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.1 ht
    rw [hnotE g hg', getD_eq_getElem _ _ _ ht']
    simp only [Bool.false_eq_true, ite_false, mul_one]
    exact hused g hg' t ht'

private theorem sum_terms (gs : List (List LnM)) (V₀ : ℂ) (V₁ : List ℤ → ℂ) :
    (gs.flatten.map fun u => ((sgn u.neg * u.c : ℤ) : ℂ) *
        (if u.own then V₀ else V₁ u.sh)).sum =
      ((ownEnts gs).sum : ℂ) * V₀ + ((imageEnts gs).map fun u =>
        (coeff u : ℂ) * V₁ u.1).sum := by
  unfold ownEnts imageEnts
  generalize gs.flatten = l
  induction l with
  | nil => simp
  | cons u l ih =>
    cases hu : u.own <;>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, hu, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false, Int.cast_add, add_mul] <;>
      rw [ih] <;> simp only [coeff] <;> ring

/-- The label of a monomial of the expansion. -/
private theorem image_label {m : Chg} {w κ : ℕ} (hkey : KeysLe 14 (digSum 14 w) (expn m.fs w))
    (hl : ∀ b < 14, digSum 14 w ≤ m.dig κ b) (u : ℕ × ℤ) (hu : u ∈ expn m.fs w) :
    packedLabel m.k' (fun b => shifted (m.dig κ)
      ((List.range 14).map fun b => -(dgt (u.1 / 16) b : ℤ)) b - 2) =
        m.base 14 κ - u.1 / 16 := by
  obtain ⟨hkeys, hsize⟩ := hkey u hu
  have he : u.1 / 16 < 16 ^ 14 := by rw [pow_succ'] at hsize; omega
  have hd (b : ℕ) (hb : b < 14) : dgt (u.1 / 16) b ≤ m.dig κ b := by
    have hb' := hkeys (b + 1) (by omega)
    rw [dgt_succ] at hb'
    exact hb'.trans (hl b hb)
  obtain ⟨_, hh, hh'⟩ := label_sub 14 (m.base 14 κ) (u.1 / 16) he
    (fun b hb => by rw [m.dgt_base 14 κ hb]; exact hd b hb)
  conv_rhs => rw [← packedLabel_eq _ _ (hh.trans (m.base_div 14 κ))]
  unfold packedLabel
  apply congrArg (fun v => m.k' * 16 ^ 14 + v)
  rw [packD_eq, packD_eq]
  apply pack_congr
  intro b hb
  have hlen : b < ((List.range 14).map fun b => -(dgt (u.1 / 16) b : ℤ)).length := by simpa using hb
  rw [shifted, getD_eq_getElem _ _ _ hlen, List.getElem_map, List.getElem_range,
    hh' b hb, m.dgt_base _ _ hb]
  have := hd b hb
  omega

/-- The terms of a template add up to zero at the values of the integrals: this is the change of the
momenta. -/
private theorem terms_eq_zero {d : ℝ} {m : Chg} {w f c f₀ gb : ℕ} {a : Dat} {grp : List Group}
    {gs : List (ℕ × List LnM)} (s : Seed m w f c a)
    (h : LongTemplateOk m w f₀ gb grp a.st gs a.s) (hm : prob.ChgOk m) (hd : 0 < d)
    (hF : prob.Fine d 1 m.k) (hF' : prob.Fine d 1 m.k') (hK : (prob.sec m.k).K = 14)
    (hK' : (prob.sec m.k').K = 14) (r : ℕ) (hr : r < a.n) :
    let κ := packedLabel m.k (s.value r)
    ((gs.map Prod.snd).flatten.map fun u => ((sgn u.neg * u.c : ℤ) : ℂ) *
      (if u.own then prob.packVal 14 d 1 κ else prob.packVal 14 d 1
        (packedLabel m.k' (fun b => shifted (m.dig κ) u.sh b - 2)))).sum = 0 := by
  intro κ
  let V₁ := fun sh => prob.packVal 14 d 1 (packedLabel m.k' (fun b => shifted (m.dig κ) sh b - 2))
  have hw : m.num 14 κ = w := seed_num s h.labels.word h.labels.order h.labels.line r
  have hl (b : ℕ) (_ : b < 14) := dig_lower hm hK s h.labels.order hr b
  have hkeys : KeysLe 14 (digSum 14 w) (expn m.fs w) := by
    have hwline (i : ℕ) (hi : i ∈ m.ls.map Prod.fst) := h.labels.line i (line_index hm hK hi) hi
    have hbound : digSum (prob.sec m.k).K w ≤ 15 := by
      rw [hK]
      exact h.labels.order.trans (by decide)
    simpa only [hK, hK'] using (prob.expn_keys (t := (1 : ℝ)) hm hwline hbound).2
  have hmove := prob.move_pack (κ := κ) hm hd (show (0 : ℝ) ≤ 1 by norm_num) hF hF' hK hK'
    (packedLabel_div _ (s.value_lt r))
    (fun i hi hil => by
      rw [hw, packedLabel_digit _ (s.value_lt r) _ hi]
      exact s.line_lower r hr i hi hil)
    (fun i hi hil => by rw [packedLabel_digit _ (s.value_lt r) _ hi, s.nonline r i hi hil]; omega)
    (by rw [hw]; exact h.labels.order)
  simp only [hw, Complex.ofReal_one, one_pow, mul_one] at hmove
  have hsame := sameL_eval h.image_coeff (fun k => V₁ k.1)
  have hexp : ((expEnts m w).map fun u => (coeff u : ℂ) * V₁ (entKey u).1).sum =
      ((expn m.fs w).map fun u =>
        (u.2 : ℂ) * prob.packVal 14 d 1 (m.base 14 κ - u.1 / 16)).sum := by
    unfold expEnts
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    change (u.2 : ℂ) * prob.packVal 14 d 1
      (packedLabel m.k' (fun b => shifted (m.dig κ) ((List.range 14).map fun b =>
        -(dgt (u.1 / 16) b : ℤ)) b - 2)) = _
    rw [image_label hkeys hl u hu]
  rw [hexp, ← hmove] at hsame
  rw [sum_terms _ _ V₁, h.own_coeff, Int.cast_pow, Int.cast_natCast]
  change ((-1 : ℤ) : ℂ) * ((imageEnts (gs.map Prod.snd)).map fun u => (coeff u : ℂ) * V₁ u.1).sum =
    ((1 : ℤ) : ℂ) * ((m.D : ℂ) ^ digSum 14 w * prob.packVal 14 d 1 κ) at hsame
  push_cast at hsame
  linear_combination -hsame

/-! ### The two theorems -/

/-- **A row of a record of moves with many terms has the value zero.** -/
theorem LongMoveOk.rowSum_eq_zero {T : Tr} {fam : List ℕ} {c r : ℕ} (hc : c < NC) (hr : r < 32)
    (h : LongMoveOk fam c (dat T c)) {d : ℝ} (hd : 0 < d) (hF : ∀ k : Fin 17, prob.Fine d 1 k) :
    rowSum T (labVal prob fam d) ((d : ℂ) - 4) c r = 0 := by
  obtain ⟨m, w, f1, f0, gb, grp, gs, ⟨hk, hk', hm, hf, hf'⟩, him, h, hseed⟩ := h
  by_cases hst : 0 < (dat T c).st
  · have hK : (prob.sec m.k).K = 14 := sec_K ⟨m.k, hk⟩
    obtain ⟨s⟩ := seed_sound hst h.labels.order hseed
    have hlen := fun u hu => (h.lane_count u hu).1
    by_cases hn : r < (dat T c).n
    · refine (rowSum_eq hc hr h.segs hlen _ (fun g hg t ht => ?_) fun g hg t ht hl =>
        co_unused hc s hm hK him h hg hr ht fun hh => by omega).trans
          (terms_eq_zero s h hm hd (hF ⟨m.k, hk⟩) (hF ⟨m.k', hk'⟩) hK (sec_K ⟨m.k', hk'⟩) r hn)
      obtain ⟨hco, hneg, hlab⟩ := read_term hc s hm hK him h hg hr hn ht
      have hu := h.lanes _ (List.getElem_mem hg) _ (List.getElem_mem ht)
      rw [Pl.sc, hco, hneg, hlab, labVal, ← sgn]
      refine congrArg (fun x : ℂ => ((sgn gs[g].2[t].neg * gs[g].2[t].c : ℤ) : ℂ) * x) ?_
      cases ho : gs[g].2[t].own <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · rw [unp_label (fun i hi => (shifted_bounds hu (fun i _ => m.dig_lt _ i) (fun i _ => by
          have := (shift_bounds hu i).1
          have := dig_lower hm hK s h.labels.order hn i
          omega) i hi).2.trans (by decide)), hf']
      · have hv (i : ℕ) (hi : i < 14) : shifted (s.value r) gs[g].2[t].sh i < 256 := by
          rw [shifted_own hu ho]
          have := s.value_lt r i hi
          omega
        rw [unp_label hv, hf]
        apply congrArg (prob.packVal 14 d 1)
        unfold packedLabel
        apply congrArg (fun x => m.k * 16 ^ 14 + x)
        rw [packD_eq, packD_eq]
        exact pack_congr _ _ fun i _ => by rw [shifted_own hu ho, Nat.add_sub_cancel]
    · have hco (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < (dat T c).st) :=
        co_unused hc s hm hK him h hg hr ht fun hh => hn hh.2
      rw [rowSum_eq hc hr h.segs hlen (fun _ => 0) (fun g hg t ht => by
        have := hco g hg t (ht.trans_le (hlen _ (List.getElem_mem hg)))
        simp [Pl.sc, this]) fun g hg t ht _ => hco g hg t ht]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
        rfl
  · apply sum_eq_zero
    intro p hp
    obtain ⟨hmem, rfl, _⟩ := mem_filter.1 hp
    exact absurd (Nat.zero_lt_of_lt (mem_allPl.1 hmem).2.2.2) hst

/-- **The labels of a record of moves with many terms are in range.** -/
theorem LongMoveOk.labOk {T : Tr} {fam : List ℕ} {c : ℕ} (hc : c < NC)
    (h : LongMoveOk fam c (dat T c)) :
    ∀ p ∈ allPl T, p.c = c → p.co T ≠ 0 → LabOk (unp fam (p.lab T)) := by
  rintro ⟨c', g, r, t⟩ hp rfl hco
  obtain ⟨m, w, f1, f0, gb, grp, gs, ⟨hk, hk', hm, hf, hf'⟩, him, h, hseed⟩ := h
  obtain ⟨_, hg, hr, ht⟩ := mem_allPl.mp hp
  have hK : (prob.sec m.k).K = 14 := sec_K ⟨m.k, hk⟩
  obtain ⟨s⟩ := seed_sound (Nat.zero_lt_of_lt ht) h.labels.order hseed
  have hg' : g < gs.length := by
    rw [← List.length_map (f := fun u => encM (dat T c').st u.1 u.2), ← h.segs]
    exact hg
  obtain ⟨ht', hn⟩ : t < gs[g].2.length ∧ r < (dat T c').n := by
    by_contra hnot
    exact hco (co_unused hc s hm hK him h hg' hr ht hnot)
  obtain ⟨_, _, hlab⟩ := read_term hc s hm hK him h hg' hr hn ht'
  rw [hlab]
  have hu := h.lanes _ (List.getElem_mem hg') _ (List.getElem_mem ht')
  cases ho : gs[g].2[t].own
  · simp only [Bool.false_eq_true, ite_false]
    have hb (i : ℕ) (hi : i < 14) := (shifted_bounds hu (v := m.dig (packedLabel m.k (s.value r)))
      (fun i _ => m.dig_lt _ i) (fun i _ => by
        have := (shift_bounds hu i).1
        have := dig_lower hm hK s h.labels.order hn i
        omega) i hi).2
    have hd (i : ℕ) (hi : i < 14) :
        shifted (m.dig (packedLabel m.k (s.value r))) gs[g].2[t].sh i - 2 < 16 := by
      have := hb i hi
      omega
    rw [unp_label (fun i hi => (hb i hi).trans (by decide)), hf']
    refine ⟨(packedLabel_div _ hd).trans_lt hk', fun i hi hoff => ?_⟩
    have hi' : i ∉ m.ls.map Prod.snd := by
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact (Nat.not_lt_of_ge hoff) ((hm.line p hp).2.1.trans_eq (sec_N ⟨m.k', hk'⟩))
    rw [packedLabel_digit _ hd _ hi, shifted, dig_nonline hi']
    have := (shift_bounds hu i).2
    omega
  · simp only [ite_true]
    have hd (i : ℕ) (hi : i < 14) : shifted (s.value r) gs[g].2[t].sh i - 2 < 16 := by
      rw [shifted_own hu ho, Nat.add_sub_cancel]
      exact s.value_lt r i hi
    rw [unp_label (fun i hi => by have := hd i hi; omega), hf]
    refine ⟨(packedLabel_div _ hd).trans_lt hk, fun i hi hoff => ?_⟩
    have hi' : i ∉ m.ls.map Prod.fst := by
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact (Nat.not_lt_of_ge hoff) ((hm.line p hp).1.trans_eq (sec_N ⟨m.k, hk⟩))
    rw [packedLabel_digit _ hd _ hi, shifted_own hu ho, Nat.add_sub_cancel, s.nonline r i hi hi']
    exact Nat.sub_le ..

/-- **The test of a record** in tables that allow moves with many terms: the test `ChunkOk`, or for
records without closing rows the test of such a move. -/
def RecordOk (fam : List ℕ) (c : ℕ) (a : Dat) : Info → Prop
  | .close Ls => closeOk 11 fam c a Ls = true
  | x => ChunkOk fam c a x ∨ LongMoveOk fam c a

end QED.FourLoop.GroupV.Relations
