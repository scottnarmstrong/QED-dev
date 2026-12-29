/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveLanes

/-!
# Change Of Variables Rows

Why each checked change-of-variables row evaluates to zero.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveRowProof

private theorem zipIdx_sum_get {α : Type*} {R : Type*} [AddCommMonoid R]
    (l : List α) (d : α) (f : α → R) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  have h := zipIdx_sum l d (fun u => f u.1)
  change ((l.zipIdx.map (f ∘ Prod.fst)).sum) = _ at h
  rw [← List.map_map, List.zipIdx_map_fst] at h
  exact h

/-- The sum of a row is the sum of `F` over all terms of its segments, if each used place has the
value `F` of its term and each unused place has coefficient zero. -/
theorem sum_row {T : Tr} {V : ℕ → ℂ} {e : ℂ} {c r : ℕ} {gs : List (List LnM)}
    (hc : c < NC) (hr : r < 32)
    (hsg : (dat T c).s = gs.zipIdx.map fun u => encM (stOf T c) (32 * u.2) u.1)
    (hlen : ∀ l ∈ gs, l.length ≤ stOf T c) (F : LnM → ℂ)
    (hused : ∀ g (hg : g < gs.length) t (ht : t < gs[g].length),
      ((Pl.mk c g r t).sc T : ℂ) * V ((Pl.mk c g r t).lab T) = F gs[g][t])
    (hpad : ∀ g (hg : g < gs.length) t, t < stOf T c → gs[g].length ≤ t → (Pl.mk c g r t).co T = 0)
        :
    rowSum T V e c r = (gs.flatten.map F).sum := by
  let E : ℕ × ℕ ↪ Pl := ⟨fun x => ⟨c, x.1, r, x.2⟩, by
    rintro ⟨g, t⟩ ⟨g', t'⟩ h
    simp only [Pl.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2⟩
  have hlen' : (dat T c).s.length = gs.length := by rw [hsg]; simp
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
    rw [segE, isE, nth_eq_getElem _ _ _ _ (hlen'.symm ▸ hg),
      List.getElem_of_eq hsg, List.getElem_map, List.getElem_zipIdx]
    rfl
  rw [rowSum, hset, Finset.sum_map, Finset.sum_product, List.flatten_eq_flatMap,
    sum_flatMap_map, zipIdx_sum_get _ []]
  apply sum_congr rfl
  intro g hg
  have hg' := mem_range.1 hg
  rw [getD_eq_getElem _ _ _ hg']
  trans ∑ t ∈ range gs[g].length, ((Pl.mk c g r t).sc T : ℂ) *
      (if segE T c g = true then -e else 1) * V ((Pl.mk c g r t).lab T)
  · symm
    apply sum_subset
    · intro t ht
      exact mem_range.2 ((mem_range.1 ht).trans_le (hlen _ (List.getElem_mem hg')))
    · intro t ht hnt
      have hp := hpad g hg' t (mem_range.1 ht) (by simpa using hnt)
      change ((Pl.mk c g r t).sc T : ℂ) * _ * _ = 0
      simp [Pl.sc, hp]
  · rw [zipIdx_sum_get _ default]
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.1 ht
    rw [hnotE g hg', id_eq, getD_eq_getElem _ _ _ ht']
    simp only [Bool.false_eq_true, ite_false, mul_one]
    exact hused g hg' t ht'

private theorem sum_lanes (gs : List (List LnM)) (V₀ : ℂ) (V₁ : List ℤ → ℂ) :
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

private theorem exp_value {m : Chg} {w κ : ℕ}
    (hkey : KeysLe 14 (digSum 14 w) (expn m.fs w))
    (hl : ∀ b < 14, digSum 14 w ≤ m.dig κ b)
    (u : ℕ × ℤ) (hu : u ∈ expn m.fs w) :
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

/-- The template identity follows from the underlying change of variables. -/
theorem move_algebra {P : Prob} {d : ℝ} {m : Chg} {w f c f₀ gb : ℕ} {a : Dat}
    {A B : ℤ} {grp : List Group} {gs : List (List LnM)}
    (s : Seed m w f c a) (h : TemplateOk m w A B f₀ gb grp a.st gs a.s)
    (hm : P.ChgOk m) (hd : 0 < d) (hF : P.Fine d 1 m.k) (hF' : P.Fine d 1 m.k')
    (hK : (P.sec m.k).K = 14) (hK' : (P.sec m.k').K = 14)
    (r : ℕ) (hr : r < a.n) :
    let κ := packedLabel m.k (s.value r)
    let V₀ := P.packVal 14 d 1 κ
    let V₁ := fun sh => P.packVal 14 d 1
      (packedLabel m.k' (fun b => shifted (m.dig κ) sh b - 2))
    (gs.flatten.map fun u => ((sgn u.neg * u.c : ℤ) : ℂ) *
      (if u.own then V₀ else V₁ u.sh)).sum = 0 := by
  dsimp only
  let κ := packedLabel m.k (s.value r)
  let V₀ := P.packVal 14 d 1 κ
  let V₁ := fun sh => P.packVal 14 d 1 (packedLabel m.k' (fun b => shifted (m.dig κ) sh b - 2))
  change (gs.flatten.map fun u => ((sgn u.neg * u.c : ℤ) : ℂ) *
    (if u.own then V₀ else V₁ u.sh)).sum = 0
  have hw : m.num 14 κ = w := seed_num s h.word h.order h.line r
  have hl (b : ℕ) (hb : b < 14) := dig_lower hm hK s h.order hr b
  have hkeys : KeysLe 14 (digSum 14 w) (expn m.fs w) := by
    have hwline (i : ℕ) (hi : i ∈ m.ls.map Prod.fst) := h.line i (line_index hm hK hi) hi
    have hbound : digSum (P.sec m.k).K w ≤ 15 := by rw [hK]; exact h.order.trans (by decide)
    simpa only [hK, hK'] using (P.expn_keys (t := (1 : ℝ)) hm hwline hbound).2
  have hm' := P.move_pack (κ := κ) hm hd (show (0 : ℝ) ≤ 1 by norm_num) hF hF' hK hK'
    (packedLabel_div _ (s.value_lt r))
    (fun i hi hil => by
      rw [hw, packedLabel_digit _ (s.value_lt r) _ hi]
      exact s.line_lower r hr i hi hil)
    (fun i hi hil => by rw [packedLabel_digit _ (s.value_lt r) _ hi, s.nonline r i hi hil]; omega)
    (by rw [hw]; exact h.order)
  simp only [hw, Complex.ofReal_one, one_pow, mul_one] at hm'
  have hsame := sameL_eval h.image_coeff (fun k => V₁ k.1)
  have hExp :
      ((expEnts m w).map fun u => (coeff u : ℂ) * V₁ (entKey u).1).sum =
      ((expn m.fs w).map fun u => (u.2 : ℂ) * P.packVal 14 d 1 (m.base 14 κ - u.1 / 16)).sum := by
    unfold expEnts
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    change (u.2 : ℂ) * P.packVal 14 d 1
      (packedLabel m.k' (fun b => shifted (m.dig κ) ((List.range 14).map fun b =>
        -(dgt (u.1 / 16) b : ℤ)) b - 2)) = _
    rw [exp_value hkeys hl u hu]
  rw [hExp, ← hm', Int.cast_neg] at hsame
  rw [sum_lanes]
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast h.scale
  apply (mul_eq_zero.mp _).resolve_left hA
  rw [mul_add, ← mul_assoc, ← Int.cast_mul, h.own_coeff, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
  change (B : ℂ) * (m.D : ℂ) ^ digSum 14 w * V₀ +
      (A : ℂ) * ((imageEnts gs).map fun u => (coeff u : ℂ) * V₁ u.1).sum = 0
  change -(A : ℂ) * ((imageEnts gs).map fun u => (coeff u : ℂ) * V₁ u.1).sum =
      (B : ℂ) * ((m.D : ℂ) ^ digSum 14 w * V₀) at hsame
  rw [mul_assoc, ← hsame, neg_mul, neg_add_cancel]

end QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.GroupV.Relations
open MoveRowProof

/-- A checked change-of-variables row evaluates to zero at the packed integral values. -/
theorem move_row {T : Tr} {c r : ℕ} (hc : c < NC) (hr : r < 32) {P : Prob} {fam : List ℕ}
    {d : ℝ} (hd : 0 < d) {m : Chg} {w : ℕ} {A B : ℤ} {f1 f0 gb : ℕ}
    {grp : List (ℕ × ℕ × ℕ)} {gs : List (List LnM)}
    (hm : P.ChgOk m) (hF : P.Fine d 1 m.k) (hF' : P.Fine d 1 m.k')
    (hK : (P.sec m.k).K = 14) (hK' : (P.sec m.k').K = 14)
    (hf : fam.getD f1 0 = m.k) (hf' : fam.getD f0 0 = m.k')
    (him : (dat T c).im = imF (dat T c).st gb grp)
    (h1 : moveOk m w A B f0 gb grp (dat T c).st gs (dat T c).s = true)
    (h2 : seedM m w f1 c (dat T c) = true) :
    rowSum T (labVal P fam d) ((d : ℂ) - 4) c r = 0 := by
  let a := dat T c
  have h := move_check h1
  by_cases hst : 0 < a.st
  · obtain ⟨s⟩ := seed_sound hst h.order h2
    have hX : a.U = pack (192 * a.st) 32 (ownRow s) := by
      rw [s.u_eq, pack_pad _ _ 32 _ s.n_le]
      rfl
    have hI : a.im a.U = pack (192 * a.st) 32 (imageRow s f0 gb) := by
      rw [him]
      exact image_sound s h hm hc hst
    have hglen : a.s.length = gs.length := by rw [h.segs]; simp
    have hsegment (g : ℕ) (hg : g < gs.length) :
        a.s[g]'(hglen.symm ▸ hg) = encM a.st (32 * g) gs[g] := by
      rw [List.getElem_of_eq h.segs, List.getElem_map, List.getElem_zipIdx, zero_add]
    have lane (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < gs[g].length) :
        LaneOk w gs[g][t] :=
      h.lanes _ (List.getElem_mem hg) _ (List.getElem_mem ht)
    have slot (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < gs[g].length) :
        32 * g + t < 2 ^ 11 := by
      have := h.seg_count
      have := (h.lane_count _ (List.getElem_mem hg)).2
      norm_num
      omega
    have hgb := inactive_lane (v := rawByte gb) (fun _ _ => Nat.mod_lt _ (by decide)) h.fam
    rw [← h.gb_eq] at hgb
    have ha (r : ℕ) (hr : r < 32) (ha : r < a.n)
        (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < gs[g].length) :
        let u := gs[g][t]
        let κ := packedLabel m.k (s.value r)
        let v := if u.own then s.value r else m.dig κ
        let f := if u.own then f1 else f0
        let x := rowWord v f (32 * c + r) + laneConst (32 * g) t u
        laneValue (32 * g) a.n gs[g] (ownRow s) (imageRow s f0 gb) r t = x ∧
        x < 2 ^ 191 ∧ x % 2 ^ 16 = u.c ∧
        x / 2 ^ 16 % 2 ^ 117 = labelWord (shifted v u.sh) f ∧ x.testBit 190 = u.neg := by
      simp only [laneValue, getD_eq_getElem _ _ _ ht, ownRow, imageRow, ite_eq_left ha]
      have ho := lane g hg t ht
      have hz := h.lane_nonneg g hg t ht
      have hj := rowId_lt c r hc hr
      have hslot := slot g hg t ht
      cases hu : gs[g][t].own <;> simp only [Bool.false_eq_true, ite_false, ite_true, true_and]
      · exact active_lane ho (fun i _ => m.dig_lt _ i)
          (fun i _ => by
            have := (shift_bounds ho i).1
            have := dig_lower hm hK s h.order ha i
            omega) h.fam hj hslot hz
      · exact active_lane ho (s.value_lt r)
          (fun i _ => by rw [ownShift_zero ho hu]; omega)
          s.f_lt hj hslot hz
    have hi (J r : ℕ) (hn : ¬ r < a.n) (l : List LnM) (t : ℕ) :
        let x := laneValue J a.n l (ownRow s) (imageRow s f0 gb) r t
        x < 2 ^ 191 ∧ x % 2 ^ 16 = 0 := by
      simp only [laneValue, ite_eq_right hn, ownRow, imageRow, add_zero]
      split
      · exact ⟨by positivity, Nat.zero_mod _⟩
      · exact hgb
    have hx (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < a.st) :
        (Pl.mk c g r t).x T = if t < gs[g].length then
          laneValue (32 * g) a.n gs[g] (ownRow s) (imageRow s f0 gb) r t else 0 := by
      have hz (i : ℕ) (hi : i < gs[g].length) : 0 ≤ laneZ (32 * g) i (gs[g].getD i default) := by
        rw [getD_eq_getElem _ _ _ hi]
        exact h.lane_nonneg g hg i hi
      have hl := (h.lane_count _ (List.getElem_mem hg)).1
      have hcells := cells_pack (hglen.symm ▸ hg) (hsegment g hg) hst s.n_le
        ⟨s.c6_zero, s.d_zero⟩ hX hI hz hl (fun i hi => by
          have := laneConst_bound (lane g hg i hi) (slot g hg i hi) (h.lane_nonneg g hg i hi)
          rw [getD_eq_getElem _ _ _ hi]
          exact this.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
      apply place_value hcells ht hl hr
      intro r' hr' t' ht'
      by_cases hnr : r' < a.n
      · have hh := ha r' hr' hnr g hg t' ht'
        exact hh.1 ▸ hh.2.1
      · exact (hi (32 * g) r' hnr gs[g] t').1
    have hpad (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < a.st) (hnt : gs[g].length ≤ t) :
        (Pl.mk c g r t).co T = 0 := by
      rw [Pl.co, hx g hg t ht, ite_eq_right (Nat.not_lt.2 hnt), Nat.zero_mod]
    by_cases hnr : r < a.n
    · let κ := packedLabel m.k (s.value r)
      let V₀ := P.packVal 14 d 1 κ
      let V₁ := fun sh => P.packVal 14 d 1
        (packedLabel m.k' (fun b => shifted (m.dig κ) sh b - 2))
      let F := fun u : LnM => ((sgn u.neg * u.c : ℤ) : ℂ) * (if u.own then V₀ else V₁ u.sh)
      rw [sum_row hc hr h.segs (fun l hl => (h.lane_count l hl).1) F ?_ hpad]
      · exact move_algebra s h hm hd hF hF' hK hK' r hnr
      · intro g hg t ht
        let u := gs[g][t]
        let p := Pl.mk c g r t
        have ht' := ht.trans_le (h.lane_count _ (List.getElem_mem hg)).1
        have hh := ha r hr hnr g hg t ht
        have hxx := hx g hg t ht'
        rw [ite_eq_left ht, hh.1] at hxx
        have hco : p.co T = u.c := by rw [Pl.co, hxx]; exact hh.2.2.1
        have hne : p.neg T = u.neg := by rw [Pl.neg, hxx]; exact hh.2.2.2.2
        have hla : p.lab T = labelWord
            (shifted (if u.own then s.value r else m.dig κ) u.sh) (if u.own then f1 else f0) := by
          rw [Pl.lab, hxx]
          exact hh.2.2.2.1
        change (p.sc T : ℂ) * labVal P fam d (p.lab T) = F u
        rw [Pl.sc, hco, hne, hla, labVal, ← sgn]
        unfold F
        apply congrArg (fun x : ℂ => ((sgn u.neg * u.c : ℤ) : ℂ) * x)
        cases hu : u.own <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · have hLane : LaneOk w u := lane g hg t ht
          have hLow (i : ℕ) (hi : i < 14) : -(m.dig κ i : ℤ) ≤ u.sh.getD i 0 := by
            have hl₁ := (shift_bounds hLane i).1
            have hl₂ : digSum 14 w ≤ m.dig κ i := dig_lower hm hK s h.order hnr i
            omega
          rw [unp_label (fun i hi => (shifted_bounds hLane (fun i _ => m.dig_lt κ i)
            hLow i hi).2.trans (by decide)), hf']
        · have hLane : LaneOk w u := lane g hg t ht
          have hv (i : ℕ) (hi : i < 14) : shifted (s.value r) u.sh i < 256 := by
            rw [shifted_own hLane hu]
            have := s.value_lt r i hi
            omega
          rw [unp_label hv, hf]
          apply congrArg (P.packVal 14 d 1)
          unfold κ packedLabel
          apply congrArg (fun x => m.k * 16 ^ 14 + x)
          rw [packD_eq, packD_eq]
          exact pack_congr _ _ fun i _ => by rw [shifted_own hLane hu, Nat.add_sub_cancel]
    · rw [sum_row hc hr h.segs (fun l hl => (h.lane_count l hl).1) (fun _ => 0) ?_ hpad]
      · generalize gs.flatten = l
        induction l with
        | nil => rfl
        | cons u l ih => rw [List.map_cons, List.sum_cons, ih, add_zero]
      · intro g hg t ht
        have ht' := ht.trans_le (h.lane_count _ (List.getElem_mem hg)).1
        have hco : (Pl.mk c g r t).co T = 0 := by
          rw [Pl.co, hx g hg t ht', ite_eq_left ht]
          exact (hi (32 * g) r hnr gs[g] t).2
        simp [Pl.sc, hco]
  · apply sum_eq_zero
    intro p hp
    have hp' := mem_filter.1 hp
    have ht := (mem_allPl.1 hp'.1).2.2.2
    rw [stOf, hp'.2.1] at ht
    exact (hst (Nat.zero_lt_of_lt ht)).elim



end QED.FourLoop.GroupV.Relations
