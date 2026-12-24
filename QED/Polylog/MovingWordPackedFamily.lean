/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedTable
public import QED.Polylog.MovingWordRoots

/-!
# Identities of functions from the check by derivatives

`Table.lettersOk` is the condition of `MwordFamily.fib_eq` for every word of a packed table.
`MwordFamily.packed_eq`: if the check accepts, then a sum of products of words at infinity in moving
letters and words in the current variable is equal to the sum of words of the target.
-/

@[expose] public section

namespace QED.Polylog

open Set Filter Topology MwordPacked WordSeries MwordSum MwordTable

namespace MwordPacked

/-- All words of the table satisfy the hypotheses of the fibration. -/
def Table.lettersOk (T : MwordTable) : Table → Bool
  | .leaf => true
  | .node w _ _ l r => cond ((dec 5 w).all fun i => Nat.blt i T.lead.length)
      (cond (okWord T (dec 5 w ++ [0])) (cond (Table.lettersOk T l) (Table.lettersOk T r) false)
        false) false

/-- The condition of the fibration for one word. -/
def WordOk (T : MwordTable) (w : List ℕ) : Prop :=
  (∀ i ∈ w, i < T.lead.length) ∧ okWord T (w ++ [0]) = true

variable {T : MwordTable} {W At : Table} {G : Gaps}

theorem Table.wordOk {X : Table} (h : Table.lettersOk T X = true) :
    X.Rows fun w _ _ => WordOk T (dec 5 w) := by
  induction X with
  | leaf => trivial
  | node w d m l r il ir =>
    rw [Table.lettersOk] at h
    cases h1 : (dec 5 w).all fun i => Nat.blt i T.lead.length with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : okWord T (dec 5 w ++ [0]) with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        cases h3 : Table.lettersOk T l with
        | false => rw [h1, h2, h3] at h; exact absurd h (by simp)
        | true =>
          rw [h1, h2, h3] at h
          exact ⟨⟨fun i hi => by simpa using List.all_eq_true.1 h1 i hi, h2⟩, il h3, ir h⟩

theorem Table.wordOk_code (h : W.Rows fun w _ _ => WordOk T (dec 5 w)) (id : ℕ) :
    WordOk T (dec 5 (W.code id)) := by
  have := h.get ⟨by simp [dec], by simp [dec, okWord]⟩ id
  rwa [Table.get_eq] at this

end MwordPacked

variable {T : MwordTable} {W At : Table} {G : Gaps} {B s y : ℝ}
  {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}

/-- **An identity of series is an identity of functions** of the current variable. -/
theorem MwordFamily.packed_of_eval (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {E m : Sum} {F : Target}
    (hE : E.eval (keySeries (serV s Λ T W)) =
      const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At)) (hy : y ∈ Ioo 0 B) :
    E.eval (keyVal (fun v => mwordK K 0 (v.map Nat.pred) y)
        fun id => mwordInf ((dec 5 (W.code id)).map (c · y))) =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => mwordK K 0 (v.map Nat.pred) y := by
  rw [← value_of_eval (mwordK_mult h.good hy) hE]
  congr 2
  funext id
  obtain ⟨h1, h2⟩ := Table.wordOk_code hL id
  exact h.fib_eq (hy.1.trans hy.2) hT _ _ le_rfl h1 h2 y hy

/-- **The check by derivatives for a family of moving letters.** -/
theorem MwordFamily.packed_eq (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true)
    (hG : G.Good T) (hW : W.Rows fun w d m => rowOk T G W At w d m = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {fuel : ℕ} {E m : Sum} {F : Target}
    (hE : check W fuel E m F = true) (hy : y ∈ Ioo 0 B) :
    E.eval (keyVal (fun v => mwordK K 0 (v.map Nat.pred) y)
        fun id => mwordInf ((dec 5 (W.code id)).map (c · y))) =
      m.eval (digitProd (atomV Λ At)) +
        F.value (atomV Λ At) fun v => mwordK K 0 (v.map Nat.pred) y :=
  h.packed_of_eval hT hL (check_eval (Table.ok_of_rows hT hG hW) fuel hE) hy

/-- A table without differences. -/
def gapFree : MwordTable := ⟨[], [], [], []⟩

/-- **Words continued through the roots respect shuffle products**, at every point that is not a
root. -/
theorem mwordGlues_mult {Z : Finset ℝ} {B₀ : ℝ} {R : ℕ → ℝ} (hZ : ∀ r ∈ Z, B₀ ≤ r) (hB : B₀ ∈ Z)
    (hB₀ : 0 < B₀) (hR0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k ∨ -R k ∈ Z) {y : ℝ} (hy : 0 < y)
    (hyZ : y ∉ Z) : Mult fun v => mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y := by
  set L := Z.sort (· ≤ ·) with hL
  set G : List ℕ → ℝ → ℝ := fun v y => mwordGlues 0 L (v.map R) y with hG
  have hmem (r : ℝ) : r ∈ L ↔ r ∈ Z := Finset.mem_sort _
  have hpw : (0 :: L).Pairwise (· < ·) := List.pairwise_cons.2 ⟨fun r hr =>
    hB₀.trans_le (hZ r ((hmem r).1 hr)), ((Finset.pairwise_sort Z _).and
      (Finset.sort_nodup Z _)).imp fun h => lt_of_le_of_ne h.1 h.2⟩
  have hlet (v : List ℕ) : ∀ c ∈ v.map R, GluesP 0 L c := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro k _
    refine gluesP_of hpw ?_
    rcases k.eq_zero_or_pos with rfl | hk
    · exact .inl hR0.ge
    · exact (hR k hk).imp le_of_lt fun h => ⟨_, (hmem _).2 h, by ring⟩
  have hC := gluesCont hpw
  have hK (k : ℕ) {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) : y + R k ≠ 0 := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [hR0, hy.ne']
    rcases hR k hk with h | h
    · linarith
    · intro e; exact hyZ (by convert h using 1; linarith)
  have behind (b B : ℝ) (hb : b ∈ Z) (hB : ∀ r ∈ Z, r ∉ Ioo b B) :
      MwordBehind gapFree b B (fun _ _ => 0) (fun _ _ => 0)
        (fun k y => (y + R k)⁻¹) G := by
    have hb0 : 0 < b := hB₀.trans_le (hZ b hb)
    have hy (y) (hy : y ∈ Ioo b B) : 0 < y ∧ y ∉ Z := ⟨hb0.trans hy.1, fun h => hB y h hy⟩
    exact { ker := fun k => ContinuousOn.inv₀ (by fun_prop) fun y h => hK k (hy y h).1 (hy y h).2
            gap := fun p hp => absurd hp List.not_mem_nil
            nil := fun y => hC.nil y
            word := fun k v y h => hC.deriv _ _ (hlet (k :: v)) y (hy y h).1 fun e =>
              (hy y h).2 ((hmem _).1 (by simpa using gluesE_sub e))
            glue := fun v => by simpa using gluesMatch hpw b ((hmem b).2 hb) _ (hlet v) }
  have hleft (v : List ℕ) {y : ℝ} (hy : y ∈ Ioo 0 B₀) :
      mwordK (fun k y => (y + R k)⁻¹) 0 v y = G v y := by
    obtain ⟨a, L', e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((hmem B₀).2 hB))
    have ha : B₀ ≤ a := hZ a ((hmem a).1 (by rw [e]; exact List.mem_cons_self))
    rw [show G v y = mwordGlues 0 L (v.map R) y from rfl, e, mwordGlues, mwordGlue,
      ite_eq_left_of_eq_true _ _ (eq_true (by linarith [hy.2] : y < a - 0))]
    refine mwordK_eq_mword (c := R) (fun k _ => ⟨fun h => h ▸ hR0, fun h => ?_⟩) (fun _ _ _ => rfl)
      y
    by_contra h0
    rcases hR k (Nat.pos_of_ne_zero h0) with h1 | h1
    · linarith
    · linarith [hZ _ h1]
  have hgood (k : ℕ) : MwordGood (fun k y => (y + R k)⁻¹) 0 B₀ k := by
    have hR' (h : 0 < k) : 0 < R k ∨ R k ≤ -B₀ := (hR k h).imp_right fun h => by linarith [hZ _ h]
    have hG := mwordGood_real (B := B₀) (r := R k)
      (k.eq_zero_or_pos.elim (fun h => .inl (h ▸ hR0.ge)) fun h => (hR' h).imp_left le_of_lt)
    exact ⟨fun hk t => by simp [hk, hR0], hG.cont, fun hk x hx => hG.bdd ((hR'
      (Nat.pos_of_ne_zero hk)).elim ne_of_gt fun h => by linarith) x hx⟩
  suffices key : ∀ N : ℕ, ∀ y > 0, y ∉ Z → (Z.filter (· < y)).card ≤ N → Mult (G · y) from
    key _ y hy hyZ le_rfl
  intro N
  induction N with
  | zero =>
    intro y hy hyZ hN
    have hyB : y < B₀ := by
      by_contra h
      have : B₀ ∈ Z.filter (· < y) :=
        Finset.mem_filter.2 ⟨hB, lt_of_le_of_ne (not_lt.1 h) fun e => hyZ (e ▸ hB)⟩
      exact absurd (Finset.card_pos.2 ⟨_, this⟩) (by omega)
    have e := fun v => hleft v ⟨hy, hyB⟩
    simpa only [e] using mwordK_mult (hgood) ⟨hy, hyB⟩
  | succ N ih =>
    intro y hy hyZ hN
    by_cases hN' : (Z.filter (· < y)).card ≤ N
    · exact ih y hy hyZ hN'
    have hne : (Z.filter (· < y)).Nonempty := Finset.card_pos.1 (by omega)
    set b := (Z.filter (· < y)).max' hne
    have hb := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    have hb0 : 0 < b := hB₀.trans_le (hZ b hb.1)
    set A := Z.filter (y < ·)
    set B := if h : A.Nonempty then A.min' h else y + 1
    have hyB : y < B := by
      simp only [B]; split_ifs with h
      · exact (Finset.mem_filter.1 (Finset.min'_mem A h)).2
      · linarith
    have hfree : ∀ r ∈ Z, r ∉ Ioo b B := fun r hr ⟨h1, h2⟩ => by
      rcases lt_trichotomy r y with h | rfl | h
      · exact absurd (Finset.le_max' _ r (Finset.mem_filter.2 ⟨hr, h⟩)) (not_le.2 h1)
      · exact hyZ hr
      · have hA : A.Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, h⟩⟩
        rw [show B = A.min' hA from dite_eq_left_of_eq_true (eq_true hA)] at h2
        exact absurd (Finset.min'_le A r (Finset.mem_filter.2 ⟨hr, h⟩)) (not_le.2 h2)
    have hbeh := behind b B hb.1 hfree
    have hev : ∀ᶠ y' in 𝓝[<] b, 0 < y' ∧ y' ∉ Z ∧ (Z.filter (· < y')).card ≤ N := by
      have h1 : ∀ᶠ y' in 𝓝 b, y' ∉ (Z.erase b : Set ℝ) :=
        (Z.erase b).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (lt_mem_nhds hb0)] with y' h1 (h2 : y' < b) h3
      refine ⟨h3, fun h => h1 (Finset.mem_erase.2 ⟨h2.ne, h⟩), ?_⟩
      have : Z.filter (· < y') ⊂ Z.filter (· < y) := (Finset.ssubset_iff_of_subset fun r hr =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2.trans
          (h2.trans hb.2)⟩).2 ⟨b, Finset.mem_filter.2 hb, by simp [h2.le]⟩
      have := Finset.card_lt_card this
      omega
    have hG' : ∀ᶠ y' in 𝓝[<] b, Mult (G · y') := hev.mono fun y' h => ih y' h.1 h.2.1 h.2.2
    have hyI : y ∈ Ioo b B := ⟨hb.2, hyB⟩
    exact ⟨hbeh.nil y, (hbeh.mul_eq hG' · · y hyI)⟩

/-- **An identity of series is an identity of functions** at every point where the moving words
`H` are equal to the fibration, with values `Y` of the words in the current variable. With
`mwordGlues_mult` and `fib_roots` this holds behind the roots of the kernels. -/
theorem MwordPacked.value_of_fib {Y : List ℕ → ℝ} (hY : Mult Y) {H : List ℕ → ℝ}
    (hH : ∀ w, WordOk T w → H w = (T.fib w.length w).value s Λ Y)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {E m : Sum} {F : Target}
    (hE : E.eval (keySeries (serV s Λ T W)) =
      const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At)) :
    E.eval (keyVal (fun v => Y (v.map Nat.pred)) fun id => H (dec 5 (W.code id))) =
      m.eval (digitProd (atomV Λ At)) + F.value (atomV Λ At) fun v => Y (v.map Nat.pred) := by
  rw [← value_of_eval hY hE]
  congr 2
  funext id
  exact hH _ (Table.wordOk_code hL id)

/-- **Assembly of a check that is cut by the first kernel.** -/
theorem MwordPacked.eval_of_top (hW : W.Ok (serV s Λ T W) (atomV Λ At)) {E m : Sum} {F : Target}
    (h : checkTop W E m F = true)
    (hF : F.Holds (atomV Λ At) (fun k => der k (E.eval (keySeries (serV s Λ T W)))) 0) :
    E.eval (keySeries (serV s Λ T W)) =
      const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At) :=
  Target.eq_of_holds (checkTop_eval hW h).1 (checkTop_eval hW h).2 hF

/-- One branch of the cut. -/
theorem MwordPacked.eval_of_branch (hW : W.Ok (serV s Λ T W) (atomV Λ At)) {E m : Sum}
    {F : Target} {fuel k : ℕ} (h : along W [k] E (fun E => check W fuel E m F) = true) :
    der k (E.eval (keySeries (serV s Λ T W))) =
      const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At) := by
  obtain ⟨E', h1, e⟩ := along_eval hW [k] h
  rw [← check_eval hW fuel h1, e]
  rfl

end QED.Polylog

end
