/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedSlopeRun
public import QED.FourLoop.SetOneD.Num.RedOld
public import QED.FourLoop.SetOneD.Num.RedClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The derivatives of the masters

`slopes_reduction`: near `d = 4` the derivative of each master of `reduction ρ z` is the
combination of the masters with the coefficients `D`.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-! ### Factored numbers -/

/-- The value of a factored number. -/
noncomputable def Fc.val (q : Fc) (d s : ℝ) : ℝ := q.1 * mon fac₂ q.2 (d - 4) s

theorem Fc.cut_mul {q r : Fc} (h : q.dvd r = true) (d s : ℝ) :
    (q.cut r).val d s * r.val d s = q.val d s := by
  rw [Fc.dvd, Bool.and_eq_true, decide_eq_true_iff] at h
  have h1 := mon_sub (d - 4) s fac₂ q.2 r.2 h.2
  have h2 : ((q.1 / r.1 : ℤ) : ℝ) * r.1 = q.1 := by exact_mod_cast Int.ediv_mul_cancel h.1
  rw [Fc.val, Fc.val, Fc.val, Fc.cut, ← h1, ← h2]
  ring

theorem Fc.up_val (k : ℕ) (q : Fc) (d s : ℝ) : (q.up k).val d s = (d - 4) ^ k * q.val d s := by
  have h0 : pv [[], [1]] (d - 4) s = d - 4 := by simp [pv_cons, ev_cons, ev_nil]
  obtain ⟨c, _ | ⟨a, x⟩⟩ := q
  · change (c : ℝ) * (pv [[], [1]] (d - 4) s ^ k * mon _ [] _ _) = _ * (c * mon _ [] _ _)
    rw [h0, mon_nil, mon_nil]; ring
  · change (c : ℝ) * (pv [[], [1]] (d - 4) s ^ (a + k) * mon _ x _ _) =
      _ * (c * (pv [[], [1]] (d - 4) s ^ a * mon _ x _ _))
    rw [h0, pow_add]; ring

theorem Fc.mt_val (q : Fc) (c : ℤ) (p : List (ℕ × ℕ × ℤ)) (u : List (List ℤ)) (d s : ℝ) :
    (q.mt c p u).val fac₂ d s = c * q.val d s * evL p d s * pv u (d - 4) s := by
  rw [Fc.mt, Mt.val, Fc.val]; push_cast; ring

theorem pOne_val (d s : ℝ) : evL pOne d s = 1 := by simp [pOne]

theorem unit_val (t s : ℝ) : pv [[1]] t s = 1 := by simp [pv_cons, ev_cons, ev_nil]

/-- The sum of the values of the items. -/
noncomputable def sumI (l : List (Mt × Row)) (d s : ℝ) (V : ℕ → ℝ) : ℝ :=
  (l.map fun i => i.1.val fac₂ d s * i.2.val d s V).sum

theorem sumI_cons (i : Mt × Row) (l : List (Mt × Row)) (d s : ℝ) (V : ℕ → ℝ) :
    sumI (i :: l) d s V = i.1.val fac₂ d s * i.2.val d s V + sumI l d s V := by simp [sumI]

theorem sumI_nil (d s : ℝ) (V : ℕ → ℝ) : sumI [] d s V = 0 := rfl

theorem sumI_append (l l' : List (Mt × Row)) (d s : ℝ) (V : ℕ → ℝ) :
    sumI (l ++ l') d s V = sumI l d s V + sumI l' d s V := by simp [sumI]

theorem sumI_flatMap (f : ℕ → List (Mt × Row)) (n : ℕ) (d s : ℝ) (V : ℕ → ℝ) :
    sumI ((List.range n).flatMap f) d s V = ∑ b ∈ Finset.range n, sumI (f b) d s V := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, sumI_append, ih, Finset.sum_range_succ]
    simp

theorem Row.val_cons (p : ℕ × List (ℕ × ℕ × ℤ)) (l : Row) (d s : ℝ) (V : ℕ → ℝ) :
    Row.val (p :: l) d s V = evL p.2 d s * V p.1 + Row.val l d s V := by simp [Row.val]

theorem Row.val_nil (d s : ℝ) (V : ℕ → ℝ) : Row.val [] d s V = 0 := rfl

theorem Row.val_one (κ : ℕ) (d s : ℝ) (V : ℕ → ℝ) : Row.val [(κ, pOne)] d s V = V κ := by
  rw [Row.val_cons, Row.val_nil, pOne_val, one_mul, add_zero]

/-! ### The derivatives of the old labels -/

/-- The derivative of the value of an old label. -/
noncomputable def oldDer (d s : ℝ) (κ : ℕ) : ℝ :=
  (oldAt κ).E.val d s (pval d s) / (oldAt κ).den.val d s

theorem oldAt_mem (κ : ℕ) : oldAt κ ∈ oldRel ∨ oldAt κ = ⟨0, 1, [], []⟩ := by
  unfold oldAt
  induction oldRel with
  | nil => exact .inr rfl
  | cons r l ih =>
    rw [List.foldr_cons]
    cases Nat.beq r.key κ
    · exact ih.imp (List.mem_cons_of_mem _) id
    · exact .inl List.mem_cons_self

/-- What the conditions for a term with a derivative mean. -/
theorem derOk_iff {q : Fc} {l : Row} (h : derOk q l = true) : ∀ p ∈ l,
    q.dvd (oldAt p.1).den = true ∧ ∀ d ∈ Dims, ∀ s, 0 < s →
      HasDerivAt (fun s => pval d s p.1) (oldDer d s p.1) s := by
  intro p hp
  have h1 := List.all_eq_true.1 h p hp
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_iff] at h1
  refine ⟨h1.1.1, fun d hd s hs => ?_⟩
  rcases oldAt_mem p.1 with h2 | h2
  · have h3 := oldRel_deriv hd hs _ h2
    rw [h1.1.2] at h3
    exact h3
  · exact absurd (by rw [← h1.1.2, h2]) h1.2

theorem derItems_sum {q : Fc} {l : Row} (h : derOk q l = true) {d s : ℝ} (hq : q.val d s ≠ 0)
    (c : ℤ) (k : ℕ) : sumI (derItems q c k l) d s (pval d s) =
      c * (d - 4) ^ k * q.val d s * (l.map fun p => evL p.2 d s * oldDer d s p.1).sum := by
  have h1 := fun p hp => (derOk_iff h p hp).1
  clear h
  induction l with
  | nil => simp [derItems, sumI]
  | cons p l ih =>
    have h2 : derItems q c k (p :: l) = (((q.cut (oldAt p.1).den).up k).mt c p.2 [[1]],
      (oldAt p.1).E) :: derItems q c k l := rfl
    have h3 := Fc.cut_mul (h1 p List.mem_cons_self) d s
    have h4 : (oldAt p.1).den.val d s ≠ 0 := fun h => hq (by rw [← h3, h, mul_zero])
    rw [h2, sumI_cons, ih fun p hp => h1 p (List.mem_cons_of_mem _ hp), Fc.mt_val, Fc.up_val,
      unit_val, List.map_cons, List.sum_cons, oldDer, ← h3]
    field_simp

/-! ### The derivative of a row -/

theorem hasDerivAt_evL (l : List (ℕ × ℕ × ℤ)) (d s : ℝ) :
    HasDerivAt (fun s => evL l d s) (evL (pDer l) d s) s := by
  induction l with
  | nil => simpa [pDer] using hasDerivAt_const s (0 : ℝ)
  | cons u l ih =>
    have h1 := ((hasDerivAt_pow u.2.1 s).const_mul ((u.2.2 : ℝ) * d ^ u.1)).add ih
    refine h1.congr_deriv ?_
    change _ = evL ((u.1, u.2.1 - 1, (u.2.1 : ℤ) * u.2.2) :: pDer l) d s
    rw [evL_cons]
    push_cast
    ring

/-- The row with the derivatives of the coefficients. -/
def Row.der (l : Row) : Row := l.map fun p => (p.1, pDer p.2)

theorem hasDerivAt_row {l : Row} {V : ℝ → ℕ → ℝ} {V' : ℕ → ℝ} {d s : ℝ}
    (h : ∀ p ∈ l, HasDerivAt (fun s => V s p.1) (V' p.1) s) :
    HasDerivAt (fun s => Row.val l d s (V s))
      (Row.val l.der d s (V s) + (l.map fun p => evL p.2 d s * V' p.1).sum) s := by
  induction l with
  | nil => simpa [Row.val, Row.der] using hasDerivAt_const s (0 : ℝ)
  | cons p l ih =>
    have h1 := ((hasDerivAt_evL p.2 d s).mul (h p List.mem_cons_self)).add
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [Row.val_cons]
    refine h1.congr_deriv ?_
    change _ = Row.val ((p.1, pDer p.2) :: Row.der l) d s (V s) + _
    rw [Row.val_cons, List.map_cons, List.sum_cons]
    ring

/-- **The derivative from a relation** `p V κ + l = 0`. -/
theorem deriv_of_rel {κ : ℕ} {p : List (ℕ × ℕ × ℤ)} {l : Row} {V : ℝ → ℕ → ℝ} {V' : ℕ → ℝ}
    {d s : ℝ} (h0 : ∀ᶠ u in 𝓝 s, evL p d u * V u κ + Row.val l d u (V u) = 0)
    (hp : evL p d s ≠ 0) (h : ∀ p ∈ l, HasDerivAt (fun s => V s p.1) (V' p.1) s) :
    ∃ X, HasDerivAt (fun s => V s κ) X s ∧ evL p d s * X + evL (pDer p) d s * V s κ +
      Row.val l.der d s (V s) + (l.map fun p => evL p.2 d s * V' p.1).sum = 0 := by
  have h1 := hasDerivAt_evL p d s
  have h2 := ((hasDerivAt_row (d := d) h).neg.div h1 hp)
  have h3 := h1.continuousAt.eventually_ne hp
  have h4 : (fun s => V s κ) =ᶠ[𝓝 s] (-fun s => Row.val l d s (V s)) / fun s => evL p d s := by
    filter_upwards [h0, h3] with u h5 h6
    rw [Pi.div_apply, Pi.neg_apply, eq_div_iff h6]
    linear_combination h5
  refine ⟨_, h2.congr_of_eventuallyEq h4, ?_⟩
  have h5 := h0.self_of_nhds
  have h6 : Row.val l d s (V s) = -(evL p d s * V s κ) := by linear_combination h5
  rw [Pi.neg_apply, h6]
  field_simp
  ring

/-! ### The items of a row -/

theorem relAt_zero {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) (b : ℕ) :
    (relAt b).E.val d s (pval d s) = 0 := by
  rcases getD_mem newRel b ⟨0, 1, [], []⟩ with h | h
  · exact newRel_zero hd hs _ h
  · rw [relAt, h]; rfl

theorem facK_ok {p : List (ℕ × ℕ × ℤ)} {c : ℤ} {x : List ℕ} (h : facK p c x = true) (d s : ℝ) :
    evL p d s = c * mon fac₂ x (d - 4) s := by
  have h1 := linK_ok h d s fun _ => 1
  have h2 : ((Int.neg c : ℤ) : ℝ) = -(c : ℝ) := Int.cast_neg c
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mt.val, Row.val,
    pOne_val, unit_val, mon_nil, h2] at h1
  push_cast at h1
  linear_combination h1

theorem mon_append (F F' : List (List (List ℤ))) (t s : ℝ) : ∀ x : List ℕ, x.length ≤ F.length →
    mon (F ++ F') x t s = mon F x t s := by
  induction F with
  | nil => intro x h; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h), mon_nil, mon_nil]
  | cons f F ih =>
    intro x h
    cases x with
    | nil => rw [mon_nil, mon_nil]
    | cons k x =>
      change _ * mon (F ++ F') x t s = _ * mon F x t s
      rw [ih x (Nat.le_of_succ_le_succ h)]

/-- The value of an entry with the factors of the relations. -/
theorem Ent.val_den {E : Ent} (h : E.exp.length ≤ 16) (d s : ℝ) :
    E.val fac (d - 4) s = pv E.num (d - 4) s / E.den.val d s := by
  have h1 := mon_append fac [[[2], [1]], [[3], [1]], [[8], [3]]] (d - 4) s _ h
  rw [Fc.val, Ent.den]
  change _ = _ / ((E.con : ℤ) * mon (fac ++ _) _ _ _)
  rw [h1]
  push_cast
  rfl

/-- The entries of a table have at most 16 exponents. -/
theorem length_getD {l : List (List Ent)} (h : ∀ r ∈ l, ∀ E ∈ r, E.exp.length ≤ 16) (a b : ℕ) :
    ((l.getD a []).getD b .o).exp.length ≤ 16 := by
  rcases getD_mem l a [] with h1 | h1
  · rcases getD_mem (l.getD a []) b .o with h' | h'
    · exact h _ h1 _ h'
    · rw [h']; exact Nat.zero_le _
  · rw [h1]; exact Nat.zero_le _

theorem slopes_length : ∀ r ∈ slopes, ∀ E ∈ r, E.exp.length ≤ 16 := by decide +kernel

theorem tailItems_sum {E : Ent} {r : Rcomb} {k : ℕ} {q : Fc} (hE : E.exp.length ≤ 16)
    (h : (E.num.isEmpty || q.dvd E.den) = true) {d s : ℝ} {V : ℕ → ℝ}
    (h1 : r.E.val d s V = 0) (hq : q.val d s ≠ 0) :
    sumI (tailItems q k E r) d s V =
      -(q.val d s * ((d - 4) ^ k * E.val fac (d - 4) s * V r.key)) := by
  rw [Ent.val_den hE]
  unfold tailItems
  cases hn : E.num.isEmpty
  · rw [hn, Bool.false_or] at h
    have h3 := Fc.cut_mul h d s
    have h4 : E.den.val d s ≠ 0 := fun h => hq (by rw [← h3, h, mul_zero])
    rw [Bool.cond_false, sumI_cons, Fc.mt_val, Fc.up_val, pOne_val, Row.val_one]
    have h5 : ∀ l : List (Mt × Row), (l = [] ∨ ∃ i, l = [i] ∧ i.2 = r.E) → sumI l d s V = 0 := by
      rintro l (rfl | ⟨i, rfl, hi⟩)
      · rfl
      · rw [sumI_cons, hi, h1, sumI_nil]
        ring
    rw [h5 _ (by cases r.E <;> simp), ← h3]
    push_cast
    field_simp
    ring
  · rw [Bool.cond_true, sumI_nil, List.isEmpty_iff.1 hn, pv_nil]
    ring

/-- **The derivative of a master** at a point where the common denominator of the row does not
vanish. -/
theorem master_deriv {a : ℕ} (ha : a < 36) (hc : linK relW relD relTree fac₂ (slopeItems a) = true)
    {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) (hq : (rowDen a).val d s ≠ 0) :
    HasDerivAt (fun s => pval d s (relAt a).key) (∑ b ∈ Finset.range 36,
      (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 * slopeF d s a b *
        pval d s (relAt b).key) s := by
  have h1 : sumI (slopeItems a) d s (pval d s) = 0 := linK_ok hc d s _
  have h2 := slope_ok a ha
  have h3 := rel_ok a ha
  have ht : d - 4 ≠ 0 := by linarith [hd.2.1]
  have hk := pow_ne_zero (scale.getD a 0) ht
  rw [slopeOk, Bool.and_eq_true, Bool.and_eq_true] at h2
  have h4 : ∑ b ∈ Finset.range 36, sumI (tailItems (rowDen a) (scale.getD b 0) (slopeE a b)
      (relAt b)) d s (pval d s) = -((rowDen a).val d s * ((d - 4) ^ scale.getD a 0 *
        ∑ b ∈ Finset.range 36, (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 *
          slopeF d s a b * pval d s (relAt b).key)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [tailItems_sum (E := slopeE a b) (length_getD slopes_length a b)
      (List.all_eq_true.1 h2.2 b (List.mem_range.2 (Finset.mem_range.1 hb)))
      (relAt_zero hd hs b) hq, show (slopeE a b).val fac (d - 4) s = slopeF d s a b from rfl]
    field_simp
  rw [slopeItems, sumI_append, sumI_flatMap, h4] at h1
  set W := ∑ b ∈ Finset.range 36, (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 *
    slopeF d s a b * pval d s (relAt b).key with hW
  have h5 := h2.1.2
  have hz := fun u (hu : 0 < u) => relAt_zero hd hu a
  unfold headItems at h1
  unfold relOk at h3
  cases hE : (relAt a).E with
  | nil =>
    simp only [hE] at h1 h5
    rw [derItems_sum h5 hq] at h1
    refine ((derOk_iff h5 _ (List.mem_singleton.2 rfl)).2 d hd s hs).congr_deriv ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pOne_val] at h1
    push_cast at h1
    have h6 : (rowDen a).val d s * ((d - 4) ^ scale.getD a 0 *
        (oldDer d s (relAt a).key - W)) = 0 := by linear_combination h1
    have h7 := (mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hq)).resolve_left hk
    linarith
  | cons p l =>
    obtain ⟨κ, p⟩ := p
    simp only [hE] at h1 h3 h5 hz
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h5
    obtain ⟨h6, -, h7, h8⟩ := h5
    have h9 := Fc.cut_mul h7 d s
    have h10 : (relAt a).den.val d s ≠ 0 := fun h => hq (by rw [← h9, h, mul_zero])
    have h11 : ((rowDen a).cut (relAt a).den).val d s ≠ 0 := fun h =>
      hq (by rw [← h9, h, zero_mul])
    have h12 : evL p d s = (relAt a).den.val d s := facK_ok h3 d s
    obtain ⟨X, h13, h14⟩ := deriv_of_rel (κ := κ) (p := p) (l := l) (V := pval d)
      (V' := oldDer d s) (d := d) (s := s) ((lt_mem_nhds hs).mono fun u hu => by
        have := hz u hu; rwa [Row.val_cons] at this) (h12 ▸ h10)
      fun p hp => (derOk_iff h8 p hp).2 d hd s hs
    rw [← h6]
    refine h13.congr_deriv ?_
    rw [sumI_cons, sumI_cons, derItems_sum h8 h11, hz s hs, Fc.mt_val, Fc.up_val, pOne_val,
      unit_val] at h1
    have h15 : Row.val (((κ, p) :: l).map fun p => (p.1, pDer p.2)) d s (pval d s) =
      evL (pDer p) d s * pval d s κ + Row.val (Row.der l) d s (pval d s) := Row.val_cons _ _ _ _ _
    rw [h15, ← h9] at h1
    push_cast at h1
    rw [h12] at h14
    have h16 : ((rowDen a).cut (relAt a).den).val d s * ((d - 4) ^ scale.getD a 0 *
        ((relAt a).den.val d s * (X - W))) = 0 := by
      linear_combination h1 + ((rowDen a).cut (relAt a).den).val d s *
        (d - 4) ^ scale.getD a 0 * h14
    have h17 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h16).resolve_left h11)).resolve_left
      hk)).resolve_left h10
    linarith

/-! ### The derivatives of all masters -/

theorem near_fac₂ : Near fun d s => ∀ f ∈ fac₂, pv f (d - 4) s ≠ 0 := by
  have h1 : ∀ f ∈ fac₂.tail, ∀ s : ℝ, 0 < s → pv f 0 s ≠ 0 := by
    intro f hf s hs
    have h2 : fac₂.tail = fac.tail ++ [[[2], [1]], [[3], [1]], [[8], [3]]] := rfl
    rw [h2, List.mem_append] at hf
    rcases hf with hf | hf
    · exact fac_ne hf hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> norm_num [pv_cons, ev_cons, ev_nil]
  have h2 : ∀ F : List (List (List ℤ)), (∀ f ∈ F, ∀ s : ℝ, 0 < s → pv f 0 s ≠ 0) →
      Near fun d s => ∀ f ∈ F, pv f (d - 4) s ≠ 0 := by
    intro F hF
    induction F with
    | nil => exact Near.of_forall fun _ _ _ _ => by simp
    | cons f F ih =>
      rw [List.forall_mem_cons] at hF
      exact (((reg_pv f).ne fun s hs => by rw [sub_self]; exact hF.1 s hs).and (ih hF.2)).mono
        fun d s h => List.forall_mem_cons.2 h
  refine (near_ne.and (h2 _ h1)).mono fun d s h => ?_
  have h3 : fac₂ = [[], [1]] :: fac₂.tail := rfl
  rw [h3]
  refine List.forall_mem_cons.2 ⟨?_, h.2⟩
  simpa [pv_cons, ev_cons, ev_nil] using h.1

theorem rowCon_ne : ∀ a < 36, (rowDen a).1 ≠ 0 := by decide +kernel

theorem masterKeys_eq : ∀ a < 36, masterKeys.getD a 0 = (relAt a).key := by decide +kernel

theorem slopes_rest : slopes.getD 36 [] = [] ∧ slopes.getD 37 [] = [] := ⟨rfl, rfl⟩

/-- **The derivatives of the masters** of the reduction. -/
theorem slopes_reduction (ρ : ℝ → ℝ) (z : ℝ) : (reduction ρ z).Slopes := by
  refine (near_dims.and near_fac₂).mono fun d s ⟨⟨hd, hs⟩, h1⟩ => ?_
  intro (a : Fin 38)
  have h0 : (∑ b : Fin 38, (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 * slopeF d s a b *
      ((reduction ρ z).point b).val d s) = ∑ b ∈ Finset.range 36,
        (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 * slopeF d s a b *
          pval d s (relAt b).key := by
    have h2 : ∀ b : Fin 38, (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 *
        slopeF d s a b * ((reduction ρ z).point b).val d s =
          (fun b : ℕ => (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 * slopeF d s a b *
            pval d s (relAt b).key) b := by
      intro b
      by_cases hb : (b : ℕ) < 36
      · have h3 : (reduction ρ z).point b = ⟨Rel.unpack Rel.sectors (relAt b).key, false⟩ := by
          change (⟨Rel.unpack Rel.sectors (masterKeys.getD b 0), decide (36 ≤ (b : ℕ))⟩ : Point) =
            _
          rw [masterKeys_eq b hb, decide_eq_false (not_le.2 hb)]
        rw [h3]
        rfl
      · simp only [slopeF_rest a.2 b.2 (not_lt.1 hb)]
        ring
    refine (Finset.sum_congr rfl fun b _ => h2 b).trans ?_
    refine (Fin.sum_univ_eq_sum_range (fun b : ℕ => (d - 4) ^ scale.getD b 0 /
      (d - 4) ^ scale.getD a 0 * slopeF d s a b * pval d s (relAt b).key) 38).trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [slopeF_rest a.2 (by norm_num : 36 < 38) le_rfl,
      slopeF_rest a.2 (by norm_num : 37 < 38) (by norm_num)]
    ring
  refine HasDerivAt.congr_deriv (f' := ∑ b ∈ Finset.range 36, _) ?_ h0.symm
  by_cases ha : (a : ℕ) < 36
  · have h3 : (reduction ρ z).point a = ⟨Rel.unpack Rel.sectors (relAt a).key, false⟩ := by
      change (⟨Rel.unpack Rel.sectors (masterKeys.getD a 0), decide (36 ≤ (a : ℕ))⟩ : Point) = _
      rw [masterKeys_eq a ha, decide_eq_false (not_le.2 ha)]
    rw [h3]
    refine master_deriv ha (slope_check a ha) hd hs (mul_ne_zero ?_ (mon_ne h1 _))
    exact_mod_cast rowCon_ne a ha
  · have h3 : (reduction ρ z).point a = ⟨Rel.unpack Rel.sectors (masterKeys.getD a 0), true⟩ := by
      change (⟨Rel.unpack Rel.sectors (masterKeys.getD a 0), decide (36 ≤ (a : ℕ))⟩ : Point) = _
      rw [decide_eq_true (not_lt.1 ha)]
    rw [h3]
    refine (slope_rest _ d hd s hs).congr_deriv ?_
    have h4 : ∀ b, slopeF d s a b = 0 := fun b => by
      have h5 : slopes.getD a [] = [] := by
        rcases (by omega : (a : ℕ) = 36 ∨ (a : ℕ) = 37) with h | h <;> rw [h]
        · exact slopes_rest.1
        · exact slopes_rest.2
      rw [slopeF, h5, List.getD_nil, Ent.val]
      exact zero_div _
    simp only [h4, mul_zero, zero_mul, Finset.sum_const_zero]
    rfl

end QED.FourLoop.QuenchedLoop.Num.Red
