/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.SectorValues
public import QED.FourLoop.SetOneD.Num.WordValue

/-!
# Labels of the words as packed labels

The labels of the words have a list of scalar products of their own. `val_dots`: only the scalar
products that occur matter for the value. `val_still`: without external momentum in the lines and
without scalar products the value does not depend on the external momentum. `packed_val`: the value
of a list of labels with polynomials as coefficients, from the packed labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussForm QED.DimReg.GaussCert QED.DimReg.DilVal

namespace QED.FourLoop.QuenchedLoop.Num.TwoLoop

open Sparse WordData QED.FourLoop.QuenchedLoop.Num.OneLoop

noncomputable section

/-! ### The scalar products that occur -/

open Classical in
/-- The real part of a number with a property. -/
def pick (p : ℂ → Prop) : ℝ := if h : ∃ v, p v then h.choose.re else 0

theorem val_pick (l : Label) (d s : ℝ) :
    l.val d s = pick (HasVal fun x => (l.dens d s x : ℂ)) := rfl

/-- The form at vanishing parameters of the scalar products. -/
theorem form_dots (L : ℕ) (ls : List (ℕ × List ℤ)) (d₁ d₂ : List (ℕ × ℕ))
    (x : Fin ls.length → ℝ) :
    Label.form ⟨L, ls, d₁⟩ (pad 0 x) = Label.form ⟨L, ls, d₂⟩ (pad 0 x) := by
  ext i j
  have h (D : List (ℕ × ℕ)) : (∑ k ∈ Finset.range D.length, let p := D.getD k (0, 0)
      pad 0 x (ls.length + k) * ((if (i : ℕ) = p.1 ∧ (j : ℕ) = p.2 then 1 else 0) +
        if (i : ℕ) = p.2 ∧ (j : ℕ) = p.1 then 1 else 0) / 2) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp [pad]
  simp only [Label.form, h]

/-- The determinant of the loop momenta does not vanish. -/
def Full (L : ℕ) (ls : List (ℕ × List ℤ)) : Prop := ∀ x ∈ orth (Fin ls.length),
  (loopBlock (Label.form ⟨L, ls, []⟩ (pad 0 x))).det ≠ 0

/-- **Only the scalar products that occur matter for the value.** -/
theorem val_dots {L : ℕ} {ls : List (ℕ × List ℤ)} {d₁ d₂ : List (ℕ × ℕ)} {den n₁ n₂ : List ℕ}
    (h₁ : (⟨L, ls, d₁⟩ : Sector).ok = true) (h₂ : (⟨L, ls, d₂⟩ : Sector).ok = true)
    (e₁ : n₁.length = d₁.length) (e₂ : n₂.length = d₂.length)
    (hp : (⟨L, ls, d₁⟩ : Sector).pairs n₁ = (⟨L, ls, d₂⟩ : Sector).pairs n₂)
    (hU : Full L ls) (d s : ℝ) :
    Label.val ⟨⟨L, ls, d₁⟩, den, n₁⟩ d s = Label.val ⟨⟨L, ls, d₂⟩, den, n₂⟩ d s := by
  have key : ∀ x ∈ orth (Fin ls.length), (Label.dens ⟨⟨L, ls, d₁⟩, den, n₁⟩ d s x : ℂ) =
      Label.dens ⟨⟨L, ls, d₂⟩, den, n₂⟩ d s x := by
    intro x hx
    have f1 := form_dots L ls d₁ [] x
    have f2 := form_dots L ls d₂ [] x
    have a1 := label_dens ⟨⟨L, ls, d₁⟩, den, n₁⟩ h₁ e₁ d s x (by rw [f1]; exact hU x hx)
    have a2 := label_dens ⟨⟨L, ls, d₂⟩, den, n₂⟩ h₂ e₂ d s x (by rw [f2]; exact hU x hx)
    rw [a1, a2]
    simp only [Label.gauss, f1, f2, hp]
  have h (v : ℂ) : HasVal (fun x => (Label.dens ⟨⟨L, ls, d₁⟩, den, n₁⟩ d s x : ℂ)) v ↔
      HasVal (fun x => (Label.dens ⟨⟨L, ls, d₂⟩, den, n₂⟩ d s x : ℂ)) v :=
    ⟨fun H => H.congr key, fun H => H.congr fun x hx => (key x hx).symm⟩
  rw [val_pick, val_pick]
  exact congrArg pick (funext fun v => propext (h v))

/-- **Lines without external momentum**: without scalar products the value is the one at rest. -/
theorem val_still {l : Label} (h : l.sector.ok = true) (hs : l.sector.still = true)
    (e : l.num.length = l.sector.dots.length) (hp : l.sector.pairs l.num = [])
    (hU : Full l.sector.loops l.sector.lines) (d s : ℝ) : l.val d s = l.val d 0 := by
  obtain ⟨⟨L, ls, dt⟩, den, n⟩ := l
  have key : ∀ x ∈ orth (Fin ls.length), (Label.dens ⟨⟨L, ls, dt⟩, den, n⟩ d s x : ℂ) =
      Label.dens ⟨⟨L, ls, dt⟩, den, n⟩ d 0 x := by
    intro x hx
    have hU' : (loopBlock (Label.form ⟨L, ls, dt⟩ (pad 0 x))).det ≠ 0 := by
      rw [form_dots L ls dt [] x]; exact hU x hx
    have a1 := label_dens ⟨⟨L, ls, dt⟩, den, n⟩ h e d s x hU'
    have a2 := label_dens ⟨⟨L, ls, dt⟩, den, n⟩ h e d 0 x hU'
    have b := Sector.schur_still hs (x := pad 0 x) (pad_bare ⟨L, ls, dt⟩ x)
    have g (t : ℝ) : Label.gauss ⟨L, ls, dt⟩ d t (pad 0 x) =
        (loopBlock (Label.form ⟨L, ls, dt⟩ (pad 0 x))).det ^ (-d / 2) *
          Real.exp (-(∑ k ∈ Finset.range ls.length, ((ls.getD k (0, [])).1 : ℝ) * pad 0 x k) -
            t * schur (Label.form ⟨L, ls, dt⟩ (pad 0 x))) := rfl
    rw [a1, a2]
    simp only [g, b, mul_zero]
    simp only at hp
    rw [hp]
    simp [wick, Sparse.val]
  have h' (v : ℂ) : HasVal (fun x => (Label.dens ⟨⟨L, ls, dt⟩, den, n⟩ d s x : ℂ)) v ↔
      HasVal (fun x => (Label.dens ⟨⟨L, ls, dt⟩, den, n⟩ d 0 x : ℂ)) v :=
    ⟨fun H => H.congr key, fun H => H.congr fun x hx => (key x hx).symm⟩
  rw [val_pick, val_pick]
  exact congrArg pick (funext fun v => propext (h' v))

/-- The determinant does not vanish for the lines of a sector with rows. -/
theorem full_of_prob {k : ℕ} (hk : k < 8) {S : Sector}
    (h : S.likeOK (RelTwo.sectors.getD k ⟨0, [], []⟩) = true) : Full S.loops S.lines := by
  obtain ⟨-, W, P, -, hx⟩ := OneWord.rows_of_prob RelTwo.same_sectors (fun _ => RelTwo.prob_sq) hk
    (RelTwo.prob_fams k hk) h (.inl one_pos)
  intro x hx'
  have h1 := (hx x hx').1
  obtain ⟨L, ls, dt⟩ := S
  rw [Sector.detAt, form_dots L ls dt [] x] at h1
  rw [h1]
  exact (P.U_pos hx').ne'

/-! ### Packed labels -/

/-- The packed label `κ` is the label `l`, up to scalar products that do not occur; it has at most
three scalar products, and the lines of `l` fit to one of the sectors `RelTwo.sectors`. -/
def PackOK (Ss : List Sector) (l : Label) (κ : ℕ) : Prop :=
  Rel.Proper Ss κ ∧ Rel.deg (Rel.unpack Ss κ) ≤ 3 ∧
    (Rel.unpack Ss κ).sector.loops = l.sector.loops ∧
    (Rel.unpack Ss κ).sector.lines = l.sector.lines ∧ (Rel.unpack Ss κ).den = l.den ∧
    (Rel.unpack Ss κ).sector.pairs (Rel.unpack Ss κ).num = l.sector.pairs l.num ∧
    (Rel.unpack Ss κ).num.length = (Rel.unpack Ss κ).sector.dots.length ∧
    l.num.length = l.sector.dots.length ∧ (Rel.unpack Ss κ).sector.ok = true ∧
    l.sector.ok = true ∧ ∃ k < 8, l.sector.likeOK (RelTwo.sectors.getD k ⟨0, [], []⟩) = true

instance (Ss : List Sector) (l : Label) (κ : ℕ) : Decidable (PackOK Ss l κ) := by
  unfold PackOK
  infer_instance

theorem PackOK.val {Ss : List Sector} {l : Label} {κ : ℕ} (h : PackOK Ss l κ) (d s : ℝ) :
    (Rel.unpack Ss κ).val d s = l.val d s := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, k, hk, h9⟩ := h
  have hU := full_of_prob hk h9
  revert h1 h2 h3 h4 h5 h7
  generalize Rel.unpack Ss κ = l'
  intro h1 h2 h3 h4 h5 h7
  obtain ⟨⟨L, ls, d₁⟩, den, n₁⟩ := l
  obtain ⟨⟨L', ls', d₂⟩, den', n₂⟩ := l'
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact val_dots h7 h8 h5 h6 h4 hU d s

/-- A polynomial times an integer. -/
def mulC (c : ℤ) (p : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  p.map fun t => (t.1, t.2.1, c * t.2.2)

theorem evL_mulC (c : ℤ) (p : List (ℕ × ℕ × ℤ)) (x y : ℝ) :
    evL (mulC c p) x y = c * evL p x y := by
  induction p with
  | nil => simp [mulC]
  | cons t p ih =>
    simp only [mulC, List.map_cons, evL_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- The packed form of a list of labels with coefficients, times `8 Q`. -/
def packed (Ss : List Sector) (Q : List (ℕ × ℕ × ℤ)) (T : List (Label × List (ℕ × ℕ × ℤ)))
    (K : List ℕ) : List (ℕ × List (ℕ × ℕ × ℤ)) :=
  List.zipWith (fun t κ => (κ, mulC (2 ^ (3 - Rel.deg (Rel.unpack Ss κ))) (mulL Q t.2))) T K

/-- The packed labels fit to the list. -/
def PackAll (Ss : List Sector) (T : List (Label × List (ℕ × ℕ × ℤ))) (K : List ℕ) : Prop :=
  List.Forall₂ (fun t κ => PackOK Ss t.1 κ) T K

/-- The finite check of `PackAll`. -/
def packAll (Ss : List Sector) : List (Label × List (ℕ × ℕ × ℤ)) → List ℕ → Bool
  | [], [] => true
  | t :: T, κ :: K => decide (PackOK Ss t.1 κ) && packAll Ss T K
  | _, _ => false

theorem packAll_sound {Ss : List Sector} : ∀ {T : List (Label × List (ℕ × ℕ × ℤ))} {K : List ℕ},
    packAll Ss T K = true → PackAll Ss T K
  | [], [], _ => .nil
  | t :: T, κ :: K, h => by
    simp only [packAll, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (packAll_sound h.2)
  | [], _ :: _, h => by simp [packAll] at h
  | _ :: _, [], h => by simp [packAll] at h

/-- **The value of the packed form.** -/
theorem packed_val {Ss : List Sector} {Q : List (ℕ × ℕ × ℤ)}
    {T : List (Label × List (ℕ × ℕ × ℤ))} {K : List ℕ} (h : PackAll Ss T K) {L : ℕ}
    (hL : ∀ t ∈ T, t.1.sector.loops = L) (r : Bool) (d s : ℝ) :
    (Rel.combOf Ss r (packed Ss Q T K)).val d s = 8 * evL Q d s *
      (T.map fun t => evL t.2 d s * t.1.val d (if r then 0 else s)).sum / loopGamma d ^ L := by
  induction h with
  | nil => simp [packed, Rel.combOf, Comb.val]
  | @cons t κ T K h1 h2 ih =>
    have ih := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
    have h3 : (Rel.unpack Ss κ).sector.loops = L := h1.2.2.1.trans (hL t List.mem_cons_self)
    simp only [packed, List.zipWith_cons_cons, Rel.combOf, List.map_cons, Comb.val,
      List.sum_cons] at ih ⊢
    rw [ih, Point.val, h1.val, evL_mulC, evL_mulL, h3]
    have h4 : (((2 ^ (3 - Rel.deg (Rel.unpack Ss κ)) : ℤ) : ℝ)) *
        2 ^ Rel.deg (Rel.unpack Ss κ) = 8 := by
      push_cast
      rw [← pow_add, Nat.sub_add_cancel h1.2.1]
      norm_num
    linear_combination (evL Q d s * evL t.2 d s * t.1.val d (if r then 0 else s) /
      loopGamma d ^ L) * h4

theorem packed_proper {Ss : List Sector} {Q : List (ℕ × ℕ × ℤ)}
    {T : List (Label × List (ℕ × ℕ × ℤ))} {K : List ℕ} (h : PackAll Ss T K) :
    ∀ p ∈ packed Ss Q T K, Rel.Proper Ss p.1 := by
  induction h with
  | nil => simp [packed]
  | cons h1 _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1.1
    · exact ih p hp

/-! ### The labels of a word -/

/-- A polynomial in the variables `10`, the dimension, and `9`, the squared momentum. -/
def toPoly (c : Sparse) : List (ℕ × ℕ × ℤ) :=
  c.map fun m => (m.2.count 10, m.2.count 9, m.1)

theorem evL_toPoly {c : Sparse} (h : ∀ m ∈ c, ∀ i ∈ m.2, i = 9 ∨ i = 10) (d s : ℝ) :
    evL (toPoly c) d s = coefAt c d s := by
  have key (l : List ℕ) (hl : ∀ i ∈ l, i = 9 ∨ i = 10) :
      (l.map fun i => if i = 9 then s else if i = 10 then d else 0).prod =
        d ^ l.count 10 * s ^ l.count 9 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      rcases hl i List.mem_cons_self with rfl | rfl
      · simp [pow_succ]; ring
      · simp [pow_succ]; ring
  induction c with
  | nil => simp [toPoly, coefAt, Sparse.val]
  | cons m c ih =>
    have ih := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    simp only [toPoly, coefAt, List.map_cons, evL_cons, val_cons] at ih ⊢
    rw [ih, key _ (h m List.mem_cons_self)]
    ring

/-- The factor `riseC` as a natural number. -/
def riseN (W : WordData) (r : List ℕ) : ℕ := ((List.range W.loop.lines.length).map fun i =>
  (W.den.getD i 0 - 1 + 1).ascFactorial (r.getD i 0)).prod

theorem riseN_eq (W : WordData) (r : List ℕ) : (riseN W r : ℝ) = W.riseC r := by
  rw [riseN, riseC, ← Finset.prod_range fun i =>
    ((W.den.getD i 0 - 1 + r.getD i 0).factorial / (W.den.getD i 0 - 1).factorial : ℝ),
    Nat.cast_list_prod, List.map_map, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
    ← Nat.factorial_mul_ascFactorial]
  push_cast
  ring

/-- The labels at the momentum `s`. -/
def termsS (W : WordData) : List (Label × List (ℕ × ℕ × ℤ)) :=
  W.H.map fun t => (W.labelAt t.1, toPoly t.2)

/-- A list of labels at rest. -/
def termsR (W : WordData) (H : List (List ℕ × List ℕ × Sparse)) :
    List (Label × List (ℕ × ℕ × ℤ)) :=
  H.map fun t => (W.restLabel t, mulC (riseN W t.1) (toPoly t.2.2))

/-- The sum of a list of labels. -/
def total (T : List (Label × List (ℕ × ℕ × ℤ))) (d s : ℝ) (r : Bool) : ℝ :=
  (T.map fun t => evL t.2 d s * t.1.val d (if r then 0 else s)).sum

theorem total_append (T T' : List (Label × List (ℕ × ℕ × ℤ))) (d s : ℝ) (r : Bool) :
    total (T ++ T') d s r = total T d s r + total T' d s r := by simp [total]

/-- **The combination of a word** from the lists of its labels. -/
theorem comb_total {W : WordData} (h : W.shapeOK = true) (hR : W.restOK = true)
    (hl : W.loop.loops = 2 ∧ W.rest.loops = 2) (d s : ℝ) : W.comb.val d s =
      (total (termsS W) d s false - total (termsR W W.H₀) d s true -
        s / (2 * d) * total (termsR W W.H₁) d s true) / loopGamma d ^ 2 := by
  have h1 : ∀ t ∈ W.H, evL (toPoly t.2) d s = coefAt t.2 d s := fun t ht =>
    evL_toPoly (shape_H h ht).2.2 d s
  have h2 (H : List (List ℕ × List ℕ × Sparse)) (hH : ∀ t ∈ H, W.termOK t = true) : ∀ t ∈ H,
      evL (mulC (riseN W t.1) (toPoly t.2.2)) d s = W.restCoef t d := by
    intro t ht
    have h3 := hH t ht
    simp only [termOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h3
    have h4 : ∀ m ∈ t.2.2, ∀ i ∈ m.2, i = 10 := h3.1.2
    have h5 : coefAt t.2.2 d s = coefAt t.2.2 d 0 := by
      unfold coefAt
      exact val_congr fun m hm i hi => by simp [h4 m hm i hi]
    rw [evL_mulC, evL_toPoly fun m hm i hi => .inr (h4 m hm i hi), h5, restCoef, ← riseN_eq]
    push_cast
    ring
  simp only [restOK, Bool.and_eq_true, List.all_eq_true] at hR
  have e1 : total (termsS W) d s false =
      (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).val d s).sum := by
    simp only [total, termsS, List.map_map]
    exact congrArg _ (List.map_congr_left fun t ht => by simp [h1 t ht])
  have e2 (H : List (List ℕ × List ℕ × Sparse)) (hH : ∀ t ∈ H, W.termOK t = true) :
      total (termsR W H) d s true =
        (H.map fun t => W.restCoef t d * (W.restLabel t).val d 0).sum := by
    simp only [total, termsR, List.map_map]
    exact congrArg _ (List.map_congr_left fun t ht => by simp [h2 H hH t ht])
  rw [e1, e2 _ hR.1.2, e2 _ hR.2]
  have k1 (t) : (W.labelAt t).sector.loops = 2 := hl.1
  have k2 (t) : (W.restLabel t).sector.loops = 2 := hl.2
  simp only [comb, Comb.val, List.map_append, List.map_map, List.sum_append, Function.comp_def,
    Point.val, k1, k2, ite_true, Bool.false_eq_true, ite_false]
  rw [sub_eq_add_neg, sub_eq_add_neg, add_div, add_div, neg_div, neg_div, ← List.sum_map_mul_left]
  simp only [div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  · congr 1
    · exact congrArg _ (List.map_congr_left fun t _ => by ring)
    · rw [← neg_one_mul, ← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left fun t _ => by ring)
  · rw [← neg_one_mul, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun t _ => by ring)

end

end QED.FourLoop.QuenchedLoop.Num.TwoLoop
