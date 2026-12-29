/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussLinePower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# A finite check of the conditions of convergence for real powers of the lines

A certificate gives circuits, which are sets of lines with a weight. Each circuit lowers the power
of one of its lines by the weight, and the power of one electron on the mass shell may be raised.

* `Cert.ok`: the check in natural numbers, once for all sets of lines and for all choices;
* `bounds_of_ok`: **the conditions of convergence** `StrictBounds` for each choice.
-/

@[expose] public section

open Finset QED.DimReg.LineCone

namespace QED.FourLoop.Ends

noncomputable section

variable {L N m : ℕ}

/-- The number of the bits of `x`, for `x < 2 ^ n`. -/
def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + popc n (x / 2)

/-- The bits of a list of numbers of lines. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun i s => s ||| 2 ^ i) 0

/-- The entry `x` of a table packed with four bits for each entry. -/
def nib (R x : ℕ) : ℕ := (R >>> (4 * x)) % 16

/-- **The check of a table of ranks** for `N` lines: for each set of lines there is a base in the
list `bs` with at least as many lines in the set as the table says. -/
def rankOk (N : ℕ) (bs : List (List ℕ)) (R : ℕ) : Bool :=
  (List.range (2 ^ N)).all fun T => bs.any fun b => Nat.ble (nib R T)
    (popc N (Nat.land T (maskOf b)))

/-- A line in the check: its bit, its power times the denominator, and whether it is an electron
on the mass shell. -/
structure Ln where
  /-- The number of the line. -/
  i : ℕ
  /-- The power times the denominator. -/
  nu : ℕ
  /-- The line is an electron on the mass shell. -/
  el : Bool
  /-- The line is heavy. -/
  hv : Bool

/-- The data of the check. A circuit `(w, c)` lowers the power of one of the lines of the mask `c`
by `w / den`; the power of one electron of the mask `E` is raised by `up / den`. -/
structure Cert where
  /-- The common denominator. -/
  den : ℕ
  /-- The lines. -/
  ls : List Ln
  /-- The raise of one electron, or `0`. -/
  up : ℕ
  /-- The circuits with their weights. -/
  cs : List (ℕ × ℕ)

/-- The mask of the lines with a property. -/
def Cert.mask (c : Cert) (p : Ln → Bool) : ℕ := maskOf ((c.ls.filter p).map (·.i))

/-- The largest amount by which the circuits lower the sum of the powers of the set `T`. -/
def hits (T : ℕ) (cs : List (ℕ × ℕ)) : ℕ :=
  (cs.map fun c => bif Nat.beq (Nat.land T c.2) 0 then 0 else c.1).sum

/-- The least amount by which the circuits lower the sum of the powers of the set `T`, where photons
count twice. `P` is the mask of the photons. -/
def reds (T P : ℕ) (cs : List (ℕ × ℕ)) : ℕ :=
  (cs.map fun c => bif Nat.beq (Nat.land T c.2) c.2 then
    (bif Nat.beq (Nat.land P c.2) c.2 then 2 * c.1 else c.1) else 0).sum

/-- The condition for the set `T`, with the sum `lo` of the powers of its lines and the sum `hi` in
which photons count twice. -/
def Cert.leaf (c : Cert) (L R on hv el ph T lo hi : ℕ) : Bool :=
  Nat.beq T 0 || (Nat.blt (2 * c.den * (L - nib R (on - T)) + hits T c.cs) lo &&
    (!(Nat.beq (Nat.land T hv) 0) ||
      Nat.blt (hi + bif Nat.beq (Nat.land T el) 0 then 0 else c.up)
        (4 * c.den * nib R T + reds T ph c.cs)))

/-- All sets of lines. -/
def walk (f : ℕ → ℕ → ℕ → Bool) : List Ln → ℕ → ℕ → ℕ → Bool
  | [], T, lo, hi => f T lo hi
  | l :: ls, T, lo, hi => walk f ls T lo hi &&
      walk f ls (T + 2 ^ l.i) (lo + l.nu) (hi + bif l.el then l.nu else 2 * l.nu)

/-- **The check**, with the table `R` of the ranks. -/
def Cert.ok (c : Cert) (L R : ℕ) : Bool :=
  Nat.blt 0 c.den && (Nat.beq (nib R (c.mask fun _ => true)) L &&
    (c.ls.all (fun l => !(l.el && l.hv)) &&
    (c.cs.all (fun e => !(Nat.beq e.2 0) && Nat.beq (Nat.land e.2 (c.mask fun _ => true)) e.2) &&
      walk (c.leaf L R (c.mask fun _ => true) (c.mask (·.hv)) (c.mask (·.el))
        (c.mask fun l => !l.el)) c.ls 0 0 0)))

/-- The powers for a choice `f` of a line in each circuit and a choice `e` of the raised
electron. -/
def Cert.pow (c : Cert) (m : ℕ) (f : Fin c.cs.length → Fin m) (e : Option (Fin m))
    (i : Fin m) : ℝ :=
  (((c.ls.map (·.nu)).getD i 0 : ℕ) + (if e = some i then (c.up : ℝ) else 0) -
    ∑ j, if f j = i then ((c.cs.getD j (0, 0)).1 : ℝ) else 0) / c.den

variable {L N m : ℕ}

/-- The bits set by a list are precisely the numbers in the list. -/
private theorem testBit_maskOf (l : List ℕ) (i : ℕ) :
    (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    change (maskOf l ||| 2 ^ a).testBit i = true ↔ i ∈ a :: l
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

/-- Disjoint bit masks can be added without carries. -/
private theorem add_eq_or {x y : ℕ} (h : x &&& y = 0) : x + y = x ||| y := by
  let w := x + y + 1
  have hxy : x + y < 2 ^ w := (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  have hb : BitVec.ofNat w x &&& BitVec.ofNat w y = 0 := by
    rw [← BitVec.ofNat_and, h]
    rfl
  have he := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hb)
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_or] at he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxy] at he
  have hor : x ||| y < 2 ^ w := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    rw [Nat.testBit_or, Nat.testBit_lt_two_pow (show x < 2 ^ i by omega),
      Nat.testBit_lt_two_pow (show y < 2 ^ i by omega)]
    rfl
  simpa [Nat.mod_eq_of_lt hor] using he

/-- A list of distinct line numbers encodes the sum of its individual bits. -/
private theorem maskOf_eq_sum (l : List ℕ) (h : l.Nodup) :
    maskOf l = (l.map fun i => 2 ^ i).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    change maskOf l ||| 2 ^ a = 2 ^ a + (l.map fun i => 2 ^ i).sum
    rw [← ih hl, Nat.or_comm, add_eq_or]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : a = i
    · subst i
      have hz : (maskOf l).testBit a = false := by
        exact Bool.eq_false_iff.mpr fun h => ha ((testBit_maskOf _ _).mp h)
      simp [hz]
    · simp [Nat.testBit_two_pow_of_ne hi]

/-- The mask for a finite set of certificate indices. -/
private def lineMask (g : Fin m ↪ Fin N) (S : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, 2 ^ (g i : ℕ)

/-- A set mask has exactly the bits of its embedded indices. -/
private theorem testBit_lineMask (g : Fin m ↪ Fin N) (S : Finset (Fin m)) (k : ℕ) :
    (lineMask g S).testBit k = true ↔ ∃ i ∈ S, (g i : ℕ) = k := by
  classical
  let v : Fin m ↪ ℕ := g.trans ⟨Fin.val, Fin.val_injective⟩
  let l := S.toList.map v
  have hnd : l.Nodup := S.nodup_toList.map v.injective
  have hsum : lineMask g S = (l.map fun i => 2 ^ i).sum := by
    simp [lineMask, l, v, List.map_map, Function.comp_def]
  rw [hsum, ← maskOf_eq_sum l hnd, testBit_maskOf]
  simp [l, v, eq_comm]

/-- Testing the bit of a certificate line recovers membership in the original set. -/
private theorem testBit_lineMask_at (g : Fin m ↪ Fin N) (S : Finset (Fin m)) (i : Fin m) :
    (lineMask g S).testBit (g i) = true ↔ i ∈ S := by
  rw [testBit_lineMask]
  constructor
  · rintro ⟨j, hj, hji⟩
    have e := g.injective (Fin.val_injective hji)
    simpa [e] using hj
  · exact fun hi => ⟨i, hi, rfl⟩

/-- Subtraction from the full certificate mask encodes the complement. -/
private theorem lineMask_compl (g : Fin m ↪ Fin N) (S : Finset (Fin m)) :
    lineMask g univ - lineMask g S = lineMask g Sᶜ := by
  have h := Finset.sum_add_sum_compl S (fun i => 2 ^ (g i : ℕ))
  unfold lineMask
  omega

/-- The population count is the number of set bits in the indicated width. -/
private theorem popc_eq_card (n x : ℕ) :
    popc n x = (univ.filter fun i : Fin n => x.testBit i = true).card := by
  induction n generalizing x with
  | zero => simp [popc]
  | succ n ih =>
    rw [popc, ih, Fin.card_filter_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    have h := Nat.mod_lt x (by decide : 0 < 2)
    by_cases hb : x % 2 = 1 <;> simp [Nat.testBit_zero, hb] <;> omega

/-- A basis tuple is indexed without repetition. -/
private theorem base_injective {u : Fin N → Fin L → ℝ} {q : Fin L → Fin N}
    (hq : IsBase u q) : Function.Injective q := by
  have hi : LinearIndependent ℝ (u ∘ q) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun k => u (q k)) hq
  exact hi.injective.of_comp

/-- The table checks a basis count for any mask of width N. -/
private theorem rank_witness {u : Fin N → Fin L → ℝ} {bs : List (List ℕ)} {R X : ℕ}
    (hbs : ∀ b ∈ bs, ∃ q : Fin L → Fin N, IsBase u q ∧ b = List.ofFn fun k => (q k : ℕ))
    (hr : rankOk N bs R = true) (hX : X < 2 ^ N) :
    ∃ q : Fin L → Fin N, IsBase u q ∧
      nib R X ≤ cnt q (univ.filter fun i => X.testBit i = true) := by
  obtain ⟨b, hb, hcount⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hr X (List.mem_range.mpr hX))
  obtain ⟨q, hq, rfl⟩ := hbs b hb
  refine ⟨q, hq, ?_⟩
  apply (Nat.ble_eq.mp hcount).trans_eq
  rw [popc_eq_card, cnt]
  symm
  refine Finset.card_bij (fun k _ => q k) ?_ (fun _ _ _ _ h => base_injective hq h) ?_
  · intro k hk
    have hbit : (maskOf (List.ofFn fun k => (q k : ℕ))).testBit (q k) = true :=
      (testBit_maskOf _ _).2 (List.mem_ofFn.mpr ⟨k, rfl⟩)
    have hx : X.testBit (q k) = true := (mem_filter.mp (mem_filter.mp hk).2).2
    simp [Nat.testBit_and, hbit, hx]
  · intro i hi
    have hbit : (X &&& maskOf (List.ofFn fun k => (q k : ℕ))).testBit i = true :=
      (mem_filter.mp hi).2
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskOf, List.mem_ofFn] at hbit
    obtain ⟨hx, k, hk⟩ := hbit
    have hki : q k = i := Fin.val_injective hk
    exact ⟨k, by simp [hki, hx], hki⟩

/-- The bits of a certificate set give a table witness for its image. -/
private theorem rank_line_witness {u : Fin N → Fin L → ℝ} {bs : List (List ℕ)} {R : ℕ}
    (hbs : ∀ b ∈ bs, ∃ q : Fin L → Fin N, IsBase u q ∧ b = List.ofFn fun k => (q k : ℕ))
    (hr : rankOk N bs R = true) (g : Fin m ↪ Fin N) (S : Finset (Fin m)) :
    ∃ q : Fin L → Fin N, IsBase u q ∧ nib R (lineMask g S) ≤ cnt q (S.map g) := by
  have hX : lineMask g S < 2 ^ N := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨i, _, rfl⟩ := (testBit_lineMask g S k).mp h
    exact (g i).isLt.not_ge hk
  have he : univ.filter (fun i : Fin N => (lineMask g S).testBit i = true) = S.map g := by
    ext i
    simp [testBit_lineMask, Finset.mem_map, ← Fin.ext_iff]
  simpa only [he] using rank_witness hbs hr hX

/-- A basis tuple contained in the certificate can be indexed by its local line numbers. -/
private theorem local_base {u : Fin N → Fin L → ℝ} {g : Fin m ↪ Fin N}
    {q : Fin L → Fin N} (hq : IsBase u q) (hcount : L ≤ cnt q (univ.map g)) :
    ∃ b, IsBase (u ∘ g) b := by
  have hc : (univ.filter fun k => q k ∈ univ.map g).card = (univ : Finset (Fin L)).card := by
    refine le_antisymm (card_filter_le _ _) ?_
    simpa [cnt] using hcount
  have hr (k : Fin L) : ∃ i : Fin m, g i = q k := by
    simpa [Finset.mem_map] using (card_filter_eq_iff.mp hc k (mem_univ k))
  choose b hb using hr
  refine ⟨b, ?_⟩
  unfold IsBase at hq ⊢
  simpa only [Function.comp_apply, hb] using hq

/-- Extend the selected entries of a global basis using the local spanning family. -/
private theorem extend_base {u : Fin N → Fin L → ℝ} {g : Fin m ↪ Fin N}
    {q : Fin L → Fin N} (hq : IsBase u q) {b₀ : Fin L → Fin m}
    (hb₀ : IsBase (u ∘ g) b₀) (S : Finset (Fin m)) :
    ∃ b, IsBase (u ∘ g) b ∧ cnt q (S.map g) ≤ cnt b S := by
  classical
  let t := Set.range q ∩ (↑(S.map g) : Set (Fin N))
  have hq' : LinearIndependent ℝ (u ∘ q) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun k => u (q k)) hq
  have ht : LinearIndepOn ℝ u t :=
    ((linearIndepOn_range_iff (base_injective hq) u).2 hq').mono Set.inter_subset_left
  have hsub : t ⊆ Set.range g := by
    intro i hi
    obtain ⟨j, _, hj⟩ := mem_map.mp hi.2
    exact ⟨j, hj⟩
  let s := ht.extend hsub
  have hs : LinearIndepOn ℝ u s := ht.linearIndepOn_extend hsub
  have hspan : Submodule.span ℝ (u '' s) = ⊤ := by
    rw [ht.span_image_extend_eq_span_image hsub]
    apply top_unique
    have hb₀' : LinearIndependent ℝ (u ∘ g ∘ b₀) :=
      Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun k => u (g (b₀ k))) hb₀
    rw [← hb₀'.span_eq_top_of_card_eq_finrank' (by simp)]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨g (b₀ k), ⟨b₀ k, rfl⟩, rfl⟩
  have hrange : Set.range (fun i : s => u i.val) = u '' s := by
    ext v
    exact ⟨fun ⟨i, hv⟩ => ⟨i.val, i.prop, hv⟩,
      fun ⟨i, hi, hv⟩ => ⟨⟨i, hi⟩, hv⟩⟩
  have hcard : Fintype.card s = L := by
    rw [← finrank_span_eq_card (show LinearIndependent ℝ (fun i : s => u i.val) from hs),
      hrange, hspan, finrank_top, Module.finrank_pi, Fintype.card_fin]
  let a : Fin L ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hmem (k : Fin L) : ∃ i : Fin m, g i = (a k).val :=
    ht.extend_subset hsub (a k).prop
  choose b hb using hmem
  have hli : LinearIndependent ℝ (fun k => u (g (b k))) := by
    simp only [hb]
    exact (show LinearIndependent ℝ (fun i : s => u i.val) from hs).comp a a.injective
  have hbase : IsBase (u ∘ g) b := by
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hli))
  let D := (S.map g).filter fun i => i ∈ Set.range q
  have hcnt : cnt q (S.map g) = cnt q D := by
    unfold cnt
    congr 1
    ext k
    simp [D]
  refine ⟨b, hbase, ?_⟩
  rw [hcnt]
  apply hq.cnt_le (b := g ∘ b)
  intro i hi
  obtain ⟨hiS, hiq⟩ := mem_filter.mp hi
  have his : i ∈ s := ht.subset_extend hsub ⟨hiq, hiS⟩
  let k := a.symm ⟨i, his⟩
  have hki : g (b k) = i := by simp [hb, k]
  refine Submodule.subset_span ⟨k, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · apply (mem_map' g).mp
    rwa [hki]
  · exact congrArg u hki

/-- The natural multiplicity in the upper bound. -/
private def lineFactor (l : Ln) : ℕ := bif l.el then 1 else 2

/-- The walk checks every sublist at the accumulators obtained by selecting its entries. -/
private theorem walk_sublist {F : ℕ → ℕ → ℕ → Bool} {s ls : List Ln}
    (hsub : List.Sublist s ls) (T lo hi : ℕ) (hw : walk F ls T lo hi = true) :
    F (T + (s.map fun l => 2 ^ l.i).sum)
      (lo + (s.map Ln.nu).sum) (hi + (s.map fun l => lineFactor l * l.nu).sum) = true := by
  induction hsub generalizing T lo hi with
  | slnil => simpa [walk] using hw
  | cons a h ih => exact ih T lo hi (Bool.and_eq_true_iff.mp hw).1
  | cons_cons a h ih =>
    have ha : (bif a.el then a.nu else 2 * a.nu) = lineFactor a * a.nu := by
      cases ha : a.el <;> simp [lineFactor, ha]
    have hw' := (Bool.and_eq_true_iff.mp hw).2
    rw [ha] at hw'
    simpa [Nat.add_assoc] using ih _ _ _ hw'

/-- A filtered list sum is the sum of the terms whose predicate holds. -/
private theorem sum_list_filter {α : Type*} (l : List α) (p : α → Bool) (v : α → ℕ) :
    ((l.filter p).map v).sum = (l.map fun a => bif p a then v a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih]

/-- Summing a filtered list of indexed entries amounts to summing over their indices. -/
private theorem sum_filter_indices {α : Type*} (a : Fin m → α)
    (p : α → Bool) (v : α → ℕ) :
    (((List.ofFn a).filter p).map v).sum =
      ∑ i ∈ univ.filter (fun i => p (a i) = true), v (a i) := by
  rw [sum_list_filter, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases hp : p (a i) <;> simp [hp]

/-- The list indices are exactly the local line indices. -/
private theorem cert_length {c : Cert} {g : Fin m ↪ Fin N}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) : c.ls.length = m := by
  simpa using congrArg List.length h

/-- A line at a local index, with a default for the list operation. -/
private def lineAt (c : Cert) (i : Fin m) : Ln := c.ls.getD i ⟨0, 0, false, false⟩

/-- Reindex the certificate line list by its local indices. -/
private theorem cert_ofFn {c : Cert} (h : c.ls.length = m) :
    c.ls = List.ofFn (lineAt c : Fin m → Ln) := by
  apply List.ext_getElem (by simp [h])
  intro j hj hj'
  rw [List.getElem_ofFn]
  exact (List.getD_eq_getElem _ _ hj).symm

/-- Under the length check, projections commute with local line lookup. -/
private theorem lineAt_map {α : Type*} {c : Cert} (h : c.ls.length = m)
    (p : Ln → α) (d : α) (i : Fin m) : (c.ls.map p).getD i d = p (lineAt c i) := by
  have hi : (i : ℕ) < c.ls.length := h ▸ i.isLt
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, lineAt,
    List.getD_eq_getElem _ _ hi]

/-- The line number at a local index is given by the embedding. -/
private theorem lineAt_id {c : Cert} {g : Fin m ↪ Fin N}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) (i : Fin m) :
    (lineAt c i).i = (g i : ℕ) := by
  rw [← lineAt_map (cert_length h) Ln.i 0 i, h, List.getD_eq_getElem _ _ (by simp)]
  simp

/-- A certificate property mask encodes the local indices with that property. -/
private theorem cert_mask_eq {c : Cert} {g : Fin m ↪ Fin N}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) (p : Ln → Bool) :
    c.mask p = lineMask g (univ.filter fun i => p (lineAt c i) = true) := by
  have hnd : (c.ls.map Ln.i).Nodup := by
    rw [h]
    exact List.nodup_ofFn_ofInjective (Fin.val_injective.comp g.injective)
  unfold Cert.mask
  rw [maskOf_eq_sum _ (hnd.sublist (List.filter_sublist.map _)), List.map_map]
  calc
    _ = ∑ i ∈ univ.filter (fun i => p (lineAt c i) = true), 2 ^ (lineAt c i).i := by
      have hs := sum_filter_indices (lineAt c : Fin m → Ln) p (fun l => 2 ^ l.i)
      rwa [← cert_ofFn (cert_length h)] at hs
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [lineAt_id h]

/-- The complete certificate mask uses every local index. -/
private theorem cert_mask_all {c : Cert} {g : Fin m ↪ Fin N}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) :
    c.mask (fun _ => true) = lineMask g univ := by
  simpa using cert_mask_eq h (fun _ => true)

/-- The unadjusted numerator of a line power. -/
private def nominal (c : Cert) (i : Fin m) : ℕ := (c.ls.map Ln.nu).getD i 0

/-- A photon has weight two and an on-shell electron has weight one. -/
private def weight (c : Cert) (i : Fin m) : ℕ :=
  bif (c.ls.map Ln.el).getD i false then 1 else 2

/-- The walk checks the leaf with the mask and the nominal sums of any local set. -/
private theorem walk_set {F : ℕ → ℕ → ℕ → Bool} {c : Cert} {g : Fin m ↪ Fin N}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ))
    (hw : walk F c.ls 0 0 0 = true) (S : Finset (Fin m)) :
    F (lineMask g S) (∑ i ∈ S, nominal c i) (∑ i ∈ S, weight c i * nominal c i) = true := by
  let p : Ln → Bool := fun l => (lineMask g S).testBit l.i
  have hp : univ.filter (fun i => p (lineAt c i) = true) = S := by
    ext i
    simp [p, lineAt_id h, testBit_lineMask_at]
  have hs (v : Ln → ℕ) : ((c.ls.filter p).map v).sum = ∑ i ∈ S, v (lineAt c i) := by
    rw [← hp]
    conv_lhs => rw [cert_ofFn (cert_length h)]
    exact sum_filter_indices _ _ _
  have hv := walk_sublist (s := c.ls.filter p) List.filter_sublist 0 0 0 hw
  simp only [zero_add, hs, lineAt_id h] at hv
  simpa only [lineMask, nominal, weight, lineFactor, lineAt_map (cert_length h)] using hv

/-- The bit of an individual line in a property mask is its property flag. -/
private theorem cert_mask_bit {c : Cert} {g : Fin m ↪ Fin N}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) (p : Ln → Bool) (i : Fin m) :
    (c.mask p).testBit (g i) = true ↔ p (lineAt c i) = true := by
  rw [cert_mask_eq h p, testBit_lineMask_at]
  simp

/-- A common set bit forces the intersection mask to be nonzero. -/
private theorem land_ne_zero {X Y k : ℕ}
    (hx : X.testBit k = true) (hy : Y.testBit k = true) : Nat.land X Y ≠ 0 := by
  intro h
  have hb := congrArg (fun n : ℕ => n.testBit k) h
  simp [Nat.testBit_and, hx, hy] at hb

/-- If all bits of a mask lie in a second mask, so does any selected bit. -/
private theorem bit_of_land_eq {X Y k : ℕ}
    (h : Nat.land X Y = Y) (hy : Y.testBit k = true) : X.testBit k = true := by
  have hb := congrArg (fun n : ℕ => n.testBit k) h
  simpa [Nat.testBit_and, hy] using hb

/-- The certificate check supplies a positive denominator, a full rank, and the walk. -/
private theorem ok_parts {c : Cert} {L R : ℕ} (h : c.ok L R = true) :
    0 < c.den ∧ nib R (c.mask fun _ => true) = L ∧
      (∀ l ∈ c.ls, !(l.el && l.hv) = true) ∧
      walk (c.leaf L R (c.mask fun _ => true) (c.mask Ln.hv) (c.mask Ln.el)
        (c.mask fun l => !l.el)) c.ls 0 0 0 = true := by
  simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  exact ⟨h.1, h.2.1, List.all_eq_true.mp h.2.2.1, h.2.2.2.2⟩

/-- The leaf gives the two integer inequalities on a nonempty local set. -/
private theorem leaf_bounds {c : Cert} {g : Fin m ↪ Fin N} {L R : ℕ}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) (hok : c.ok L R = true)
    {S : Finset (Fin m)} (hne : S.Nonempty) :
    let T := lineMask g S
    (2 * c.den * (L - nib R (lineMask g Sᶜ)) + hits T c.cs < ∑ i ∈ S, nominal c i) ∧
    (Nat.land T (c.mask Ln.hv) = 0 →
      (∑ i ∈ S, weight c i * nominal c i) +
        (bif Nat.beq (Nat.land T (c.mask Ln.el)) 0 then 0 else c.up) <
      4 * c.den * nib R T + reds T (c.mask fun l => !l.el) c.cs) := by
  dsimp only
  have hnz : lineMask g S ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    have hb := (testBit_lineMask_at g S i).2 hi
    intro hz
    simp [hz] at hb
  have hp := walk_set h (ok_parts hok).2.2.2 S
  simp only [Cert.leaf, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq,
    hnz, false_or] at hp
  rw [cert_mask_all h, lineMask_compl] at hp
  refine ⟨hp.1, fun hz => hp.2.resolve_left ?_⟩
  simp only [hz, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, not_false_eq_true]

/-- The circuit selected at a valid index. -/
private def circuit (c : Cert) (j : Fin c.cs.length) : ℕ × ℕ := c.cs.getD j (0, 0)

/-- The total weighted increase contributed by the optional raised electron. -/
private def raised (c : Cert) (w : Fin m → ℕ) (S : Finset (Fin m))
    (e : Option (Fin m)) : ℕ :=
  match e with
  | none => 0
  | some i => if i ∈ S then w i * c.up else 0

/-- The total weighted decrease contributed by the chosen circuits. -/
private def lowered (c : Cert) (w : Fin m → ℕ) (S : Finset (Fin m))
    (f : Fin c.cs.length → Fin m) : ℕ :=
  ∑ j, if f j ∈ S then w (f j) * (circuit c j).1 else 0

/-- The increase is gathered into the contribution of the one chosen index. -/
private theorem sum_raise (c : Cert) (w : Fin m → ℕ) (S : Finset (Fin m))
    (e : Option (Fin m)) :
    (∑ i ∈ S, (w i : ℝ) * (if e = some i then (c.up : ℝ) else 0)) = raised c w S e := by
  cases e with
  | none => simp [raised]
  | some i => by_cases hi : i ∈ S <;> simp [raised, Finset.sum_ite_eq, hi]

/-- Switching the order of summation gathers each circuit at its chosen index. -/
private theorem sum_lower (c : Cert) (w : Fin m → ℕ) (S : Finset (Fin m))
    (f : Fin c.cs.length → Fin m) :
    (∑ i ∈ S, (w i : ℝ) * ∑ j, if f j = i then ((circuit c j).1 : ℝ) else 0) =
      lowered c w S f := by
  simp only [Finset.mul_sum, lowered, Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : f j ∈ S <;> simp [Finset.sum_ite_eq, hi]

/-- Clearing the denominator makes the weighted power sum a signed sum of numerators. -/
private theorem sum_pow_mul_den (c : Cert) (hd : 0 < c.den) (w : Fin m → ℕ)
    (S : Finset (Fin m)) (f : Fin c.cs.length → Fin m) (e : Option (Fin m)) :
    (∑ i ∈ S, (w i : ℝ) * c.pow m f e i) * c.den =
      ((∑ i ∈ S, w i * nominal c i : ℕ) : ℝ) + raised c w S e - lowered c w S f := by
  calc
    _ = ∑ i ∈ S, (w i : ℝ) * ((nominal c i : ℝ) +
        (if e = some i then (c.up : ℝ) else 0) -
        ∑ j, if f j = i then ((circuit c j).1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold Cert.pow nominal circuit
      rw [mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
    _ = _ := by
      rw [← sum_raise c w S e, ← sum_lower c w S f]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Nat.cast_sum, Nat.cast_mul]

/-- A list sum over circuits can use the same indexing as the chosen lines. -/
private theorem sum_circuits (c : Cert) (F : ℕ × ℕ → ℕ) :
    (c.cs.map F).sum = ∑ j : Fin c.cs.length, F (circuit c j) := by
  conv_lhs => rw [← List.ofFn_getElem (xs := c.cs)]
  simp [circuit]

/-- A failed natural-number equality test has Boolean value false. -/
private theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hb => h (Nat.eq_of_beq_eq_true hb)

/-- Each circuit's unweighted decrease is bounded above by its hit allowance. -/
private theorem lowered_le_hits {c : Cert} {g : Fin m ↪ Fin N} {f : Fin c.cs.length → Fin m}
    (hf : ∀ j, (circuit c j).2.testBit (g (f j)) = true) (S : Finset (Fin m)) :
    lowered c (fun _ => 1) S f ≤ hits (lineMask g S) c.cs := by
  unfold lowered hits
  rw [sum_circuits]
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : f j ∈ S
  · have hz := land_ne_zero ((testBit_lineMask_at g S (f j)).2 hi) (hf j)
    rw [ite_eq_left hi, one_mul, nat_beq_false hz, Bool.cond_false]
  · simp [hi]

/-- Each circuit's weighted decrease is bounded below by its guaranteed reduction. -/
private theorem reds_le_lowered {c : Cert} {g : Fin m ↪ Fin N} {f : Fin c.cs.length → Fin m}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ))
    (hf : ∀ j, (circuit c j).2.testBit (g (f j)) = true) (S : Finset (Fin m)) :
    reds (lineMask g S) (c.mask fun l => !l.el) c.cs ≤ lowered c (weight c) S f := by
  unfold reds lowered
  rw [sum_circuits]
  apply Finset.sum_le_sum
  intro j _
  by_cases ht : Nat.land (lineMask g S) (circuit c j).2 = (circuit c j).2
  · have hi := (testBit_lineMask_at g S (f j)).1 (bit_of_land_eq ht (hf j))
    simp only [ht, Nat.beq_refl, Bool.cond_true, hi, ite_true]
    by_cases hp : Nat.land (c.mask fun l => !l.el) (circuit c j).2 = (circuit c j).2
    · have hb := (cert_mask_bit h (fun l => !l.el) (f j)).1 (bit_of_land_eq hp (hf j))
      have hz : (lineAt c (f j)).el = false := by simpa using hb
      rw [hp, Nat.beq_refl, Bool.cond_true, weight, lineAt_map (cert_length h), hz,
        Bool.cond_false]
    · have hw : 1 ≤ weight c (f j) := by
        unfold weight
        cases (c.ls.map Ln.el).getD (f j) false <;> decide
      rw [nat_beq_false hp, Bool.cond_false]
      simpa using Nat.mul_le_mul_right (circuit c j).1 hw
  · rw [nat_beq_false ht, Bool.cond_false]
    exact Nat.zero_le _

/-- A selected electron contributes at most the upper leaf's raise allowance. -/
private theorem raised_le_allowance {c : Cert} {g : Fin m ↪ Fin N} {e : Option (Fin m)}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ))
    (he : ∀ i, e = some i → (c.ls.map Ln.el).getD i false = true) (S : Finset (Fin m)) :
    raised c (weight c) S e ≤
      (bif Nat.beq (Nat.land (lineMask g S) (c.mask Ln.el)) 0 then 0 else c.up) := by
  cases e with
  | none => simp [raised]
  | some i =>
    by_cases hi : i ∈ S
    · have hel := he i rfl
      have hb := (cert_mask_bit h Ln.el i).2 (by rwa [← lineAt_map (cert_length h) Ln.el false])
      have hz := land_ne_zero ((testBit_lineMask_at g S i).2 hi) hb
      rw [raised, ite_eq_left hi, weight, hel, Bool.cond_true, one_mul,
        nat_beq_false hz, Bool.cond_false]
    · simp [raised, hi]

/-- Electron flags exclude heavy flags at every index of a checked certificate. -/
private theorem electron_not_heavy {c : Cert} {g : Fin m ↪ Fin N} {L R : ℕ}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) (hok : c.ok L R = true)
    {Hv El : Fin m → Prop}
    (hh : ∀ i : Fin m, (c.ls.map Ln.hv).getD i false = true ↔ Hv i)
    (he : ∀ i : Fin m, (c.ls.map Ln.el).getD i false = true ↔ El i)
    {i : Fin m} (hi : El i) : ¬ Hv i := by
  intro hh'
  have hmem : lineAt c i ∈ c.ls := by
    rw [cert_ofFn (cert_length h)]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hh'' := (hh i).2 hh'
  have he' := (he i).2 hi
  rw [lineAt_map (cert_length h)] at hh'' he'
  have hboth := (ok_parts hok).2.2.1 (lineAt c i) hmem
  simp [hh'', he'] at hboth

/-- A set with no heavy indices has zero intersection with the heavy mask. -/
private theorem land_heavy_eq_zero {c : Cert} {g : Fin m ↪ Fin N}
    (h : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) {Hv : Fin m → Prop}
    (hh : ∀ i : Fin m, (c.ls.map Ln.hv).getD i false = true ↔ Hv i)
    {S : Finset (Fin m)} (hS : ∀ i ∈ S, ¬ Hv i) :
    Nat.land (lineMask g S) (c.mask Ln.hv) = 0 := by
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hn
  change (lineMask g S &&& c.mask Ln.hv).testBit k = true at hk
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  obtain ⟨i, hi, hik⟩ := (testBit_lineMask g S k).1 hk.1
  apply hS i hi
  apply (hh i).1
  rw [lineAt_map (cert_length h)]
  apply (cert_mask_bit h Ln.hv i).1
  simpa only [hik] using hk.2

/-- The weighted sum on the union splits into photon and electron contributions. -/
private theorem weighted_union {c : Cert} {El : Fin m → Prop}
    (he : ∀ i : Fin m, (c.ls.map Ln.el).getD i false = true ↔ El i)
    (A E : Finset (Fin m)) (hA : ∀ i ∈ A, ¬ El i) (hE : ∀ i ∈ E, El i)
    (ν : Fin m → ℝ) :
    (∑ i ∈ A ∪ E, (weight c i : ℝ) * ν i) =
      2 * (∑ i ∈ A, ν i) + ∑ i ∈ E, ν i := by
  have hd : Disjoint A E := disjoint_left.mpr fun i hiA hiE => hA i hiA (hE i hiE)
  rw [sum_union hd, mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hf := Bool.eq_false_iff.mpr fun ht => hA i hi ((he i).1 ht)
    rw [weight, hf, Bool.cond_false]
    norm_num
  · apply Finset.sum_congr rfl
    intro i hi
    rw [weight, (he i).2 (hE i hi), Bool.cond_true, Nat.cast_one, one_mul]

/-- The lower leaf inequality persists for the chosen real powers. -/
private theorem lower_power {c : Cert} {g : Fin m ↪ Fin N} {r : ℕ}
    {f : Fin c.cs.length → Fin m} {e : Option (Fin m)} (hd : 0 < c.den)
    (hf : ∀ j, (circuit c j).2.testBit (g (f j)) = true) (S : Finset (Fin m))
    (h : 2 * c.den * r + hits (lineMask g S) c.cs < ∑ i ∈ S, nominal c i) :
    (r : ℝ) * 2 < ∑ i ∈ S, c.pow m f e i := by
  have hd' : (0 : ℝ) < c.den := by exact_mod_cast hd
  have hlo : (2 : ℝ) * c.den * r + hits (lineMask g S) c.cs <
      ((∑ i ∈ S, nominal c i : ℕ) : ℝ) := by exact_mod_cast h
  have hred : (lowered c (fun _ => 1) S f : ℝ) ≤ hits (lineMask g S) c.cs := by
    exact_mod_cast lowered_le_hits hf S
  have hup : 0 ≤ (raised c (fun _ => 1) S e : ℝ) := Nat.cast_nonneg _
  have hs := sum_pow_mul_den c hd (fun _ => 1) S f e
  simp only [one_mul, Nat.cast_one] at hs
  apply (mul_lt_mul_iff_left₀ hd').mp
  rw [hs]
  linarith

/-- The upper leaf inequality persists for the chosen weighted real powers. -/
private theorem upper_power {c : Cert} {g : Fin m ↪ Fin N} {r : ℕ}
    {f : Fin c.cs.length → Fin m} {e : Option (Fin m)}
    (hids : c.ls.map Ln.i = List.ofFn fun i => (g i : ℕ)) (hd : 0 < c.den)
    (hf : ∀ j, (circuit c j).2.testBit (g (f j)) = true)
    (he : ∀ i, e = some i → (c.ls.map Ln.el).getD i false = true) (S : Finset (Fin m))
    (h : (∑ i ∈ S, weight c i * nominal c i) +
        (bif Nat.beq (Nat.land (lineMask g S) (c.mask Ln.el)) 0 then 0 else c.up) <
      4 * c.den * r + reds (lineMask g S) (c.mask fun l => !l.el) c.cs) :
    (∑ i ∈ S, (weight c i : ℝ) * c.pow m f e i) < 2 * (r : ℝ) * 2 := by
  let up := bif Nat.beq (Nat.land (lineMask g S) (c.mask Ln.el)) 0 then 0 else c.up
  let red := reds (lineMask g S) (c.mask fun l => !l.el) c.cs
  have hd' : (0 : ℝ) < c.den := by exact_mod_cast hd
  have hhi : ((∑ i ∈ S, weight c i * nominal c i : ℕ) : ℝ) + up <
      (4 : ℝ) * c.den * r + red := by exact_mod_cast h
  have hred : (red : ℝ) ≤ lowered c (weight c) S f := by
    exact_mod_cast reds_le_lowered hids hf S
  have hup : (raised c (weight c) S e : ℝ) ≤ up := by
    exact_mod_cast raised_le_allowance hids he S
  apply (mul_lt_mul_iff_left₀ hd').mp
  rw [sum_pow_mul_den c hd]
  linarith

/-- Every entry of a basis lies on exactly one side of the local partition. -/
private theorem cnt_add_compl (b : Fin L → Fin m) (S : Finset (Fin m)) :
    cnt b S + cnt b Sᶜ = L := by
  simpa [cnt] using
    (Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin L))) (fun k => b k ∈ S))

/-- The check gives the conditions of convergence for the dimension `4`, for each choice.
`u` are the vectors of `N` lines, `bs` is a list of bases, and `g i` is the line of number `i` in
the certificate. -/
theorem bounds_of_ok :
  ∀ (L N m : ℕ) (u : Fin N → Fin L → ℝ) (bs : List (List ℕ)) (R : ℕ) (c : Cert)
    (g : Fin m ↪ Fin N) (Hv El : Fin m → Prop),
    (∀ b ∈ bs, ∃ q : Fin L → Fin N, IsBase u q ∧ b = List.ofFn fun k => (q k : ℕ)) →
    rankOk N bs R = true → c.ok L R = true → c.ls.map (·.i) = List.ofFn (fun i => (g i : ℕ)) →
    (∀ i : Fin m, (c.ls.map (·.hv)).getD i false = true ↔ Hv i) →
    (∀ i : Fin m, (c.ls.map (·.el)).getD i false = true ↔ El i) →
    ∀ (f : Fin c.cs.length → Fin m) (e : Option (Fin m)),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (g (f j)) = true) →
      (∀ i, e = some i → El i) →
      (∃ b, IsBase (u ∘ g) b) ∧ StrictBounds (u ∘ g) Hv El (c.pow m f e) 2
 := by
  intro L N m u bs R c g Hv El hbs hr hok hids hHv hEl f e hf he
  classical
  obtain ⟨hd, ha, -, -⟩ := ok_parts hok
  rw [cert_mask_all hids] at ha
  obtain ⟨q₀, hq₀, hc₀⟩ := rank_line_witness hbs hr g univ
  rw [ha] at hc₀
  obtain ⟨b₀, hb₀⟩ := local_base hq₀ hc₀
  have local_rank (S : Finset (Fin m)) :
      ∃ b, IsBase (u ∘ g) b ∧ nib R (lineMask g S) ≤ cnt b S := by
    obtain ⟨q, hq, hcnt⟩ := rank_line_witness hbs hr g S
    obtain ⟨b, hb, hle⟩ := extend_base hq hb₀ S
    exact ⟨b, hb, hcnt.trans hle⟩
  refine ⟨⟨b₀, hb₀⟩, StrictBounds.of_bases (by norm_num) ?_ ?_⟩
  · intro S hS
    obtain ⟨b, hb, hcnt⟩ := local_rank Sᶜ
    have hpart := cnt_add_compl b S
    have hle : cnt b S ≤ L - nib R (lineMask g Sᶜ) := by omega
    have hle' : (cnt b S : ℝ) ≤ (↑(L - nib R (lineMask g Sᶜ)) : ℝ) := by
      exact_mod_cast hle
    exact ⟨b, hb, (mul_le_mul_of_nonneg_right hle' (by norm_num)).trans_lt
      (lower_power hd hf S (leaf_bounds hids hok hS).1)⟩
  · intro A E hne hA hE
    let S := A ∪ E
    have hH (i : Fin m) (hi : i ∈ S) : ¬ Hv i := by
      rcases mem_union.mp hi with hi | hi
      · exact (hA i hi).1
      · exact electron_not_heavy hids hok hHv hEl (hE i hi)
    have hleaf := (leaf_bounds hids hok hne).2 (land_heavy_eq_zero hids hHv hH)
    have hraise (i : Fin m) (hi : e = some i) := (hEl i).2 (he i hi)
    obtain ⟨b, hb, hcnt⟩ := local_rank S
    have hcnt' : (nib R (lineMask g S) : ℝ) ≤ cnt b S := by exact_mod_cast hcnt
    refine ⟨b, hb, ?_⟩
    rw [← weighted_union hEl A E (fun i hi => (hA i hi).2) hE]
    exact (upper_power hids hd hf hraise S hleaf).trans_le (by gcongr)

end

end QED.FourLoop.Ends

end
