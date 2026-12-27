/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleClass

/-!
# Fast checks of the members and the labels of a class

The exponents of a sector and the powers of a label are numbers in base `16`. `memberK` compares
the exponents on a face with those of a class through a search tree, and `labelK` looks up the
order of a label in a table with one entry for each different label of the class. `codesOk` and
`sectorOk` are the finite conditions on the data of a class and of a sector.
-/

@[expose] public section

open QED.DimReg.LineCont QED.DimReg.Sector Filter Topology Asymptotics
open QED.DimReg.LineCont.Pack
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx digit digit_eq force dgt_zero dgt_succ)

namespace QED.DimReg.GaussCert

/-! ### Numbers for lists of digits -/

/-- The digits of `x` at the places `gl`, minus `a`, as one number. -/
noncomputable def codeG (a x : ℕ) (gl : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun c _ ih => Nat.add (Nat.sub (digit x c) a) (Nat.mul (nat_lit 16) ih)) gl

theorem codeG_eq (a x : ℕ) (gl : List ℕ) :
    codeG a x gl = enc (gl.map fun c => dgt x c - a) := by
  induction gl with
  | nil => rfl
  | cons c gl ih =>
    rw [List.map_cons, enc, ← ih, ← digit_eq]
    rfl

theorem enc_mod (l : List ℕ) : enc l % 15 = l.sum % 15 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [enc, List.sum_cons]; omega

theorem enc_append (l : List ℕ) (r : ℕ) : enc (l ++ [r]) = enc l + 16 ^ l.length * r := by
  induction l with
  | nil => simp [enc]
  | cons a l ih => rw [List.cons_append, enc, ih, enc, List.length_cons, pow_succ]; ring

theorem enc_inj : ∀ {l m : List ℕ}, l.length = m.length → (∀ d ∈ l, d < 16) →
    (∀ d ∈ m, d < 16) → enc l = enc m → l = m
  | [], [], _, _, _, _ => rfl
  | a :: l, b :: m, h, h1, h2, h3 => by
    have h4 := h1 a List.mem_cons_self
    have h5 := h2 b List.mem_cons_self
    rw [enc, enc] at h3
    have h6 : a = b := by omega
    have h7 : l = m := enc_inj (by simpa using h) (fun d hd => h1 d (List.mem_cons_of_mem _ hd))
      (fun d hd => h2 d (List.mem_cons_of_mem _ hd)) (by omega)
    rw [h6, h7]

theorem dgt_enc_add : ∀ (l : List ℕ) (r j : ℕ), (∀ d ∈ l, d < 16) → j < l.length →
    dgt (enc l + 16 ^ l.length * r) j = l.getD j 0
  | a :: l, r, 0, h, _ => by
    have := h a List.mem_cons_self
    rw [dgt_zero, enc, List.length_cons, pow_succ, List.getD_cons_zero,
      show a + 16 * enc l + 16 ^ l.length * 16 * r = a + 16 * (enc l + 16 ^ l.length * r) by ring]
    omega
  | a :: l, r, j + 1, h, hj => by
    have := h a List.mem_cons_self
    rw [dgt_succ, enc, List.length_cons, pow_succ, List.getD_cons_succ,
      show a + 16 * enc l + 16 ^ l.length * 16 * r = a + 16 * (enc l + 16 ^ l.length * r) by ring,
      show (a + 16 * (enc l + 16 ^ l.length * r)) / 16 = enc l + 16 ^ l.length * r by omega]
    exact dgt_enc_add l r j (fun d hd => h d (List.mem_cons_of_mem _ hd)) (by simpa using hj)

theorem dgt_enc {l : List ℕ} (h : ∀ d ∈ l, d < 16) (j : ℕ) : dgt (enc l) j = l.getD j 0 := by
  rw [← enc_digit l j h, ← digit_eq]
  rfl

theorem force_eq'' {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

/-! ### Members -/

/-- The weight of one monomial in the count: `x` is the packed exponent, `v` its degree, plus `8`
if the coefficient is positive. A monomial on the face counts `1`, one off the face `0`, and a
failure of a condition gives a large number. -/
noncomputable def weightK (t : LineCont.Pack.Tab) (N : ℕ) (gl : List ℕ) (x v : ℕ) : ℕ :=
  force (codeG (nat_lit 0) x gl) fun y => force (Nat.sub (Nat.mod v (nat_lit 8))
    (Nat.mod y (nat_lit 15))) fun o =>
      Bool.rec (nat_lit 1000000) (Bool.rec (nat_lit 0) (Bool.rec (nat_lit 1000000) (nat_lit 1)
        (Nat.ble (nat_lit 8) v)) (Nat.beq o (nat_lit 0)))
          (leAt t (nat_lit 7) (Nat.add y (Nat.mul (Nat.pow (nat_lit 16) N) o)))

/-- The number of monomials on the face, if all conditions hold. -/
noncomputable def countK (t : LineCont.Pack.Tab) (N : ℕ) (gl : List ℕ) (Ds : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun e _ ih => Nat.add (weightK t N gl e.1 e.2) ih) Ds

/-- **The fast check of a member.** -/
noncomputable def memberK (t : LineCont.Pack.Tab) (N M a : ℕ) (Ds : List (ℕ × ℕ)) (gl : List ℕ) :
    Bool :=
  Nat.beq gl.length N && (decide gl.Nodup && (allK (fun c => Nat.blt c M) gl &&
    Nat.beq (countK t N gl Ds) a))

/-- The first `n` digits of a number, as a list. -/
noncomputable def digsK (n x : ℕ) : List ℕ :=
  (List.range n).map fun j => digit x j

/-- The keys of a table, in their order. -/
noncomputable def keysK (t : LineCont.Pack.Tab) : List ℕ :=
  LineCont.Pack.Tab.rec [] (fun _ c _ _ a b => a ++ c :: b) t

theorem mem_keysK {t : LineCont.Pack.Tab} {x v : ℕ} (h : t.get x = some v) : x ∈ keysK t := by
  have h1 (t' : LineCont.Pack.Tab) (l : List ℕ) (h2 : keysK t' ⊆ l) :
      t'.all (fun y _ => decide (y ∈ l)) = true := by
    induction t' with
    | leaf => rfl
    | node a c v b ha hb =>
      have h3 : keysK (.node a c v b) = keysK a ++ c :: keysK b := rfl
      rw [h3] at h2
      have h4 : c ∈ l := h2 (by simp)
      have h5 := ha fun y hy => h2 (List.mem_append_left _ hy)
      have h6 := hb fun y hy => h2 (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      change (decide (c ∈ l) && (LineCont.Pack.Tab.all _ a && LineCont.Pack.Tab.all _ b)) = true
      rw [h5, h6, decide_eq_true h4]
      rfl
  exact of_decide_eq_true (LineCont.Pack.Tab.of_get (h1 t _ fun _ h => h) h)

/-- A list whose numbers increase has no double entries. -/
theorem nodup_of_chain {α : Type} (f : α → ℕ) {l : List α}
    (h : (l.map f).IsChain (· < ·)) : l.Nodup :=
  List.Nodup.of_map f ((List.isChain_iff_pairwise.1 h).imp fun h => h.ne)

/-- The conditions on the data of a class: the keys of `t` are the numbers of `E'`, and `A` are the
exponents in `E'` with last entry `0`. -/
def codesOk (L N a : ℕ) (A E' : List (List ℕ)) (t : LineCont.Pack.Tab) : Prop :=
  keysK t = E'.map enc ∧ (∀ e ∈ E', e.length = N + 1 ∧ ∀ d ∈ e, d < 16) ∧
  (E'.filter fun e => e.getD N 0 == 0).map (fun e => e.take N) = A ∧
  (∃ b ∈ A, b.sum = L) ∧ A.length = a ∧ a < 1000000

/-- The conditions on the data of a sector: `Ds` are its packed monomials, and the
monomials increase in the order of the degree and then of the exponents from the left. -/
def Tab.sectorOk (τ : Tab) (K : ℕ) (Ds : List (ℕ × ℕ)) : Prop :=
  Ds = τ.all.map (fun t => (enc t.1, t.1.sum +
    if 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧ 1 ≤ t.2.1 + t.2.2 then 8 else 0)) ∧
  (τ.all.map fun t => t.1.foldl (fun x d => 16 * x + d) t.1.sum).IsChain (· < ·) ∧
  ∀ t ∈ τ.all, t.1.length = K ∧ (∀ d ∈ t.1, d < 16) ∧ t.1.sum < 8

variable {P : Prob} {k N a : ℕ} {τ : Tab} {A E' : List (List ℕ)} {gl : List ℕ}
  {t : LineCont.Pack.Tab} {Ds : List (ℕ × ℕ)}

theorem sum_range_getD (e : List ℕ) :
    ((List.range e.length).map fun c => e.getD c 0).sum = e.sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]

/-- The degree is the sum of the powers on the face and off it. -/
theorem sum_split {K : ℕ} (h1 : gl.Nodup) (h2 : ∀ c ∈ gl, c < K) (f : ℕ → ℕ) :
    (gl.map f).sum + ((List.range K).map fun c => bif gl.contains c then 0 else f c).sum =
      ((List.range K).map f).sum := by
  have h3 : (gl.map f).sum =
      ((List.range K).map fun c => if c ∈ gl then f c else 0).sum := by
    rw [← List.sum_toFinset _ h1, ← List.sum_toFinset _ List.nodup_range, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
    simp only [List.mem_toFinset, Finset.mem_filter, List.mem_range]
    exact ⟨fun h => ⟨h2 c h, h⟩, fun h => h.2⟩
  rw [h3, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  by_cases hc : c ∈ gl
  · simp [hc]
  · simp [hc]

theorem offL_all_iff {K : ℕ} (e : List ℕ) :
    (offL K gl e).all (· == 0) = true ↔ (offL K gl e).sum = 0 := by
  rw [List.sum_eq_zero_iff, List.all_eq_true]
  simp

/-- The weight of a monomial, for lists. -/
theorem weightK_eq {K : ℕ} (h1 : gl.length = N) (h2 : gl.Nodup) (h3 : ∀ c ∈ gl, c < K)
    {e : List ℕ} (he : e.length = K) (hd : ∀ d ∈ e, d < 16) (hs : e.sum < 8) (b : Prop)
    [Decidable b] : weightK t N gl (enc e) (e.sum + if b then 8 else 0) =
      if (t.get (enc (gl.map (fun c => e.getD c 0) ++ [(offL K gl e).sum]))).isSome then
        if (offL K gl e).sum = 0 then if b then 1 else 1000000 else 0 else 1000000 := by
  have h4 : codeG 0 (enc e) gl = enc (gl.map fun c => e.getD c 0) := by
    rw [codeG_eq]
    exact congrArg enc (List.map_congr_left fun c _ => by rw [dgt_enc hd, Nat.sub_zero])
  have h5 := sum_split h2 h3 fun c => e.getD c 0
  rw [← he, sum_range_getD, he] at h5
  change _ + (offL K gl e).sum = _ at h5
  have h6 : (e.sum + if b then 8 else 0) % 8 - enc (gl.map fun c => e.getD c 0) % 15 =
      (offL K gl e).sum := by
    rw [enc_mod]
    split_ifs <;> omega
  have h7 : Nat.ble 8 (e.sum + if b then 8 else 0) = decide b := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
    split_ifs with hb <;> simp only [hb, iff_true, iff_false] <;> omega
  have h8 : enc (gl.map fun c => e.getD c 0) + 16 ^ N * (offL K gl e).sum =
      enc (gl.map (fun c => e.getD c 0) ++ [(offL K gl e).sum]) := by
    rw [enc_append, List.length_map, h1]
  simp only [weightK, force_eq'', h4]
  change (Bool.rec _ (Bool.rec _ (Bool.rec _ _ (Nat.ble 8 (e.sum + if b then 8 else 0)))
    (Nat.beq ((e.sum + if b then 8 else 0) % 8 - enc (gl.map fun c => e.getD c 0) % 15) 0))
      (leAt t 7 (enc (gl.map fun c => e.getD c 0) + 16 ^ N *
        ((e.sum + if b then 8 else 0) % 8 - enc (gl.map fun c => e.getD c 0) % 15))) : ℕ) = _
  rw [h6, h7, h8, leAt_eq]
  cases t.get (enc (gl.map (fun c => e.getD c 0) ++ [(offL K gl e).sum])) with
  | none => rfl
  | some w =>
    have h9 : Nat.ble (w % 8) 7 = true := by rw [Nat.ble_eq]; omega
    simp only [Option.elim_some, h9, Option.isSome_some, ite_true]
    by_cases h10 : (offL K gl e).sum = 0
    · by_cases h11 : b <;> simp [h10, h11]
    · have h12 : Nat.beq (offL K gl e).sum 0 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact h10
      simp [h12, h10]

/-- What a small count says. -/
theorem count_sound {α : Type} (f : α → Bool) (c : α → Prop) [DecidablePred c] (b : α → Prop)
    [DecidablePred b] {a : ℕ} (ha : a < 1000000) (l : List α)
    (h : (l.map fun x => if f x then if c x then if b x then 1 else 1000000 else 0
      else 1000000).sum = a) : (∀ x ∈ l, f x = true ∧ (c x → b x)) ∧
        (l.filter fun x => decide (c x)).length = a := by
  induction l generalizing a with
  | nil => simpa using h
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons] at h
    by_cases h1 : f x = true
    · by_cases h2 : c x
      · by_cases h3 : b x
        · simp only [h1, h2, h3, ite_true] at h
          obtain ⟨h4, h5⟩ := ih (a := a - 1) (by omega) (by omega)
          refine ⟨fun y hy => ?_, ?_⟩
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨h1, fun _ => h3⟩
            · exact h4 y hy
          · rw [List.filter_cons_of_pos (by simpa using h2), List.length_cons, h5]
            omega
        · simp only [h1, h2, h3, ite_true, ite_false] at h
          omega
      · simp only [h1, h2, ite_true, ite_false, zero_add] at h
        obtain ⟨h4, h5⟩ := ih ha h
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨h1, fun h => absurd h h2⟩
          · exact h4 y hy
        · rw [List.filter_cons_of_neg (by simpa using h2), h5]
    · simp only [h1, ite_false, Bool.false_eq_true] at h
      omega

/-- **Soundness of the fast check of a member.** -/
theorem Tab.member_of_codes (hτ : τ.fullOk P k = true) (hc : codesOk P.L N a A E' t)
    (hs : τ.sectorOk ((P.sec k).N + (P.sec k).M) Ds)
    (h : memberK t N (P.sec k).N a Ds gl = true) : τ.Member P k N A E' gl := by
  obtain ⟨c1, c2, c2', ⟨b, c3, c4⟩, c5, c6⟩ := hc
  obtain ⟨s1, s2', s3⟩ := hs
  have s2 : (τ.all.map fun p => enc p.1).Nodup := by
    have h1 := (List.isChain_iff_pairwise.1 s2').imp fun h => Nat.ne_of_lt h
    have h2 : (τ.all.map Prod.fst).Nodup := by
      refine List.Nodup.of_map (fun e : List ℕ => e.foldl (fun x d => 16 * x + d) e.sum) ?_
      rw [List.map_map]
      exact h1
    refine (List.Nodup.of_map _ h2).map_on fun p hp q hq hpq =>
      List.inj_on_of_nodup_map h2 hp hq ?_
    exact enc_inj (by rw [(s3 p hp).1, (s3 q hq).1]) (s3 p hp).2.1 (s3 q hq).2.1 hpq
  simp only [memberK, allK_eq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true,
    Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  set K := (P.sec k).N + (P.sec k).M with hK
  have h3' : ∀ c ∈ gl, c < K := fun c hc => (h3 c hc).trans_le (Nat.le_add_right _ _)
  let col (e : List ℕ) : List ℕ := gl.map (fun c => e.getD c 0) ++ [(offL K gl e).sum]
  have h5 : countK t N gl Ds = (τ.all.map fun p => if (t.get (enc (col p.1))).isSome then
      if (offL K gl p.1).sum = 0 then
        if 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ 1 ≤ p.2.1 + p.2.2 then 1 else 1000000 else 0
          else 1000000).sum := by
    rw [s1]
    clear s1 s2 s2' h4
    revert s3
    generalize τ.all = D
    intro s3
    induction D with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨e1, e2, e3⟩ := s3 p List.mem_cons_self
      rw [List.map_cons, List.map_cons, List.sum_cons,
        ← ih fun q hq => s3 q (List.mem_cons_of_mem _ hq),
        ← weightK_eq h1 h2 h3' e1 e2 e3 (0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ 1 ≤ p.2.1 + p.2.2)]
      rfl
  obtain ⟨h6, h7⟩ := count_sound _ _ _ c6 _ (h5.symm.trans h4)
  have hsum (p) (hp : p ∈ τ.all) :
      (gl.map fun c => p.1.getD c 0).sum + (offL K gl p.1).sum = p.1.sum := by
    have h8 := sum_split h2 h3' fun c => p.1.getD c 0
    rwa [← (s3 p hp).1, sum_range_getD, (s3 p hp).1] at h8
  have hcol : ∀ p ∈ τ.all, col p.1 ∈ E' := fun p hp => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h6 p hp).1
    have h8 := mem_keysK hw
    rw [c1, List.mem_map] at h8
    obtain ⟨e', he', h9⟩ := h8
    obtain ⟨d1, d2⟩ := c2 e' he'
    have h10 : e' = col p.1 := enc_inj (by simp [d1, col, h1]) d2 (fun d hd => by
      have h11 := hsum p hp
      have h12 := (s3 p hp).2.2
      rcases List.mem_append.1 hd with hd | hd
      · have := List.le_sum_of_mem hd
        omega
      · rw [List.mem_singleton.1 hd]
        omega) h9
    exact h10 ▸ he'
  have hB : (faceD K gl τ.all).length = a := by
    rw [faceD, List.length_map, ← h7]
    congr 1
    refine List.filter_congr fun p _ => ?_
    rw [Bool.eq_iff_iff, offL_all_iff, decide_eq_true_iff]
  have hfst : (faceD K gl τ.all).map Prod.fst =
      (τ.all.filter fun p => (offL K gl p.1).all (· == 0)).map fun p =>
        gl.map fun c => p.1.getD c 0 := by
    rw [faceD, List.map_map]; rfl
  have hnd : ((faceD K gl τ.all).map Prod.fst).Nodup := by
    rw [hfst]
    have h8 : τ.all.Nodup := List.Nodup.of_map _ s2
    refine (h8.filter _).map_on fun p hp q hq hpq => ?_
    rw [List.mem_filter, offL_all_iff] at hp hq
    have h9 : enc p.1 = enc q.1 := by
      congr 1
      refine List.ext_getElem (by rw [(s3 p hp.1).1, (s3 q hq.1).1]) fun c i1 i2 => ?_
      rw [← List.getD_eq_getElem _ 0 i1, ← List.getD_eq_getElem _ 0 i2]
      by_cases hc : c ∈ gl
      · exact List.map_inj_left.1 hpq c hc
      · have hcK : c < K := (s3 p hp.1).1 ▸ i1
        have h10 (r : List ℕ × ℤ × ℤ) (hr : (offL K gl r.1).sum = 0) : r.1.getD c 0 = 0 := by
          have h11 := List.sum_eq_zero_iff.1 hr (bif gl.contains c then 0 else r.1.getD c 0)
            (List.mem_map.2 ⟨c, List.mem_range.2 hcK, rfl⟩)
          simpa [hc] using h11
        rw [h10 p hp.2, h10 q hq.2]
    exact List.inj_on_of_nodup_map s2 hp.1 hq.1 h9
  have hperm : A.Perm ((faceD K gl τ.all).map Prod.fst) := by
    refine ((List.subperm_of_subset hnd fun x hx => ?_).perm_of_length_le ?_).symm
    · rw [hfst] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_filter, offL_all_iff] at hp
      have h8 : (col p.1).getD N 0 = 0 → (col p.1).take N ∈ A := fun h0 => by
        rw [← c2']
        exact List.mem_map.2 ⟨_, List.mem_filter.2
          ⟨hcol p hp.1, by simp only [h0, beq_self_eq_true]⟩, rfl⟩
      have h9 : (gl.map fun c => p.1.getD c 0).length = N := by rw [List.length_map, h1]
      have h10 : (col p.1).getD N 0 = 0 := by
        simp only [col]
        rw [List.getD_append_right _ _ _ _ h9.le, h9, Nat.sub_self]
        exact hp.2
      have h11 := h8 h10
      simp only [col] at h11
      rwa [List.take_append_of_le_length h9.ge, ← h9, List.take_length] at h11
    · rw [List.length_map, hB, c5]
  refine ⟨h1, h2, h3, hperm, fun p hp => ?_, ?_, hcol⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_filter, offL_all_iff] at hq
    exact (h6 q hq.1).2 hq.2
  · have h8 := hperm.mem_iff.1 c3
    rw [hfst] at h8
    obtain ⟨p, hp, h9⟩ := List.mem_map.1 h8
    rw [List.mem_filter] at hp
    have h10 := hsum p hp.1
    rw [h9, c4, (offL_all_iff _).1 hp.2, add_zero] at h10
    rcases List.mem_append.1 hp.1 with h11 | h11
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h11
      exact ⟨q, hq, hp.2⟩
    · exfalso
      simp only [Tab.fullOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hτ
      have h12 := hτ.1.2.2 p h11
      have h13 : ∑ i : Fin K, p.1.getD i 0 = p.1.sum := by
        rw [← sum_range_getD, (s3 p hp.1).1, ← List.sum_ofFn]
        refine congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
      rw [h13] at h12
      omega

/-! ### Labels -/

/-- The powers of a label from its number: `N` digits, and minus the rest. -/
def decL (N y : ℕ) : List ℤ :=
  (List.range N).map (fun j => (dgt y j : ℤ)) ++ [-((y / 16 ^ N : ℕ) : ℤ)]

/-- The total power of the numerators, from the variables `ol` off the face. -/
noncomputable def offK (ol : List ℕ) (κ : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun c _ ih => Nat.add (Nat.sub (nat_lit 6) (digit κ c)) ih) ol

/-- **The fast check of a label**: a look-up in the table `T` of the labels of the class. -/
noncomputable def labelK (N k : ℕ) (gl ol : List ℕ) (T : LineCont.Pack.Tab) (κ p : ℕ) : Bool :=
  Bool.rec false (Bool.rec false (leAt T p (Nat.add (codeG (nat_lit 6) κ gl)
      (Nat.mul (Nat.pow (nat_lit 16) N) (offK ol κ))))
    (allK (fun c => Nat.ble (digit κ c) (nat_lit 6)) ol))
      (Nat.beq (Nat.div κ (Nat.pow (nat_lit 16) (nat_lit 9))) k)

theorem offK_eq (ol : List ℕ) (κ : ℕ) : offK ol κ = (ol.map fun c => 6 - dgt κ c).sum := by
  induction ol with
  | nil => rfl
  | cons c ol ih => rw [List.map_cons, List.sum_cons, ← ih, ← digit_eq]; rfl

/-- **The order of the pole of a label from the fast checks.** `T` is the table of the labels of
the class, `ol` are the variables off the face. -/
theorem Prob.isBigO_value_of_codes {R : ℕ → List ℤ → Bool} (hc : PoleClass P.L N A E' R)
    {T : LineCont.Pack.Tab} (hT : T.all (fun y v => R (v % 8) (decL N y)) = true)
    (hF : ∀ d t : ℝ, Irr d → 0 < t → P.Fine d t k) (hτ : τ.fullOk P k = true)
    (hm : τ.Member P k N A E' gl) {ol : List ℕ}
    (hol : ol = (List.range ((P.sec k).N + (P.sec k).M)).filter fun c => !gl.contains c)
    {κ p : ℕ} (h : labelK N k gl ol T κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => P.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  have h' : κ / 16 ^ 9 = k ∧ (∀ c ∈ ol, dgt κ c ≤ 6) ∧
      leAt T p (codeG 6 κ gl + 16 ^ N * offK ol κ) = true := by
    simp only [labelK, allK_eq, digit_eq] at h
    cases h1 : Nat.beq (Nat.div κ (Nat.pow 16 9)) k with
    | false => rw [h1] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [h1] at h
      cases h2 : ol.all fun c => Nat.ble (dgt κ c) 6 with
      | false => rw [h2] at h; exact absurd h Bool.false_ne_true
      | true =>
        rw [h2] at h
        exact ⟨Nat.eq_of_beq_eq_true h1, fun c hc =>
          Nat.le_of_ble_eq_true (List.all_eq_true.1 h2 c hc), h⟩
  obtain ⟨h1, h2, h3⟩ := h'
  rw [leAt_eq] at h3
  cases h4 : T.get (codeG 6 κ gl + 16 ^ N * offK ol κ) with
  | none => rw [h4] at h3; exact absurd h3 Bool.false_ne_true
  | some v =>
  rw [h4, Option.elim_some, Nat.ble_eq] at h3
  have h5 := LineCont.Pack.Tab.of_get hT h4
  set K := (P.sec k).N + (P.sec k).M with hK
  have hz : ∀ d ∈ gl.map fun c => dgt κ c - 6, d < 16 := fun d hd => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
    have : dgt κ c < 16 := Nat.mod_lt _ (by norm_num)
    omega
  have hzl : (gl.map fun c => dgt κ c - 6).length = N := by rw [List.length_map, hm.length]
  rw [codeG_eq, offK_eq] at h5
  set r := (ol.map fun c => 6 - dgt κ c).sum with hr
  have h6 : ∀ i < N, dgt (enc (gl.map fun c => dgt κ c - 6) + 16 ^ N * r) i =
      dgt κ (gl.getD i 0) - 6 := fun i hi' => by
    have h7 := dgt_enc_add _ r i hz (hzl.symm ▸ hi')
    rw [hzl] at h7
    have h8 : i < gl.length := hm.length.symm ▸ hi'
    rw [h7, List.getD_eq_getElem _ _ (by simpa using h8), List.getElem_map,
      List.getD_eq_getElem _ _ h8]
  have h7 : (enc (gl.map fun c => dgt κ c - 6) + 16 ^ N * r) / 16 ^ N = r := by
    have h8 := enc_lt _ hz
    rw [hzl, pow_mul] at h8
    norm_num at h8
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h8, zero_add]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h8⟩ := id hc
  have h9 := (h8 _ _ h5).1
  have h10 : ∀ i < N, 7 ≤ dgt κ (gl.getD i 0) := fun i hi' => by
    have h11 := h9 i hi'
    rw [decL, List.getD_append _ _ _ _ (by simpa using hi'),
      List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range,
      h6 i hi'] at h11
    omega
  have h11 : ∀ c ∈ gl, 7 ≤ dgt κ c := fun c hc => by
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hc
    have := h10 i (hm.length ▸ hi')
    rwa [List.getD_eq_getElem _ _ hi'] at this
  have h12 : r = ((List.range K).map fun c => 6 - dgt κ c).sum := by
    rw [hr, hol]
    clear h2 h5 h6 h7 h9 hr r h4 h h3 hol
    induction List.range K with
    | nil => rfl
    | cons c l ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
      by_cases hcg : c ∈ gl
      · have := h11 c hcg
        have h13 : 6 - dgt κ c = 0 := by omega
        simp [hcg, h13]
      · simp [hcg]
  have h13 : faceLabel K gl κ = decL N (enc (gl.map fun c => dgt κ c - 6) + 16 ^ N * r) := by
    rw [faceLabel, decL, h7, ← h12]
    congr 1
    refine List.ext_getElem (by simp [hm.length]) fun i i1 i2 => ?_
    have hi' : i < N := by simpa using i2
    have h14 := h10 i hi'
    have h15 : i < gl.length := by simpa using i1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, h6 i hi']
    rw [List.getD_eq_getElem _ _ h15] at h14 ⊢
    omega
  have h14 : labelOk P k gl R κ (v % 8) = true := by
    simp only [labelOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, List.contains_iff_mem, Nat.ble_eq]
    refine ⟨⟨h1, fun c hc => ?_⟩, ?_⟩
    · by_cases hcg : c ∈ gl
      · exact .inl hcg
      · exact .inr (h2 c (by
          rw [hol, List.mem_filter]; exact ⟨List.mem_range.2 hc, by simp [hcg]⟩))
    · rw [← hK, h13]
      exact h5
  refine (P.isBigO_value_of_member hc hF hτ hm h14 hl hi ht₀).trans
    (FacetPole.isBigO_mono (y := fun x : ℝ × ℝ => (x.1 : ℂ)) ?_ ?_ h3)
  · have h13 := (Complex.continuous_ofReal.tendsto 4).comp
      ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) l).mono_right hl)
    rwa [Complex.ofReal_ofNat] at h13
  · filter_upwards [tendsto_fst.eventually hi] with x hx h13
    exact hx 4 (by simpa using h13)

end QED.DimReg.GaussCert
end
