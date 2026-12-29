/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.PackedLaneChecks

/-!
# Label Balance

The equality of positive and negative contributions for one label.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations

/-- The function `Nat.add` is addition. -/
theorem add_z (a b : Nat) : Nat.add a b = a + b := rfl
/-- The shift to the left by `b` bits is the multiplication with `2 ^ b`. -/
theorem sl_z (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
/-- A list of lanes with no negative places consists of `k` positive places, with these lanes and
this sum of products. -/
theorem Ls0 {T : Tr} {S B k : Nat} (H : Ls T S B (nat_lit 0) (nat_lit 0) k) : ∃ P : List (Pc T), S =
    SM (P.map Pc.ln) ∧ B = BG P ∧ P.length = k := by
  obtain ⟨N, P, h1, h2, h3, h4, h5⟩ := H
  have : N = [] := List.length_eq_zero_iff.1 h4
  subst this
  exact ⟨P, by simpa using h1, h2, by simpa using h5⟩
/-- A list of places forms positive lanes, with the sum of its products. -/
theorem Ls0' {T : Tr} (P : List (Pc T)) (S B : Nat) (h1 : S = SM (P.map Pc.ln)) (h2 : B = BG P) : Ls
    T S B (nat_lit 0) (nat_lit 0) P.length :=
  ⟨[], P, by simpa using h1, h2, rfl, rfl, by simp⟩

/-- The sum of the products of a list with a first place is its product plus that of the rest. -/
theorem BGc {T : Tr} (p : Pc T) (P : List (Pc T)) : BG (p :: P) = p.cf * p.h.v + BG P := by simp
    [BG]
/-- The sum of the products of the empty list is zero. -/
theorem BG0 {T : Tr} : BG ([] : List (Pc T)) = 0 := by simp [BG]

/-- the place of the table which belongs to a place of the label -/
theorem Pc.pl {T : Tr} (p : Pc T) : ∃ q : Pl, (q.c < 8192 ∧ q.r < 32) ∧ q.t = p.t ∧ p.ln = q.x T ∧
    p.h.v = vOf T q.c q.g q.r ∧ p.cf = q.co T := by
  obtain ⟨⟨c, g, r, hc, hr, h1, h2⟩, _⟩ := p.h.ok
  have e : p.ln = (⟨c, g, r, p.t⟩ : Pl).x T := by
    show Nat.land (Nat.shiftRight p.h.q (Nat.mul (nat_lit 192) p.t)) _ = _
    rw [Pl.x, ← h1, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]; rfl
  refine ⟨⟨c, g, r, p.t⟩, ⟨hc, hr⟩, rfl, e, h2, ?_⟩
  rw [Pl.co, ← e]
  show Nat.land p.sh 65535 = Nat.land p.sh _ % 2 ^ 16
  rw [← Nat.and_two_pow_sub_one_eq_mod]
  show p.sh &&& 65535 = p.sh &&& _ &&& (2 ^ 16 - 1)
  rw [Nat.and_assoc]; congr 1
/-- The lane of a place is below `2 ^ 191`. -/
theorem Pc.ln_lt {T : Tr} (p : Pc T) : p.ln < 2 ^ 191 := by
  show Nat.land p.sh _ < _
  exact lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
/-- The coefficient of a place is at most `65535`. -/
theorem Pc.cf_le {T : Tr} (p : Pc T) : p.cf ≤ 65535 := Nat.and_le_right
/-- The multiplier of a place is `2 ^ 64` times its high part plus the tag `1`. -/
theorem Pc.v_eq {T : Tr} (p : Pc T) : p.h.v = 2 ^ 64 * (p.h.v / 2 ^ 64) + 1 := by
  have := p.h.ok.2.1; have := Nat.div_add_mod p.h.v (2 ^ 64); omega

/-- value of a list of places, without the tag -/
def VA {T : Tr} (l : List (Pc T)) : Nat := (l.map fun p => p.cf * (p.h.v / 2 ^ 64)).sum
/-- The total unsigned coefficient of a list of lanes. -/
def CF {T : Tr} (l : List (Pc T)) : Nat := (l.map Pc.cf).sum
/-- The sum of the products is `2 ^ 64` times the value of the list plus its total coefficient. -/
theorem BG_eq {T : Tr} (l : List (Pc T)) : BG l = 2 ^ 64 * VA l + CF l := by
  induction l with
  | nil => simp [BG, VA, CF]
  | cons p l ih =>
    rw [BGc, ih]; conv_lhs => rw [p.v_eq]
    simp only [VA, CF, List.map_cons, List.sum_cons]
    ring
/-- The total coefficient of a list is at most its length times `65535`. -/
theorem CF_le {T : Tr} (l : List (Pc T)) : CF l ≤ l.length * 65535 := by
  induction l with
  | nil => simp [CF]
  | cons p l ih =>
    have := p.cf_le
    simp only [CF, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
/-- The fixed offset used to subtract negative contributions in natural-number arithmetic. -/
def KN : Nat := 2 ^ 11763 + 2
/-- the sum of the products of the negative places with the negative multipliers -/
def NG {T : Tr} (l : List (Pc T)) : Nat := (l.map fun p => p.cf * (2 ^ 11699 - p.h.v / 2 ^ 64)).sum
/-- The quotient of `2 ^ (a + b)` by `2 ^ b` is `2 ^ a`. -/
theorem pdiv (a b c : Nat) (h : c = a + b) : (2 : Nat) ^ c / 2 ^ b = 2 ^ a := by
  subst h; rw [pow_add]; exact Nat.mul_div_cancel _ (by positivity)
/-- The high part of the multiplier of a place is at most `2 ^ 11699`. -/
theorem v_le {T : Tr} (p : Pc T) : p.h.v / 2 ^ 64 ≤ 2 ^ 11699 := by
  have h := p.h.ok.2.2
  have key : ∀ a b c v : ℕ, c = a + b → v ≤ 2 ^ c → v / 2 ^ a ≤ 2 ^ b := fun a b c v hc hv =>
    Nat.div_le_of_le_mul (by rw [← pow_add, ← hc]; exact hv)
  generalize hm : (11763 : ℕ) = m at h
  exact key 64 11699 m _ (by omega) h
/-- The offset `KN` times the total coefficient minus the sum of the products is `2 ^ 64` times
`NG` plus the total coefficient, and the subtraction is exact. -/
theorem NG_eq {T : Tr} (l : List (Pc T)) : KN * CF l - BG l = 2 ^ 64 * NG l + CF l ∧ BG l ≤ KN * CF
    l := by
  have hK : KN = 2 ^ 64 * 2 ^ 11699 + 2 := by unfold KN; rw [← pow_add 2 64 11699]
  have e : BG l + (2 ^ 64 * NG l + CF l) = KN * CF l := by
    rw [hK]
    induction l with
    | nil => rfl
    | cons p l ih =>
      have h1 := v_le p; have h2 := p.v_eq
      simp only [BGc, NG, CF, List.map_cons, List.sum_cons] at *
      generalize 2 ^ 11699 = M at *
      generalize hw : p.h.v / 2 ^ 64 = w at *
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h1
      rw [h2, hu, Nat.add_sub_cancel_left]
      rw [hu] at ih
      linear_combination ih
  omega
/-- the sum with signs -/
theorem VN {T : Tr} (N P : List (Pc T)) : ((VA P + NG N : Nat) : ℤ) = (VA P : ℤ) - VA N + 2 ^ 11699
    * CF N := by
  rw [Nat.cast_add]
  have : (NG N : ℤ) = - VA N + 2 ^ 11699 * CF N := by
    induction N with
    | nil =>
      simp only [NG, VA, CF, List.map_nil, List.sum_nil, Nat.cast_zero, neg_zero, mul_zero,
        add_zero]
    | cons p l ih =>
      have h1 := v_le p
      have e : ((p.cf * (2 ^ 11699 - p.h.v / 2 ^ 64) : Nat) : ℤ) = (p.cf : ℤ) * (2 ^ 11699 - ((p.h.v
          / 2 ^ 64 : Nat) : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat]
      have e1 : NG (p :: l) = p.cf * (2 ^ 11699 - p.h.v / 2 ^ 64) + NG l := by
        simp only [NG, List.map_cons, List.sum_cons]
      have e2 : VA (p :: l) = p.cf * (p.h.v / 2 ^ 64) + VA l := by simp [VA]
      have e3 : CF (p :: l) = p.cf + CF l := by simp [CF]
      rw [e1, e2, e3, Nat.cast_add, e, ih, Nat.cast_add, Nat.cast_mul, Nat.cast_add]
      generalize (2 : ℤ) ^ 11699 = A
      ring
  rw [this]
  generalize (2 : ℤ) ^ 11699 = A
  ring

/-- For a list of places there are terms of the certificate, in range, with the same lanes,
multipliers and coefficients. -/
theorem map_pl {T : Tr} (l : List (Pc T)) : ∃ A : List Pl, List.Forall₂ (fun (p : Pc T) (q : Pl) =>
    (q.c < 8192 ∧ q.r < 32) ∧ p.ln = q.x T ∧ p.h.v = vOf T q.c q.g q.r ∧ p.cf = q.co T) l A := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons p l ih =>
    obtain ⟨A, h⟩ := ih
    obtain ⟨q, h1, _, h2, h3, h4⟩ := p.pl
    exact ⟨q :: A, .cons ⟨h1, h2, h3, h4⟩ h⟩

/-- **one label**: `N` negative and `P` positive places -/
theorem core {T : Tr} (N P : List (Pc T)) (F d m Z : Nat) (r : Run T) (hk : N.length + P.length ≤
    4097)
    (hZ : Z = 2 ^ 64 * (VA P + NG N) + (CF N + CF P))
    (ht : LT (N.map Pc.ln ++ P.map Pc.ln) = on (N.length + P.length) * 2 ^ 16 * (F + d + 1) + on
        N.length * 2 ^ 190)
    (hr : r.run (F + d + 1) (m + Z % 2 ^ 11072) ≠ 0) : Concl T F m (r.run (F + d + 1) (m + Z % 2 ^
        11072)) := by
  obtain ⟨Fe, We, h1, h2, h3, h4⟩ := r.ok _ _ hr
  refine ⟨Fe, We, h1, h2, by omega, fun hF hFe => ?_⟩
  obtain ⟨A, a1, a2, a3, a4⟩ := h4 (by omega) hFe
  set F' := F + d + 1 with hF'
  have hF1 : 2 ^ 175 ≤ F' := by omega
  have hF2 : F' < 2 ^ 175 + 2 ^ 117 := by omega
  have hlen : (N.map Pc.ln ++ P.map Pc.ln).length = N.length + P.length := by simp
  have key := lanes_eq F' hF1 hF2 (N.map Pc.ln ++ P.map Pc.ln) N.length (by rw [hlen]; omega)
    (by intro x hx; simp only [List.mem_append, List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩ |
        ⟨p, _, rfl⟩ <;> exact p.ln_lt) (by rw [hlen]; exact ht)
  obtain ⟨k1, k2, _⟩ := key
  -- weights
  have hw : CF N + CF P < 2 ^ 64 := by have := CF_le N; have := CF_le P; omega
  have hmod : Z % 2 ^ 11072 = 2 ^ 64 * ((VA P + NG N) % 2 ^ 11008) + (CF N + CF P) := by
    rw [hZ, show (2 : Nat) ^ 11072 = 2 ^ 64 * 2 ^ 11008 by rw [← pow_add]]
    generalize (2 : Nat) ^ 11008 = M
    rw [Nat.add_mod, Nat.mul_mod_mul_left]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have h5 : (VA P + NG N) % M < M := Nat.mod_lt _ hM
      have h6 : 2 ^ 64 ≤ 2 ^ 64 * M := Nat.le_mul_of_pos_right _ hM
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hw h6), Nat.mod_eq_of_lt]
      calc 2 ^ 64 * ((VA P + NG N) % M) + (CF N + CF P) < 2 ^ 64 * ((VA P + NG N) % M) + 2 ^ 64 :=
          by omega
        _ = 2 ^ 64 * ((VA P + NG N) % M + 1) := by ring
        _ ≤ 2 ^ 64 * M := Nat.mul_le_mul_left _ h5
  rw [hmod] at a3
  have hz : (VA P + NG N) % 2 ^ 11008 = 0 := by omega
  rw [hz] at a3
  -- the places
  obtain ⟨AN, hN⟩ := map_pl N; obtain ⟨AP, hP⟩ := map_pl P
  have hNP : List.Forall₂ (fun (p : Pc T) (q : Pl) => (q.c < 8192 ∧ q.r < 32) ∧ p.ln = q.x T ∧ p.h.v
      = vOf T q.c q.g q.r ∧ p.cf = q.co T) (N ++ P) (AN ++ AP) := List.rel_append hN hP
  have hx : (N.map Pc.ln ++ P.map Pc.ln) = (AN ++ AP).map (Pl.x T) := by
    rw [← List.map_append]
    generalize N ++ P = l1 at hNP; generalize AN ++ AP = l2 at hNP
    induction hNP with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, h.2.1]
  have hnd : (AN ++ AP).Nodup := by
    rw [hx, List.pairwise_map] at k2
    exact k2.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  have hlN : AN.length = N.length := hN.length_eq.symm
  have hall : ∀ i (hi : i < (AN ++ AP).length), (AN ++ AP)[i].lab T = F' - 2 ^ 175 ∧ (AN ++
      AP)[i].neg T = decide (i < N.length) := by
    intro i hi
    have hi' : i < (N.map Pc.ln ++ P.map Pc.ln).length := by rw [hx]; simpa using hi
    have := k1 i hi'
    simp only [hx, List.getElem_map] at this
    exact this
  have hlab : ∀ q ∈ AN ++ AP, q.lab T = F' - 2 ^ 175 := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    exact (hall i hi).1
  have hnN : ∀ q ∈ AN, q.neg T = true := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    have := (hall i (by simp; omega)).2
    rw [List.getElem_append_left hi] at this; rw [this]; simp; omega
  have hnP : ∀ q ∈ AP, q.neg T = false := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    have := (hall (AN.length + i) (by simp; omega)).2
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this; rw [this]; simp; omega
  have hr32 : ∀ q ∈ AN ++ AP, q.c < 8192 ∧ q.r < 32 := by
    intro q hq
    generalize N ++ P = l1 at hNP; generalize AN ++ AP = l2 at hNP hq
    induction hNP with
    | nil => simp at hq
    | cons h _ ih => rcases List.mem_cons.1 hq with rfl | hq; exacts [h.1, ih hq]
  have hcf : ∀ (l : List (Pc T)) (A : List Pl), List.Forall₂ (fun (p : Pc T) (q : Pl) => (q.c < 8192
      ∧ q.r < 32) ∧ p.ln = q.x T ∧ p.h.v = vOf T q.c q.g q.r ∧ p.cf = q.co T) l A →
      (A.map (Pl.co T)).sum = CF l ∧ ∀ b : Bool, (∀ q ∈ A, q.neg T = b) → (A.map (Pl.val T)).sum =
          (if b then -1 else 1) * (VA l : ℤ) := by
    intro l A h
    induction h with
    | nil => simp [CF, VA]
    | cons h _ ih =>
      constructor
      · simp only [CF, List.map_cons, List.sum_cons] at *; rw [ih.1, h.2.2.2]
      · intro b hb
        have := ih.2 b fun q hq => hb q (List.mem_cons_of_mem _ hq)
        simp only [VA, List.map_cons, List.sum_cons] at *
        rw [this, Pl.val, hb _ List.mem_cons_self, ← h.2.2.1, ← h.2.2.2]; push_cast; ring
  have hsum : ((AN ++ AP).map (Pl.val T)).sum = (VA P : ℤ) - VA N := by
    rw [List.map_append, List.sum_append, (hcf _ _ hN).2 true hnN, (hcf _ _ hP).2 false hnP]; simp;
        ring
  have hdvd : (2 ^ 11008 : ℤ) ∣ ((AN ++ AP).map (Pl.val T)).sum := by
    rw [hsum]
    have h7 : ((2 ^ 11008 : Nat) : ℤ) ∣ ((VA P + NG N : Nat) : ℤ) := Int.natCast_dvd_natCast.2
        (Nat.dvd_of_mod_eq_zero hz)
    rw [VN] at h7
    have h8 : (2 ^ 11008 : ℤ) ∣ 2 ^ 11699 * CF N := Dvd.dvd.mul_right (pow_dvd_pow _ (by norm_num))
        _
    have h9 : (2 ^ 11008 : ℤ) ∣ (VA P : ℤ) - VA N + 2 ^ 11699 * CF N := by
      rw [Nat.cast_pow, Nat.cast_ofNat] at h7; exact h7
    have h10 := dvd_sub h9 h8
    rwa [add_sub_cancel_right] at h10
  refine ⟨(AN ++ AP) ++ A, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hnd, a1, fun p hp q hq e => ?_⟩
    have := hlab p hp; have := (a2 q hq).2.1; rw [← e] at this; omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · have := hlab p hp; exact ⟨hr32 p hp, by omega, by omega⟩
    · have := a2 p hp; exact ⟨this.1, by omega, this.2.2⟩
  · rw [List.map_append, List.sum_append, List.map_append, List.sum_append, (hcf _ _ hN).1, (hcf _ _
      hP).1]; omega
  · intro L
    rw [List.filter_append, List.map_append, List.sum_append]
    refine dvd_add ?_ (a4 L)
    by_cases hL : L = F' - 2 ^ 175
    · rw [List.filter_eq_self.2 fun q hq => by simp [hlab q hq, hL]]; exact hdvd
    · rw [List.filter_eq_nil_iff.2 fun q hq => by
        simp only [hlab q hq, beq_iff_eq]
        exact fun e => hL e.symm]
      exact dvd_zero _
end QED.FourLoop.GroupV.Relations
