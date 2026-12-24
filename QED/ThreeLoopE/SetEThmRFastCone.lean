/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRFastTree
import Mathlib.Data.List.GetD

/-!
# A fast check of the cones

`coneP` is a version of `coneOK` with tables that are computed once: for each ray its masks of
minimal monomials in one number (base `2 ^ 64`); for each partition of the terms the set of rays
where it is allowed; for each exponent piece the two sets of rays where it has a sign.
`coneOK_of_coneP`: if the fast check succeeds, then so does `coneOK`.
-/

@[expose] public section

namespace QED.ThreeLoopE.ThmR.Fast

/-! ### Definitions -/

/-- The set of rays with a property, as a bit mask. -/
def msk (R : List Ray) (f : Ray → Bool) : ℕ := R.foldr (fun r s => 2 * s + (f r).toNat) 0

/-- The masks of a ray as one number. -/
def pkN (l : List ℕ) : ℕ := l.foldr (fun a s => 2 ^ 64 * s + a) 0

/-- `a` is a subset of `b`. -/
noncomputable def sub (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a

/-- The first `k` digits in base `2 ^ 64` are not zero. -/
noncomputable def nz (M k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => Bool.rec b false
    (Nat.beq (Nat.land (Nat.shiftRight M (Nat.mul 64 i)) 18446744073709551615) 0)) k

/-- The set of the rays of a cone. -/
noncomputable def orS (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun i _ s => Nat.lor (Nat.shiftLeft 1 i) s) l

/-- The common minimal monomials, starting from `s`. -/
noncomputable def landS (RM : LT ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun s => s)
    (fun i _ ih s => ns (Nat.land (LT.get 0 RM i) s) ih) l

/-- **The fast check of a cone**, given by its rays and the number of its partition; `N` is the
number of rays, `NP` the number of polynomials. -/
noncomputable def coneP (N NP : ℕ) (RM GM : LT ℕ) (E : List (ℕ × ℕ)) (c : List ℕ × ℕ) : Bool :=
  ns (orS c.1) fun m => ns (landS RM c.1 (Nat.sub (Nat.pow 2 (Nat.mul 64 NP)) 1)) fun M =>
    Nat.blt 0 m && Nat.blt m (Nat.pow 2 N) && nz M NP && sub m (LT.get 0 GM c.2) &&
      E.all fun e => sub m e.1 || sub m e.2

/-- A partition of the terms is allowed on a ray. -/
def grAll (S : Data) (G : List (List ℕ)) (r : Ray) : Bool := G.all (S.grpOK [r])

/-- The table of the exponent pieces. -/
def exT (R : List Ray) (exs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  exs.map fun e => (msk R fun r => decide (0 ≤ r.pc e), msk R fun r => decide (r.pc e ≤ 0))

/-- The conditions that do not depend on the cone. -/
def sideC (S : Data) (R : List Ray) (Gs : List (List (List ℕ))) (exs : List (ℕ × ℕ)) : Bool :=
  (R.all fun r => (r.ms.length == S.P.length) && r.ms.all fun a => decide (a < 2 ^ 64)) &&
    (S.terms.all fun X => X.ex.all exs.contains) &&
    Gs.all fun G => G.flatten.isPerm (List.range S.terms.length)

/-- The cone with given rays and the number of its partition. -/
def mkCone (Gs : List (List (List ℕ))) (c : List ℕ × ℕ) : Cone := ⟨c.1, Gs.getD c.2 []⟩

/-! ### Bit masks -/

theorem testBit_msk (f : Ray → Bool) : ∀ (R : List Ray) (i : ℕ),
    (msk R f).testBit i = true → i < R.length ∧ f (R.getD i ray0) = true
  | [], i => by simp [msk]
  | r :: R, i => by
    have e : msk (r :: R) f = 2 ^ 1 * msk R f + (f r).toNat := rfl
    rw [e, Nat.testBit_two_pow_mul_add _ (by cases f r <;> decide)]
    cases i with
    | zero => cases h : f r <;> simp [h]
    | succ i => simpa using testBit_msk f R i

theorem sub_imp {a b : ℕ} (h : sub a b = true) {i : ℕ} (hi : a.testBit i = true) :
    b.testBit i = true := by
  have h1 : a &&& b = a := Nat.eq_of_beq_eq_true h
  rw [← h1, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.2

theorem testBit_orS {i : ℕ} : ∀ {l : List ℕ}, i ∈ l → (orS l).testBit i = true
  | a :: l, h => by
    change (1 <<< a ||| orS l).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
    rcases List.mem_cons.1 h with h | h
    · exact .inl (by simp [h])
    · exact .inr (testBit_orS h)

theorem testBit_landS {RM : LT ℕ} {t : ℕ} : ∀ {l : List ℕ} {s : ℕ},
    (landS RM l s).testBit t = true →
    s.testBit t = true ∧ ∀ i ∈ l, (LT.get 0 RM i).testBit t = true
  | [], s, h => ⟨h, by simp⟩
  | a :: l, s, h => by
    change (ns (LT.get 0 RM a &&& s) (landS RM l)).testBit t = true at h
    rw [ns_eq] at h
    obtain ⟨h1, h2⟩ := testBit_landS h
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    exact ⟨h1.2, List.forall_mem_cons.2 ⟨h1.1, h2⟩⟩

theorem testBit_pkN {j : ℕ} (hj : j < 64) : ∀ (l : List ℕ) (k : ℕ), (∀ a ∈ l, a < 2 ^ 64) →
    (pkN l).testBit (64 * k + j) = (l.getD k 0).testBit j
  | [], k, _ => by simp [pkN]
  | a :: l, k, h => by
    rw [List.forall_mem_cons] at h
    have e : pkN (a :: l) = 2 ^ 64 * pkN l + a := rfl
    rw [e, Nat.testBit_two_pow_mul_add _ h.1]
    cases k with
    | zero => simp [hj]
    | succ k =>
      rw [ite_eq_right (by omega), show 64 * (k + 1) + j - 64 = 64 * k + j by omega,
        testBit_pkN hj l k h.2, List.getD_cons_succ]

theorem nz_imp {M : ℕ} : ∀ {n : ℕ}, nz M n = true → ∀ k < n, ∃ j < 64,
    M.testBit (64 * k + j) = true
  | n + 1, h, k, hk => by
    have e : nz M (n + 1) = (!Nat.beq ((M >>> (64 * n)) &&& (2 ^ 64 - 1)) 0 && nz M n) := by
      change Bool.rec (motive := fun _ => Bool) _ _ (Nat.beq _ 0) = _
      cases Nat.beq ((M >>> (64 * n)) &&& (2 ^ 64 - 1)) 0 <;> rfl
    rw [e, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact nz_imp h.2 k hk
    · obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_shiftRight] at hj
      exact ⟨j, hj.2, hj.1⟩

/-! ### Common minimal monomials -/

theorem zland_spec : ∀ a b : List ℕ, (zland a b).length = min a.length b.length ∧
    ∀ k, (zland a b).getD k 0 = a.getD k 0 &&& b.getD k 0
  | [], b => by simp [zland]
  | a :: l, [] => by simp [zland]
  | a :: l, b :: m => by
    obtain ⟨h1, h2⟩ := zland_spec l m
    exact ⟨by simp [zland, h1], fun k => by cases k with | zero => rfl | succ k => exact h2 k⟩

theorem masks_spec {n : ℕ} : ∀ {rs : List Ray}, rs ≠ [] → (∀ r ∈ rs, r.ms.length = n) →
    (masks rs).length = n ∧ ∀ k j, (∀ r ∈ rs, (r.ms.getD k 0).testBit j = true) →
      ((masks rs).getD k 0).testBit j = true
  | [r], _, h => ⟨h r (by simp), fun k j hk => hk r (by simp)⟩
  | r :: r' :: rs, _, h => by
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h2⟩ := masks_spec (rs := r' :: rs) (by simp) h.2
    have e : masks (r :: r' :: rs) = zland r.ms (masks (r' :: rs)) := rfl
    refine ⟨by rw [e, (zland_spec _ _).1, h1, h.1, min_self], fun k j hk => ?_⟩
    rw [List.forall_mem_cons] at hk
    rw [e, (zland_spec _ _).2, Nat.testBit_and, hk.1, h2 k j hk.2]; rfl

/-! ### The cone -/

/-- **The fast check of a cone is sound.** -/
theorem coneOK_of_coneP {S : Data} {R : List Ray} {Gs : List (List (List ℕ))}
    {exs E : List (ℕ × ℕ)} {RM GM : LT ℕ} {N NP : ℕ} (hs : sideC S R Gs exs = true)
    (hN : N = R.length) (hP : NP = S.P.length) (hR : RM = LT.of (R.map fun r => pkN r.ms))
    (hG : GM = LT.of (Gs.map fun G => msk R (grAll S G))) (hE : E = exT R exs)
    {c : List ℕ × ℕ} (h : coneP N NP RM GM E c = true) : S.coneOK R (mkCone Gs c) = true := by
  subst hN hP hR hG hE
  simp only [sideC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_iff_mem] at hs
  obtain ⟨⟨s1, s2⟩, s3⟩ := hs
  simp only [coneP, ns_eq, Bool.and_eq_true, Nat.blt_eq, LT.get_of, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have b1 : ∀ i ∈ c.1, i < R.length := fun i hi => by
    by_contra hc
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right two_pos (not_lt.1 hc)))
    rw [testBit_orS hi] at this; cases this
  have b2 : c.1 ≠ [] := fun h => by rw [h] at h1; exact absurd h1 (lt_irrefl 0)
  have b3 : ∀ {f : Ray → Bool}, sub (orS c.1) (msk R f) = true →
      ∀ r ∈ c.1.map fun i => R.getD i ray0, f r = true := fun {f} hf r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact (testBit_msk f R i (sub_imp hf (testBit_orS hi))).2
  have b4 : ∀ i ∈ c.1, R.getD i ray0 ∈ R := fun i hi => by
    rw [List.getD_eq_getElem _ _ (b1 i hi)]; exact List.getElem_mem _
  obtain ⟨m1, m2⟩ := masks_spec (n := S.P.length) (rs := c.1.map fun i => R.getD i ray0)
    (by simpa using b2) (by simpa using fun i hi => (s1 _ (b4 i hi)).1)
  have b5 : c.2 < Gs.length := by
    by_contra hc
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ b2
    have := sub_imp h4 (testBit_orS hi)
    rw [List.getD_eq_default _ _ (by simpa using hc)] at this
    simp at this
  rw [List.getD_eq_getElem _ _ (by simpa using b5), List.getElem_map] at h4
  have b6 := b3 h4
  simp only [Data.coneOK, mkCone, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, Bool.or_eq_true, List.getD_eq_getElem _ _ b5]
  refine ⟨⟨⟨⟨⟨b1, m1⟩, fun a ha => ?_⟩, fun X hX e he => ?_⟩, s3 _ (List.getElem_mem b5)⟩,
    fun g hg => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, h6⟩ := nz_imp h3 k (hk.trans_eq m1)
    have h7 := m2 k j (by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have h8 := (testBit_landS h6).2 i hi
      rw [LT.get_of, List.getD_eq_getElem _ _ (by simpa using b1 i hi), List.getElem_map,
        ← List.getD_eq_getElem _ ray0 (b1 i hi), testBit_pkN hj _ _ (s1 _ (b4 i hi)).2] at h8
      exact h8)
    rw [List.getD_eq_getElem _ _ hk] at h7
    intro h0
    rw [h0, Nat.zero_testBit] at h7; cases h7
  · rcases h5 _ (List.mem_map_of_mem (s2 X hX e he)) with h | h
    · exact .inl fun r hr => of_decide_eq_true (b3 h r hr)
    · exact .inr fun r hr => of_decide_eq_true (b3 h r hr)
  · rw [Data.grpOK, List.all_eq_true]
    intro r hr
    have := List.all_eq_true.1 (b6 r hr) g hg
    rwa [Data.grpOK, List.all_cons, List.all_nil, Bool.and_true] at this

end QED.ThreeLoopE.ThmR.Fast
