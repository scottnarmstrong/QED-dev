/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Decay
public import QED.DimReg.GaussCert.Perm
public import QED.DimReg.GaussCert.Prod
public import QED.FourLoop.SetThree.Num.Exist
public import QED.FourLoop.SetThree.Num.FarTables

/-!
# The masters for a large photon mass

`value_far`: a label of `prob` without numerators is a label of a sector of `far` that contains only
its lines. Then the check of decay applies: the values of the masters in the start row for `T → ∞`
are positive, decrease in `T` and tend to zero, uniformly for `d` close to `4` (`Tame`).
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

/-- The sectors of `far`, and after them the sectors of `prob`. -/
def farJoined : Prob := ⟨3, -1, 0, far.secs ++ prob.secs⟩

theorem farJoined_sq (t : ℝ) : farJoined.sq t = -1 := by simp [Prob.sq, farJoined]

theorem length_far : far.secs.length = 11 := rfl

theorem farJoined_sec_far {k : ℕ} (hk : k < 11) : farJoined.sec k = far.sec k := by
  rw [Prob.sec, Prob.sec, farJoined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rwa [length_far])]

theorem farJoined_sec_prob (k : ℕ) : farJoined.sec (k + 11) = prob.sec k := by
  rw [Prob.sec, Prob.sec, farJoined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_far]; omega), length_far, Nat.add_sub_cancel]

theorem far_le (k : ℕ) : (far.sec k).N + (far.sec k).M ≤ 9 := by
  by_cases hk : k < 11
  · have h : ∀ k < 11, (far.sec k).N + (far.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_far]; omega)]
    simp

theorem value_farJoined_far {κ : ℕ} (hκ : κ / 16 ^ 9 < 11) :
    farJoined.value d t κ = far.value d t κ := by
  have h := Prob.value_shift (P := farJoined) (P₁ := far) (d := d) (t := t) (κ := κ) (c := 0)
    rfl rfl rfl (farJoined_sec_far hκ) (far_le _)
  rwa [zero_mul, add_zero] at h

theorem value_farJoined_prob (κ : ℕ) :
    farJoined.value d t (κ + 11 * 16 ^ 9) = prob.value d t κ :=
  Prob.value_shift rfl rfl rfl (farJoined_sec_prob _) (prob_le _)

theorem far_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 11) : far.Fine d t k := by
  interval_cases k
  exacts [farOk0.fine hd ht, farOk1.fine hd ht, farOk2.fine hd ht, farOk3.fine hd ht,
    farOk4.fine hd ht, farOk5.fine hd ht, farOk6.fine hd ht, farOk7.fine hd ht,
    farOk8.fine hd ht, farOk9.fine hd ht, farOk10.fine hd ht]

theorem far_good (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : far.Good d t where
  pos := h0
  irr := hd
  nonneg := ht.le
  le := far_le
  fine _ hk := far_fine hd ht hk

theorem sec_fine_congr {P P₁ : Prob} {k k₁ : ℕ} (hL : P.L = P₁.L) (hsq : P.sq t = P₁.sq t)
    (hs : P.sec k = P₁.sec k₁) (h : P₁.Fine d t k₁) : P.Fine d t k := by
  have key (S : Sec) (L : ℕ) (hS : S = P₁.sec k₁) (hL : L = P₁.L) :
      (S.form L t).Lines S.lines (P₁.sq t) ∧ (S.form L t).Valued S.lines d (P₁.sq t) := by
    subst hS hL
    exact h
  rw [Prob.Fine, hsq]
  exact key _ _ hs hL

theorem farJoined_fine_far (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 11) :
    farJoined.Fine d t k :=
  sec_fine_congr (P₁ := far) rfl (by rw [farJoined_sq, far_sq]) (farJoined_sec_far hk)
    (far_fine hd ht hk)

theorem farJoined_fine_prob (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 31) :
    farJoined.Fine d t (k + 11) :=
  sec_fine_congr (P₁ := prob) rfl (by rw [farJoined_sq, prob_sq]) (farJoined_sec_prob k)
    ((fams k hk).fine hd ht)

/-- **A label of `prob` as a label of `far`.** -/
theorem value_far {r : Perm} {κ κ' : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok farJoined = true) (hf : r.fits farJoined (κ + 11 * 16 ^ 9) κ' = true)
    (hk : κ / 16 ^ 9 < 31 ∧ κ / 16 ^ 9 + 11 = r.k ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 11) :
    prob.value d t κ = far.value d t κ' := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [← value_farJoined_prob, ← value_farJoined_far (h3 ▸ h4)]
  exact Perm.value_eq hr h0 ht.le (h2 ▸ farJoined_fine_prob hd ht h1) (farJoined_fine_far hd ht h4)
    ((Nat.add_mul_div_right _ _ (by positivity)).trans h2) h3 hf

/-! ### The labels -/

/-- Label `[1, 1, 1, 0, 2, 0, 2, 0, 0]` of the sector 1 of `prob`. -/
theorem value_far_b16 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 96240953207 = far.value d t 206158989175 :=
  value_far (r := ⟨12, 3, [(0, 0), (1, 1), (2, 2), (4, 3), (6, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1),
    ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1,
    0, 0, 0], [0, 0, 1, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b16 : Tame fun d t => prob.value d t 96240953207 :=
  (farOk3.famsOn.tame (r := 0) (κ := 206158989175) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b16 hd h0 ht

/-- Label `[1, 2, 1, 0, 2, 0, 2, 0, 0]` of the sector 1 of `prob`. -/
theorem value_far_b25 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 96240953223 = far.value d t 206158989191 :=
  value_far (r := ⟨12, 3, [(0, 0), (1, 1), (2, 2), (4, 3), (6, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1),
    ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1,
    0, 0, 0], [0, 0, 1, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b25 : Tame fun d t => prob.value d t 96240953223 :=
  (farOk3.famsOn.tame (r := 1) (κ := 206158989191) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b25 hd h0 ht

/-- Label `[1, 1, 1, 0, 2, 0, 3, 0, 0]` of the sector 1 of `prob`. -/
theorem value_far_b23 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 96257730423 = far.value d t 206159054711 :=
  value_far (r := ⟨12, 3, [(0, 0), (1, 1), (2, 2), (4, 3), (6, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1),
    ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1,
    0, 0, 0], [0, 0, 1, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b23 : Tame fun d t => prob.value d t 96257730423 :=
  (farOk3.famsOn.tame (r := 1) (κ := 206159054711) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b23 hd h0 ht

/-- Label `[1, 1, 1, 0, 3, 0, 2, 0, 0]` of the sector 0 of `prob`. -/
theorem value_far_b24 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 27521542007 = far.value d t 274878470007 :=
  value_far (r := ⟨11, 4, [(0, 0), (1, 1), (2, 2), (4, 3), (6, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1),
    ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1,
    0, 0, 0], [0, 0, 1, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b24 : Tame fun d t => prob.value d t 27521542007 :=
  (farOk4.famsOn.tame (r := 1) (κ := 274878470007) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b24 hd h0 ht

/-- Label `[2, 1, 1, 0, 1, 0, 2, 0, 0]` of the sector 0 of `prob`. -/
theorem value_far_b19 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 27521410936 = far.value d t 274878461816 :=
  value_far (r := ⟨11, 4, [(0, 0), (1, 1), (2, 2), (4, 3), (6, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1),
    ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1,
    0, 0, 0], [0, 0, 1, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b19 : Tame fun d t => prob.value d t 27521410936 :=
  (farOk4.famsOn.tame (r := 0) (κ := 274878461816) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b19 hd h0 ht

/-- Label `[2, 1, 0, 0, 1, 1, 0, 3, 0]` of the sector 6 of `prob`. -/
theorem value_far_b27 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 440611071608 = far.value d t 343598004088 :=
  value_far (r := ⟨17, 5, [(0, 0), (1, 1), (4, 2), (5, 3), (7, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1),
    ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1, -1, 0, 1, 0]], [[1, 0, 0, 0, 0], [0,
    1, 0, 0, 0], [-1, -1, 0, 1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b27 : Tame fun d t => prob.value d t 440611071608 :=
  (farOk5.famsOn.tame (r := 1) (κ := 343598004088) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b27 hd h0 ht

/-- Label `[2, 1, 0, 0, 1, 1, 0, 2, 0]` of the sector 6 of `prob`. -/
theorem value_far_b18 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 440342636152 = far.value d t 343597938552 :=
  value_far (r := ⟨17, 5, [(0, 0), (1, 1), (4, 2), (5, 3), (7, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1),
    ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1, -1, 0, 1, 0]], [[1, 0, 0, 0, 0], [0,
    1, 0, 0, 0], [-1, -1, 0, 1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b18 : Tame fun d t => prob.value d t 440342636152 :=
  (farOk5.famsOn.tame (r := 0) (κ := 343597938552) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b18 hd h0 ht

/-- Label `[1, 1, 1, 1, 1, 0, 3, 0, 0]` of the sector 0 of `prob`. -/
theorem value_far_b41 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 27538192247 = far.value d t 412326786935 :=
  value_far (r := ⟨11, 6, [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 5)], [[1, 0, 0, 0], [0,
    1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1,
    1), ([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]], [[1, 0, 0,
    0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_b41 : Tame fun d t => prob.value d t 27538192247 :=
  (farOk6.famsOn.tame (r := 1) (κ := 412326786935) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_b41 hd h0 ht

/-- Label `[0, 2, 1, 3, 0, 2, 0, 0, 0]` of the sector 26 of `prob`. -/
theorem value_far_S212 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1814196295558 = far.value d t 481036372344 :=
  value_far (r := ⟨37, 7, [(1, 0), (2, 1), (3, 2), (5, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0,
    0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 0,
    1, 0], [1, 0, 0, 0], [0, 1, 0, 0]], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0,
    0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_S212 : Tame fun d t => prob.value d t 1814196295558 :=
  (farOk7.famsOn.tame (r := 1) (κ := 481036372344) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_S212 hd h0 ht

/-- Label `[0, 1, 0, 3, 1, 2, 1, 0, 0]` of the sector 26 of `prob`. -/
theorem value_far_M8 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1814213138038 = far.value d t 549756307351 :=
  value_far (r := ⟨37, 8, [(1, 0), (3, 1), (4, 2), (5, 3), (6, 4)], [[1, 0, 0, 0], [0, 1, 0,
    0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (-1, -1),
    ([[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [1, 0, 0, -1, 0]], [[0, -1, 0, 0, 0],
    [-1, 0, 0, 0, 0], [1, 0, 0, -1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_M8 : Tame fun d t => prob.value d t 1814213138038 :=
  (farOk8.famsOn.tame (r := 1) (κ := 549756307351) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_M8 hd h0 ht

/-- Label `[1, 0, 0, 2, 3, 0, 3, 0, 0]` of the sector 25 of `prob`. -/
theorem value_far_Bt (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745525245543 = far.value d t 618475329927 :=
  value_far (r := ⟨36, 9, [(0, 0), (3, 1), (4, 2), (6, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0,
    0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0,
    0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0,
    1]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_Bt : Tame fun d t => prob.value d t 1745525245543 :=
  (farOk9.famsOn.tame (r := 2) (κ := 618475329927) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_Bt hd h0 ht

/-- Label `[0, 2, 0, 3, 0, 2, 1, 0, 0]` of the sector 26 of `prob`. -/
theorem value_far_V (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1814213072518 = far.value d t 137438984329 :=
  value_far (r := ⟨37, 2, [(1, 1), (3, 0), (5, 2), (6, 3)], [[1, 0, 0, 1], [0, 1, 0, 0], [0,
    -1, -1, -1], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, -1, -1]], (-1, -1),
    ([[0, -1, 0, 0], [-1, 0, 0, 0], [1, 0, -1, 0]], [[0, -1, 0, 0], [-1, 0, 0, 0],
    [0, 0, -1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[3, 0, 0, 0, 3, 0, 3, 0, 0]` of the sector 25 of `prob`. -/
theorem value_far_lu (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745525237353 = far.value d t 2457 :=
  value_far (r := ⟨36, 0, [(0, 1), (4, 0), (6, 2)], [[0, 1, 0, 1], [1, 0, 0, 0], [0, 0, 1, 1],
    [0, 0, 0, 1]], [[0, 1, 0], [1, 0, 0], [0, 0, 1]], (1, -1), ([[1, 0, 0], [0, 1,
    0], [0, 0, 1]], [[0, -1, 0], [-1, 0, 0], [0, 0, -1]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tame_lu : Tame fun d t => prob.value d t 1745525237353 :=
  (farOk0.famsOn.tame (r := 2) (κ := 2457) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_lu hd h0 ht

/-- Label `[0, 0, 0, 3, 3, 0, 3, 0, 0]` of the sector 25 of `prob`. -/
theorem value_far_oneu (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745525249638 = far.value d t 68719479193 :=
  value_far (r := ⟨36, 1, [(3, 0), (4, 1), (6, 2)], [[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1],
    [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1,
    0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[0, 1, 1, 3, 0, 1, 0, 0, 0]` of the sector 25 of `prob`. -/
theorem value_far_oneo (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745475770230 = far.value d t 687194798455 :=
  value_far (r := ⟨36, 10, [(1, 0), (2, 1), (3, 2), (5, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0,
    0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 0,
    1, 0], [1, 0, 0, 0], [0, 1, 0, 0]], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0,
    0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetThree.Num

end
