/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Perm
public import QED.DimReg.GaussCert.Prod
public import QED.FourLoop.SetThree.Num.Exist
public import QED.FourLoop.SetThree.Num.StartTables
public import QED.FourLoop.SetThree.Num.StartTablesLow

/-!
# Labels that are products of one and two loops

`value_split`: a label of `prob` corresponds, after a change of the momenta, to a label of a sector
of `shell` whose lines split, so its value is the product of a value of `oneLoop` and a value of
`twoLoop`. Only the first factor depends on the squared photon mass. The file lists nine such
labels of the sector 0, and three masters on the mass shell.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

/-! ### All sectors together -/

/-- The sectors of `shell`, and after them the sectors of `prob`. -/
def joined : Prob := ⟨3, -1, 0, shell.secs ++ prob.secs⟩

theorem joined_sq (t : ℝ) : joined.sq t = -1 := by simp [Prob.sq, joined]

theorem length_shell : shell.secs.length = 21 := rfl

theorem joined_sec_shell {k : ℕ} (hk : k < 21) : joined.sec k = shell.sec k := by
  rw [Prob.sec, Prob.sec, joined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rwa [length_shell])]

theorem joined_sec_prob (k : ℕ) : joined.sec (k + 21) = prob.sec k := by
  rw [Prob.sec, Prob.sec, joined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_shell]; omega), length_shell, Nat.add_sub_cancel]

theorem shell_le {k : ℕ} (hk : k < 21) : (shell.sec k).N + (shell.sec k).M ≤ 9 := by
  have h : ∀ k < 21, (shell.sec k).N + (shell.sec k).M ≤ 9 := by decide +kernel
  exact h k hk

theorem value_joined_shell {κ : ℕ} (hκ : κ / 16 ^ 9 < 21) :
    joined.value d t κ = shell.value d t κ := by
  have h := Prob.value_shift (P := joined) (P₁ := shell) (d := d) (t := t) (κ := κ) (c := 0)
    rfl rfl rfl (joined_sec_shell hκ) (shell_le hκ)
  rwa [zero_mul, add_zero] at h

theorem value_joined_prob (κ : ℕ) :
    joined.value d t (κ + 21 * 16 ^ 9) = prob.value d t κ :=
  Prob.value_shift rfl rfl rfl (joined_sec_prob _) (prob_le _)

/-! ### All labels have values -/

theorem fine_congr {P P₁ : Prob} {k k₁ : ℕ} (hL : P.L = P₁.L) (hsq : P.sq t = P₁.sq t)
    (hs : P.sec k = P₁.sec k₁) (h : P₁.Fine d t k₁) : P.Fine d t k := by
  have key (S : Sec) (L : ℕ) (hS : S = P₁.sec k₁) (hL : L = P₁.L) :
      (S.form L t).Lines S.lines (P₁.sq t) ∧ (S.form L t).Valued S.lines d (P₁.sq t) := by
    subst hS hL
    exact h
  rw [Prob.Fine, hsq]
  exact key _ _ hs hL

theorem shell_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 21) : shell.Fine d t k := by
  interval_cases k
  exacts [shellOk0.fine hd ht, shellOk1.fine hd ht, shellOk2.fine hd ht, shellOk3.fine hd ht,
    shellOk4.fine hd ht, shellOk5.fine hd ht, shellOk6.fine hd ht, shellOk7.fine hd ht,
    shellOk8.fine hd ht, shellOk9.fine hd ht, shellOk10.fine hd ht, shellOk11.fine hd ht,
    shellOk12.fine hd ht, shellOk13.fine hd ht, shellOk14.fine hd ht, shellOk15.fine hd ht,
    shellOk16.fine hd ht, shellOk17.fine hd ht, shellOk18.fine hd ht, shellOk19.fine hd ht,
    shellOk20.fine hd ht]

theorem oneLoop_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 3) : oneLoop.Fine d t k := by
  interval_cases k
  exacts [oneOk0.fine hd ht, oneOk1.fine hd ht, oneOk2.fine hd ht]

theorem twoLoop_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 4) : twoLoop.Fine d t k := by
  interval_cases k
  exacts [twoOk0.fine hd ht, twoOk1.fine hd ht, twoOk2.fine hd ht, twoOk3.fine hd ht]

theorem joined_fine_shell (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 21) : joined.Fine d t k :=
  fine_congr (P₁ := shell) rfl (by rw [joined_sq, shell_sq]) (joined_sec_shell hk)
    (shell_fine hd ht hk)

theorem joined_fine_prob (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 31) :
    joined.Fine d t (k + 21) :=
  fine_congr (P₁ := prob) rfl (by rw [joined_sq, prob_sq]) (joined_sec_prob k)
    ((fams k hk).fine hd ht)

/-! ### Changes of the momenta -/

/-- **A label of `prob` as a label of `shell`.** -/
theorem value_perm {r : Perm} {κ κ' : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined (κ + 21 * 16 ^ 9) κ' = true)
    (hk : κ / 16 ^ 9 < 31 ∧ κ / 16 ^ 9 + 21 = r.k ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21) :
    prob.value d t κ = shell.value d t κ' := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [← value_joined_prob, ← value_joined_shell (h3 ▸ h4)]
  exact Perm.value_eq hr h0 ht.le (h2 ▸ joined_fine_prob hd ht h1) (joined_fine_shell hd ht h4)
    ((Nat.add_mul_div_right _ _ (by positivity)).trans h2) h3 hf

/-- Two labels of `shell` which correspond. -/
theorem value_perm_shell {r : Perm} {κ κ' : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined κ κ' = true)
    (hk : κ / 16 ^ 9 = r.k ∧ r.k < 21 ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21) :
    shell.value d t κ = shell.value d t κ' := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [← value_joined_shell (h1 ▸ h2), ← value_joined_shell (h3 ▸ h4)]
  exact Perm.value_eq hr h0 ht.le (joined_fine_shell hd ht h2) (joined_fine_shell hd ht h4)
    h1 h3 hf

/-- The value of a label of `shell` whose lines split. -/
theorem value_shell_prod {κ κ₁ κ₂ : ℕ} (hd : Irr d) (ht : 0 < t)
    (h : prodOk shell oneLoop twoLoop κ κ₁ κ₂ = true)
    (hk : κ₁ / 16 ^ 9 < 3 ∧ κ₂ / 16 ^ 9 < 4) :
    shell.value d t κ = oneLoop.value d t κ₁ * twoLoop.value d t κ₂ :=
  Prob.value_prod h (oneLoop_fine hd ht hk.1) (twoLoop_fine hd ht hk.2)
    (by rw [oneLoop_sq, shell_sq]) (by rw [twoLoop_sq, shell_sq])

/-- **A label of `prob` as a product.** -/
theorem value_split {r : Perm} {κ κ' κ₁ κ₂ : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined (κ + 21 * 16 ^ 9) κ' = true)
    (hk : κ / 16 ^ 9 < 31 ∧ κ / 16 ^ 9 + 21 = r.k ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21)
    (h : prodOk shell oneLoop twoLoop κ' κ₁ κ₂ = true)
    (hk' : κ₁ / 16 ^ 9 < 3 ∧ κ₂ / 16 ^ 9 < 4) :
    prob.value d t κ = oneLoop.value d t κ₁ * twoLoop.value d t κ₂ :=
  (value_perm hd h0 ht hr hf hk).trans (value_shell_prod hd ht h hk')

/-- A label of `shell` as a product. -/
theorem value_split_shell {r : Perm} {κ κ' κ₁ κ₂ : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined κ κ' = true)
    (hk : κ / 16 ^ 9 = r.k ∧ r.k < 21 ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21)
    (h : prodOk shell oneLoop twoLoop κ' κ₁ κ₂ = true)
    (hk' : κ₁ / 16 ^ 9 < 3 ∧ κ₂ / 16 ^ 9 < 4) :
    shell.value d t κ = oneLoop.value d t κ₁ * twoLoop.value d t κ₂ :=
  (value_perm_shell hd h0 ht hr hf hk).trans (value_shell_prod hd ht h hk')

/-! ### The labels -/

/-- Label `[0, 1, 1, 3, 0, 0, 1, 0, 0]` of the sector 0: the electron line, and two photons without mass and an electron. -/
theorem value_one_o (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 27504580470 =
    oneLoop.value d t 137438953481 * twoLoop.value d t 1911 :=
  value_split (r := ⟨21, 18, [(1, 1), (2, 2), (3, 0), (6, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]],
      [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]])⟩)
    (κ' := 1236950611833) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[0, 0, 0, 3, 0, 2, 2, 1, 0]` of the sector 0: the electron line, and three electrons. -/
theorem value_one_s (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 27791890022 =
    oneLoop.value d t 137438953481 * twoLoop.value d t 68719478664 :=
  value_split (r := ⟨21, 19, [(3, 0), (5, 1), (6, 2), (7, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]],
      [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]])⟩)
    (κ' := 1305670088841) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[0, 0, 0, 3, 0, 3, 0, 3, 0]` of the sector 0: the electron line, and two independent electrons. -/
theorem value_one_u (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 28296255078 =
    oneLoop.value d t 137438953481 * twoLoop.value d t 137438953625 :=
  value_split (r := ⟨21, 20, [(3, 0), (5, 1), (7, 2)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1,
      0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0],
      [0, 0, 1]])⟩)
    (κ' := 1374389537177) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[3, 1, 1, 0, 0, 0, 1, 0, 0]` of the sector 0: the massive photon, and two photons without mass and an electron. -/
theorem value_l_o (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 27504568185 =
    oneLoop.value d t 68719476745 * twoLoop.value d t 1911 :=
  value_split (r := ⟨21, 15, [(0, 0), (1, 1), (2, 2), (6, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]],
      [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]])⟩)
    (κ' := 1030792181625) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[3, 0, 0, 0, 0, 2, 2, 1, 0]` of the sector 0: the massive photon, and three electrons. -/
theorem value_l_s (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 27791877737 =
    oneLoop.value d t 68719476745 * twoLoop.value d t 68719478664 :=
  value_split (r := ⟨21, 16, [(0, 0), (5, 1), (6, 2), (7, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]],
      [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]])⟩)
    (κ' := 1099511658633) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[3, 0, 0, 0, 0, 3, 0, 3, 0]` of the sector 0: the massive photon, and two independent electrons. -/
theorem value_l_u (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 28296242793 =
    oneLoop.value d t 68719476745 * twoLoop.value d t 137438953625 :=
  value_split (r := ⟨21, 17, [(0, 0), (5, 1), (7, 2)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1,
      0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0],
      [0, 0, 1]])⟩)
    (κ' := 1168231106969) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[1, 1, 1, 2, 0, 0, 1, 0, 0]` of the sector 0: the massive photon and the electron, and two photons without mass and an electron. -/
theorem value_b_o (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 27504576375 =
    oneLoop.value d t 135 * twoLoop.value d t 1911 :=
  value_split (r := ⟨21, 12, [(0, 0), (1, 2), (2, 3), (3, 1), (6, 4)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0,
      0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0,
      1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]])⟩)
    (κ' := 824634210183) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[1, 0, 0, 2, 0, 2, 2, 1, 0]` of the sector 0: the massive photon and the electron, and three electrons. -/
theorem value_b_s (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 27791885927 =
    oneLoop.value d t 135 * twoLoop.value d t 68719478664 :=
  value_split (r := ⟨21, 13, [(0, 0), (3, 1), (5, 2), (6, 3), (7, 4)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0,
      0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0,
      -1, 1, 0]], [[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, -1, 1, 0]])⟩)
    (κ' := 893353691271) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[1, 0, 0, 2, 0, 3, 0, 3, 0]` of the sector 0: the massive photon and the electron, and two independent electrons. -/
theorem value_b_u (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : prob.value d t 28296250983 =
    oneLoop.value d t 135 * twoLoop.value d t 137438953625 :=
  value_split (r := ⟨21, 14, [(0, 0), (3, 1), (5, 2), (7, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
      [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])⟩)
    (κ' := 962072713607) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I18` is a tadpole times a two-loop integral. -/
theorem value_I18 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : shell.value d t 68719478647 =
    oneLoop.value d t 137438953479 * twoLoop.value d t 137438953591 :=
  value_split_shell (r := ⟨1, 20, [(0, 0), (1, 1), (2, 2)], [[1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1,
      0, 0], [0, 1, -1], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1, -1], [0, 0, 1]], [[1, 0, 0], [0, 1,
      0], [0, 0, 1]])⟩)
    (κ' := 1374389536631) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I15` is a tadpole times a two-loop integral. -/
theorem value_I15 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : shell.value d t 274877937527 =
    oneLoop.value d t 137438953479 * twoLoop.value d t 68719478647 :=
  value_split_shell (r := ⟨4, 19, [(0, 1), (1, 0), (2, 2), (3, 3)], [[0, 1, 1, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
      1]], [[-1, 1, 1], [1, 0, -1], [0, 0, 1]], (1, -1), ([[0, -1, 1, 0], [1, 1, -1, 0], [-1, 0, 1,
      0]], [[0, -1, 0, 0], [-1, 0, 0, 0], [1, 0, -1, 0]])⟩)
    (κ' := 1305670088567) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I16` is a tadpole times a two-loop integral. -/
theorem value_I16 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : shell.value d t 343597414263 =
    oneLoop.value d t 137438953479 * twoLoop.value d t 1911 :=
  value_split_shell (r := ⟨5, 18, [(0, 0), (1, 3), (2, 1), (3, 2)], [[1, 1, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0,
      1]], [[1, -1, -1], [0, 1, 0], [0, 0, 1]], (-1, -1), ([[-1, 1, 0, 0], [0, 0, -1, 0], [0, -1, 1,
      0]], [[-1, 0, 0, 0], [0, 0, -1, 0], [0, -1, 1, 0]])⟩)
    (κ' := 1236950611831) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetThree.Num

end
