/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.CutTarget

/-!
# The left side of a cut certificate, for evaluation in the kernel

`tgLabels k (cutSide l)` and the check `tgOk N (cutSide l)` use powers, binomial coefficients and
decidable propositions, which the kernel evaluates slowly. `sideK b l` and `sideOkK N l` are the same
list and a sufficient check, written with recursors and arithmetic of natural numbers. For a target
with 3000 labels this saves most of the time and of the memory.

* `sideK_eq`: the two lists are equal.
* `tgOk_cutSide`: the check `sideOkK` implies `tgOk`.
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

/-- The coefficients of `(d - 4) ^ j`: exponents of `d` and integers. -/
def row4 (j : ℕ) : List (ℕ × ℤ) :=
  cif Nat.beq j (nat_lit 0) then [(nat_lit 0, .ofNat (nat_lit 1))]
  else cif Nat.beq j (nat_lit 1) then [(nat_lit 0, .negSucc (nat_lit 3)),
    (nat_lit 1, .ofNat (nat_lit 1))]
  else cif Nat.beq j (nat_lit 2) then [(nat_lit 0, .ofNat (nat_lit 16)),
    (nat_lit 1, .negSucc (nat_lit 7)), (nat_lit 2, .ofNat (nat_lit 1))]
  else cif Nat.beq j (nat_lit 3) then [(nat_lit 0, .negSucc (nat_lit 63)),
    (nat_lit 1, .ofNat (nat_lit 48)), (nat_lit 2, .negSucc (nat_lit 11)),
    (nat_lit 3, .ofNat (nat_lit 1))]
  else cif Nat.beq j (nat_lit 4) then [(nat_lit 0, .ofNat (nat_lit 256)),
    (nat_lit 1, .negSucc (nat_lit 255)), (nat_lit 2, .ofNat (nat_lit 96)),
    (nat_lit 3, .negSucc (nat_lit 15)), (nat_lit 4, .ofNat (nat_lit 1))]
  else cif Nat.beq j (nat_lit 5) then [(nat_lit 0, .negSucc (nat_lit 1023)),
    (nat_lit 1, .ofNat (nat_lit 1280)), (nat_lit 2, .negSucc (nat_lit 639)),
    (nat_lit 3, .ofNat (nat_lit 160)), (nat_lit 4, .negSucc (nat_lit 19)),
    (nat_lit 5, .ofNat (nat_lit 1))]
  else (List.range (j + 1)).map fun m => (m, (-4) ^ (j - m) * (j.choose m : ℤ))

theorem row4_eq (j : ℕ) :
    row4 j = (List.range (j + 1)).map fun m => (m, (-4) ^ (j - m) * (j.choose m : ℤ)) := by
  rcases j with _ | _ | _ | _ | _ | _ | j
  iterate 6 decide +kernel
  rfl

/-- The sum of a list of integers. -/
def sumK (n : List ℤ) : ℤ := List.rec (.ofNat (nat_lit 0)) (fun x _ ih => Int.add x ih) n

theorem sumK_eq : ∀ n : List ℤ, sumK n = n.sum
  | [] => rfl
  | x :: n => (congrArg (x + ·) (sumK_eq n)).trans List.sum_cons.symm

/-- The sum of a list of integers is even. -/
def evenK (n : List ℤ) : Bool := Nat.beq (Nat.mod (Int.natAbs (sumK n)) (nat_lit 2)) (nat_lit 0)

theorem evenK_iff (n : List ℤ) : evenK n = true ↔ n.sum % 2 = 0 := by
  rw [evenK, sumK_eq, Nat.beq_eq]
  change n.sum.natAbs % 2 = 0 ↔ _
  omega

/-- A polynomial in `t` and `d - 4`, with the sign `b`, as a polynomial in `d` and `t`. -/
def polyK (b : Bool) (p : Poly3) : List (ℕ × ℕ × ℤ) :=
  List.rec [] (fun w _ ih => List.rec ih (fun u _ ih' =>
    (u.1, w.1, Int.mul (cif b then w.2.2.2 else Int.neg w.2.2.2) u.2) :: ih') (row4 w.2.1)) p

theorem polyK_eq (b : Bool) (p : Poly3) : polyK b p =
    (cutPoly p).map fun w => (w.1, w.2.1, if b = true then w.2.2.2 else -w.2.2.2) := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    have h (l : List (ℕ × ℤ)) : (List.rec (polyK b p) (fun u _ ih' =>
        (u.1, w.1, Int.mul (cif b then w.2.2.2 else Int.neg w.2.2.2) u.2) :: ih') l :
          List (ℕ × ℕ × ℤ)) = (l.map fun u => (u.1, w.1,
            if b = true then w.2.2.2 * u.2 else -(w.2.2.2 * u.2))) ++ polyK b p := by
      induction l with
      | nil => rfl
      | cons u l ih' =>
        rw [List.map_cons, List.cons_append, ← ih']
        cases b
        · exact congrArg (fun x => (u.1, w.1, x) :: _) (Int.neg_mul _ _)
        · rfl
    refine (h (row4 w.2.1)).trans ?_
    have hc : cutPoly (w :: p) = cutMon w ++ cutPoly p := List.flatMap_cons
    rw [ih, row4_eq, hc, List.map_append, cutMon, List.map_map, List.map_map]
    rfl

/-- The left side of a cut certificate as a combination of labels, for the kernel. Here `b` is the
label of the sector with all digits zero. -/
noncomputable def sideK (b : ℕ) (l : List (List ℤ × Poly3)) : List (ℕ × List (ℕ × ℕ × ℤ)) :=
  List.rec [] (fun u _ ih => (Nat.add b (shPack u.1), polyK (evenK u.1) u.2) :: ih) l

theorem sideK_eq {k b : ℕ} (hb : b = k * 16 ^ 9) (l : List (List ℤ × Poly3)) :
    sideK b l = tgLabels k (cutSide l) := by
  subst hb
  induction l with
  | nil => rfl
  | cons u l ih =>
    have h : tgLabels k (cutSide (u :: l)) = (packLab k u.1, (cutPoly u.2).map fun w =>
      (w.1, w.2.1, if u.1.sum % 2 = 0 then w.2.2.2 else -w.2.2.2)) :: tgLabels k (cutSide l) := rfl
    rw [h, ← ih]
    refine congrArg (fun x => (packLab k u.1, x) :: _) ((polyK_eq _ _).trans ?_)
    simp only [evenK_iff]

/-- The powers from the number `j` on are between `-6` and `9`, and not positive from `N` on. -/
noncomputable def digK (N : ℕ) (n : List ℤ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun x _ ih j => cif Int.rec (fun a => cif Nat.ble N j
    then Nat.beq a (nat_lit 0) else Nat.ble a (nat_lit 9)) (fun a => Nat.ble a (nat_lit 5)) x
    then ih (Nat.succ j) else false) n

theorem digK_sound {N : ℕ} : ∀ {n : List ℤ} {j : ℕ}, digK N n j = true → ∀ i < n.length,
    -6 ≤ n.getD i 0 ∧ n.getD i 0 ≤ 9 ∧ (N ≤ j + i → n.getD i 0 ≤ 0)
  | [], _, _, i, hi => absurd hi i.not_lt_zero
  | x :: n, j, h, i, hi => by
    have h' : (cif (Int.rec (fun a => cif Nat.ble N j then Nat.beq a 0 else Nat.ble a 9)
        (fun a => Nat.ble a 5) x : Bool) then digK N n (j + 1) else false) = true := h
    rcases hb : (Int.rec (fun a => cif Nat.ble N j then Nat.beq a 0 else Nat.ble a 9)
        (fun a => Nat.ble a 5) x : Bool) with _ | _
    · rw [hb] at h'; exact absurd h' Bool.false_ne_true
    rw [hb] at h'
    rcases i with _ | i
    · rw [List.getD_cons_zero, Nat.add_zero]
      cases x with
      | ofNat a =>
        rcases hc : Nat.ble N j with _ | _
        · have h1 : (cif Nat.ble N j then Nat.beq a 0 else Nat.ble a 9) = true := hb
          rw [hc] at h1
          have h2 : a ≤ 9 := Nat.le_of_ble_eq_true h1
          have h3 : ¬ N ≤ j := fun h => by rw [Nat.ble_eq_true_of_le h] at hc; cases hc
          simp only [Int.ofNat_eq_natCast]
          exact ⟨by omega, by omega, fun h => absurd h h3⟩
        · have h1 : (cif Nat.ble N j then Nat.beq a 0 else Nat.ble a 9) = true := hb
          rw [hc] at h1
          have h2 : a = 0 := Nat.eq_of_beq_eq_true h1
          subst h2
          exact ⟨by decide, by decide, fun _ => le_rfl⟩
      | negSucc a =>
        have h2 : a ≤ 5 := Nat.le_of_ble_eq_true hb
        rw [Int.negSucc_eq]
        exact ⟨by omega, by omega, fun _ => by omega⟩
    · rw [List.getD_cons_succ]
      have h1 := digK_sound h' i (Nat.lt_of_succ_lt_succ hi)
      rwa [Nat.add_right_comm, Nat.add_assoc] at h1

/-- The left side of a cut certificate has labels in range, for the kernel. -/
noncomputable def sideOkK (N : ℕ) (l : List (List ℤ × Poly3)) : Bool :=
  l.all fun u => cif Nat.beq (List.length u.1) (nat_lit 9) then
    cif digK N u.1 (nat_lit 0) then u.2.all fun w => Nat.beq w.2.2.1 (nat_lit 0) else false
    else false

theorem cif_true {a b : Bool} (h : (cif a then b else false) = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem mem_cutMon {w v : ℕ × ℕ × ℕ × ℤ} (h : v ∈ cutMon w) : v.2.2.1 = w.2.2.1 := by
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 h
  rfl

/-- **The check of the left side.** -/
theorem tgOk_cutSide {N : ℕ} {l : List (List ℤ × Poly3)} (h : sideOkK N l = true) :
    tgOk N (cutSide l) = true := by
  rw [tgOk, cutSide, List.all_map, List.all_eq_true]
  intro u hu
  obtain ⟨h1, h'⟩ := cif_true (List.all_eq_true.1 h u hu)
  obtain ⟨h2, h3⟩ := cif_true h'
  have h1' : u.1.length = 9 := Nat.eq_of_beq_eq_true h1
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨h1', fun j hj => ?_, fun w hw => ?_⟩
  · have h7 := digK_sound h2 j (hj.trans_eq h1'.symm)
    rwa [Nat.zero_add] at h7
  · obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
    exact (mem_cutMon hw).trans (Nat.eq_of_beq_eq_true (List.all_eq_true.1 h3 v hv))

end QED.DimReg.GaussCert
