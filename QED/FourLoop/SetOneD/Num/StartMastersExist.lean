/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartStill
public import QED.FourLoop.SetOneD.Num.StartMastersCheck

/-!
# The masters with three loops have expansions at `s = 0`

`masterKey`: the packed labels of the 36 masters, in the order of the table. `still0`, …: their
sectors have the same exponents at `s = 0` as at `s > 0`. `master_expansion`: so the masters have
expansions to every order.
-/

@[expose] public section

open Polynomial QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num

open Rel

theorem still0 : Still 0 :=
  still_of_ok (τ := tab0) (U := rows0) (w := [5, 5, 5])
    (h := 4) (C := cone0) (D := -1)
    (A := [[0, 0, -1], [0, -1, 0], [-1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still1 : Still 1 :=
  still_of_ok (τ := tab1) (U := rows1) (w := [8, 8, 12, 12])
    (h := 11) (C := cone1) (D := -1)
    (A := [[0, -1, 0, 0], [-1, 0, 0, 0], [0, 0, -1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still2 : Still 2 :=
  still_of_ok (τ := tab2) (U := rows2) (w := [8, 8, 12, 12])
    (h := 11) (C := cone2) (D := -1)
    (A := [[0, -1, 0, 0], [-1, 0, 0, 0], [0, 0, -1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still3 : Still 3 :=
  still_of_ok (τ := tab3) (U := rows3) (w := [7, 14, 10, 10])
    (h := 11) (C := cone3) (D := -1)
    (A := [[-1, 0, 0, 0], [0, 0, -1, 0], [0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still5 : Still 5 :=
  still_of_ok (τ := tab5) (U := rows5) (w := [6, 6, 11, 11])
    (h := 9) (C := cone5) (D := -1)
    (A := [[0, 0, 0, -1], [0, 0, -1, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still6 : Still 6 :=
  still_of_ok (τ := tab6) (U := rows6) (w := [16, 16, 16, 16])
    (h := 17) (C := cone6) (D := -1)
    (A := [[-1, -1, -1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still7 : Still 7 :=
  still_of_ok (τ := tab7) (U := rows7) (w := [16, 16, 16, 16])
    (h := 17) (C := cone7) (D := -1)
    (A := [[-1, -1, -1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still8 : Still 8 :=
  still_of_ok (τ := tab8) (U := rows8) (w := [16, 16, 15, 15, 23])
    (h := 23) (C := cone8) (D := -1)
    (A := [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still9 : Still 9 :=
  still_of_ok (τ := tab9) (U := rows9) (w := [16, 16, 24, 20, 24])
    (h := 27) (C := cone9) (D := -1)
    (A := [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still12 : Still 12 :=
  still_of_ok (τ := tab12) (U := rows12) (w := [16, 17, 17, 22, 22])
    (h := 25) (C := cone12) (D := -1)
    (A := [[-1, 0, 0, 0, 0], [0, 0, 0, -1, 0], [0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still15 : Still 15 :=
  still_of_ok (τ := tab15) (U := rows15) (w := [16, 27, 27, 27, 27])
    (h := 33) (C := cone15) (D := -1)
    (A := [[-1, 0, 0, 0, 0], [0, 0, -1, 0, 0], [0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still18 : Still 18 :=
  still_of_ok (τ := tab18) (U := rows18) (w := [13, 13, 13, 13, 24])
    (h := 20) (C := cone18) (D := -1)
    (A := [[0, 0, 0, 0, -1], [0, 0, -1, 0, 0], [-1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still19 : Still 19 :=
  still_of_ok (τ := tab19) (U := rows19) (w := [19, 19, 29, 29, 29])
    (h := 33) (C := cone19) (D := -1)
    (A := [[-1, 0, -1, -1, 0], [0, 0, -1, 0, 0], [-1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still20 : Still 20 :=
  still_of_ok (τ := tab20) (U := rows20) (w := [26, 30, 29, 29, 34, 43])
    (h := 51) (C := cone20) (D := -1)
    (A := [[0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still24 : Still 24 :=
  still_of_ok (τ := tab24) (U := rows24) (w := [30, 30, 28, 28, 28, 28])
    (h := 46) (C := cone24) (D := -1)
    (A := [[0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still25 : Still 25 :=
  still_of_ok (τ := tab25) (U := rows25) (w := [30, 30, 44, 44, 44, 44])
    (h := 63) (C := cone25) (D := -1)
    (A := [[0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still29 : Still 29 :=
  still_of_ok (τ := tab29) (U := rows29) (w := [27, 32, 32, 47, 47, 42])
    (h := 60) (C := cone29) (D := -1)
    (A := [[-1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still32 : Still 32 :=
  still_of_ok (τ := tab32) (U := rows32) (w := [34, 34, 34, 34, 50, 50])
    (h := 62) (C := cone32) (D := -1)
    (A := [[-1, 0, -1, 0, -1, 0], [0, 0, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still33 : Still 33 :=
  still_of_ok (τ := tab33) (U := rows33) (w := [28, 28, 28, 28, 28, 28])
    (h := 44) (C := cone33) (D := -1)
    (A := [[0, 0, 0, 0, -1, 0], [0, 0, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still35 : Still 35 :=
  still_of_ok (τ := tab35) (U := rows35) (w := [47, 47, 51, 51, 57, 51, 51])
    (h := 94) (C := cone35) (D := -1)
    (A := [[0, -1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem still43 : Still 43 :=
  still_of_ok (τ := tab43) (U := rows43) (w := [72, 72, 84, 84, 100, 84, 84, 100])
    (h := 179) (C := cone43) (D := -1)
    (A := [[0, -1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **The packed labels of the masters**, in the order of the table. -/
def masterKey (a : ℕ) : ℕ := [27487790967, 96207271799, 96207275895, 96207271815, 164926748535,
  508524132215, 233646225271, 233646229367, 371085178743, 439804663671, 439804655479,
  439804659575, 577243674487, 645963216759, 645963151223, 645963155319, 852121581431,
  852121646967, 1058280077175, 1058280011639, 1264438441847, 1333157918583, 1676756350839,
  1401878443895, 1745476876151, 1745475831671, 1745475827575, 2020354783095, 2020353734519,
  2226513213303, 2226512164727, 2295231641463, 2432704149367, 2432687372151, 2982980056951,
  2982711621495].getD a 0

theorem masterKey_ok : ∀ a < 36, Proper sectors (masterKey a) ∧
    deg (unpack sectors (masterKey a)) = 0 ∧
    masterKey a / 16 ^ 9 ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 15, 18, 19, 20, 24, 25,
      29, 32, 33, 35, 43] := by decide +kernel

theorem masterStill : ∀ k ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 15, 18, 19, 20, 24, 25, 29, 32, 33,
      35, 43],
    Still k := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨still0, still1, still2, still3, still5, still6, still7, still8, still9, still12,
    still15, still18, still19, still20, still24, still25, still29, still32, still33,
    still35, still43⟩

/-- The master of number `a`. -/
def masterPoint (a : ℕ) : Point := ⟨unpack sectors (masterKey a), false⟩

/-- The master of number `a` at rest. -/
def masterRest (a : ℕ) : Point := ⟨unpack sectors (masterKey a), true⟩

/-- **The masters have expansions at `s = 0`**, with the values at rest as constant terms. -/
theorem master_expansion {a : ℕ} (ha : a < 36) {d : ℝ} (hd : d ∈ Dims) (M : ℕ) :
    ∃ p : ℝ[X], p.eval 0 = (masterRest a).val d 0 ∧ Agrees ((masterPoint a).val d) p M := by
  obtain ⟨h1, h2, h3⟩ := masterKey_ok a ha
  obtain ⟨p, h4, h5⟩ := expansion_label h1 (masterStill _ h3) h2 hd M
  have hc := h5.mul (C (loopGamma d ^ (unpack sectors (masterKey a)).sector.loops)⁻¹)
  refine ⟨_, ?_, hc.congr (.of_forall fun s => ?_)⟩
  · rw [eval_mul, eval_C, h4]
    simp only [masterRest, Point.val, ite_true]
    ring
  · simp only [masterPoint, Point.val, eval_C, Bool.false_eq_true, ite_false]
    ring

end QED.FourLoop.QuenchedLoop.Num

end
