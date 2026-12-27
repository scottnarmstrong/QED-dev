/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleOrders
public import QED.FourLoop.SetThree.Num.PoleKey.Sector0
public import QED.FourLoop.SetThree.Num.PoleKey.Sector1
public import QED.FourLoop.SetThree.Num.PoleKey.Sector6
public import QED.FourLoop.SetThree.Num.PoleKey.Sector7
public import QED.FourLoop.SetThree.Num.PoleKey.Sector31
public import QED.FourLoop.SetThree.Num.PoleKey.Sector32

/-!
# The orders of the poles of the masters

`masterOrders` are the labels of the masters of the closed system that are single labels. Their
values are bounded for `d → 4`, locally uniformly for `T > 0`; this is `Poles` with the order `0`.
-/

@[expose] public section

open QED.DimReg.GaussCert Filter Topology

namespace QED.FourLoop.SetThree.Num.PoleKey

/-- **The look-up of a label of the masters** in the tables of `PoleKey`: `true` if they give the
order `p`. -/
noncomputable def keyBound (κ p : ℕ) : Bool :=
  match κ / 16 ^ 9 with
  | 0 => faces0.bound 0 κ p
  | 1 => faces1.bound 1 κ p
  | 6 => faces6.bound 6 κ p
  | 7 => faces7.bound 7 κ p
  | 25 => squareFits κ && faces31.bound 31 (κ + 6 * 16 ^ 9) p
  | 26 => squareFits κ && faces32.bound 32 (κ + 6 * 16 ^ 9) p
  | _ => false

/-- A label with a successful look-up has the order `p`. -/
theorem hasPole_of_keyBound {κ p : ℕ} (h : keyBound κ p = true) : HasPole κ p := by
  unfold keyBound at h
  split at h
  · exact fun T₀ h₀ => isBigO0 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO1 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO6 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO7 h toFour_le toFour_irr h₀
  · rw [Bool.and_eq_true] at h
    exact hasPole_of_square h.1 fun T₀ h₀ => isBigO31 h.2 toFour_le toFour_irr h₀
  · rw [Bool.and_eq_true] at h
    exact hasPole_of_square h.1 fun T₀ h₀ => isBigO32 h.2 toFour_le toFour_irr h₀
  · exact absurd h Bool.false_ne_true

/-- **The labels of the masters that are single labels**, with the order `0`. -/
def masterOrders : List (ℕ × ℕ) :=
  [(1745525249638, 0), (1745525245543, 0), (1814213072518, 0), (1814213138038, 0),
  (1814196295558, 0), (28058351206, 0), (96240961382, 0), (28058347111, 0), (28058281576, 0),
  (28326782567, 0), (28042622566, 0), (96761050742, 0), (96240957302, 0), (28058285671, 0),
  (27521480551, 0), (96240953207, 0), (27521476471, 0), (440342636152, 0), (27521410936, 0),
  (96257734518, 0), (28326721127, 0), (96257730423, 0), (27521542007, 0), (96240953223, 0),
  (440611071608, 0), (28042557031, 0), (27789850471, 0), (96509327207, 0), (27773134711, 0),
  (27521415031, 0), (96240891767, 0), (27773069176, 0), (96762099318, 0), (28310992487, 0),
  (28059334247, 0), (28043605607, 0), (27806627687, 0), (27789911927, 0), (27538192247, 0),
  (27521480567, 0), (27521419127, 0), (96492550007, 0), (440091965302, 0), (439839324022, 0),
  (439823595382, 0), (440359413367, 0), (440107755127, 0), (440091043447, 0), (440342640247, 0),
  (439839319927, 0), (439823591287, 0), (439822608247, 0), (440075188087, 0), (440108742518, 0),
  (440093013878, 0), (440090916727, 0), (439822546807, 0), (440107693943, 0), (440091965303, 0),
  (439839324023, 0), (439823595383, 0), (439822612343, 0), (439822550903, 0), (439822546808, 0),
  (440090982263, 0), (440107759479, 0), (440092030839, 0), (509078894198, 0), (508811507318, 0),
  (509062116983, 0), (508558796663, 0), (508543068023, 0), (508794664823, 0), (508542019463, 0),
  (508793616263, 0), (508559845239, 0), (508810458999, 0), (508827236215, 0), (440107693944, 0),
  (96492550023, 0), (440090916728, 0), (440090982264, 0), (509062116999, 0), (508810459015, 0)]

/-- Further labels of the sectors 25 and 26, products of integrals with one and two loops, with
their orders. -/
def productOrders : List (ℕ × ℕ) :=
  [(1745525237353, 0), (1745475770230, 2), (1745475757945, 2), (1745475766135, 2),
  (1745493726822, 0), (1745493714537, 0), (1745493722727, 0), (1814196295574, 0),
  (1814197344134, 0)]

/-- **The values of the masters are bounded** for `d → 4`, and the further products have the orders
of `productOrders`. -/
theorem poles : Poles prob (masterOrders ++ productOrders) :=
  poles_of_hasPole fun u hu => hasPole_of_keyBound (by
    have h : ∀ u ∈ masterOrders ++ productOrders, keyBound u.1 u.2 = true := by decide +kernel
    exact h u hu)

end QED.FourLoop.SetThree.Num.PoleKey

end
