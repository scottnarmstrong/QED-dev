/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleKey.Orders
public import QED.FourLoop.SetThree.Num.PoleAll.Sector0
public import QED.FourLoop.SetThree.Num.PoleAll.Sector1
public import QED.FourLoop.SetThree.Num.PoleAll.Sector3
public import QED.FourLoop.SetThree.Num.PoleAll.Sector4
public import QED.FourLoop.SetThree.Num.PoleAll.Sector5
public import QED.FourLoop.SetThree.Num.PoleAll.Sector6
public import QED.FourLoop.SetThree.Num.PoleAll.Sector7
public import QED.FourLoop.SetThree.Num.PoleAll.Sector9
public import QED.FourLoop.SetThree.Num.PoleAll.Sector10
public import QED.FourLoop.SetThree.Num.PoleAll.Sector11
public import QED.FourLoop.SetThree.Num.PoleAll.Sector12
public import QED.FourLoop.SetThree.Num.PoleAll.Sector14
public import QED.FourLoop.SetThree.Num.PoleAll.Sector15
public import QED.FourLoop.SetThree.Num.PoleAll.Sector16
public import QED.FourLoop.SetThree.Num.PoleAll.Sector18
public import QED.FourLoop.SetThree.Num.PoleAll.Sector19
public import QED.FourLoop.SetThree.Num.PoleAll.Sector21
public import QED.FourLoop.SetThree.Num.PoleAll.Sector22
public import QED.FourLoop.SetThree.Num.PoleAll.Sector23

/-!
# The proposition `Poles` from look-ups

`poles_of_bound` gives `Poles prob O` for every list `O` of labels and orders that are found in the
tables. The hypothesis is a finite check for the kernel.
-/

@[expose] public section

open QED.DimReg.GaussCert Filter Topology

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- **The look-up of a label** in the tables of `PoleAll`, for the 19 sectors with three loops:
`true` if they give the order `p`. -/
noncomputable def allBound (κ p : ℕ) : Bool :=
  match κ / 16 ^ 9 with
  | 0 => faces0.bound 0 κ p
  | 1 => faces1.bound 1 κ p
  | 3 => faces3.bound 3 κ p
  | 4 => faces4.bound 4 κ p
  | 5 => faces5.bound 5 κ p
  | 6 => faces6.bound 6 κ p
  | 7 => faces7.bound 7 κ p
  | 9 => faces9.bound 9 κ p
  | 10 => faces10.bound 10 κ p
  | 11 => faces11.bound 11 κ p
  | 12 => faces12.bound 12 κ p
  | 14 => faces14.bound 14 κ p
  | 15 => faces15.bound 15 κ p
  | 16 => faces16.bound 16 κ p
  | 18 => faces18.bound 18 κ p
  | 19 => faces19.bound 19 κ p
  | 21 => faces21.bound 21 κ p
  | 22 => faces22.bound 22 κ p
  | 23 => faces23.bound 23 κ p
  | _ => false

/-- A label with a successful look-up has the order `p`. -/
theorem hasPole_of_allBound {κ p : ℕ} (h : allBound κ p = true) : HasPole κ p := by
  unfold allBound at h
  split at h
  · exact fun T₀ h₀ => isBigO0 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO1 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO3 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO4 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO5 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO6 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO7 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO9 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO10 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO11 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO12 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO14 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO15 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO16 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO18 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO19 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO21 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO22 h toFour_le toFour_irr h₀
  · exact fun T₀ h₀ => isBigO23 h toFour_le toFour_irr h₀
  · exact absurd h Bool.false_ne_true

/-- **The proposition `Poles` from look-ups**: each label of the list has its order in the tables
of this folder or in those of the masters. -/
theorem poles_of_bound {O : List (ℕ × ℕ)}
    (h : O.all (fun u => allBound u.1 u.2 || PoleKey.keyBound u.1 u.2) = true) : Poles prob O :=
  poles_of_hasPole fun u hu => by
    have h1 := List.all_eq_true.1 h u hu
    rw [Bool.or_eq_true] at h1
    exact h1.elim hasPole_of_allBound PoleKey.hasPole_of_keyBound

end QED.FourLoop.SetThree.Num.PoleAll

end
