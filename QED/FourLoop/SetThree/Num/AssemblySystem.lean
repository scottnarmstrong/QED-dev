/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyKeys
public import QED.FourLoop.SetThree.Num.CtRed.Limit
public import QED.FourLoop.SetThree.Num.FinalRows
public import QED.FourLoop.SetThree.Num.LimitDim
public import QED.FourLoop.SetThree.Num.LimitHolo
public import QED.FourLoop.SetThree.Num.LimitMass
public import QED.FourLoop.SetThree.Num.PoleAll.Orders
public import QED.FourLoop.SetThree.Num.System.StartRows

/-!
# Group III from the data of the closed system

`certificates_data` is the theorem `certificates` for the data of the system: what remains as a
hypothesis are the bare densities, the rows and the finite checks `Reduces`. `decimals_data` is the
theorem `decimals_of_packets` for these data, with all premises that are theorems.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

open QED.FourLoop.SetThree.Num.System (key data startValue)

/-- **The counterterms in the form for the assembly.** -/
theorem near_ctVal {S : Finset ℝ} (h2 : (2 : ℝ) ∈ S) (h4 : (4 : ℝ) ∈ S) :
    Near S fun d T => (ctVal d T).re = CtRed.ctRed.val prob d T := fun _ h0 hS =>
  (CtRed.eventually_gen (l := toFour) nhdsWithin_le_nhds
    (toFour_dims.mono fun _ h => irr_of_dims h) h0 (fun h => hS (h ▸ h2))
    fun h => hS (h ▸ h4)).mono fun _ h => CtRed.ctVal_re h

/-- **The reduction**: the data of the closed system with the finite set `S` of excluded points, for
instance `badSet`. -/
noncomputable def system (S : Finset ℝ) : Reduction := { data with bad := S }.reduction

/-- The masters are combinations of labels with a known order of the pole. -/
theorem system_key {S : Finset ℝ} {O : List (ℕ × ℕ)} (hO : ∀ κ, some κ ∈ keyLab → (κ, 0) ∈ O)
    (a : Fin 91) : ((system S).key a, (system S).order a) ∈ specialOrders ∨
      ∃ c κ, (system S).key a = [(fun _ _ => c, κ)] ∧ (κ, (system S).order a) ∈ O := by
  rcases key_cases a with h | ⟨c, κ, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨c, κ, h1, hO κ h2⟩

/-- **The certificates for the data of the closed system, from two estimates.** -/
theorem certificates_data_of_order {S : Finset ℝ} (hS : ({2, 4} : Finset ℝ) ⊆ S)
    {O : List (ℕ × ℕ)} {Y : Fin 10 → Fin 3 → Comb}
    (hY : ∀ u ∈ pairs, Small S fun d T =>
      (bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)
    (hO : ∀ κ, some κ ∈ keyLab → (κ, 0) ∈ O)
    (hV : BigO S 1 fun d T =>
      (vertexRed Y CtRed.ctRed).val prob d T - (system S).rowComb.val prob d T)
    (hD : ∀ a : Fin 91, BigO S ((System.depths.getD a 0 : ℕ) + 1) fun d T =>
      (masterSlope a).val prob d T - ((system S).derivComb a).val prob d T) :
    Certificates (system S) prob vertexComb [] [] O specialOrders :=
  certificates_of_order (Q := system S) (slope := masterSlope) hY
    (near_ctVal (hS (by simp)) (hS (by simp)))
    (Near.of_forall fun _ hd _ hT a => hasDerivAt_masters a hd hT) (system_key hO) hV hD

/-- **The certificates for the data of the closed system.** -/
theorem certificates_data {S : Finset ℝ} (hS : ({2, 4} : Finset ℝ) ⊆ S)
    {O : List (ℕ × ℕ)} {Y : Fin 10 → Fin 3 → Comb}
    (hY : ∀ u ∈ pairs, Small S fun d T =>
      (bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)
    {R : List Row} (hR : ∀ r ∈ R, r.Holds prob S)
    (hO : ∀ κ, some κ ∈ keyLab → (κ, 0) ∈ O) (hn : (O.map Prod.fst).Nodup)
    {V : List ((ℝ → ℝ → ℝ) × Row)} {D : Fin 91 → List ((ℝ → ℝ → ℝ) × Row)}
    (hVR : ∀ u ∈ V, u.2 ∈ R ∨ ∃ a : Fin 91, u.2 = ⟨key a, 0⟩)
    (hDR : ∀ a, ∀ u ∈ D a, u.2 ∈ R ∨ ∃ a : Fin 91, u.2 = ⟨key a, 0⟩)
    (hV : Reduces S O 1 (vertexRed Y CtRed.ctRed ++ (system S).rowComb.scale fun _ _ => -1) V)
    (hD : ∀ a : Fin 91, Reduces S O ((System.depths.getD a 0 : ℕ) + 1)
      (masterSlope a ++ ((system S).derivComb a).scale fun _ _ => -1) (D a)) :
    Certificates (system S) prob vertexComb [] [] O specialOrders := by
  refine certificates (Q := system S) (slope := masterSlope) hY
    (near_ctVal (hS (by simp)) (hS (by simp))) hR
    (Near.of_forall fun d hd T hT a => hasDerivAt_masters a hd hT) (system_key hO) hn
    (V := V) (D := D) (fun u hu => ?_) (fun a u hu => ?_) hV hD
  · rcases hVR u hu with h | ⟨a, h⟩
    · exact .inl h
    · exact .inr ⟨a, h.trans (congrArg (Row.mk _) (by exact neg_zero.symm))⟩
  · rcases hDR a u hu with h | ⟨a, h⟩
    · exact .inl h
    · exact .inr ⟨a, h.trans (congrArg (Row.mk _) (by exact neg_zero.symm))⟩

/-- **Decimals of group III from the open parts**: the bare densities `Y` of the pairs, the orders
of the two differences, the checks of the system, the enclosures `X` and the quadrature. All other
premises of `decimals_of_packets` are theorems. -/
theorem decimals_data_of_order {S : Finset ℝ} (hS : ({1, 2, 4, 16} : Finset ℝ) ⊆ S)
    {O : List (ℕ × ℕ)} {Y : Fin 10 → Fin 3 → Comb}
    (hY : ∀ u ∈ pairs, Small S fun d T =>
      (bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)
    (hP : O.all (fun u => PoleAll.allBound u.1 u.2 || PoleKey.keyBound u.1 u.2) = true)
    (hO : ∀ κ, some κ ∈ keyLab → (κ, 0) ∈ O)
    (hV : BigO S 1 fun d T =>
      (vertexRed Y CtRed.ctRed).val prob d T - (system S).rowComb.val prob d T)
    (hD : ∀ a : Fin 91, BigO S ((System.depths.getD a 0 : ℕ) + 1) fun d T =>
      (masterSlope a).val prob d T - ((system S).derivComb a).val prob d T)
    {z₁ z₂ z₃ : SysData.Size} (hC : { data with bad := S }.Checks z₁ z₂ z₃)
    {X : List (ℝ × (Fin (system S).n → ℝ) × ℝ)} {v : ℝ} {N : ℕ}
    (hB : (system S).Boxes startValue X)
    (hN : (system S).Quadrature startValue X v (10 ^ (-(N : ℤ)))) :
    |coefficientIII - v| ≤ 10 ^ (-(N : ℤ)) :=
  decimals_of_packets dispersion massiveHolo massiveRegular dimLimit labelled
    (Z := []) (L := []) (by simp) (by simp [Relations]) (massSlope_of_fams fams)
    (PoleAll.poles_of_bound hP) special_poles'
    (certificates_data_of_order (fun x hx => hS (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)) hY hO hV hD)
    hC.firstRow hC.shallow hC.closed hC.smallRest hC.matrixLimit
    (Final.independent (S := { data with bad := S }) ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ _ => rfl⟩ hC.sub) hC.startRows
    (System.startLimit fun x hx => hS (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
    (System.farLimit S) hB hN

/-- **Decimals of group III from the open parts**, with the rows `R` and the finite checks
`Reduces` in place of the two orders. -/
theorem decimals_data {S : Finset ℝ} (hS : ({1, 2, 4, 16} : Finset ℝ) ⊆ S) {O : List (ℕ × ℕ)}
    {Y : Fin 10 → Fin 3 → Comb}
    (hY : ∀ u ∈ pairs, Small S fun d T =>
      (bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)
    {R : List Row} (hR : ∀ r ∈ R, r.Holds prob S)
    (hP : O.all (fun u => PoleAll.allBound u.1 u.2 || PoleKey.keyBound u.1 u.2) = true)
    (hO : ∀ κ, some κ ∈ keyLab → (κ, 0) ∈ O) (hn : (O.map Prod.fst).Nodup)
    {V : List ((ℝ → ℝ → ℝ) × Row)} {D : Fin 91 → List ((ℝ → ℝ → ℝ) × Row)}
    (hVR : ∀ u ∈ V, u.2 ∈ R ∨ ∃ a : Fin 91, u.2 = ⟨key a, 0⟩)
    (hDR : ∀ a, ∀ u ∈ D a, u.2 ∈ R ∨ ∃ a : Fin 91, u.2 = ⟨key a, 0⟩)
    (hV : Reduces S O 1 (vertexRed Y CtRed.ctRed ++ (system S).rowComb.scale fun _ _ => -1) V)
    (hD : ∀ a : Fin 91, Reduces S O ((System.depths.getD a 0 : ℕ) + 1)
      (masterSlope a ++ ((system S).derivComb a).scale fun _ _ => -1) (D a))
    {z₁ z₂ z₃ : SysData.Size} (hC : { data with bad := S }.Checks z₁ z₂ z₃)
    {X : List (ℝ × (Fin (system S).n → ℝ) × ℝ)} {v : ℝ} {N : ℕ}
    (hB : (system S).Boxes startValue X)
    (hN : (system S).Quadrature startValue X v (10 ^ (-(N : ℤ)))) :
    |coefficientIII - v| ≤ 10 ^ (-(N : ℤ)) := by
  have hP' := PoleAll.poles_of_bound hP
  have row (u : Row) (h : u ∈ R ∨ ∃ a : Fin 91, u = ⟨key a, 0⟩) : u.Holds prob S := by
    rcases h with h | ⟨a, rfl⟩
    · exact hR u h
    · exact masterPoles_of (Q := system S) (system_key hO) hP' special_poles' a
  exact decimals_data_of_order hS hY hP hO
    (hV.bigO_sub (fun u hu => row u.2 (hVR u hu)) hP' hn)
    (fun a => (hD a).bigO_sub (fun u hu => row u.2 (hDR a u hu)) hP' hn) hC hB hN

end QED.FourLoop.SetThree.Num

end
