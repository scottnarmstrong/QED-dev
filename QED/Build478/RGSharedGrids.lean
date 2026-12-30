/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.ProductionChecks

/-! # Shared grid arguments in the sector, link and column checks -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.RowsTwo

open FastC RowGen

noncomputable section

/-- Expose both grid depths and the factor list when checking a sector slot. -/
def verifySlot (A : Bank) (t : Table) (r : Nat) (s : Slot) : Bool :=
  Slot.rec (fun col data y src d q =>
    Term.rec (fun key x D =>
      Den.rec (fun k ids =>
        FastC.Field.rec (fun label H shape _ _ b z =>
          Grid.rec (fun w n Q =>
            let g : Grid := ⟨w, n, q⟩
            let h : Grid := ⟨w, n, Q⟩
            Nat.blt col t.length && fastFit D ⟨k,ids⟩ H &&
            Nat.ble (5 + r + H.pole) q &&
            g.equal (scaled g k (cofactorCode A g ids) (x.read g)) (y.read g) &&
            (Nat.beq key label && inside h b z y && Nat.beq (residue h y) data))
            shape) (field t col)) d) src) s

/-- Exposing the slot fields leaves the lower check unchanged. -/
theorem verifySlot_eq (A : Bank) (t : Table) (r : Nat) (s : Slot) :
    verifySlot A t r s = slotTest A t r s := by
  rcases s with ⟨col,data,y,⟨key,x,D⟩,⟨k,ids⟩,q⟩
  simp only [verifySlot, slotTest, Slot.cache]
  cases field t col with
  | mk _ _ g _ _ _ _ => cases g; rfl

/-- The slot checks imply the cell and cache obligations at each position. -/
theorem lower (A : Bank) (t : Table) (r : Nat) (ss : List Slot)
    (ht : tableOK A t) (h : ss.all (verifySlot A t r) = true) :
    lowerOK A t r ss := by
  apply acceptLower A t r ss ht
  exact List.all_eq_true.mpr fun s hs =>
    (verifySlot_eq A t r s) ▸ List.all_eq_true.mp h s hs

/-- Expose the denominator and grid once per upper link. -/
def verifyUp (A : Bank) (K : Den) (a : Link) : Bool :=
  Link.rec (fun src y d g =>
    Term.rec (fun key x E =>
      Den.rec (fun k ids =>
        Grid.rec (fun w n q =>
          let u : Grid := ⟨w,n,q⟩
          safe key && E.good A && fastFit K ⟨k,ids⟩ E &&
            Nat.ble (5 + E.pole) q &&
            u.equal (x.read u) (scaled u k (cofactorCode A u ids) (y.read u))) g) d) src) a

/-- The exposed link check implies the upper numerator identity and denominator checks. -/
theorem upper (A : Bank) (K : Den) (a : Link) (h : verifyUp A K a = true) :
    a.up A K = true := by
  apply acceptUp A K a
  rcases a with ⟨⟨_,_,_⟩,_,⟨_,_⟩,⟨_,_,_⟩⟩
  exact h

/-- Use the column dimensions and the two upper bounds as explicit arguments. -/
def agree (xs : Strip) (col : Nat) (g : Grid) (b z : Nat) (ps : Picks) : Bool :=
  Picks.rec true (fun i j _ r =>
    Nat.beq (atSlot xs i j).col col && inside g b z (atX xs i) && r) ps

/-- Retain the full grid for the products and use the output depth for the comparison. -/
def verifyColumn (t : Table) (K : Den) (xs : Strip) (o : Out) : Bool :=
  Out.rec (fun col q dst ps =>
    FastC.Field.rec (fun _ H shape b z c d =>
      Grid.rec (fun w n Q =>
        let g : Grid := ⟨w,n,q⟩
        let u : Grid := ⟨w,n,Q⟩
        Nat.blt 0 col && Nat.blt col t.length && Nat.ble q Q &&
          Nat.ble (5 + (K.pole + H.pole)) q && agree xs col u b z ps &&
          g.equal ⟨ps.dot xs u, ps.count * (q * min z d * b * c), z + d - 1, true⟩
            (dst.read g)) shape) (field t col)) o

/-- The column check gives the same Boolean after exposing the field and grid. -/
theorem verifyColumn_eq (t : Table) (K : Den) (xs : Strip) (o : Out) :
    verifyColumn t K xs o = cheapColumn t K xs o := by
  rcases o with ⟨col,q,dst,ps⟩
  simp only [verifyColumn, cheapColumn]
  cases field t col with
  | mk _ _ g _ _ _ _ => cases g; rfl

/-- Success on all the exposed columns implies the original column conditions. -/
theorem columns (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out)
    (ht : tableOK A t) (hk : K.good A = true)
    (h : os.all (verifyColumn t K xs) = true) : columnOK A t K xs os := by
  apply acceptColumns A t K xs os ht hk
  exact List.all_eq_true.mpr fun o ho =>
    (verifyColumn_eq t K xs o) ▸ List.all_eq_true.mp h o ho

end

end QED.FourLoop.GroupV.Path.FormC.Trace.RowsTwo

end
