/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Elim
public import QED.Algebra.RatCert.ReplaySound

/-!
# The elimination on the relations of the replay

The elimination test reads the relations of the replay test directly, so they are stored once. The
labels get numbers inside the block.
-/

@[expose] public section

open QED.Algebra.RowCert (Pol2 Poly ev px py)
open QED.Algebra.CompactCert (force force_eq rec_eq)

namespace QED.Algebra.RatCert

namespace Replay

/-- The coefficient with a sign, as a list of terms. -/
def ShortPoly.poly (s : ℤ) : ShortPoly → Poly
  | .z => []
  | .c r i j l => (i, j, s * r) :: l.poly s

/-- The value of the polynomial at a point. -/
theorem ShortPoly.eval_poly {K : Type*} [CommRing K] (x y : K) (s : ℤ) : ∀ k : ShortPoly,
    Poly.eval x y (k.poly s) = s * RowCert.ev x y k.pol
  | .z => by simp [ShortPoly.poly, Poly.eval, ShortPoly.pol]
  | .c r i j l => by
    have h : Poly.eval x y ((ShortPoly.c r i j l).poly s) = ((s * r : ℤ) : K) * x ^ i * y ^ j +
        Poly.eval x y (l.poly s) := by
      simp [ShortPoly.poly, Poly.eval, mul_assoc]
    rw [h, ShortPoly.eval_poly x y s l, ShortPoly.pol, map_add, mul_add]
    simp only [map_mul, map_pow, map_natCast, RowCert.ev_px, RowCert.ev_py]
    push_cast
    ring

/-- A relation with the numbers `f id` for its labels. -/
def Relation.rel (f : ℕ → ℕ) (r : Relation) : Elim.Rel := r.list.map fun u => (f u.2.2.id,
    u.2.1.poly u.1)

end Replay

namespace Elim

open Replay (ShortPoly Label ShortTerms Relation)

/-- The value of a coefficient at the point `(2 ^ a, 2 ^ b)`. -/
noncomputable def maskedValue (a b : ℕ) (k : ShortPoly) : ℕ := ShortPoly.rec 0 (fun r i j _ s =>
  Nat.add (Nat.shiftLeft r (Nat.add (Nat.mul a i) (Nat.mul b j))) s) k

/-- The same, times `m`, modulo the prime. -/
noncomputable def coeffValueMod (a b m : ℕ) (k : ShortPoly) : ℕ :=
    Nat.mod (Nat.mul m (maskedValue a b k)) 2147483647

/-- The value modulo the prime of a masked number. -/
theorem maskedValue_cast (a b : ℕ) : ∀ k : ShortPoly, ((maskedValue a b k : ℕ) : ZMod P) = ev (pt a)
    (pt b) k.pol
  | .z => by simp [ShortPoly.pol, maskedValue]
  | .c r i j l => by
    have h : maskedValue a b (.c r i j l) = r <<< (a * i + b * j) + maskedValue a b l := rfl
    rw [h, Nat.shiftLeft_eq, Nat.cast_add, maskedValue_cast a b l, ShortPoly.pol, map_add]
    simp only [map_mul, map_pow, map_natCast, RowCert.ev_px, RowCert.ev_py, pt]
    push_cast
    ring

/-- The value modulo the prime of a coefficient. -/
theorem coeffValueMod_cast (a b m : ℕ) (s : ℤ) (h : (m : ZMod P) = s) (k : ShortPoly) :
    coeffValueMod a b m k = cof a b (k.poly s) 0 0 := by
  have h1 : ((coeffValueMod a b m k : ℕ) : ZMod P) = (cof a b (k.poly s) 0 0 : ℕ) := by
    have h3 : coeffValueMod a b m k = m * maskedValue a b k % P := rfl
    rw [cof_cast, ShortPoly.eval_poly, h3, ZMod.natCast_mod, Nat.cast_mul, maskedValue_cast, h]
    simp
  have h2 : coeffValueMod a b m k < P := Nat.mod_lt _ (by norm_num [P])
  have h3 : cof a b (k.poly s) 0 0 < P := cof_lt a b _ 0 0
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  rwa [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at h4

/-- One term is added to the row `A`; `s` is the number of terms. -/
noncomputable def eliminationStep (n : ℕ) (ih : ℕ → ℕ → Bool) (i c A s : ℕ) : Bool :=
  cif Nat.ble n i then ih A s else force (Nat.add A (Nat.shiftLeft c (Nat.mul 80 (Nat.succ i))))
      fun A =>
    force (Nat.succ s) fun s => ih A s

/-- The state after one more term. -/
theorem relSt_cons (a b n : ℕ) (K : ℕ → ℕ → Bool) (u : ℕ × Poly) (r : Rel) (A s : ℕ) :
    relSt a b n K (u :: r) A s = eliminationStep n (relSt a b n K r) u.1 (cof a b u.2 0 0) A s := by
  have h : relSt a b n K (u :: r) A s = (cif Nat.ble n u.1 then relSt a b n K r A s else
    force (cof a b u.2 0 0) fun c => force (Nat.add A (Nat.shiftLeft c (Nat.mul 80 (Nat.succ u.1))))
        fun A =>
      force (Nat.succ s) fun s => relSt a b n K r A s) := rfl
  rw [h, force_eq]
  rfl

/-- The terms with one sign: `m` is `1` or `-1` modulo the prime. The label with the number `i` has
the number `i + d` modulo `M` in the block. -/
noncomputable def termsState (a b n M d m : ℕ) (K : ℕ → ℕ → Bool) (l : ShortTerms) : ℕ → ℕ → Bool :=
  ShortTerms.rec (motive := fun _ => ℕ → ℕ → Bool) K
    (fun L _ ih => force (Nat.mod (Nat.add L.id d) M) fun i => eliminationStep n ih i m)
    (fun k L _ ih => force (Nat.mod (Nat.add L.id d) M) fun i => force (coeffValueMod a b m k)
        fun c =>
      eliminationStep n ih i c) l

/-- The state after a list of terms. -/
theorem termsState_eq (a b n M d m : ℕ) (s : ℤ) (h : (m : ZMod P) = s) (hm : m < P) (r : Rel)
    (K : ℕ → ℕ → Bool) :
    ∀ l : ShortTerms, termsState a b n M d m (relSt a b n K r) l = relSt a b n K
      ((l.list.map fun u => ((u.2.id + d) % M, u.1.poly s)) ++ r)
  | .z => rfl
  | .o L l => by
    have h1 : termsState a b n M d m (relSt a b n K r) (.o L l) = force ((L.id + d) % M) fun i =>
      eliminationStep n (termsState a b n M d m (relSt a b n K r) l) i m := rfl
    have h2 : m = cof a b ((ShortPoly.c 1 0 0 .z).poly s) 0 0 := by
      rw [← coeffValueMod_cast a b m s h]
      have h3 : coeffValueMod a b m (.c 1 0 0 .z) = m * (1 <<< (a * 0 + b * 0) + 0) % P := rfl
      rw [h3, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.shiftLeft_zero, Nat.mul_one,
        Nat.mod_eq_of_lt hm]
    rw [h1, force_eq, termsState_eq a b n M d m s h hm r K l]
    funext A s'
    rw [ShortTerms.list, List.map_cons, List.cons_append, relSt_cons, ← h2]
  | .c k L l => by
    have h1 : termsState a b n M d m (relSt a b n K r) (.c k L l) = force ((L.id + d) % M) fun i =>
      force (coeffValueMod a b m k) fun c => eliminationStep n (termsState a b n M d m (relSt a b n
          K r) l) i c := rfl
    rw [h1, force_eq, force_eq, termsState_eq a b n M d m s h hm r K l, coeffValueMod_cast a b m s
        h]
    funext A s'
    rw [ShortTerms.list, List.map_cons, List.cons_append, relSt_cons]

/-- The packed row of a relation of the replay. -/
noncomputable def relationState (a b n M d : ℕ) (K : ℕ → ℕ → Bool) (r : Relation) : ℕ → ℕ → Bool :=
  Relation.rec (fun p q _ => termsState a b n M d 1 (termsState a b n M d 2147483646 K q) p) r

/-- The state after a relation. -/
theorem relationState_eq (a b n M d : ℕ) (K : ℕ → ℕ → Bool) (r : Relation) :
    relationState a b n M d K r = relSt a b n K (r.rel fun i => (i + d) % M) := by
  have h1 : relationState a b n M d K r = termsState a b n M d 1 (termsState a b n M d 2147483646
      (relSt a b n K []) r.n) r.p := rfl
  have h2 : ((2147483646 : ℕ) : ZMod P) = ((-1 : ℤ) : ZMod P) := by
    have := cast_neg
    push_cast at this ⊢
    exact this
  rw [h1, termsState_eq a b n M d _ (-1) h2 (by norm_num [P]), termsState_eq a b n M d _ 1 (by simp)
      (by norm_num [P])]
  simp [Relation.rel, Relation.list, Function.comp_def]

/-- The steps of the elimination on the relations of the replay. -/
noncomputable def runRelations (a b n M d m h o : ℕ) (l : List (Relation × List ℕ)) : ℕ → Store →
    Bool :=
  List.rec (motive := fun _ => ℕ → Store → Bool) (fun k _ => Nat.beq k n) (fun x _ ih k T =>
    relationState a b n M d (fun A s => opsSt T (finish m h o k T (fun T => force (Nat.succ k)
        fun k => ih k T) s)
      x.2 A 0) x.1 (Nat.mod (Nat.succ k) 2147483648) 1) l

/-- The run over a list of relations. -/
theorem runRelations_eq (a b n M d m h o : ℕ) : ∀ l : List (Relation × List ℕ), runRelations a b n M
    d m h o l =
    run a b n m h o (l.map fun x => (x.1.rel (fun i => (i + d) % M), x.2))
  | [] => rfl
  | x :: l => by
    have h1 : runRelations a b n M d m h o (x :: l) = fun k T =>
      relationState a b n M d (fun A s => opsSt T (finish m h o k T (fun T => force (Nat.succ k)
          fun k =>
        runRelations a b n M d m h o l k T) s) x.2 A 0) x.1 (Nat.mod (Nat.succ k) 2147483648) 1 :=
            rfl
    rw [h1, runRelations_eq a b n M d m h o l]
    simp only [relationState_eq]
    rfl

/-- The elimination test for one block of the replay. -/
noncomputable def testRelations (a b n M d : ℕ) (l : List (Relation × List ℕ)) : Bool :=
  force (lowPat (Nat.succ n)) fun m => force (highPat (Nat.succ n)) fun h => force (ones 1 n)
      fun o =>
    Bool.and (Nat.ble n 65536) (runRelations a b n M d m h o l 0 .nil)

/-- The elimination test for the relations of the replay. -/
theorem testRelations_eq (a b n M d : ℕ) (l : List (Relation × List ℕ)) : testRelations a b n M d l
    =
    test a b n (l.map fun x => (x.1.rel (fun i => (i + d) % M), x.2)) := by
  simp only [testRelations, test, runRelations_eq]

end Elim

end QED.Algebra.RatCert

end
