/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsValue
public import QED.FourLoop.SetThree.LongRowsSplit

/-!
# The integrals of the words

`Env.amp d` is the integrand of the word `d`: the photon functions with the constants `i / (2 π)⁴`
and the metric tensors, times the product of the matrices, summed over the Lorentz indices.
`Env.val d` is its integral over the momenta of the photons, and `Env.total` the sum over a list of
words. `Env.Fine d` is the integrability.

* `val_mul`: the product of two words has the product of the integrals;
* `val_rename`: the names of the photons do not matter;
* `total_eq`: two lists that agree after `rename`, up to the order, have the same total.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward.Long.Env

variable (E : Env)

/-- The photon functions with their constants and metric tensors. -/
noncomputable def light {c : ℕ} (y : Fin c → Pt) (t : Fin c → Duo) : ℂ :=
  ∏ k, E.X.D (y k) * (I * Mixed.norm 1 * (Minkowski.metric (t k).1 (t k).2 : ℂ))

/-- The integrand of a word. -/
noncomputable def amp (d : Dia) (y : Fin d.1 → Pt) : Mat :=
  ∑ t : Fin d.1 → Duo, E.light y t • E.prod (fun j => turn E.X.d (y j)) t d.2

/-- The integral of a word. -/
noncomputable def val (d : Dia) : Mat := matInt volume (E.amp d)

/-- The integrand of the word is integrable. -/
def Fine (d : Dia) : Prop := MatIntegrable volume (E.amp d)

/-- The sum of the integrals over a list of words. -/
noncomputable def total (A : List Dia) : Mat := (A.map E.val).sum

variable {E}

theorem total_nil : E.total [] = 0 := rfl

theorem total_cons (d : Dia) (A : List Dia) : E.total (d :: A) = E.val d + E.total A := by
  simp [total]

theorem total_append (A B : List Dia) : E.total (A ++ B) = E.total A + E.total B := by
  simp [total]

/-! ### Other names for the photons -/

section Relabel
variable {c d : ℕ} {f : Fin d → Option (Fin c)} {g : Fin c → Fin d} {w' : Fin d → Fin 4 → ℂ}
  {w : Fin c → Fin 4 → ℂ} {t' : Fin d → Duo} {t : Fin c → Duo}

theorem mat_relabel (hw : ∀ S : Fin c → Bool,
      (∑ j, if (f j).elim false S then w' j else 0) = ∑ i, if S i then w i else 0)
    (ht : ∀ i, t' (g i) = t i) (a : Atom c) : E.mat w' t' (a.relabel f g) = E.mat w t a := by
  have hp (a : Option (Fin c × Fin 2)) :
      port E.μ t' (a.map fun p => (g p.1, p.2)) = port E.μ t a := by
    cases a with
    | none => rfl
    | some p => simp only [Option.map_some, port, ht]
  cases a with
  | line o v S => simp only [Atom.relabel, mat, mom, hw]
  | gauge a => simp only [Atom.relabel, mat, hp]
  | current l a => simp only [Atom.relabel, mat, hp]
  | kinetic l o v S => simp only [Atom.relabel, mat, mom, hw]
  | slash => rfl
  | slashCt l => rfl

theorem prod_relabel (hw : ∀ S : Fin c → Bool,
      (∑ j, if (f j).elim false S then w' j else 0) = ∑ i, if S i then w i else 0)
    (ht : ∀ i, t' (g i) = t i) (L : List (Atom c)) :
    E.prod w' t' (L.map (Atom.relabel f g)) = E.prod w t L := by
  rw [prod, List.map_map, prod]
  exact congrArg _ (List.map_congr_left fun a _ => mat_relabel hw ht a)

end Relabel

/-! ### Products -/

theorem amp_mul (a b : Dia) (y : Fin (a.1 + b.1) → Pt) : E.amp (a.mul b) y =
    E.amp a (fun i => y (Fin.castAdd b.1 i)) * E.amp b fun j => y (Fin.natAdd a.1 j) := by
  obtain ⟨m, L⟩ := a
  obtain ⟨n, M⟩ := b
  have h1 (t : (Fin m → Duo) × (Fin n → Duo)) :
      E.prod (fun j => turn E.X.d (y j)) (Fin.append t.1 t.2) (Dia.mul ⟨m, L⟩ ⟨n, M⟩).2 =
        E.prod (fun i => turn E.X.d (y (Fin.castAdd n i))) t.1 L *
          E.prod (fun j => turn E.X.d (y (Fin.natAdd m j))) t.2 M := by
    refine (prod_append _ _).trans (congrArg₂ (· * ·) (prod_relabel (fun S => ?_) ?_ L)
      (prod_relabel (fun S => ?_) ?_ M))
    · simp [Fin.sum_univ_add]
    · simp
    · simp [Fin.sum_univ_add]
    · simp
  have h2 (t : (Fin m → Duo) × (Fin n → Duo)) : E.light y (Fin.append t.1 t.2) =
      E.light (fun i => y (Fin.castAdd n i)) t.1 * E.light (fun j => y (Fin.natAdd m j)) t.2 := by
    simp [light, Fin.prod_univ_add]
  change (∑ t : Fin (m + n) → Duo, _) = (∑ t : Fin m → Duo, _) * ∑ t : Fin n → Duo, _
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv m n).sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (congrArg₂ (· • ·) (h2 t) (h1 t)).trans (smul_mul_smul_comm ..).symm

/-- **The integral of a product of words is the product of the integrals.** -/
theorem val_mul {a b : Dia} (ha : E.Fine a) (hb : E.Fine b) :
    E.Fine (a.mul b) ∧ E.val (a.mul b) = E.val a * E.val b := by
  have h := matInt_split ha hb
  have e : E.amp (a.mul b) = fun y : Fin (a.1 + b.1) → Pt =>
      E.amp a (fun i => y (Fin.castAdd b.1 i)) * E.amp b fun j => y (Fin.natAdd a.1 j) :=
    funext (amp_mul a b)
  constructor
  · change MatIntegrable volume (E.amp (a.mul b))
    rw [e]
    exact h.1
  · change matInt volume (E.amp (a.mul b)) = _
    rw [e]
    exact h.2

theorem fine_mulAll {A B : List Dia} (hA : ∀ d ∈ A, E.Fine d) (hB : ∀ d ∈ B, E.Fine d) :
    ∀ d ∈ mulAll A B, E.Fine d := by
  intro d hd
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  exact (val_mul (hA a ha) (hB b hb)).1

theorem total_mulAll {A B : List Dia} (hA : ∀ d ∈ A, E.Fine d) (hB : ∀ d ∈ B, E.Fine d) :
    E.total (mulAll A B) = E.total A * E.total B := by
  have key (a : Dia) (ha : E.Fine a) : ∀ B : List Dia, (∀ d ∈ B, E.Fine d) →
      E.total (B.map a.mul) = E.val a * E.total B := by
    intro B
    induction B with
    | nil => intro _; simp [total]
    | cons b B ih =>
      intro hB
      rw [List.map_cons, total_cons, total_cons, ih fun d hd => hB d (.tail _ hd),
        (val_mul ha (hB b (.head _))).2, mul_add]
  induction A with
  | nil => simp [mulAll, total]
  | cons a A ih =>
    rw [total_cons, add_mul, ← ih fun d hd => hA d (.tail _ hd), ← key a (hA a (.head _)) B hB]
    exact total_append ..

/-! ### The order of the photons -/

theorem amp_reverse (d : Dia) (y : Fin d.1 → Pt) :
    E.amp d.reverse y = E.amp d fun i => y (Fin.revPerm i) := by
  obtain ⟨c, L⟩ := d
  have h1 (t : Fin c → Duo) : E.prod (fun j => turn E.X.d (y j)) (fun i => t i.rev)
      (Dia.reverse ⟨c, L⟩).2 = E.prod (fun j => turn E.X.d (y (Fin.revPerm j))) t L := by
    refine prod_relabel (fun S => ?_) (fun i => by simp) L
    rw [← Equiv.sum_comp Fin.revPerm]
    simp
  have h2 (t : Fin c → Duo) : E.light y (fun i => t i.rev) =
      E.light (fun i => y (Fin.revPerm i)) t := by
    rw [light, light, ← Equiv.prod_comp Fin.revPerm]
    simp
  change (∑ t : Fin c → Duo, _) = ∑ t : Fin c → Duo, _
  rw [← (Equiv.arrowCongr (Fin.revPerm (n := c)) (Equiv.refl Duo)).sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact congrArg₂ (· • ·) (h2 t) (h1 t)

theorem val_reverse (d : Dia) : E.val d.reverse = E.val d := by
  have h := (matInt_equiv (Fin.revPerm (n := d.1)) (E.amp d)).2
  rw [val, val, ← h]
  exact congrArg _ (funext (amp_reverse d))

/-- **The names of the photons do not matter.** -/
theorem val_rename (d : Dia) : E.val d.rename = E.val d := by
  rw [Dia.rename]
  split_ifs
  · rfl
  · exact val_reverse d

/-- **Two lists of words that agree up to the order and the names of the photons have the same
total.** -/
theorem total_eq {A B : List Dia} (h : (A.map Dia.rename).Perm (B.map Dia.rename)) :
    E.total A = E.total B := by
  have e (A : List Dia) : E.total A = ((A.map Dia.rename).map E.val).sum := by
    rw [List.map_map, total]
    exact congrArg _ (List.map_congr_left fun d _ => (val_rename d).symm)
  rw [e A, e B]
  exact (h.map _).sum_eq

/-! ### Sums of integrals -/

theorem matInt_const_smul {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (z : ℂ) (F : Y → Mat) :
    matInt ν (fun y => z • F y) = z • matInt ν F :=
  Matrix.ext fun _ _ => integral_const_mul ..

/-- The sum of the integrals of words with the same photons. -/
theorem sum_val {c : ℕ} : ∀ Q : List (List (Atom c)), (∀ L ∈ Q, E.Fine ⟨c, L⟩) →
    MatIntegrable volume (fun y : Fin c → Pt =>
      ∑ t, E.light y t • E.sum (fun j => turn E.X.d (y j)) t Q) ∧
    E.total (Q.map fun L => ⟨c, L⟩) = matInt volume fun y : Fin c → Pt =>
      ∑ t, E.light y t • E.sum (fun j => turn E.X.d (y j)) t Q
  | [], _ => by
    have e : (fun y : Fin c → Pt => ∑ t, E.light y t • E.sum (fun j => turn E.X.d (y j)) t []) =
        fun _ => 0 := funext fun y => by simp [sum_nil]
    rw [e]
    refine ⟨fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · simp
    · simp [total, matInt]
  | L :: Q, h => by
    obtain ⟨h1, h2⟩ := sum_val Q fun M hM => h M (.tail _ hM)
    have hL := h L (.head _)
    have e : (fun y : Fin c → Pt =>
        ∑ t, E.light y t • E.sum (fun j => turn E.X.d (y j)) t (L :: Q)) = fun y =>
          E.amp ⟨c, L⟩ y + ∑ t, E.light y t • E.sum (fun j => turn E.X.d (y j)) t Q := by
      funext y
      simp only [sum_cons, smul_add, Finset.sum_add_distrib]
      rfl
    rw [e]
    refine ⟨hL.add h1, ?_⟩
    rw [matInt_add hL h1, ← h2, List.map_cons, total_cons]
    rfl

end QED.FourLoop.SetThree.Ward.Long.Env

end
