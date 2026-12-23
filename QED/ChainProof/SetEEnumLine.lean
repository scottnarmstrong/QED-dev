/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumReps
public import QED.ChainProof.SetALinkSum

/-!
# Set (e) enumeration: the open line, the signature and the checks

* `QED.ChainProof.SetEEnum.seLine C`: the vertices on the open line of `C`, read from `Ψ(x)`.
* `QED.ChainProof.SetEEnum.seSig C`: along that line, the kind of each vertex and the position of
  its photon partner. It is unchanged by relabelling (`seSig_relabelK`) and separates the
  representatives (`nodup_seSig`).
* `QED.ChainProof.SetEEnum.repsE_props`: every representative is 1PI, satisfies (Se₁)
  `QED.ThreeLoop.IsOpenLineOnly`, has graded order `7` and fermionic sign `+1`, and its grading is
  fixed by the graded order (`SeRigid`).
-/

@[expose] public section

namespace QED.ChainProof.SetEEnum

open QED.WickModel QED.TwoLoop.Relabel QED.ChainProof.Enum QED.GradedProof.VP2
open QED.TwoLoop.Enumeration
open QED.ChainProof.SetALink (fvt fstep pstep)
open QED.ChainProof.SetCLink (RepC)

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-! ### The open line -/

/-- `n` further steps of the fermion pairing from the vertices `l`. -/
def seWalk (C : Contraction 1 1 κ) : ℕ → List (Fin N) → List (Fin N)
  | 0, l => l
  | n + 1, l => l ++ seWalk C n (l.flatMap (fstep C))

/-- The vertices of the open line, from `Ψ(x)`. -/
def seLine (C : Contraction 1 1 κ) : List (Fin N) := seWalk C N (fvt (C.1.1 (.inl 0)))

/-- The kinds along the open line, each with the position of its photon partner. -/
def seSig (C : Contraction 1 1 κ) : List (Wick.VertexKind × List ℕ) :=
  (seLine C).map fun t => (κ t, (pstep C t).map fun s => (seLine C).idxOf s)

/-- Vertex `t` is a fermion vertex on the open line. -/
def SeOnLine (C : Contraction 1 1 κ) (t : Fin N) : Prop :=
  ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)

theorem seOnLine_of_mem_fvt {C : Contraction 1 1 κ} {z : Fin 1 ⊕ Wick.FermionVertex κ}
    (hz : (C.1.1).SameCycle (.inl 0) z) {t : Fin N} (ht : t ∈ fvt (C.1.1 z)) : SeOnLine C t := by
  have h := Equiv.Perm.sameCycle_apply_right.mpr hz
  rcases e : C.1.1 z with i | v
  · simp [e, fvt] at ht
  · rw [e] at ht h
    simp only [fvt, Sum.elim_inr, List.mem_singleton] at ht
    exact ⟨v, ht.symm, h⟩

theorem seOnLine_of_mem_walk {C : Contraction 1 1 κ} : ∀ (n : ℕ) (l : List (Fin N)),
    (∀ t ∈ l, SeOnLine C t) → ∀ t ∈ seWalk C n l, SeOnLine C t
  | 0, _, h => h
  | n + 1, l, h => by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h t ht
    · refine seOnLine_of_mem_walk n _ (fun s hs => ?_) t ht
      obtain ⟨u, hu, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨v, rfl, hv⟩ := h u hu
      unfold fstep at hs
      rw [dite_eq_right v.2] at hs
      exact seOnLine_of_mem_fvt hv hs

/-- If the open line covers all vertices, (Se₁) holds. -/
theorem isOpenLineOnly_of_seLine {C : Contraction 1 1 κ} (h : ∀ t, t ∈ seLine C) :
    QED.ThreeLoop.IsOpenLineOnly C := fun t =>
  seOnLine_of_mem_walk N _ (fun _ hs => seOnLine_of_mem_fvt (.refl _ _) hs) t (h t)

/-! ### Relabelling -/

section Equivariance

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ)

/-- **(Se₁) is invariant under relabelling.** -/
theorem isOpenLineOnly_relabelK {C : Contraction 1 1 κ} (hC : QED.ThreeLoop.IsOpenLineOnly C) :
    QED.ThreeLoop.IsOpenLineOnly (relabelK π hκ C) := by
  intro t
  obtain ⟨t, rfl⟩ := π.surjective t
  obtain ⟨v, rfl, hv⟩ := hC t
  exact ⟨fvMap π hκ v, rfl, (SetALink.sameCycle_relabelK π hκ C (.inl 0) (.inr v)).2 hv⟩

theorem seWalk_relabelK : ∀ (n : ℕ) (l : List (Fin N)),
    seWalk (relabelK π hκ C) n (l.map π) = (seWalk C n l).map π
  | 0, _ => rfl
  | n + 1, l => by
    simp only [seWalk, List.map_append,
      SetALink.flatMap_map_map π (SetALink.fstep_relabelK π hκ C), seWalk_relabelK n]

theorem seLine_relabelK : seLine (relabelK π hκ C) = (seLine C).map π := by
  rw [seLine, SetALink.fvt_relabelK_inl, seWalk_relabelK, seLine]

theorem idxOf_map_perm (l : List (Fin N)) (a : Fin N) : (l.map π).idxOf (π a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.idxOf_cons, ih, beq_eq_decide,
      π.injective.eq_iff]

/-- **The signature is unchanged by relabelling.** -/
theorem seSig_relabelK : seSig (relabelK π hκ C) = seSig C := by
  simp only [seSig, seLine_relabelK, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, hκ, SetALink.pstep_relabelK, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  exact idxOf_map_perm π _ s

end Equivariance

/-! ### The checks -/

/-- Graded order `7` leaves one grading: all levels are `0`, or there is at most one counterterm
vertex. -/
def SeRigid (R : RepC N) : Prop :=
  (∑ t, (R.kinds t).order = 7 ∧ ∀ t, R.grad t = 0) ∨ ∀ t t' : Graded.CtVertex R.kinds, t = t'

instance (R : RepC N) : Decidable (SeRigid R) := by unfold SeRigid; infer_instance

/-- What the kernel checks for each representative. -/
def SeCheck (R : RepC N) : Prop :=
  IsOnePI R.rep ∧ (∀ t, t ∈ seLine R.rep) ∧ Graded.gradedOrder R.kinds R.grad = 7 ∧
    (∀ t, R.grad t ≤ 7) ∧ SeRigid R ∧ fermionSign R.rep = 1

instance (R : RepC N) : Decidable (SeCheck R) := by unfold SeCheck; infer_instance

theorem seCheck1 : ∀ R ∈ repsE 1, SeCheck R := by decide +kernel

theorem seCheck3 : ∀ R ∈ repsE 3, SeCheck R := by decide +kernel

theorem seCheck4 : ∀ R ∈ repsE 4, SeCheck R := by decide +kernel

theorem seCheck5 : ∀ R ∈ repsE 5, SeCheck R := by decide +kernel

theorem seCheck6 : ∀ R ∈ repsE 6, SeCheck R := by decide +kernel

theorem seCheck7a : ∀ (f j : Fin 5),
    SeCheck ⟨gauges 7, seDiag (Fin.castAdd 5 f) j, 0⟩ := by decide +kernel

theorem seCheck7b : ∀ (f j : Fin 5),
    SeCheck ⟨gauges 7, seDiag (Fin.natAdd 5 f) j, 0⟩ := by decide +kernel

theorem seCheck7 : ∀ R ∈ repsE 7, SeCheck R := by
  intro R hR
  simp only [repsE, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hR
  obtain ⟨f, j, rfl⟩ := hR
  exact Fin.addCases (m := 5) (n := 5)
    (motive := fun f => SeCheck ⟨gauges 7, seDiag f j, 0⟩) (fun f => seCheck7a f j)
    (fun f => seCheck7b f j) f

theorem repsE_check : ∀ R ∈ repsE N, SeCheck R :=
  repsE_cases (fun _ R => SeCheck R) seCheck1 seCheck3 seCheck4 seCheck5 seCheck6 seCheck7

/-- **Every representative is in the selection**, at graded order `7`, with sign `+1`. -/
theorem repsE_props (R : RepC N) (hR : R ∈ repsE N) :
    IsOnePI R.rep ∧ QED.ThreeLoop.IsOpenLineOnly R.rep ∧
      Graded.gradedOrder R.kinds R.grad = 7 ∧ fermionSign R.rep = 1 := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := repsE_check R hR
  exact ⟨h1, isOpenLineOnly_of_seLine h2, h3, h6⟩

/-- **The fifty diagrams are in the selection**, with sign `+1`. -/
theorem seDiag_props (f : Fin 10) (j : Fin 5) : IsOnePI (seDiag f j) ∧
    QED.ThreeLoop.IsOpenLineOnly (seDiag f j) ∧ fermionSign (seDiag f j) = 1 := by
  obtain ⟨h1, h2, -, h4⟩ := repsE_props (N := 7) ⟨gauges 7, seDiag f j, 0⟩
    (List.mem_flatMap.mpr ⟨f, List.mem_finRange f,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
  exact ⟨h1, h2, h4⟩

/-- The signatures of the representatives with `N` vertices are pairwise distinct. -/
theorem nodup_seSig : ((repsE N).map fun R => seSig R.rep).Nodup := by
  by_cases e1 : N = 1
  · subst e1; decide +kernel
  by_cases e3 : N = 3
  · subst e3; decide +kernel
  by_cases e4 : N = 4
  · subst e4; decide +kernel
  by_cases e5 : N = 5
  · subst e5; decide +kernel
  by_cases e6 : N = 6
  · subst e6; decide +kernel
  by_cases e7 : N = 7
  · subst e7; decide +kernel
  rw [repsE_eq_nil e1 e3 e4 e5 e6 e7]
  exact List.nodup_nil

/-! ### Distinct orbits, no automorphism -/

/-- **The relabelled representatives are pairwise distinct**: if two relabellings of
representatives with `N` vertices are the same contraction, then the representatives (as positions
in `repsE N`) and the permutations agree. In particular distinct representatives are in distinct
orbits, and no representative has a nontrivial automorphism. -/
theorem relabelK_repE_inj {i j : Fin (repsE N).length} {π π' : Equiv.Perm (Fin N)}
    (hκ : ∀ t, κ (π t) = ((repsE N).get i).kinds t)
    (hκ' : ∀ t, κ (π' t) = ((repsE N).get j).kinds t)
    (h : relabelK π hκ ((repsE N).get i).rep = relabelK π' hκ' ((repsE N).get j).rep) :
    i = j ∧ π = π' := by
  have hsig := congrArg seSig h
  rw [seSig_relabelK, seSig_relabelK] at hsig
  have hij : i = j := by
    have hn := nodup_seSig (N := N)
    have hi : ((repsE N).map fun R => seSig R.rep).get (i.cast (List.length_map _).symm) =
        seSig ((repsE N).get i).rep := by simp
    have hj : ((repsE N).map fun R => seSig R.rep).get (j.cast (List.length_map _).symm) =
        seSig ((repsE N).get j).rep := by simp
    have := (List.Nodup.get_inj_iff hn).mp (hi.trans (hsig.trans hj.symm))
    exact Fin.ext (by simpa using congrArg Fin.val this)
  subst hij
  refine ⟨rfl, Equiv.ext fun t => ?_⟩
  have e := congrArg seLine h
  rw [seLine_relabelK, seLine_relabelK] at e
  exact List.map_inj_left.mp e t ((repsE_check _ (List.get_mem _ _)).2.1 t)

end QED.ChainProof.SetEEnum

end
