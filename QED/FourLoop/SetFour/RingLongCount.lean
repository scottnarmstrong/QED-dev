/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingLongFlavour

/-!
# Power counting for the triangles and the remainders of the longitudinal photon

The photon `j` is longitudinal, and `a`, `b` are the two other photons in their order on the closed
loop, whose momentum is `x`. The lines belong to six classes: the three photons, the momentum `x`,
and two more momenta of the loop. There are three choices of these two momenta (`rowsA`, `rowsB`,
`rowsC`), for the three positions of the photon `j`.

The basis criterion with threshold five is checked by the kernel for the photons `(0, 1, 2)`. It
depends only on the absolute values of the determinants (`BasisCrit.congr`), which are the same for
all orders of the photons.

* `crit_triangleA`, `crit_triangleA'`, `crit_triangleC`, `crit_triangleC'`: the flavour sums of the
  four triangles, with any one of the lines doubled.
* `crit_remainderA`, `crit_remainderB`, `crit_remainderC`: the three remainders.
-/

@[expose] public section

namespace QED.FourLoop.Link

open QED.ChainProof.SetALinkV

/-- The criterion depends only on the absolute values of the determinants. -/
theorem BasisCrit.congr {m : ℕ} {a a' : Fin m → Fin 3 → ℤ} {e : Fin m → ℕ} {R : ℕ}
    (h : BasisCrit a e R) (hd : ∀ t, |triDet a' t| = |triDet a t|) : BasisCrit a' e R := by
  have h0 (t) : triDet a' t ≠ 0 ↔ triDet a t ≠ 0 := by
    rw [← abs_ne_zero, hd, abs_ne_zero]
  have hA (t x p) : admB a' t x p = admB a t x p := by
    unfold admB
    exact decide_eq_decide.mpr (h0 _)
  refine ⟨h.1.imp fun t ht => (h0 t).mpr ht, fun t hs ht => ?_⟩
  obtain ⟨h1, c, h2, h3, h4, h5⟩ := h.2 t hs ((h0 t).mp ht)
  refine ⟨(hd t).trans h1, c, h2, fun x p hp => ?_, h4, fun x => (h5 x).imp fun p hp => ?_⟩
  · rw [hA]; exact h3 x p hp
  · rw [hA]; exact hp

/-- The rows of the three photon momenta. -/
def lightRow : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 0]]

/-- The row of the momentum of the closed loop. -/
def loopRow : Fin 3 → ℤ := ![0, 0, 1]

/-- The classes for the photon `j` at the last vertex of the loop. -/
def rowsA (a b j : Fin 3) : Fin 6 → Fin 3 → ℤ :=
  ![lightRow a, lightRow b, lightRow j, loopRow,
    loopRow - lightRow j - lightRow b, loopRow - lightRow j]

/-- The classes for the photon `j` at the middle vertex. -/
def rowsB (a b j : Fin 3) : Fin 6 → Fin 3 → ℤ :=
  ![lightRow a, lightRow b, lightRow j, loopRow,
    loopRow - lightRow b - lightRow j, loopRow - lightRow b]

/-- The classes for the photon `j` at the first vertex. -/
def rowsC (a b j : Fin 3) : Fin 6 → Fin 3 → ℤ :=
  ![lightRow b, lightRow a, lightRow j, loopRow,
    loopRow - lightRow b, loopRow - lightRow b - lightRow a]

/-- The three photons are different. -/
abbrev Distinct (a b j : Fin 3) : Prop := a ≠ b ∧ a ≠ j ∧ b ≠ j

theorem det_rowsA : ∀ a b j, Distinct a b j → ∀ x y z : Fin 6,
    |triDet (rowsA a b j) (x, y, z)| = |triDet (rowsA 0 1 2) (x, y, z)| := by decide +kernel

theorem det_rowsB : ∀ a b j, Distinct a b j → ∀ x y z : Fin 6,
    |triDet (rowsB a b j) (x, y, z)| = |triDet (rowsB 0 1 2) (x, y, z)| := by decide +kernel

theorem det_rowsC : ∀ a b j, Distinct a b j → ∀ x y z : Fin 6,
    |triDet (rowsC a b j) (x, y, z)| = |triDet (rowsA 0 1 2) (x, y, z)| := by decide +kernel

/-! ### Kernel checks -/

theorem critB_remainderA : critB (rowsA 0 1 2) ![4, 4, 6, 3, 1, 2] 5 = true := by decide +kernel

theorem critB_remainderB : critB (rowsB 0 1 2) ![4, 4, 6, 2, 2, 2] 5 = true := by decide +kernel

theorem critB_triangle0 : critB (rowsA 0 1 2) ![4, 4, 7, 3, 1, 1] 5 = true := by decide +kernel

theorem critB_triangle1 : critB (rowsA 0 1 2) ![4, 4, 7, 1, 3, 1] 5 = true := by decide +kernel

theorem critB_triangle2 : critB (rowsA 0 1 2) ![4, 4, 7, 1, 1, 3] 5 = true := by decide +kernel

theorem critB_parallel0 : critB (rowsA 0 1 2) ![4, 4, 7, 4, 1, 0] 5 = true := by decide +kernel

theorem critB_parallel1 : critB (rowsA 0 1 2) ![4, 4, 7, 2, 3, 0] 5 = true := by decide +kernel

/-! ### All orders of the photons -/

variable {a b j : Fin 3} (h : Distinct a b j)
include h

theorem crit_remainderA : BasisCrit (rowsA a b j) ![4, 4, 6, 3, 1, 2] 5 :=
  BasisCrit.congr (basisCrit_of_critB critB_remainderA) fun _ => det_rowsA a b j h ..

theorem crit_remainderB : BasisCrit (rowsB a b j) ![4, 4, 6, 2, 2, 2] 5 :=
  BasisCrit.congr (basisCrit_of_critB critB_remainderB) fun _ => det_rowsB a b j h ..

theorem crit_remainderC : BasisCrit (rowsC a b j) ![4, 4, 6, 3, 1, 2] 5 :=
  BasisCrit.congr (basisCrit_of_critB critB_remainderA) fun _ => det_rowsC a b j h ..

omit h in
theorem crit_triangle (s : Fin 3) :
    BasisCrit (rowsA 0 1 2) (triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 5] s) 5 := by
  have e : triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 5] s =
      (![![4, 4, 7, 3, 1, 1], ![4, 4, 7, 1, 3, 1], ![4, 4, 7, 1, 1, 3]] :
        Fin 3 → Fin 6 → ℕ) s := by
    revert s
    decide +kernel
  rw [e]
  fin_cases s
  · exact basisCrit_of_critB critB_triangle0
  · exact basisCrit_of_critB critB_triangle1
  · exact basisCrit_of_critB critB_triangle2

omit h in
theorem crit_parallel (s : Fin 3) :
    BasisCrit (rowsA 0 1 2) (triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 3] s) 5 := by
  have e : triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 3] s =
      (![![4, 4, 7, 4, 1, 0], ![4, 4, 7, 2, 3, 0], ![4, 4, 7, 4, 1, 0]] :
        Fin 3 → Fin 6 → ℕ) s := by
    revert s
    decide +kernel
  rw [e]
  fin_cases s
  · exact basisCrit_of_critB critB_parallel0
  · exact basisCrit_of_critB critB_parallel1
  · exact basisCrit_of_critB critB_parallel0

/-- The triangle with the momenta `x`, `x - K j - K b`, `x - K j`. -/
theorem crit_triangleA (s : Fin 3) :
    BasisCrit (rowsA a b j) (triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 5] s) 5 :=
  BasisCrit.congr (crit_triangle s) fun _ => det_rowsA a b j h ..

/-- The triangle with the momenta `x`, `x - K j - K b`, `x`. -/
theorem crit_triangleA' (s : Fin 3) :
    BasisCrit (rowsA a b j) (triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 3] s) 5 :=
  BasisCrit.congr (crit_parallel s) fun _ => det_rowsA a b j h ..

/-- The triangle with the momenta `x`, `x - K b`, `x`. -/
theorem crit_triangleC' (s : Fin 3) :
    BasisCrit (rowsC a b j) (triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 3] s) 5 :=
  BasisCrit.congr (crit_parallel s) fun _ => det_rowsC a b j h ..

/-- The triangle with the momenta `x - K b - K a`, `x - K b`, `x`. -/
theorem crit_triangleC (s : Fin 3) :
    BasisCrit (rowsC a b j) (triExp ![4, 4, 7, 0, 0, 0] ![5, 4, 3] s) 5 := by
  have e : triExp ![4, 4, 7, 0, 0, 0] ![5, 4, 3] s =
      triExp ![4, 4, 7, 0, 0, 0] ![3, 4, 5] (2 - s) := by
    revert s
    decide +kernel
  rw [e]
  exact BasisCrit.congr (crit_triangle _) fun _ => det_rowsC a b j h ..

end QED.FourLoop.Link

end
