/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingLongWard
public import QED.FourLoop.SetFour.RingLongPhoton
public import QED.FourLoop.SetFour.RingLongCount
public import QED.FourLoop.SetFour.LinkMild
public import QED.FourLoop.SetFour.LinkShell

/-!
# The longitudinal photon on the path of the full rotation

The electron is at rest before the scattering, and the momentum transfer is `shellQ X.m Q`. The
parameter is `ω = (ε, Q)`, as in `shellRoute`. The factors of `triangle` and `remainder` are values
of functions of complex loop momenta in the class `Tilt`:

* `outerC` (`outerC_real`, `tilt_outer`): the open line, the photons, and the constants;
* `leftC` (`tilt_left`, both in `QED.FourLoop.SetFour.RingLongLimit`): the remainders, together
  with one factor of the longitudinal photon.
-/

@[expose] public section

open Complex MeasureTheory Filter

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Ends)
open QED.ChainPilot.KS (Physical)
open QED.OrderNine QED.TwoLoop
open QED.TwoLoop.PauliZero (restMomentum boostMomentum)
open QED.FourLoop.Ring
open QED.WickModel (Params)
open QED.OneLoop (electronPropagator)
open QED.TwoLoop.Bridge (propDenom)
open QED.GradedProof.VP2 (tr3)

/-! ### Lines -/

variable (X : Params) (D : Ct)

/-- The momentum transfer in the photon `e`. -/
def lightOff : Fin 3 → ℝ := ![0, 0, 1]

/-- The parameters with the prescription of `ω`. -/
abbrev atEps (ω : Corner (topQ X)) : Params := { X with ε := ω.1.1 }

/-- The outgoing momentum. -/
noncomputable abbrev outP (ω : Corner (topQ X)) : Momentum := boostMomentum X.m ω.1.2

/-- The incoming momentum. -/
noncomputable abbrev inP : Momentum := restMomentum X.m

/-- The momentum of a line at real loop momenta. -/
noncomputable def lineR (ω : Corner (topQ X)) (r : Fin 3 → ℤ) (x y : ℝ) (ℓ : Fin 3 → Momentum) :
    Momentum := rowMom3 r (shellLine X x y ω) ℓ

/-- The momentum of a line at complex loop momenta. -/
noncomputable def sideC (ω : Corner (topQ X)) (r : Fin 3 → ℤ) (x y : ℝ) (w : CLoops) :
    Fin 4 → ℂ := lc r (shellLine X x y ω) w

theorem sideC_cv (ω : Corner (topQ X)) (r : Fin 3 → ℤ) (x y : ℝ) (ℓ : Fin 3 → Momentum) :
    sideC X ω r x y (fun s => cv (ℓ s)) = cv (lineR X ω r x y ℓ) := lc_cv _ _ _

variable (ω : Corner (topQ X)) (ℓ : Fin 3 → Momentum)

theorem lineR_photon (e : Fin 3) :
    lineR X ω (lightRow e) 0 (lightOff e) ℓ = photonMomentum (outP X ω) (inP X) ℓ e := by
  fin_cases e <;> ext μ <;>
    simp [lineR, rowMom3, lightRow, lightOff, shellLine, photonMomentum, shellQ,
      Fin.sum_univ_three]
  ring

theorem lineR_sub (r r' : Fin 3 → ℤ) (y y' : ℝ) :
    lineR X ω (r - r') 0 (y - y') ℓ = lineR X ω r 0 y ℓ - lineR X ω r' 0 y' ℓ := by
  ext μ
  simp [lineR, rowMom3, shellLine, Fin.sum_univ_three]
  ring

theorem lineR_loop : lineR X ω loopRow 0 0 ℓ = ℓ 2 := by
  ext μ
  simp [lineR, rowMom3, loopRow, shellLine, Fin.sum_univ_three]

theorem lineR_first : lineR X ω loopRow 0 (-1) ℓ = ℓ 2 - (outP X ω - inP X) := by
  ext μ
  simp [lineR, rowMom3, loopRow, shellLine, shellQ, Fin.sum_univ_three]
  ring

/-- The rows of the open line. -/
def openRow : Fin 2 → Fin 3 → ℤ := ![lightRow 2, -lightRow 0]

theorem lineR_open (i : Fin 2) : electronPropagator X.m ω.1.1 (lineR X ω (openRow i) 1 1 ℓ) =
    openLine (atEps X ω) (outP X ω) (inP X) ℓ i := by
  have h : lineR X ω (openRow i) 1 1 ℓ = (![inP X + photonMomentum (outP X ω) (inP X) ℓ 2,
      inP X + photonMomentum (outP X ω) (inP X) ℓ 2 + photonMomentum (outP X ω) (inP X) ℓ 1] :
        Fin 2 → Momentum) i := by
    fin_cases i <;> ext μ <;>
      simp [lineR, rowMom3, openRow, lightRow, shellLine, photonMomentum, shellQ,
        Fin.sum_univ_three] <;> ring
  rw [h]
  fin_cases i <;> rfl

/-! ### Everything outside of the closed loop -/

section Outer

variable (j : Fin 3) (t : Ends) (u : Fin 3 → Id) (w : CLoops)

/-- The photon function of the photon `e`. -/
noncomputable def lightC (e : Fin 3) : ℂ :=
  photC X ω.1.1 (dotC (sideC X ω (lightRow e) 0 (lightOff e) w)
    (sideC X ω (lightRow e) 0 (lightOff e) w))

/-- The longitudinal photon with `n + 1` photon functions and one component of the momentum. -/
noncomputable def longC (n : ℕ) (e : Fin 3) (α : Id) : ℂ :=
  I * (lightC X ω w e ^ n * (transC X D ω.1.1 (dotC (sideC X ω (lightRow e) 0 (lightOff e) w)
    (sideC X ω (lightRow e) 0 (lightOff e) w)) *
      (lowerC (sideC X ω (lightRow e) 0 (lightOff e) w) α * lightC X ω w e)))

/-- The factor `outer` at complex loop momenta, with `n + 1` photon functions of the photon `j`. -/
noncomputable def outerC (n : ℕ) : ℂ :=
  Mixed.norm 3 * openWord X.e t u (fun i => epC X.m ω.1.1 (sideC X ω (openRow i) 1 1 w)) *
    -(X.e : ℂ) ^ 4 * ∏ e, if e = j then longC X D ω w n e (u e) else (1 / I) * lightC X ω w e

theorem lightC_cv (e : Fin 3) : lightC X ω (fun s => cv (ℓ s)) e =
    photC X ω.1.1 (Minkowski.dot (photonMomentum (outP X ω) (inP X) ℓ e)
      (photonMomentum (outP X ω) (inP X) ℓ e)) := by
  rw [lightC, sideC_cv, dotC_cv, lineR_photon]

theorem outerC_real : outerC X D ω j t u (fun s => cv (ℓ s)) 1 =
    Ring.outer (atEps X ω) D j (outP X ω) (inP X) t ℓ u := by
  unfold outerC Ring.outer
  refine congrArg₂ _ (congrArg (fun N => Mixed.norm 3 * openWord X.e t u N * -(X.e : ℂ) ^ 4)
    (funext fun i => ?_)) (Finset.prod_congr rfl fun e _ => ?_)
  · rw [sideC_cv, epC_cv, lineR_open]
  · split_ifs
    · rw [longC, lightC_cv, sideC_cv, dotC_cv, lineR_photon, lowerC_cv, longScalar]
      change _ = I * photC X ω.1.1 _ ^ 2 * transC X D ω.1.1 _ * _
      ring
    · rw [lightC_cv]
      rfl

theorem outerC_succ : outerC X D ω j t u w 1 = outerC X D ω j t u w 0 * lightC X ω w j := by
  unfold outerC
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (a := j) _ _ (Finset.mem_univ j)]
  have h (n : ℕ) : (∏ e ∈ Finset.univ.erase j, if e = j then longC X D ω w n e (u e) else
      (1 / I) * lightC X ω w e) = ∏ e ∈ Finset.univ.erase j, (1 / I) * lightC X ω w e :=
    Finset.prod_congr rfl fun e he => ite_eq_right (Finset.ne_of_mem_erase he)
  rw [h, h]
  simp only [↓reduceIte, longC]
  ring

end Outer

/-! ### Exponents -/

/-- The three photons have the classes `c`; the photon `j` has the class `2`. -/
structure Seat (a : Fin 6 → Fin 3 → ℤ) (j : Fin 3) (c : Fin 3 → Fin 6) : Prop where
  row : ∀ e, lightRow e = a (c e)
  last : c j = 2
  low : ∑ e, Pi.single (c e) (if e = j then 3 else 4) = ![4, 4, 3, 0, 0, 0]
  high : ∑ e, Pi.single (c e) (if e = j then 7 else 4) = ![4, 4, 7, 0, 0, 0]

/-- The class of the photon `e`. -/
def seat (a j e : Fin 3) : Fin 6 := if e = j then 2 else if e = a then 0 else 1

instance (a : Fin 6 → Fin 3 → ℤ) (j : Fin 3) (c : Fin 3 → Fin 6) : Decidable (Seat a j c) :=
  decidable_of_iff ((∀ e, lightRow e = a (c e)) ∧ c j = 2 ∧
    (∑ e, Pi.single (c e) (if e = j then 3 else 4) = (![4, 4, 3, 0, 0, 0] : Fin 6 → ℕ)) ∧
    (∑ e, Pi.single (c e) (if e = j then 7 else 4) = (![4, 4, 7, 0, 0, 0] : Fin 6 → ℕ)))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem seat_A : ∀ a b j, Link.Distinct a b j → Seat (rowsA a b j) j (seat a j) := by
  decide +kernel

theorem seat_B : ∀ a b j, Link.Distinct a b j → Seat (rowsB a b j) j (seat a j) := by
  decide +kernel

theorem seat_C : ∀ a b j, Link.Distinct a b j → Seat (rowsC a b j) j (seat b j) := by
  decide +kernel

section Tilt

variable {X} {a : Fin 6 → Fin 3 → ℤ} {j : Fin 3} {c : Fin 3 → Fin 6}

theorem photon_side (h : Physical X) {M : ℝ} (hM : X.mγ / 2 ≤ M) (e : Fin 3) :
    Safe (shellRoute X) (lightRow e) (shellLine X 0 (lightOff e)) M :=
  safe_photon h (by fin_cases e <;> simp [lightRow, lightOff]) hM

variable (h : Physical X) (hs : Seat a j c)
include h hs

omit h in
theorem photon_ray' (e : Fin 3) :
    Ray (shellRoute X) a (c e) (lightRow e) (shellLine X 0 (lightOff e)) :=
  ray_shell (.inl (hs.row e)) 0 _

theorem tilt_light (e : Fin 3) : Tilt (shellRoute X) a (Pi.single (c e) 4) fun ω w =>
    lightC X ω w e :=
  have := h.hγ
  have := h.hL
  Tilt.photon (photon_ray' hs e) (photon_side h (by linarith) e) (photon_side h (by linarith) e)

theorem tilt_long (n : ℕ) (e : Fin 3) (α : Id) :
    Tilt (shellRoute X) a (Pi.single (c e) (4 * n + 3)) fun ω w => longC X D ω w n e α := by
  have h1 := h.hγ
  have h2 := h.hL
  have hp : Tilt (shellRoute X) a (Pi.single (c e) (4 * n)) fun ω w => lightC X ω w e ^ n := by
    have := Tilt.prod (Finset.range n) fun _ _ => tilt_light h hs e
    simp only [Finset.prod_const, Finset.card_range, Finset.sum_const] at this
    refine this.mono (le_of_eq ?_)
    rw [← Pi.single_smul, smul_eq_mul, mul_comm]
  have hT := Tilt.mild (photon_ray' hs e) (photon_side h le_rfl e) (mild_transC h D)
  have hL := Tilt.photon_coord (photon_ray' hs e) (photon_side h (by linarith) e)
    (photon_side h (by linarith) e) (X := X) α
  have := (hp.mul (hT.mul hL)).const_mul I
  refine this.mono (le_of_eq ?_)
  rw [zero_add, ← Pi.single_add]

theorem tilt_outer (t : Ends) (u : Fin 3 → Id) (n : ℕ) :
    Tilt (shellRoute X) a (∑ e, Pi.single (c e) (if e = j then 4 * n + 3 else 4))
      fun ω w => outerC X D ω j t u w n := by
  have hm := h.hm
  have hN (i : Fin 2) : Cell (shellRoute X) a 0 fun ω w =>
      epC X.m ω.1.1 (sideC X ω (openRow i) 1 1 w) := by
    have hr : openRow i = a (![c 2, c 0] i) ∨ openRow i = -a (![c 2, c 0] i) := by
      fin_cases i
      · exact .inl (hs.row 2)
      · exact .inr (congrArg Neg.neg (hs.row 0))
    exact (Cell.propagator (ray_shell hr 1 1)
      (safe_open h (by fin_cases i <;> simp [openRow, lightRow]) le_rfl)).mono zero_le
  have hO : Tilt (shellRoute X) a 0 fun ω w =>
      openWord X.e t u fun i => epC X.m ω.1.1 (sideC X ω (openRow i) 1 1 w) := by
    unfold openWord
    refine Tilt.sum _ fun y _ => Tilt.const_mul _ ?_
    have := Tilt.prod Finset.univ fun i _ => (hN i (y.2 i) (y.1 i)).const_mul (1 / I)
    simpa only [Finset.sum_const_zero] using this
  have hP := Tilt.prod (R := shellRoute X) (a := a) Finset.univ
    (G := fun e ω w => if e = j then longC X D ω w n e (u e) else (1 / I) * lightC X ω w e)
    (e := fun e => Pi.single (c e) (if e = j then 4 * n + 3 else 4)) fun e _ => by
      by_cases he : e = j
      · simp only [he, ↓reduceIte]
        exact tilt_long D h hs n j (u j)
      · simp only [he, ↓reduceIte]
        exact (tilt_light h hs e).const_mul _
  have := ((hO.const_mul (Mixed.norm 3)).mul (Tilt.const (-(X.e : ℂ) ^ 4))).mul hP
  simpa only [zero_add, outerC] using this

end Tilt

end QED.FourLoop.Link

end
