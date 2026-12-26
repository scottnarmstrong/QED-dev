/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorTail
public import QED.FourLoop.SetTwo.DampedLineCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The subtracted pair gives the physical two-loop polarization error
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

open QED.OrderNine QED.GradedProof QED.ChainProof QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli
open QED.ChainPilot.KS (Physical)

structure Fermions (P : Params) : Prop where
  he : P.e ≠ 0
  hm : 0 < P.m
  h₁ : P.m < P.M₁
  h₂ : P.m < P.M₂
  ha : 1 + P.c₁ + P.c₂ = 0
  hb : P.m^2 + P.c₁ * P.M₁^2 + P.c₂ * P.M₂^2 = 0

def atPair (P : Params) (p : ℝ × ℝ) := { P with mγ := p.1, Λ := p.2 }

theorem fermions (hp : Regulated P) : Fermions P :=
  ⟨hp.he,hp.hm,hp.h₁,hp.h₂,hp.ha,hp.hb⟩

theorem Fermions.physical (h : Fermions P) : ∀ᶠ p in photons, Physical (atPair P p) := by
  have hm := h.hm
  filter_upwards [range (R := 2*P.m) (show 0 < 2*P.m by positivity)] with p hp
  exact ⟨⟨h.he,h.hm,hp.1,(show 0 < 2*P.m by positivity).trans hp.2.2,
    h.h₁,h.h₂,h.ha,h.hb⟩,hp.2.1.trans hp.2.2,hp.2.1⟩

theorem Fermions.config (h : Fermions P) : Config P (flavors P) leptonRep P.m :=
  ⟨h.he,h.hm,le_leptonFlavors_mass P noHeavy h.h₁ h.h₂ (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0),leptonRep_idem,
    leptonFlavors_blockPV₁ P noHeavy h.ha (fun i => i.elim0),
    leptonFlavors_blockPV₂ P noHeavy h.hb (fun i => i.elim0)⟩

theorem form_pair (hp : Physical P) (hs : 0 ≤ s) :
    setAPol P P.mγ P.Λ P.M₁ P.M₂ s = subQ (flavors P) leptonRep P.e P.mγ P.Λ s := by
  obtain ⟨D,hd⟩ := hp.toRegulated.lower_exists
  have ha : SetAAdm P P.M₁ P.M₂ P.c₁ P.c₂ P.mγ P.Λ D :=
    ⟨hp.h₁,hp.h₂,hp.ha,hp.hb,hp.hγ,hp.hΛ,hp.hL,hp.ht,hd⟩
  obtain ⟨A,hA⟩ := exists_isPol hp.hm ha
  have hm := hp.hm
  have hr : -(4 * P.m^2) < s := by nlinarith
  have hw := (fermions hp.toRegulated).config
  rw [setAPol_eq hp.he hp.hm ha hA hr]
  exact pol_eq_qPair_sub (flavors P) leptonRep hp.hm hw.mass hw.repr hw.pv₁ hw.pv₂
    P D hp.he hp.hγ hp.hΛ hd hA hr

def factor (P : Params) := 16*π^4/P.e^4

theorem real_error (hp : Physical P) (hs : 0 ≤ s) :
    error P s = factor P * (remainder (flavors P) leptonRep P.e P.mγ P.Λ (P.m^2*s)).re := by
  have h : asmΦ P Insert.empty P.M₁ P.M₂ P.c₁ P.c₂
      Insert.empty Insert.empty Insert.empty Insert.empty = flavors P := by
    have h' : heavyH Insert.empty Insert.empty Insert.empty Insert.empty Insert.empty =
        noHeavy := funext fun i => i.elim0
    unfold asmΦ
    rw [h']
    rfl
  rw [error,KS.pol,Insert.limitModel,h,form_pair hp (mul_nonneg (sq_nonneg _) hs),
    remainder,Complex.sub_re,← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.div_ofReal_re,factor]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
