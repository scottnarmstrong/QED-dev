/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorLine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A local change of grade-two counterterms and its complete response
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.OpenCatalogue QED.OpenCatalogue.Routing
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Donor
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZeroExplicit
open QED.TwoLoop.LimitCovariance QED.OneLoop QED.ChainProof.SetEFixed
open QED.ChainProof.SetCRegDisp
variable {q : ℝ}

/-- Coefficients before the explicit factor of e^6. -/
structure Slice where
  charge : ℝ
  kinetic : ℝ
  mass : ℝ

def remove (s : Slice) (D : Ct) : Ct where
  d₁ f k := D.d₁ f k - if k = 2 then s.charge else 0
  d₂ f k := D.d₂ f k - if k = 2 then s.kinetic else 0
  dm f k := D.dm f k - if k = 2 then s.mass else 0
  d₃ := D.d₃

theorem only (s : Slice) (D : Ct) : Only D (remove s D) := by
  intro n hn
  simp [remove,hn]

def Slice.apply (P : Params) (s : Slice) := linearForm P s.charge s.kinetic s.mass

def basis (P : Params) (D : Ct) :=
  linearForm P (scaled P D).δ₁ (scaled P D).δ₂ (scaled P D).δm

theorem five_pauli (hp : QED.ChainPilot.KS.Physical P) (D : Ct) :
    pauli P D = unit P * (basis P D:ℂ) := by
  rw [pauli,Fin.sum_univ_five,line hp D 0 (by decide),line hp D 1 (by decide),
    vertex hp.toRegulated D 2 (by decide),vertex hp.toRegulated D 3 (by decide),
    vertex hp.toRegulated D 4 (by decide),basis,linearForm]
  push_cast
  ring

theorem shift (s : Slice) (P : Params) (D : Ct) :
    basis P D - basis P (remove s D) = P.e^6 * s.apply P := by
  simp only [basis,scaled,ctParamsLevel,Slice.apply,linearForm,remove,ite_true,Nat.reduceAdd,
    Nat.reduceMul]
  ring

theorem scale (hp : Regulated P) (x : ℝ) :
    QED.PowerCounting.Joint.normalization P *
      ((1/I) * (unit P * ((P.e^6 * x : ℝ):ℂ))) = ((64 * Real.pi^6 * x : ℝ):ℂ) := by
  have he := ofReal_ne_zero.mpr hp.he
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := I_ne_zero
  rw [QED.PowerCounting.Joint.normalization,unit]
  push_cast
  field_simp
  ring

theorem subtract_share (hp : QED.ChainPilot.KS.Physical P) (s : Slice) (D : Ct) :
    openValue P D - openValue P (remove s D) = ((64*Real.pi^6 * s.apply P:ℝ):ℂ) := by
  rw [response hp.toRegulated (only _ _),five_pauli hp,five_pauli hp,←mul_sub,←ofReal_sub,shift,
    scale hp.toRegulated]
end
end QED.OrderNine.Campaign.Donor
end
