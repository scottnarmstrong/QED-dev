/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# On the real axis the mixture represents the real part of the atom
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

variable {g : ℂ → ℂ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

variable {F G J : Reader}


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {w u : Ω → ℝ} {j : ℕ}

open QED.ChainPilot.Dispersion (Density)
open QED.ChainPilot.Dispersion.Continuation (atom term pole analytic zero_integrable section_int quarter)
open QED.ChainPilot.Spectral (b_pos)
variable {M y : ℝ} {c : ℂ}

theorem at_real (hx : x ∈ Ioo (0:ℝ) 1) (M y : ℝ) :
    K (M^2 / Spectral.B x) y = ((M^2 / (M^2 + Spectral.B x * y):ℝ):ℂ) := by
  have hh := (b_pos hx).ne'
  have hh' : M^2 / Spectral.B x / (y + M^2 / Spectral.B x) =
      M^2 / (M^2 + Spectral.B x * y) := by
    rw [show y + M^2 / Spectral.B x = (M^2 + Spectral.B x*y)/Spectral.B x by field_simp; ring,
      div_div_div_cancel_right₀ hh]
  unfold K
  rw [← ofReal_add,← ofReal_div,hh']

theorem re_atom (hp : Regulated P) (d : Density (Tube.Second.threshold P) μ)
    {t : Ω} (hM : Tube.Second.threshold P ≤ d.M t) (hx : d.x t ∈ Ioo (0:ℝ) 1)
    (c : ℂ) (r j : ℕ) (y : ℝ) :
    weight d c r t • ((y:ℂ)^j * K (max (floorMass P) (mass d t)) y ^ r) =
      (((c * ((y:ℂ)^j * Dispersion.Continuation.term d r y t)).re:ℝ):ℂ) := by
  have hm := (Tube.Second.threshold_pos hp).trans_le hM
  have hm' : (d.M t ^ 2)^r ≠ 0 := by positivity
  rw [mass,max_eq_right (admissible hp hM hx),at_real hx,Dispersion.Continuation.term,weight,Complex.real_smul]
  let X := d.M t ^ 2 + Spectral.B (d.x t) * y
  have he : Dispersion.Continuation.pole (d.M t) (d.x t) 0 y = (X:ℂ) := by simp [Dispersion.Continuation.pole,X]
  rw [he,← ofReal_pow,← ofReal_pow,← ofReal_pow,← ofReal_inv]
  rw [show c * (↑(y^j) * (d.w 0 t * ↑((X^r)⁻¹))) =
    c * d.w 0 t * (↑(y^j) * ↑((X^r)⁻¹)) by ring]
  rw [← ofReal_mul,← ofReal_mul,← ofReal_mul,Complex.re_mul_ofReal]
  congr 1
  rw [div_pow,div_eq_mul_inv,div_eq_mul_inv]
  dsimp [X]
  field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
