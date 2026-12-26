/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsFraction
public import QED.FourLoop.SetTwo.PortsCatalogue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact pointwise and integrated pullback for a marked host
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open Photon (admits scale)
variable {T : ℝ}

theorem extra_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    (hp : Regulated P) (h : Regular P T) {F : X → ℝ → ℂ}
    (hi : ∀ {u}, admits P u → Integrable (fun x => F x u) μ) :
    (∫ x, extra P T (F x) ∂μ) = extra P T (fun u => ∫ x, F x u ∂μ) := by
  have ht := hi h.spectral
  have ha := hi (Photon.fixed hp).1
  have hb := hi (Photon.fixed hp).2
  unfold extra
  rw [integral_sub (by exact (ht.sub hb).const_mul _) (by exact (ht.sub ha).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub ht hb,integral_sub ht ha]

namespace Plate
variable (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends)

def unit (x : E (s+1)) (T : ℝ) :=
  let w := mainLine P (s+1) x
  C.first P D p' p t 0 w * Photon.pole (scale P (w C.j)) T

def value (T : ℝ) := zeta^(s+1) * ∫ x, C.unit P D p' p t x T

def Good := ∀ {T}, admits P T → Integrable fun x => C.unit P D p' p t x T

variable {P}

theorem density (hp : Regulated P) (h : Regular P T) (x : E (s+1)) :
    Photon.density P D p' p t C.expand T x = Photon.alpha P * extra P T (C.unit P D p' p t x) := by
  let w := mainLine P (s+1) x
  have hk : mark P C.expand.plain p' p x 0 = w C.j :=
    Photon.feed_eq (S:=C.expand) (j:=C.j) P p' p x 0 rfl
  have he : extra P T (Photon.pole (scale P (w C.j))) =
      dotC (w C.j) (w C.j) * diff P 0 (w C.j) * Photon.pole (scale P (w C.j)) T :=
    on_path hp h (x C.j)
  unfold Photon.density Photon.ratio Photon.momentum unit
  rw [hk,C.compress P D p' p t x]
  change _ = Photon.alpha P * extra P T (fun u =>
    C.first P D p' p t 0 w * Photon.pole (scale P (w C.j)) u)
  rw [extra_mul,he]
  unfold w
  ring

theorem integrate (hp : Regulated P) (h : Regular P T) (hi : C.Good P D p' p t) :
    Photon.lineValue P D p' p t C.expand T = Photon.alpha P * extra P T (C.value P D p' p t) := by
  have he : Photon.density P D p' p t C.expand T =
      fun x => Photon.alpha P * extra P T (C.unit P D p' p t x) :=
    funext (C.density D p' p t hp h)
  rw [Photon.lineValue,he,integral_const_mul]
  change zeta^(s+1) * (Photon.alpha P * ∫ x, extra P T (C.unit P D p' p t x)) = _
  rw [extra_integral hp h hi]
  unfold value
  rw [extra_mul]
  ring
end Plate
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
