/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsJoin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Divided differences of complex resolvents on the deformed energy line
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

open Photon (admits scale pole small large)

def extra (P : Params) (T : ℝ) (g : ℝ → ℂ) :=
  ((large P/(large P-T) : ℝ):ℂ)*(g T-g (large P)) -
    ((small P/(small P-T) : ℝ):ℂ)*(g T-g (small P))

structure Regular (P : Params) (T : ℝ) : Prop where
  spectral : admits P T
  lo : small P ≠ T
  hi : large P ≠ T

variable {q : ℂ} {u T : ℝ}

theorem fraction (ht : q + T ≠ 0) (hu : q + u ≠ 0) (hne : u ≠ T) :
    ((u/(u-T) : ℝ):ℂ) * (pole q T-pole q u) = u/(q+u) * pole q T := by
  have e := ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [ofReal_sub] at e
  rw [ofReal_div,ofReal_sub,Photon.pole,Photon.pole]
  field_simp
  ring

theorem resolvents (ha : q + small P ≠ 0) (hb : q + large P ≠ 0)
    (ht : q+T ≠ 0) (h : Regular P T) :
    extra P T (pole q) = (pole q (small P) - pole q (large P)) * pole q T := by
  rw [extra,fraction ht hb h.hi,fraction ht ha h.lo,← sub_mul]
  congr 1
  unfold Photon.pole
  field_simp
  ring

theorem as_pole (hm : 0 < P.m) (k : CVec) (u : ℝ) :
    dotC k k * (denC u 0 k)⁻¹ = pole (scale P k) ((u/P.m)^2) := by
  have hx := ofReal_ne_zero.mpr hm.ne'
  rw [Photon.pole,scale,ofReal_pow,ofReal_div,div_pow,← add_div,div_div_div_cancel_right₀ (pow_ne_zero 2 hx)]
  simp [denC,div_eq_mul_inv]

theorem on_path (hp : Regulated P) (h : Regular P T) (x : Vec) :
    let k := Tube.turn (-delta P) x
    extra P T (pole (scale P k)) = dotC k k * diff P 0 k * pole (scale P k) T := by
  intro k
  have safe {u : ℝ} (hu : admits P u) : scale P k + u ≠ 0 :=
    (Photon.no_pole (hu.pos hp) (Photon.clearance hp hu x)).1
  rw [resolvents (safe (Photon.fixed hp).1) (safe (Photon.fixed hp).2) (safe h.spectral) h,
    diff,mul_sub,as_pole hp.hm,as_pole hp.hm]
  rfl

theorem extra_mul (P : Params) (T : ℝ) (z : ℂ) (g : ℝ → ℂ) :
    extra P T (fun u => z * g u) = z * extra P T g := by
  unfold extra
  ring

theorem extra_sum {ι : Type} [Fintype ι] (P : Params) (T : ℝ) (g : ι → ℝ → ℂ) :
    extra P T (fun u => ∑ i, g i u) = ∑ i, extra P T (g i) := by
  simp only [extra,← Finset.sum_sub_distrib,Finset.mul_sum]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
