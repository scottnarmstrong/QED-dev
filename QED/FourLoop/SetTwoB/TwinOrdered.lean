/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Attach the inner photon limit while keeping the heavy masses fixed
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainProof.SetCRegDisp
variable {P X : Params}
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QFT.Fold.Extension (simple)

structure Heavy (P : Params) (a b c d : ℝ) : Prop where
  he : P.e ≠ 0
  hm : 0 < P.m
  ha : P.m < a
  hb : P.m < b
  charge : 1+c+d = 0
  mass : P.m^2+c*a^2+d*b^2 = 0

namespace Heavy

variable (h : Heavy P a b c d)

theorem ratio {m z : ℝ} (hm : 0 < m) (hz : m < z) : 1 ≤ z^2/m^2 :=
  (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hm.le hz.le 2)

def data (h : Heavy P a b c d) : PV where
  a := a^2/P.m^2
  b := b^2/P.m^2
  c := c
  d := d
  ha := ratio h.hm h.ha
  hb := ratio h.hm h.hb
  charge := h.charge
  mass := by
    have hm := h.hm
    field_simp
    linarith only [h.mass]

include h in
theorem physical : ∀ᶠ p in photon, Physical (withPhoton (withHeavy P a b c d) p) := by
  have hz := mul_pos (show (0:ℝ)<2 by norm_num) h.hm
  filter_upwards [eventually_regRange hz (2*P.m)] with p hp
  exact ⟨⟨h.he,h.hm,hp.1,hz.trans hp.2.2,h.ha,h.hb,h.charge,h.mass⟩,
    hp.2.1.trans hp.2.2,hp.2.1⟩

theorem transfer :
    ∀ᶠ p in photon, Integrable (test (mixed h.data) (mixed h.data) (stage P p)) square ∧
      Solitary.full (withPhoton (withHeavy P a b c d) p) = against (mixed h.data) (stage P p) := by
  filter_upwards [h.physical] with p hp
  have hw := represent hp
  have he : stage (withPhoton (withHeavy P a b c d) p) = stage P := no_heavy P a b c d
  rw [he] at hw
  exact hw

theorem light (hc : Control (stage P) K) :
    Tendsto (fun p => Solitary.full (withPhoton (withHeavy P a b c d) p)) photon
      (𝓝 (against (mixed h.data) K)) :=
  (hc.integrate h.data (h.transfer.mono fun _ ht => ht.1)).congr'
    (h.transfer.mono fun _ ht => ht.2.symm)

end Heavy
end
end QED.ChainPilot.Twin
end
