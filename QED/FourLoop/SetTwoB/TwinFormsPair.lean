/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFormsAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Symmetry in two finite sums without any regularity requirement on the mass gap
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
variable {D E F G : Form}

def pair (D E : Form) := value D.line E

theorem add_left (hd : D.valid) (he : E.valid) (hf : F.valid) :
    pair (D.add E) F = pair D F + pair E F :=
  (value_map hf).plus (Form.regular hd) (Form.regular he)

theorem scale_left (hd : D.valid) (he : E.valid) (c : ℝ) :
    pair (D.scale c) E = c * pair D E := (value_map he).scale (Form.regular hd) _

theorem sub_left (hd : D.valid) (he : E.valid) (hf : F.valid) :
    pair (D.sub E) F = pair D F - pair E F := by
  rw [pair,Form.line_sub]
  exact (value_map hf).minus (Form.regular hd) (Form.regular he)

theorem add_right (D E F : Form) :
    pair D (E.add F) = pair D E + pair D F := rfl

theorem sub_right (D E F : Form) :
    pair D (E.sub F) = pair D E - pair D F := value_sub ..

theorem scale_right (D E : Form) (c : ℝ) :
    pair D (E.scale c) = c * pair D E := rfl

theorem pair_atom (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    pair (atom x y) (atom a b) = locus (diff x y) (√a) (√b) :=
  value_atom (diff_regular hx hy) ha hb

theorem atom_swap (hd : D.valid) (ha : 0 < a) (hb : 0 < b) :
    pair D (atom a b) = pair (atom a b) D := by
  have hf : (atom a b).valid := ⟨ha,hb⟩
  induction D with
  | atom x y =>
    rw [pair_atom hd.1 hd.2 ha hb,pair_atom ha hb hd.1 hd.2]
    exact Exchange.mirror hd.1 hd.2 ha hb
  | add D E hD hE => rw [add_left hd.1 hd.2 hf,add_right,hD hd.1,hE hd.2]
  | scale c D hD =>
    change D.valid at hd
    rw [scale_left hd hf,scale_right,hD hd]

theorem swap (hd : D.valid) (he : E.valid) : pair D E = pair E D := by
  induction E with
  | atom a b => exact atom_swap hd he.1 he.2
  | add E F hE hF => rw [add_right,add_left he.1 he.2 hd,hE he.1,hF he.2]
  | scale c E hE =>
    change E.valid at he
    rw [scale_right,scale_left he hd,hE he]

theorem estimate (hd : D.valid) (he : E.valid) (hs : Small N D.line) :
    |pair D E| ≤ width * N * E.cost :=
  value_bound he (Form.regular hd) hs
end
end QED.ChainPilot.Twin.Line
end
