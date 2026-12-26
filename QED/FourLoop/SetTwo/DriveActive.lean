/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveDiagram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Contour passage and variation for a general first insertion with one extra line
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

variable {C : Plate n r s} (D : Ct) (t : Ends) {A : Factor (s+1)}

theorem Sound.group (h : Sound C) (hp : Regulated P) (ha : Factor.Valid P A) :
    Controlled P (fun p' p ε w => C.first P D p' p t ε w * A.eval p' p ε w) := by
  have he (l x) := Factor.product (h.valid D t l x A hp ha)
    (h.pay D t l x A) (start C P D t l x)
  have hh := (Controlled.sum (F:=fun l p' p ε w =>
    ∑ x, start C P D t l x * ∏ i, (whole C P D t l x A i).eval p' p ε w)
    (fun l => Controlled.sum (F:=fun x p' p ε w =>
      start C P D t l x * ∏ i, (whole C P D t l x A i).eval p' p ε w) (he l))).scalar
        (QED.ChainPilot.Mixed.norm (s+1))
  refine hh.congr hp fun p' p ε w hw => ?_
  simp only [Plate.first,Drive.spin C P D t _ h.first,Plate.spectators,whole,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique,ordinary_apply _ _ _ hw,marked_apply _ _ _ hw,
    mul_assoc,Finset.sum_mul,Finset.mul_sum]

def unitFactor (P : Params) (j : Fin L) : Factor L :=
  ⟨basis (.inl j),fun _ => 1,[],1,least P,0⟩

theorem Sound.first_control (h : Sound C) (hp : Regulated P) :
    Controlled P (fun p' p ε w => C.first P D p' p t ε w) := by
  have ha : Factor.Valid P (unitFactor P C.j) :=
    ⟨one_pos,by simp [unitFactor],fun _ => photon_at hp _ _ _ (photon_bounds hp).1,le_rfl,
      Growth.const 1⟩
  refine (h.group D t hp ha).congr hp fun p' p ε w _ => ?_
  simp [Factor.eval,unitFactor,dProdC]

variable {T c : ℝ}

def dressed (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (T c : ℝ) :
    TestFn (s+1) :=
  fun p' p ε w => C.first P D p' p t ε w * spectral P T c ε (w C.j)

theorem Sound.spectral (h : Sound C) (hp : Regulated P) (ht : Photon.admits P T) (hc : 0 < c) :
    Controlled P (dressed C P D t T c) := by
  refine (h.group D t hp (additional_ok hp ht hc C.j)).congr hp fun p' p ε w _ => ?_
  rw [dressed,additional_apply]

theorem at_zero (C : Plate n r s) (hp : Regulated P) (ht : Photon.admits P T) (c : ℝ)
    (p' p : Vec) (x : E (s+1)) :
    dressed C P D t T c p' p 0 (mainLine P (s+1) x) = C.unit P D p' p t x T := by
  rw [dressed,spectral_zero hp ht]
  rfl

theorem Sound.good (h : Sound C) (hp : Regulated P) (hb : band P p' p) :
    C.Good P D p' p t := by
  intro T ht
  have he := ((h.spectral D t hp ht one_pos).scale hb).integrable (ε:=0) le_rfl
  simp only [at_zero D t C hp ht] at he
  exact he

theorem Sound.limit (h : Sound C) (hp : Regulated P) (hb : band P p' p)
    (ht : Photon.admits P T) (hc : 0 < c) :
    Tendsto (fun ε => jointEnergyFirstIntegral (s+1)
      (fun x => dressed C P D t T c p' p ε (cv ∘ x))) (𝓝[>] 0) (𝓝 (C.value P D p' p t T)) := by
  have he := ((h.spectral D t hp ht hc).scale hb).limit
  simp only [integralAtZero,at_zero D t C hp ht] at he
  exact he
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
