/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixExchange
public import QED.FourLoop.SetOne.MixTensors

/-!
# From the two exchanges to the joint energy-first theorem
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

noncomputable section

def ray (w : Spatial) (s : ℝ) : Vec := Fin.cons s w

theorem ray_cont (w : Spatial) : Continuous (ray w) :=
  Continuous.finCons (A:=fun _ => ℝ) continuous_id continuous_const

def realLeg (P : Params) (D : Ct) (A : Piece) (a : Duo) : Legs A.d :=
  fun k q => inner P D A k q a

structure SliceL1 (F : Legs d) : Prop where
  profile : ∀ w, Profile (fiber F w) (17/2)

structure Fixed (F : Legs d) : Prop extends SliceL1 F where
  point : ∀ w v, Growth (fun s => fiber F w s v) 4

structure Complete (G : Legs e) : Prop extends SliceL1 G where
  bound : ∀ w, Growth (full (fiber G w)) 4

def RegularLeg (F : Legs d) : Prop := Continuous (fun p : Vec × (Fin d → Vec) => F p.1 p.2)

theorem smooth_of_regular {F : Legs d} (h : RegularLeg F) (w : Spatial) :
    Smooth (fiber F w) := by
  have c : Continuous (fun p : (ℝ × (Fin d → Spatial)) × (Fin d → ℝ) =>
      F (ray w p.1.1) (pack p.2 p.1.2)) := by
    refine Continuous.comp h (((ray_cont w).comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_pi fun i => ?_))
    exact Continuous.finCons (A:=fun _ => ℝ)
      ((continuous_apply i).comp continuous_snd)
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  exact c.stronglyMeasurable.integral_prod_right'

variable {O : Vec → ℂ} {F : Legs d} {G : Legs e}

theorem exchange_contract (hj : jointEnergyFirstIntegrable (d+e+1) (stitch O F G))
    (hK : ∀ w, Exchange (fun t => O (ray w t)) (fiber F w) (fiber G w)) :
    Reduces (stitch O F G) (contracted O F G) := by
  let L : Bundle Spatial d e → ℂ := fun x =>
    before (fun t => O (ray x.1 t)) (fiber F x.1) (fiber G x.1) x.2
  have hL : Integrable L := (sep_iff L).mp <|
    hj.2.congr (ae_of_all _ (dual_time hj))
  have hw : ∀ᵐ w, (∫ v, L (w,v)) = ∫ s : ℝ, contracted O F G (ray w s) :=
    hL.prod_right_ae.mono fun w h => (hK w).2 h
  refine ⟨hj,⟨fun w => (hK w).1,hL.integral_prod_left.congr hw⟩,?_⟩
  refine (integral_congr_ae (ae_of_all _ (dual_time hj))).trans ?_
  exact (sep_of_int L hL).trans (integral_congr_ae hw)

theorem exchange_legs (mo : Continuous O) (mf : RegularLeg F) (mg : RegularLeg G)
    (ho : ∀ w, Growth (fun t => O (ray w t)) (-14))
    (hf : Fixed F) (hg : Complete G) (w : Spatial) :
    Exchange (fun t => O (ray w t)) (fiber F w) (fiber G w) :=
  exchange (mo.comp (ray_cont w)).stronglyMeasurable (smooth_of_regular mf w)
    (smooth_of_regular mg w) (ho w) (hf.point w) (hg.bound w) (hf.profile w) (hg.profile w)

end

end QED.ChainPilot.Mixed
end
