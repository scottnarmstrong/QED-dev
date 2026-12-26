/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPRotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Identify the zero-prescription insertion with the graded two-loop form factor
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}
open QED.PowerCounting (CLoops Times Spaces move bent deform)
open QED.Integration.ThreeLoop QED.OneLoop
variable {b : ℝ}
open QED.PowerCounting (pole_eq inner_nz linear_inner time_bound inverse_rule innerCost innerCost_pos)
open QED.ChainPilot QED.ChainProof.SetANestedAt QED.TwoLoop.VPHalfAtAssembly
open QED.ChainProof QED.GradedProof QED.GradedProof.RPi4
open QED.Graded

def form (P : Params) := setAPol P P.mγ P.Λ P.M₁ P.M₂

theorem canonical (hp : KS.Physical P) (hd : OrderNine.lower P D) {r : Momentum}
    (hr : -(4 * P.m ^ 2) < Minkowski.dot r r) (a : Duo) :
    Tendsto (fun η => KS.vp P D 2 η r a.1 a.2) (𝓝[>] 0)
      (𝓝 (vpT (form P (Minkowski.dot r r)) 0 r a.1 a.2)) := by
  have ha : QED.ChainProof.SetAPauli.SetAAdm P P.M₁ P.M₂ P.c₁ P.c₂ P.mγ P.Λ D :=
    ⟨hp.h₁,hp.h₂,hp.ha,hp.hb,hp.hγ,hp.hΛ,hp.hL,hp.ht,hd⟩
  obtain ⟨A,hA⟩ := exists_isPol hp.hm ha
  rw [form,setAPol_eq hp.he hp.hm ha hA hr,vpT,zero_mul,add_zero]
  exact hA r hr a.1 a.2

theorem admissible (hp : Regulated P) (hb : |b| < threshold P/2) (u : Space) :
    -(4 * P.m ^ 2) < Minkowski.dot (pack b u) (pack b u) := by
  have h : |b| < P.m := (hb.trans (half_lt_self (threshold_pos hp))).trans_le (min_le_left _ _)
  have h2 := pow_lt_pow_left₀ h (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at h2
  have he : Minkowski.dot (pack b u) (pack b u) = -(b^2) + sq3 u := by
    simp [QED.PowerCounting.pack,Minkowski.dot_eq,sq3,Fin.sum_univ_three,pow_two,
      show (Fin.cons b u : Vec) 2 = u 1 from rfl,show (Fin.cons b u : Vec) 3 = u 2 from rfl]
    ring
  rw [he]
  linarith [sq3_nonneg u,sq_nonneg P.m]

theorem original (hp : KS.Physical P) (hd : OrderNine.lower P D)
    (hb : |b| < threshold P/2) (u : Space) (a : Duo) :
    second P D 0 (mk b u) a = I * form P (Minkowski.dot (pack b u) (pack b u)) *
      tensor (mk b u) a := by
  have h := (canonical hp hd (admissible hp.toRegulated hb u) a).const_mul I
  have he := tendsto_nhds_unique (zero_second hp.toRegulated D a (on_real hb) u)
    (h.congr' (show _ =ᶠ[𝓝[>] (0:ℝ)] fun η => second P D η (mk b u) a from by
      filter_upwards [self_mem_nhdsWithin,Ioc_mem_nhdsGT (zero_lt_one' ℝ)]
        with η (hη : 0 < η) ht
      exact (matches_real hp hd hη ht.2 hb u a).symm))
  rw [he,tensor,← cv_cons,dotC_cv,vpT,zero_mul,add_zero,mul_assoc]
  simp only [QED.PowerCounting.pack,cv,ofReal_mul,ofReal_sub]
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
