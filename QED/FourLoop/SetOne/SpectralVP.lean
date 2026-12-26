/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralLimit

/-!
# Vacuum polarization and the prescription term have spectral degree one

At positive prescription the two factors are the original QED-dev
functions on the entire real line. At zero prescription only their
spacelike values will be used.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

namespace QED.ChainPilot.Spectral
noncomputable section

variable {P : Params} (hp : ChainAdmissible P)

structure Weight where
  f : ℝ → ℂ
  cont : Continuous f

def main : Weight := ⟨wOne, by unfold wOne; fun_prop⟩
def extra : Weight := ⟨wId, by unfold wId; fun_prop⟩

def input (w : Weight) (i : Fin 3) : Slot P.m where
  mass := P.mass i
  lower := mass_ge hp.hM₁ hp.hM₂ i
  w := fun x => ((P.loopCoeff i : ℂ) * ((1-2*x:ℝ):ℂ)) * w.f x
  cont := by have := w.cont; fun_prop

def spec (a : ℂ) (w : Weight) : Scalar :=
  fun ε s => a * logSum P ε - ∑ i, (input hp w i).fn ε s

def polar : Scalar := fun ε s => cOne P * spec hp (1/6) main ε s
def remainder : Scalar := fun ε s => cTwo P * spec hp 1 extra ε s

theorem built_spec (a : ℂ) (w : Weight) : Built P.m 1 (spec hp a w) :=
  (Built.scalar (m:=P.m) (d:=1) (c:=fun ε => a * logSum P ε)
    ((tendsto_logSum P fun i => (mass_pos' hp i).ne').const_mul a)).sub
      (Built.sum _ (f:=fun i => (input hp w i).fn) fun _ _ => Built.single _)

theorem built_polar : Built P.m 1 (polar hp) :=
  (built_spec hp (1/6) main).scale (c:=fun _ => cOne P) tendsto_const_nhds

theorem built_remainder : Built P.m 1 (remainder hp) :=
  (built_spec hp 1 extra).scale (c:=fun _ => cTwo P) tendsto_const_nhds

variable {ε s : ℝ}

def term (w : Weight) (ε s : ℝ) (i : Fin 3) (x : ℝ) :=
  (input hp w i).w x * (s:ℂ) *
    (((vacuumPolarizationFeynmanMass (P.mass i) s x : ℝ) : ℂ) - ε*I)⁻¹

theorem term_cont (w : Weight) (i : Fin 3) (h : 0 < ε ∨ ε = 0 ∧ 0 ≤ s) :
    ContinuousOn (term hp w ε s i) (Icc 0 1) := by
  refine (((input hp w i).cont.mul continuous_const).continuousOn).mul (ContinuousOn.inv₀ ?_ ?_)
  · unfold vacuumPolarizationFeynmanMass
    fun_prop
  intro x hx
  rcases h with hε|⟨rfl,hs⟩
  · exact Complex.slitPlane_ne_zero (feynmanMass_sub_mem_slitPlane _ _ _ hε)
  have hm := mass_pos' hp i
  have h0 := sub_nonneg.mpr hx.2
  have h1 := hx.1
  simp only [ofReal_zero,zero_mul,sub_zero,ne_eq,ofReal_eq_zero]
  exact (show 0 < vacuumPolarizationFeynmanMass (P.mass i) s x by
    unfold vacuumPolarizationFeynmanMass; positivity).ne'

theorem integrate_term (w : Weight) (i : Fin 3) (h : 0 < ε ∨ ε = 0 ∧ 0 ≤ s) :
    (input hp w i).fn ε s = ∫ t in (0:ℝ)..1, term hp w ε s i t := by
  have hc := (term_cont hp w i h).mono (show X '' uIcc 0 1 ⊆ Icc (0:ℝ) 1 by
    rw [uIcc_of_le zero_le_one]
    exact image_subset_iff.mpr fun _ h' => x_closed h')
  have hh := intervalIntegral.integral_deriv_smul_comp' (fun t _ => x_deriv t)
    (by unfold J B; fun_prop) hc
  rw [show X 0 = 0 by norm_num [X],show X 1 = 1 by norm_num [X],
    intervalIntegral.integral_of_le zero_le_one] at hh
  rw [← hh]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [Slot.line,Slot.coef,Function.comp_apply,term,Complex.real_smul,input]
  ring

theorem spec_eq (a : ℂ) (w : Weight) (h : 0 < ε ∨ ε = 0 ∧ 0 ≤ s) :
    spec hp a w ε s = gSpec P a w.f ε s := by
  simp only [spec,gSpec,integrate_term hp w _ h]
  congr 1
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_finsetSum _ fun i _ =>
    (term_cont hp w i h).integrableOn_Icc.mono_set Ioc_subset_Icc_self]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [vpRatSum,Finset.sum_mul,term,input,div_eq_mul_inv,ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem polar_at (h : 0 < ε) (s : ℝ) : polar hp ε s = vpLoopEps P ε s := by
  rw [polar, spec_eq hp _ _ (.inl h), vpLoopEps_eq_gSpec P h]
  rfl

theorem remainder_at (h : 0 < ε) (s : ℝ) : remainder hp ε s = vpExtraEps P ε s := by
  rw [remainder, spec_eq hp _ _ (.inl h), vpExtraEps_eq_gSpec P h]
  rfl

theorem polar_zero (hs : 0 ≤ s) : polar hp 0 s = (vacuumPolarizationLoop P s : ℂ) := by
  rw [polar,spec_eq hp _ _ (.inr ⟨rfl,hs⟩),gSpec,logSum_zero,
    vacuumPolarizationLoop_eq_ibp P (fun i => (mass_pos' hp i).ne') hs,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  simp only [cOne, main, wOne, ofReal_mul,ofReal_sub,ofReal_div,ofReal_one,
    ofReal_ofNat, L0,ofReal_sum]
  congr 2
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [vpRatSum,ofReal_sum,ofReal_mul,ofReal_div,ofReal_sub,ofReal_ofNat,ofReal_one,ofReal_zero,zero_mul,
    sub_zero,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end QED.ChainPilot.Spectral
end
