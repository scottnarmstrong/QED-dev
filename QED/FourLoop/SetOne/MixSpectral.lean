/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixSmall

/-!
# Fourth-power growth of an integrated two-loop term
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

open QED.ChainProof.SetANestV QED.ChainProof.SetASpec QED.GradedProof.RPi4
open QED.ChainProof.SetANestedAt QED.TwoLoop.NestedVPFubiniBound

variable (h : PositiveData P D)

open QED.Integration.Feynman

theorem tens_bound (t : Bool) (w : Spatial) (a : Duo) :
    Growth (fun s => saTens t (ray w s) a.1 a.2) (if t then 2 else 0) := by
  cases t
  · exact Growth.const _
  · simp only [saTens,ofReal_mul,↓reduceIte]
    exact ((coord w a.1).mul (coord w a.2)).weaken (by norm_num)

theorem term_bound {m ε : ℝ} {τ : SAUTerm} (hg : τ.Good m) (he : 0 < ε) (ht : ε ≤ 1)
    (w : Spatial) (a : Duo) :
    Growth (fun s => τ.val ε (ray w s) a.1 a.2) 4 := by
  obtain ⟨⟨H,hH,hB⟩,_,_,_,_,hj⟩ := hg
  have hi : Growth (fun s => ∫ x in simplexSet τ.m,
      τ.w ε x * (fDen (τ.mass x) ε (τ.xi x) (ray w s) ^ τ.r)⁻¹) 0 := by
    let R := fun x => H x * (ε ^ τ.r)⁻¹
    have hr : IntegrableOn R (simplexSet τ.m) := hH.mul_const _
    refine ⟨‖∫ x in simplexSet τ.m, R x‖,norm_nonneg _,fun s => ?_⟩
    rw [Real.rpow_zero,mul_one]
    refine (norm_integral_le_of_norm_le hr ?_).trans (Real.le_norm_self _)
    filter_upwards [(hB ε he ht).2] with x hx
    dsimp only [R]
    rw [norm_mul]
    exact mul_le_mul hx (norm_fDen_inv_pow_le he _ _ _ _) (norm_nonneg _)
      ((norm_nonneg _).trans hx)
  refine (((tens_bound _ w a).mul ((quadratic w).pow τ.j)).mul hi).weaken ?_
  split <;> rename_i h
  · rw [ite_eq_left h] at hj
    have : (τ.j : ℝ) ≤ 1 := by exact_mod_cast (show τ.j ≤ 1 by omega)
    linarith
  · rw [ite_eq_right h] at hj
    have : (τ.j : ℝ) ≤ 2 := by exact_mod_cast (show τ.j ≤ 2 by omega)
    linarith

theorem form_bound {m ε : ℝ} {W : ℝ → Vec → Id → Id → ℂ} (hg : SAUForm m W)
    (he : 0 < ε) (ht : ε ≤ 1) (w : Spatial) (a : Duo) :
    Growth (fun s => W ε (-(ray w s)) a.1 a.2) 4 := by
  obtain ⟨l,hl,eq⟩ := hg
  simp_rw [eq ε he ht,QED.ChainProof.SetANest.SAUTerm.val_neg]
  clear eq
  induction l with
  | nil => simpa only [List.map_nil,List.sum_nil] using Growth.zero 4
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (term_bound (hl t List.mem_cons_self) he ht w a).add
      (ih (fun t h => hl _ (List.mem_cons_of_mem _ h)))

end QED.ChainPilot.Mixed
end
