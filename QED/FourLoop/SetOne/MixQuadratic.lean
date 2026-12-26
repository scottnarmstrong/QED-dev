/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixL1

/-!
# Polynomial bounds along an outer energy line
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

variable {f g : ℝ → ℂ} {r : ℝ}

theorem Growth.add (hf : Growth f r) (hg : Growth g r) : Growth (fun s => f s + g s) r := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨B,hB,j⟩ := hg
  refine ⟨A+B,by positivity,fun s => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h s) (j s))

theorem Growth.scale (hf : Growth f r) (c : ℂ) : Growth (fun t => c*f t) r :=
  ((Growth.const c).mul hf).weaken (by simp)

theorem Growth.zero (r : ℝ) : Growth (fun _ : ℝ => (0:ℂ)) r :=
  ⟨0,le_rfl,by simp⟩

theorem Growth.finsum {ι : Type} (S : Finset ι) {F : ι → ℝ → ℂ}
    (hf : ∀ i, Growth (F i) r) : Growth (fun t => ∑ i ∈ S, F i t) r := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Growth.zero r
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem Growth.pow (hf : Growth f r) (n : ℕ) :
    Growth (fun t => (f t)^n) (r*(n:ℝ)) := by
  induction n with
  | zero => simpa using Growth.const 1
  | succ n ih =>
    simp only [pow_succ,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact ih.mul hf

theorem Growth.neg_ray (hf : Growth f r) : Growth (fun t => f (-t)) r := by
  obtain ⟨C,hC,hc⟩ := hf
  exact ⟨C,hC,fun t => by simpa using hc (-t)⟩

theorem coord (w : Spatial) (i : Id) : Growth (fun s => (ray w s i : ℂ)) 1 := by
  refine ⟨1+‖w‖,by positivity,fun s => ?_⟩
  rw [norm_real,Real.rpow_one,mul_comm,Real.norm_eq_abs s]
  exact (norm_le_pi_norm (ray w s) i).trans
    ((le_add_of_nonneg_left zero_le_one).trans (one_add_norm_cons_le s w))

theorem quadratic (w : Spatial) :
    Growth (fun s => (Minkowski.dot (ray w s) (ray w s):ℂ)) 2 := by
  simp only [Minkowski.dot,ofReal_sum,ofReal_mul]
  exact Growth.finsum _ fun i => Growth.finsum _ fun j =>
    (((coord w i).scale (Minkowski.metric i j)).mul (coord w j)).weaken (by norm_num)

theorem ct_bound (P : Params) (D : Ct) (g : ℕ) (w : Spatial) (a : Duo) :
    Growth (fun s => (1/I) * ctTerm P D g (ray w s) a) 4 := by
  simp only [ctTerm,photonCtFactor,ofReal_mul,ofReal_sub]
  have hw := (quadratic w).mul (Growth.const (Minkowski.metric a.1 a.2))
  have hu := ((coord w a.1).mul (coord w a.2)).scale (-1)
  have hv := (hw.weaken (show 2+(0:ℝ) ≤ 2 by norm_num)).add (hu.weaken (by norm_num))
  simp only [neg_one_mul,← sub_eq_add_neg] at hv
  exact (((hv.scale _).scale _).scale _).weaken (by norm_num)

theorem outer_growth (he : 0 < P.ε) (p' p : Momentum) (t : Ends) (d : Keys) (w : Spatial) :
    Growth (fun s => outer P p' p (ray w s) t d) (-14) := by
  have hχ := (decaysLike_chain he P.m p' p w t.2.2 d.1.1 d.1.2).apply t.1 t.2.1
  have hδ (i j : Id) := (DecaysLike.const (1/I)).mul
    (decaysLike_photon_cons he P.mγ P.Λ w i j)
  have hw := (DecaysLike.const (I^2)).mul
    (((hδ d.1.1 d.2.1.1).mul (hδ d.2.1.2 d.2.2.1)).mul (hδ d.2.2.2 d.1.2))
  simp only [outer,Spectral.Path.op,Spectral.spinor,sub_neg_eq_add,links,light,ray]
  exact of_decay (((DecaysLike.const (norm 1)).mul
    ((DecaysLike.const ((I*P.e)^3 * (1/I)^2)).mul hχ)).mul hw) (by norm_num)

end QED.ChainPilot.Mixed
end
