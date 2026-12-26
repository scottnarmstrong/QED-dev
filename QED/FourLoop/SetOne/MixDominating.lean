/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixOutsideBound

/-!
# A product majorant for all loop variables, on either contour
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

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {Y : Type} {u s : ℝ}


variable {O : Mom → ℂ} {F : Clegs d} {G : Clegs e}

def combined (O : Mom → ℂ) (F : Clegs d) (G : Clegs e) (y : Fin (d+e+1) → Mom) :=
  O (y 0) * F (y 0) (qa y) * G (y 0) (qb y)

variable {X : Type} [NormedAddCommGroup X]

def boundAll (C : ℝ) (M : X → (Fin d → X) → ℝ) (N : X → (Fin e → X) → ℝ)
    (x : Fin (d+e+1) → X) :=
  C * (height (x 0)^12)⁻¹ * M (x 0) (qa x) * N (x 0) (qb x)


variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem bound_integrable (hd : Module.finrank ℝ X < 5) {C : ℝ} (hc : 0 ≤ C)
    {M : X → (Fin d → X) → ℝ} {N : X → (Fin e → X) → ℝ}
    (hm : Weight M) (hn : Weight N) :
    Integrable (boundAll C M N) := by
  let R (x : X) := C * (height x ^ 12)⁻¹
  have hg : Growth R (-12) := by
    refine ⟨C,hc,fun x => ?_⟩
    have := height_pos x
    unfold R
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
      show (12:ℝ) = ((12:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact le_rfl
  have hr : Continuous R :=
    continuous_const.mul (((continuous_const.add continuous_norm).pow 12).inv₀
      fun x => pow_ne_zero 12 (height_pos x).ne')
  let K (p : Bundle X d e) := R p.1 * M p.1 p.2.1 * N p.1 p.2.2
  refine (sep_iff K).mpr (profile_product hg hm.2.1 hn.2.1 ?_ ?_)
  · rw [show (-12:ℝ)+2+2 = -8 by norm_num]
    exact integrable_one_add_norm (E:=X) (by exact_mod_cast (show Module.finrank ℝ X < 8 by omega))
  · have h₁ : Continuous (fun p : Bundle X d e => M p.1 p.2.1) :=
      hm.1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h₂ : Continuous (fun p : Bundle X d e => N p.1 p.2.2) :=
      hn.1.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (((hr.comp continuous_fst).mul h₁).mul h₂).aestronglyMeasurable

theorem complete_bound (hd : Module.finrank ℝ X < 5) (B : Track P Y X)
    (hf : Controlled P F) (hg : Controlled P G)
    {x : Y → Fin (d+e+1) → X} {y : Y → Fin (d+e+1) → Mom}
    (hxy : ∀ i, B.rel (fun j => x j i) (fun j => y j i))
    {C : ℝ} (hc : 0 ≤ C) (ho : ∀ j, ‖O (y j 0)‖ ≤ C * (height (x j 0)^12)⁻¹) :
    ∃ W, Integrable W ∧ ∀ j, ‖combined O F G (y j)‖ ≤ W (x j) := by
  obtain ⟨M,hm,h1⟩ := hf hd B (q:=fun j => qa (x j)) (Q:=fun j => qa (y j))
    (hxy 0) (fun i => hxy (i.castAdd e).succ)
  obtain ⟨N,hn,h2⟩ := hg hd B (q:=fun j => qb (x j)) (Q:=fun j => qb (y j))
    (hxy 0) (fun i => hxy (i.natAdd d).succ)
  refine ⟨_,bound_integrable hd hc hm hn,fun j => ?_⟩
  have hp := (norm_nonneg _).trans (ho j)
  rw [combined,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (ho j) (h1 j) (norm_nonneg _) hp) (h2 j)
    (norm_nonneg _) (mul_nonneg hp (hm.2.2 ..))

end

end QED.ChainPilot.Mixed
end
