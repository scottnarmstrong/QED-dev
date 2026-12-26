/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenFormalSpin

/-!
# Recover the separate line estimates after forming the polynomial
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (S : ProjLines L (Fields n L)) (e : Fin (t+1) ≃ Fields n L)

def polynomial (μ i j : Fin 4) := (formal O Q U S μ i j).choose

theorem evaluate (μ i j : Fin 4) (z : Moment L) :
    MvPolynomial.eval (Function.uncurry z) (polynomial O Q U S μ i j) =
      Motion.poly O Q U S 0 μ i j 0 z :=
  (formal O Q U S μ i j).choose_spec.2 z

def sorted : ProjLines L (Fin (t+1)) := ⟨S.row ∘ e,S.q ∘ e,S.c ∘ e,S.M ∘ e⟩

theorem grows (μ i j : Fin 4) :
    Grows (sorted S e).α (sorted S e).q (projDeg κ O ∘ e) (polynomial O Q U S μ i j) := by
  constructor
  · simp only [Function.comp_apply,e.sum_comp]
    exact (formal O Q U S μ i j).choose_spec.1
  obtain ⟨B,hB,hb⟩ := (Motion.numer O Q U S 0 μ i j).growth
  refine ⟨B * ∏ i, 2 ^ projDeg κ O (e i),by positivity,fun z R hR hr => ?_⟩
  let w : Moment L := fun k ν => z (k,ν)
  have he (k ν) : S.qx 0 0 w (e k) ν = sdComplexLine (sorted S e).α (sorted S e).q z k ν := by
    simp [ProjLines.qx,sdComplexLine,sorted,w,ProjLines.α]
  have h (k) : 1 + ‖S.qx 0 0 w (e k)‖ ≤ 2 * R k := by
    have h' := (pi_norm_le_iff_of_nonneg (zero_le_one.trans (hR k))).mpr
      (fun ν => (congrArg norm (he k ν)).le.trans (hr k ν))
    linarith [hR k]
  rw [show z = Function.uncurry w from rfl,evaluate]
  refine (hb 0 w (by simp)).trans ?_
  rw [← e.prod_comp (fun k => (1 + ‖S.qx 0 0 w k‖) ^ projDeg κ O k),
    mul_assoc,← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ => by positivity)
    (fun k _ => ?_)) hB
  rw [Function.comp_apply,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h k) _

theorem count (h : S.PowerCount (projDeg κ O)) :
    (sorted S e).PowerCount (projDeg κ O ∘ e) := by
  have he {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
      (sorted S e).maj (E:=E) (projDeg κ O ∘ e) = S.maj (projDeg κ O) := by
    funext x
    exact e.prod_comp (fun i => (1 + ‖rowv (S.row i) x‖)^projDeg κ O i *
      ((1 + ‖rowv (S.row i) x‖)^2)⁻¹)
  unfold ProjLines.PowerCount
  rw [he,he]
  exact h

end Shell

end
end QED.OpenCatalogue.Routing
end
