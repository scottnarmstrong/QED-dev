/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEThreeLimDiag, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenMajorant

/-!
# Prescription limit from the line bounds, a gap, and the two power counts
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

open SetEThree (Grows)
variable (S : ProjLines L (Fin (n+1)))

theorem real_den (i : Fin (n+1)) (ε : ℝ) (ℓ : Fin L → Vec) :
    lineDenom S.α S.q S.M ε i ℓ = S.den 0 ε 0 (fun j => cx (ℓ j)) i := by
  rw [lineDenom,ProjLines.den]
  have he : S.qx 0 0 (fun j => cx (ℓ j)) i = cx (QED.Integration.LoopParam.lineMomentum S.α S.q i ℓ) := by
    funext μ
    simp [ProjLines.qx,cx,QED.Integration.LoopParam.lineMomentum,ProjLines.α]
  push_cast
  rw [he,dot_eq]

theorem word_limit {P : MvPolynomial (Fin L × Fin 4) ℂ} {d : Fin (n+1) → ℕ}
    (hP : Grows S.α S.q d P) (hd : S.PowerCount d)
    (hdeg : ∑ i, d i + 4 * L < 2 * (n+1))
    (hs : ∀ y : Fin L → ℝ, (∀ i, ∑ s, S.α i s * y s = 0) → y = 0) {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU S.α (simplexPoint x) ≠ 0 →
      c ≤ symanzikV S.α S.q S.M (simplexPoint x)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable L fun ℓ => loopParamEval P ℓ *
      ∏ i, (lineDenom S.α S.q S.M ε i ℓ)⁻¹) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral L fun ℓ => loopParamEval P ℓ *
      ∏ i, (lineDenom S.α S.q S.M ε i ℓ)⁻¹) (𝓝[>] 0) (𝓝 (pvL S.α S.q S.M P)) := by
  refine sd_paramWord_limit_and_integrable _ _ _ _ (by have := hP.1; omega) hs hc hV
    (eucl_majorant S hP hd hs hc) fun v => ?_
  obtain ⟨-,K,hK,hB⟩ := hP
  obtain ⟨C,hC,hG⟩ := energy_growth S.row S.q v
  refine ⟨fun t => K * ∏ i, (C * nu (rowv (S.row i) t)) ^ d i, by unfold nu rowv; fun_prop,
    fun t => hB _ _ (fun i => one_le_mul_of_one_le_of_one_le hC (one_le_nu _)) (hG t), ?_⟩
  have h := positive_lines S (fun i t => 1 + (rowv (S.row i) t + S.q i 0) ^ 2)
    (fun _ => by unfold rowv; fun_prop) (fun _ _ => by positivity)
    (fun i => 2 * (1 + |S.q i 0|) ^ 2) (fun _ _ => sd_radial_square_le_shifted _ _) hd.1
  refine (h.const_mul (K * ∏ i, C ^ d i)).congr (.of_forall fun t => ?_)
  simp only [rowv,ProjLines.α,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,mul_assoc]

end Shell

end
end QED.OpenCatalogue.Routing
end
