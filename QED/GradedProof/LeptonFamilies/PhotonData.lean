/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.PhotonCone
public import QED.GradedProof.LeptonFamilies.Reality

/-!
# The photon condition of order `e⁶` can be satisfied, with muon and tau loops

`photonData_exists`: on the light cone the vacuum polarization of order `e⁶`, without its tree
graph, tends to `b p^μ p^ν` with a real number `b`. The photon counterterm of level two cancels this
term; no photon mass counterterm is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane QED.PowerCounting.Source
open QED.PowerCounting.RealForm
open QED.Numerical.Level QED.GradedProof
open QED.OrderNine (Regulated)
open QED.Minkowski (dot dot_eq)
open scoped Classical ComplexConjugate

namespace QED.LeptonFamilies

noncomputable section

variable {nf na : ℕ} {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
  {D : Counterterms F} {rep : F → F} {k : ℕ} {p : Vec}

omit [DecidableEq F] in
theorem limitPart_skew {K : ℕ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → IsOnePI C → Skew (entries P Φ D C g po pi q)) :
    Skew (fun e : Pins nf na => limitPart P Φ D nf na K po pi q e.1 e.2.1 e.2.2) := by
  unfold limitPart
  refine Skew.sum _ _ fun n _ => Skew.mul _ (by rw [map_inv₀, map_natCast]) ?_
  refine Skew.sum _ _ fun κ _ => Skew.sum _ _ fun g hg =>
    Skew.sum _ _ fun C hc => Skew.mul _ (by rw [map_intCast]) ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

/-- The limit of the vacuum polarization is real near the light cone. -/
theorem photonLimit_conj (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hr : -(lightRadius P) ^ 2 < dot p p) (i j : Fin 4) :
    conj (photonLimit P Φ D k p i j) = photonLimit P Φ D k p i j := by
  have hx := Skew.normalize (limitPart_skew (P := P) (Φ := Φ) (D := D) (K := 2 * k)
    (po := ![]) (pi := ![]) (q := ![p, -p]) fun C g hg hc =>
      limitValue_conj hA (hD.blocked (C := C) (g := g) (by omega)) (.of_one hc (by decide))
        (hA.photon_ray hc hr))
  have he := hx (lightPair (i, j))
  unfold transform RealForm.mirror at he
  rw [← lightPair.sum_comp] at he
  simp only [Fintype.sum_prod_type, light_action] at he
  refine (light_sum (fun μ ν => conj (photonLimit P Φ D k p μ ν)) i j).symm.trans ?_
  exact he

variable {n : ℕ} {H : Fin n → Lepton.HeavyLepton} {E : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}

/-- **The photon condition of order `e⁶`, with any number of heavier leptons**: on the light cone
the vacuum polarization without its tree graph tends to `b p^μ p^ν`, with a real number `b`. -/
theorem photonData_exists (hA : Admissible P (Lepton.leptonFlavors P H) leptonRep)
    (hp : ∀ b, Regulated (own P H b)) (hD : BlockedBelow E leptonRep 2) :
    ∃ b, PhotonData P (Lepton.leptonFlavors P H) (cleared E 2) 3 b := by
  have hr := neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have hn : dot SE2.nullVec SE2.nullVec = 0 := SE2.dot_nullVec
  have hc := Complex.conj_eq_iff_real.mp (photonLimit_conj hA hD.cleared
    (p := SE2.nullVec) (by rwa [hn]) 0 0)
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, fun p hq μ ν => ?_⟩
  have h := photon_form hA hp hD hq μ ν
  rw [hb] at h
  rw [Complex.ofReal_mul]
  exact h

end

end QED.LeptonFamilies

end
