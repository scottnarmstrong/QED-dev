/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkLimit
public import QED.FourLoop.SetFour.LinkSplit
public import QED.FourLoop.SetFour.RingSeparated
public import QED.ChainProof.SetDWardIntegrated
import QED.ChainProof.SetDPauliVertex

/-!
# The six light-by-light diagrams with one renormalized photon

With the photons in the Feynman gauge, and the factor `gainC` on one of them, the sum over the six
diagrams and over the photon is the integral of the cyclic sum `sdWardBoxes` times `gainSum`
(`metric_sum`). The energy-first integral exists whenever the longitudinal parts of the six diagrams
have one (`metric_integrable`): the renormalized photon itself is integrable.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest QED.ChainProof.SetDLink
open QED.ChainProof.SetANest (routedIntegrand)
open QED.ChainProof.SetDPauli (fermionSign_repSD)
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegrable_const_mul jointEnergyFirstIntegral_add
  jointEnergyFirstIntegral_const_mul)
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.GradedProof.X1C (jointEnergyFirstIntegral_finsetSum)
open QED.TwoLoop (jointEnergyFirstIntegrable jointEnergyFirstIntegral)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Ends light Id realize basis)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.OrderNine QED.FourLoop.Ring

variable {P : Params} {D : Ct}

/-! ### The routing of the contraction -/

theorem mom_eq (i : Fin 6) (p' p : Momentum) (k : Fin 3 → Momentum) :
    (plain_valid i).mom p' p k = sdMom i p (p' - p) k := by
  have ha (j : Fin 3) : realize (l := 3 + 0) p' p k (absorbed 0 j) = sdAbsorbed (p' - p) k j :=
    (realize_absorbed p' p (d := 0) k j).trans (by fin_cases j <;> rfl)
  funext f
  rcases f with f | f
  · obtain ⟨j, rfl⟩ := (plain_valid i).electrons.2 f
    rw [(plain_valid i).mom_e]
    rcases j with j | j | j
    · fin_cases j
      · change realize (l := 3 + 0) p' p k (basis (.inr false) + absorbed 0 2) =
          p + (p' - p - k 0 - k 1)
        rw [map_add, realize_in, ha]
        rfl
      · change realize (l := 3 + 0) p' p k (basis (.inr false) + absorbed 0 2 + absorbed 0 1) =
          p + (p' - p) - k 0
        rw [map_add, map_add, realize_in, ha, ha]
        change p + (p' - p - k 0 - k 1) + k 1 = _
        abel
    · fin_cases j
      · change realize (l := 3 + 0) p' p k (basis (.inl 2) - basis (.inr true) +
          basis (.inr false)) = k 2 - (p' - p)
        rw [map_add, map_sub, realize_in, realize_out, realize_loop]
        abel
      · change realize (l := 3 + 0) p' p k (basis (.inl 2) - absorbed 0 (source i 2) -
          absorbed 0 (source i 1)) = _
        rw [map_sub, map_sub, ha, ha, realize_loop, ← source_eq,
          ← source_eq]
        rfl
      · change realize (l := 3 + 0) p' p k (basis (.inl 2) - absorbed 0 (source i 2)) = _
        rw [map_sub, ha, realize_loop, ← source_eq]
        rfl
      · exact realize_loop p' p k 2
    · exact j.1.elim0
  · obtain ⟨j, rfl⟩ := (plain_valid i).photons.2 f
    rw [(plain_valid i).mom_g]
    rcases j with j | j
    · change realize (l := 3 + 0) p' p k (-absorbed 0 j) = _
      rw [map_neg, ha]
      fin_cases j <;> rfl
    · exact j.1.elim0

theorem graph_routed (i : Fin 6) (p' p : Momentum) (α β μ : Fin 4) (k : Fin 3 → Momentum) :
    photonGraph P D i (fun _ => light P) p' p (α, β, μ) k =
      -routedIntegrand P (flavors P) D (repSD i) 0 3 (fun _ => p) (fun _ => p' - p)
        (sdMom i p (p' - p) k) (fun _ => α) (fun _ => β) (fun _ => μ) := by
  rw [← raw_plain, ← (plain_valid i).integrand (plain_wired i), mom_eq, fermionSign_repSD]
  push_cast
  ring

/-! ### The factor of one photon -/

theorem photonSq_momentum (p' p : Momentum) (k : Fin 3 → Momentum) (j : Fin 3) :
    photonSq (p' - p) j (fun s => cv (k s)) =
      (Minkowski.dot (photonMomentum p' p k j) (photonMomentum p' p k j) : ℂ) := by
  rw [photonSq, photonC, lc_cv, dotC_cv]
  have hn (q : Momentum) : Minkowski.dot (-q) (-q) = Minkowski.dot q q := by
    simp [Minkowski.dot]
  congr 1
  fin_cases j
  · simp [rowMom3, photonMomentum, Fin.sum_univ_three]
  · simp [rowMom3, photonMomentum, Fin.sum_univ_three]
  · rw [← hn (photonMomentum p' p k _)]
    refine congrArg (fun q => Minkowski.dot q q) ?_
    simp [rowMom3, photonMomentum, Fin.sum_univ_three]
    abel

theorem onPhoton_add (i : Fin 6) (j : Fin 3) (G H : Momentum → Id → Id → ℂ) (p' p : Momentum)
    (t : Ends) (k : Fin 3 → Momentum) :
    onPhoton P D i j (fun q a b => G q a b + H q a b) p' p t k =
      onPhoton P D i j G p' p t k + onPhoton P D i j H p' p t k := by
  simp only [onPhoton_eq, mul_add, Finset.sum_add_distrib]

theorem onPhoton_factor (i : Fin 6) (j : Fin 3) (g : Momentum → ℂ) (p' p : Momentum)
    (t : Ends) (k : Fin 3 → Momentum) :
    onPhoton P D i j (fun q a b => light P q a b * g q) p' p t k =
      photonGraph P D i (fun _ => light P) p' p t k * g (photonMomentum p' p k j) := by
  have h : photonGraph P D i (fun _ => light P) p' p t k = onPhoton P D i j (light P) p' p t k := by
    rw [onPhoton, Function.update_eq_self_iff.2 rfl]
  rw [h]
  simp only [onPhoton_eq, Finset.sum_mul, mul_assoc]

/-- The renormalized photon is the metric part, a factor times the diagram, and the longitudinal
part. -/
theorem onPhoton_renormalized (h : Physical P) (hd : lower P D) (hε : 0 < P.ε) (i : Fin 6)
    (j : Fin 3) (p' p : Momentum) (t : Ends) (k : Fin 3 → Momentum) :
    onPhoton P D i j (renormalizedPhoton P D) p' p t k =
      photonGraph P D i (fun _ => light P) p' p t k *
        gainC P D P.ε (photonSq (p' - p) j fun s => cv (k s)) +
      onPhoton P D i j (longPhoton P D) p' p t k := by
  have e : renormalizedPhoton P D = fun q a b =>
      light P q a b * gainC P D P.ε (Minkowski.dot q q) + longPhoton P D q a b :=
    funext fun q => funext fun a => funext fun b => renormalizedPhoton_split h hd hε q a b
  rw [e, onPhoton_add, onPhoton_factor i j fun q => gainC P D P.ε (Minkowski.dot q q),
    photonSq_momentum]

/-- The renormalized photon has an energy-first integral. -/
theorem renormalized_integrable (h : Physical P) (hd : lower P D) (hε : 0 < P.ε) (h1 : P.ε ≤ 1)
    (i : Fin 6) (j : Fin 3) (p' p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable 3 (onPhoton P D i j (renormalizedPhoton P D) p' p t) := by
  have e : onPhoton P D i j (renormalizedPhoton P D) p' p t = fun k =>
      ∑ a, onPhoton P D i j (insertedPhoton P D (Mixed.first a)) p' p t k := by
    funext k
    simp only [onPhoton_eq, ← sum_insertion h hd hε h1, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e]
  exact jointEnergyFirstIntegrable_sum' _ fun a _ =>
    (separated i j p' p t ⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩ hd hε).integrable a

/-! ### The sum over the diagrams -/

/-- The cyclic sum of the boxes, contracted with the open line, times the factor of the three
photons. -/
noncomputable def metricPart (P : Params) (D : Ct) (p q : Momentum) (α β ρ : Fin 4)
    (ℓ : Fin 3 → Momentum) : ℂ :=
  sdModelPack P (flavors P) p q ℓ α β (fun M u => sdWardBoxes M P.ε q ℓ u (Dirac.gamma ρ)) *
    gainSum P D P.ε q fun s => cv (ℓ s)

/-- One diagram times the factor of the three photons. -/
noncomputable def graphPart (P : Params) (D : Ct) (i : Fin 6) (p' p : Momentum) (t : Ends)
    (k : Fin 3 → Momentum) : ℂ :=
  photonGraph P D i (fun _ => light P) p' p t k * gainSum P D P.ε (p' - p) fun s => cv (k s)

section Sum

variable (h : Physical P) (hd : lower P D) (hε : 0 < P.ε) (h1 : P.ε ≤ 1) (i : Fin 6)
  (p' p : Momentum) (t : Ends)
  (hL : ∀ i j, jointEnergyFirstIntegrable 3 (onPhoton P D i j (longPhoton P D) p' p t))
include h hd hε h1 hL

theorem graph_gain_integrable (j : Fin 3) : jointEnergyFirstIntegrable 3 fun k =>
    photonGraph P D i (fun _ => light P) p' p t k *
      gainC P D P.ε (photonSq (p' - p) j fun s => cv (k s)) := by
  have e := jointEnergyFirstIntegrable_add (renormalized_integrable h hd hε h1 i j p' p t)
    (jointEnergyFirstIntegrable_const_mul (-1) (hL i j))
  refine (congrArg (jointEnergyFirstIntegrable 3) (funext fun k => ?_)).mp e
  rw [onPhoton_renormalized h hd hε]
  ring

theorem graphPart_integrable : jointEnergyFirstIntegrable 3 (graphPart P D i p' p t) := by
  have e := jointEnergyFirstIntegrable_sum' Finset.univ fun j _ =>
    graph_gain_integrable h hd hε h1 i p' p t hL j
  refine (congrArg (jointEnergyFirstIntegrable 3) (funext fun k => ?_)).mp e
  rw [graphPart, gainSum, Finset.mul_sum]

theorem graphPart_integral :
    ∑ j, jointEnergyFirstIntegral 3 (onPhoton P D i j (renormalizedPhoton P D) p' p t) =
      jointEnergyFirstIntegral 3 (graphPart P D i p' p t) +
        ∑ j, jointEnergyFirstIntegral 3 (onPhoton P D i j (longPhoton P D) p' p t) := by
  have e (j : Fin 3) := jointEnergyFirstIntegral_add
    (graph_gain_integrable h hd hε h1 i p' p t hL j) (hL i j)
  simp only [show ∀ j, onPhoton P D i j (renormalizedPhoton P D) p' p t = _ from
    fun j => funext (onPhoton_renormalized h hd hε i j p' p t), e, Finset.sum_add_distrib]
  rw [← jointEnergyFirstIntegral_finsetSum _ _ fun j _ =>
    graph_gain_integrable h hd hε h1 i p' p t hL j]
  congr 2
  funext k
  rw [graphPart, gainSum, Finset.mul_sum]

end Sum

/-- The factor of the photons does not contain the momentum of the loop. -/
theorem gainSum_inner (ε : ℝ) (q : Momentum) (ℓ : Fin 3 → Momentum) (x : Momentum) :
    (gainSum P D ε q fun s => cv ((![ℓ 0, ℓ 1, x] : Fin 3 → Momentum) s)) =
      gainSum P D ε q fun s => cv (ℓ s) := by
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [photonSq, photonSq, photonC, photonC, lc_cv, lc_cv]
  fin_cases j <;> simp [rowMom3, Fin.sum_univ_three]

theorem graphPart_anchored (i : Fin 6) (p' p : Momentum) (α β ρ : Fin 4)
    (ℓ : Fin 3 → Momentum) :
    graphPart P D i p' p (α, β, ρ)
        ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i (p' - p) (sdAbsorbed (p' - p) ℓ)] =
      -(sdModelPack P (flavors P) p (p' - p) ℓ α β fun M u =>
        sdAnchoredDiagram M P.ε i (p' - p) ℓ u (Dirac.gamma ρ)) *
        gainSum P D P.ε (p' - p) fun s => cv (ℓ s) := by
  rw [graphPart, graph_routed, sd_routedIntegrand_anchored, gainSum_inner]

theorem sum_anchored (p' p : Momentum) (α β ρ : Fin 4) (ℓ : Fin 3 → Momentum) :
    ∑ i, graphPart P D i p' p (α, β, ρ)
        ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i (p' - p) (sdAbsorbed (p' - p) ℓ)] =
      -1 * metricPart P D p (p' - p) α β ρ ℓ := by
  have e : (sdModelPack P (flavors P) p (p' - p) ℓ α β fun M u =>
      sdWardBoxes M P.ε (p' - p) ℓ u (Dirac.gamma ρ)) = ∑ i, sdModelPack P (flavors P) p (p' - p) ℓ
        α β fun M u => sdAnchoredDiagram M P.ε i (p' - p) ℓ u (Dirac.gamma ρ) := by
    simp only [← sd_six_boxes_eq, Fin.sum_univ_six, sd_modelPack_add]
  simp only [graphPart_anchored, metricPart, e, ← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

/-- **The metric part is integrable** if the longitudinal parts are. -/
theorem metric_integrable (h : Physical P) (hd : lower P D) (hε : 0 < P.ε) (h1 : P.ε ≤ 1)
    (p' p : Momentum) (α β ρ : Fin 4)
    (hL : ∀ i j, jointEnergyFirstIntegrable 3 (onPhoton P D i j (longPhoton P D) p' p (α, β, ρ))) :
    jointEnergyFirstIntegrable 3 (metricPart P D p (p' - p) α β ρ) := by
  have e := jointEnergyFirstIntegrable_const_mul (-1) (jointEnergyFirstIntegrable_sum'
    Finset.univ fun i _ => sd_joint_reanchor_integrable i (p' - p) _
      (graphPart_integrable h hd hε h1 i p' p (α, β, ρ) hL))
  refine (congrArg (jointEnergyFirstIntegrable 3) (funext fun ℓ => ?_)).mp e
  rw [sum_anchored]
  ring

/-- **The six diagrams with one renormalized photon**: the metric part and the longitudinal
part. -/
theorem metric_sum (h : Physical P) (hd : lower P D) (hε : 0 < P.ε) (h1 : P.ε ≤ 1)
    (p' p : Momentum) (α β ρ : Fin 4)
    (hL : ∀ i j, jointEnergyFirstIntegrable 3 (onPhoton P D i j (longPhoton P D) p' p (α, β, ρ))) :
    ∑ i, ∑ j, jointEnergyFirstIntegral 3
        (onPhoton P D i j (renormalizedPhoton P D) p' p (α, β, ρ)) =
      -jointEnergyFirstIntegral 3 (metricPart P D p (p' - p) α β ρ) +
        ∑ i, ∑ j, jointEnergyFirstIntegral 3
          (onPhoton P D i j (longPhoton P D) p' p (α, β, ρ)) := by
  simp only [fun i => graphPart_integral h hd hε h1 i p' p (α, β, ρ) hL, Finset.sum_add_distrib]
  congr 1
  have e (i : Fin 6) := sd_joint_reanchor i (p' - p) (graphPart P D i p' p (α, β, ρ))
  simp only [← e]
  rw [← jointEnergyFirstIntegral_finsetSum _ _ fun i _ => sd_joint_reanchor_integrable i (p' - p) _
      (graphPart_integrable h hd hε h1 i p' p (α, β, ρ) hL)]
  simp only [sum_anchored]
  rw [jointEnergyFirstIntegral_const_mul]
  ring

end QED.FourLoop.Link

end
