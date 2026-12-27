/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingGroup
public import QED.FourLoop.PowerCounting.DetourLimit

/-!
# Integrability of the 54 integrands of group IV(a) at finite regulators

`place_regular`: for `ε > 0` and all external momenta, the integrand of each light-by-light diagram
with an insertion is integrable in the energy-first sense. This is the general theorem
`QED.PowerCounting.regularity` in the routing of the host. For the photon counterterms the integrand
is that of a three-loop diagram, and `inserted_tree` states the result for it.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends light input)
open QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainProof.SetANest QED.PowerCounting QED.TwoLoop.ClassLimit
open Complex Filter Topology

namespace QED.FourLoop.Ring

variable {N : ℕ} {P : Params} {D : Ct}

theorem Routed.regular {e : Entry N} {H : Host} (h : Routed e H) (hp : Regulated P)
    (hd : lower P D) (hε : 0 < P.ε) (p' p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable H.l (raw P D H p' p t) := by
  classical
  obtain ⟨X, hv, hw, hc, hi⟩ := h
  have hr := regularity P (flavors P) D e.row.grad (fun _ => p) (fun _ => p' - p) (fun _ => t.1)
    (fun _ => t.2.1) (fun _ => t.2.2) (fun _ => p') (.of_one e.irreducible (by decide))
    (ninth hd e.irreducible (by decide) e.degree.le _) (moments hp.ha hp.hb) hε
  have hj := jointEnergyFirstIntegrable_of_routing P (flavors P) D e.row.rep e.row.grad hv.loops
    (hv.mom p' p) (hv.conserved p' p · hc) (matrix X) hi.unit (offset X p' p) (hv.map p' p)
    (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)
    (jointEnergyFirstIntegrable_const_mul _ hr)
  have hs := jointEnergyFirstIntegrable_const_mul (fermionSign e.row.rep : ℂ) hj
  rwa [funext (hv.integrand hw P D p' p t)] at hs

theorem Pack.routed {es : List (Entry N)} {xs : List Place} (h : Pack es xs) {x : Place}
    (hx : x ∈ xs) : ∃ e : Entry N, Routed e (insertHost x) := by
  unfold Pack at h
  generalize es.filter (fun r => decide (r.job = .IVa)) = l at h
  induction h with
  | nil => exact absurd hx List.not_mem_nil
  | cons a _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, a⟩
    · exact ih hx

/-- **The 54 integrands are integrable in the energy-first sense** at every `ε > 0`. -/
theorem place_regular (hp : Regulated P) (hd : lower P D) (hε : 0 < P.ε) (p' p : Momentum)
    (t : Ends) (x : Place) :
    jointEnergyFirstIntegrable (insertHost x).l (raw P D (insertHost x) p' p t) := by
  rcases List.mem_append.mp (places.2 x) with hx | hx
  · obtain ⟨e, he⟩ := packs8.routed hx
    exact he.regular hp hd hε p' p t
  · obtain ⟨e, he⟩ := packs9.routed hx
    exact he.regular hp hd hε p' p t

/-- The diagrams with a photon counterterm, as three-loop integrals. -/
theorem inserted_tree (hp : Regulated P) (hd : lower P D) (hε : 0 < P.ε) (i : Fin 6) (j : Fin 3)
    (w : Fin 2) (p' p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable 3 (onPhoton P D i j (insertedPhoton P D (.tree 0 w)) p' p t) := by
  have h : jointEnergyFirstIntegrable 3 (raw P D (pieceHost i j (.tree 0 w)) p' p t) := by
    fin_cases w
    · exact place_regular hp hd hε p' p t (i, j, 1)
    · exact place_regular hp hd hε p' p t (i, j, 2)
  have e : raw P D (pieceHost i j (.tree 0 w)) p' p t =
      onPhoton P D i j (insertedPhoton P D (.tree 0 w)) p' p t := by
    funext k
    refine (raw_piece P D i j (.tree 0 w) p' p t k).trans ?_
    unfold onPhoton insertedPhoton
    simp only [Mixed.input_tree, Mixed.tree_eq]
    rfl
  rwa [e] at h

end QED.FourLoop.Ring

end
