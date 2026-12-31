module

public import QED.FourLoop.MuonTau.ShellShares.SelfHostValue
public import QED.FourLoop.MuonTau.ShellShares.VertexHostValue
public import QED.FourLoop.Shares.Limits

/-! The prescribed limits of the certified self-energy and vertex rows in the
complete lepton theory. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params fermionSign)
open Graded
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own BlockedBelow)
open OrderNine (Ct lower)
open OrderNine.Campaign.Source
open ChainPilot ChainPilot.Marked ChainPilot.Marked.Coil
open Mixed (Ends Piece)
open TwoLoop.Routing TwoLoop.JointIntegralInvariance
open PowerCounting PowerCounting.Detour PowerCounting.Frame
open ChainProof.RepsIntBB ChainProof.SetANest
open Shares

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct} {B : Host} {N : ℕ} {p' p : Momentum}

/-- Both levels used by the non-tree marked hosts are below level two. -/
theorem own_clear_lower (hd : Lower P H D) : Lower P H (Numerical.Level.cleared D 2) :=
  (ChainProof.SetANestedAt.isRenormalizedThrough_congr (Numerical.Level.below D 2 0) P _ _).mpr hd

private theorem physical_with_prescription (hp : Physical P H) (ε : ℝ) : Physical {P with ε} H :=
  ⟨⟨hp.he, hp.hm, hp.heavy, hp.electron, hp.pairs⟩, hp.photon, hp.ordered, hp.small⟩

/-- The self-energy host uses the full colour sum before either integration stage. -/
theorem block_self_graph {e : Entry 1 0 6 N} (h : SelfServed e B) (ht : Tidy B)
    (hgrade : ∀ i, (B.A i).grade ≤ 1) (hp : Physical P H) (hd : Lower P H D)
    (hbelow : BlockedBelow D leptonRep 3)
    (he : ∀ b, lower (own P H b) (E b)) (hb : |p 0| < P.m) (t : Ends) :
    Integrable (blockFull P H E B p p t ∘ point 0) ∧
    Tendsto (fun ε => (fermionSign e.rep : ℂ) * contractionValue {P with ε} (leptonFlavors P H) D e.rep
      e.grad ![p] ![p] ![] (fun _ => t.1) (fun _ => t.2.1) ![]) (𝓝[>] 0)
      (𝓝 (zeta ^ B.l * ∫ x, blockFull P H E B p p t (point 0 x))) := by
  obtain ⟨X,hv,hw,hc,hi⟩ := h
  have hr := (hp.own_physical none).toRegulated
  have hs := Straight.fits ht hr (p' := p) (p := p) ⟨hb,hb⟩
  have hf := hp.toFermions.config
  have hblocked : LeptonFamilies.Blocked (leptonFlavors P H) D e.grad leptonRep e.rep :=
    hbelow.blocked (g := e.grad) (by rw [e.degree]; decide)
  have hraw (ε : ℝ) (x : PowerCounting.Loops B.l) :=
    selfCycles_integrand hv (P := {P with ε}) (H := H) (D := D) (E := E)
      (physical_with_prescription hp ε) hd (fun b => by cases b <;> exact he _) p x t hw hgrade
  exact lepton_routed hr hf.mass hp.blocks hblocked (.of_one e.irreducible (by decide)) hv.loops
    ((fun _ => t.1,fun _ => t.2.1,![]) : Pins 1 0) hi.unit (hv.mom p p)
    (fun x => lineMomentum₂_of_routing (hv.mom p p) (hv.conserved hc p) _ _ (hv.map p p) x)
    (line_room hs hv) hraw (blockFull_test hp ht ⟨hb,hb⟩ t)

/-- The vertex row uses the same independently summed inner factors as the
self-energy row. -/
theorem block_vertex_graph {e : Entry 1 1 7 N} (h : VertexServed e B) (ht : Tidy B)
    (hgrade : ∀ i, (B.A i).grade ≤ 1) (hp : Physical P H) (hd : Lower P H D)
    (hbelow : BlockedBelow D leptonRep 3)
    (he : ∀ b, lower (own P H b) (E b)) (hb : Straight.Below P p' p) (t : Ends) :
    Integrable (blockFull P H E B p' p t ∘ point 0) ∧
    Tendsto (fun ε => (fermionSign e.rep : ℂ) * contractionValue {P with ε} (leptonFlavors P H) D e.rep
      e.grad (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2))
      (𝓝[>] 0) (𝓝 (zeta ^ B.l * ∫ x, blockFull P H E B p' p t (point 0 x))) := by
  obtain ⟨X,hv,hw,hc,hi⟩ := h
  have hr := (hp.own_physical none).toRegulated
  have hs := Straight.fits ht hr hb
  have hf := hp.toFermions.config
  have hblocked : LeptonFamilies.Blocked (leptonFlavors P H) D e.grad leptonRep e.rep :=
    hbelow.blocked (g := e.grad) (by rw [e.degree]; decide)
  have hraw (ε : ℝ) (x : PowerCounting.Loops B.l) :=
    vertexCycles_integrand hv (P := {P with ε}) (H := H) (D := D) (E := E)
      (physical_with_prescription hp ε) hd (fun b => by cases b <;> exact he _) p' p x t hw hgrade
  exact lepton_routed hr hf.mass hp.blocks hblocked (.of_one e.irreducible (by decide)) hv.loops
    (tags t) hi.unit (hv.mom p' p)
    (fun x => lineMomentum₂_of_routing (hv.mom p' p) (hv.conserved hc p' p) _ _ (hv.map p' p) x)
    (hs.on_graph hv) hraw (blockFull_test hp ht hb t)

end
end QED.FourLoop.MuonTau

end
