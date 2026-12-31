module

public import QED.FourLoop.MuonTau.ShellShares.GraphLimits
public import QED.FourLoop.MuonTau.ShellShares.SelfReading
public import QED.FourLoop.MuonTau.ShellShares.ChargeReading
public import QED.FourLoop.Shares.Nine

/-! Assemble the certified nine hosts of each shell selection, after clearing
the level-two tree. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction IsOnePI fermionSign)
open Graded
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own BlockedBelow reach VertexCone)
open OrderNine (Ct lower)
open OrderNine.Campaign.Source
open ChainPilot ChainPilot.Marked ChainPilot.Marked.Coil
open Mixed (Ends Piece)
open TwoLoop.Relabel (relabelK)
open PowerCounting PowerCounting.Detour PowerCounting.Frame
open ChainProof.RepsIntBB
open Numerical.Level (cleared)
open Shares
open Minkowski (dot dot_eq)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct} {p : Momentum}

/-- The contour reading of a host before evaluating its inner polarizations. -/
def blockValue (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (p : Momentum) (t : Ends) (B : Host) : ℂ :=
  zeta ^ B.l * ∫ x, blockFull P H E B p p t (point 0 x)

private theorem self_readings_list {N : ℕ} {l : List (Entry 1 0 6 N)} {ls : List Host}
    (h : SelfList l ls) (hgrade : ∀ B ∈ ls, ∀ i, (B.A i).grade ≤ 1)
    (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (t : Ends) :
    Tendsto (fun ε => (l.map fun e => (fermionSign e.rep : ℂ) *
      contractionValue {P with ε} (leptonFlavors P H) (cleared D 2) e.rep e.grad ![p] ![p] ![]
        (fun _ => t.1) (fun _ => t.2.1) ![]).sum) (𝓝[>] 0)
      (𝓝 ((ls.map (blockValue P H E p t)).sum)) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons,blockValue]
    exact (block_self_graph h.1 h.2 (hgrade _ List.mem_cons_self) hp (own_clear_lower hd)
      (BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)) he hb t).2.add
      (ih fun B hB => hgrade B (List.mem_cons_of_mem _ hB))

private theorem vertex_readings_list {N : ℕ} {l : List (Entry 1 1 7 N)} {ls : List Host}
    (h : VertexList l ls) (hgrade : ∀ B ∈ ls, ∀ i, (B.A i).grade ≤ 1)
    (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (t : Ends) :
    Tendsto (fun ε => (l.map fun e => (fermionSign e.rep : ℂ) *
      contractionValue {P with ε} (leptonFlavors P H) (cleared D 2) e.rep e.grad
        (fun _ => p) (fun _ => p) (fun _ => p-p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum)
      (𝓝[>] 0) (𝓝 ((ls.map (blockValue P H E p t)).sum)) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons,blockValue]
    exact (block_vertex_graph h.1 h.2 (hgrade _ List.mem_cons_self) hp (own_clear_lower hd)
      (BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)) he ⟨hb,hb⟩ t).2.add
      (ih fun B hB => hgrade B (List.mem_cons_of_mem _ hB))

variable {G₀ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop}
  {T₀ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop}
  [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, DecidablePred (T₀ (N := N) (κ := κ))]
  {G₁ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop}
  {T₁ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop}
  [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, DecidablePred (T₁ (N := N) (κ := κ))]

/-- Assemble the limits of the non-tree self-energy rows. -/
theorem block_self_family
    (ht : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ), (G₀ C ∨ N = 1) ↔ T₀ C)
    (hr : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 0 κ), G₀ C → G₀ (relabelK π hκ C))
    (hosts : ℕ → List Host) (h1 : chosen Sigma.table T₀ 1 = [itemS073]) (hz : hosts 1 = [])
    (hl : ∀ N ∈ Finset.range 7, N ≠ 1 → SelfList (chosen Sigma.table T₀ N) (hosts N))
    (hgrade : ∀ N ∈ Finset.range 7, ∀ B ∈ hosts N, ∀ i, (B.A i).grade ≤ 1)
    (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (hq : -(reach P (leptonFlavors P H)) ^ 2 < dot p p) (t : Ends) :
    selectedSelf P (leptonFlavors P H) (cleared D 2) (withTree G₀) p t.1 t.2.1 = (1/I) *
      ∑ N ∈ Finset.range 7, ((hosts N).map (blockValue P H E p t)).sum := by
  have hbelow := BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)
  have hs := selectedSelf_tendsto hp.share_admissible hbelow (withTree_proper G₀).irreducible hq t.1 t.2.1
  refine tendsto_nhds_unique hs ?_
  have hsel : (withTree G₀ : Selection 1 0) = fun {N _} C _ => IsOnePI C ∧ T₀ C := by
    funext N κ C g
    exact propext (and_congr_right fun _ => ht C)
  have hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 0 κ), T₀ C → T₀ (relabelK π hκ C) :=
    fun π hκ C hC => (ht _).mp (((ht C).mpr hC).imp (hr π hκ C) id)
  have heq (ε : ℝ) : selfEnergySelPart {P with ε} (leptonFlavors P H) (cleared D 2) (withTree G₀)
      (leptonFlavors P H).openLine 3 p t.1 t.2.1 = (1/I) * ∑ N ∈ Finset.range 7,
        ((chosen Sigma.table T₀ N).map fun e => (fermionSign e.rep : ℂ) *
          contractionValue {P with ε} (leptonFlavors P H) (cleared D 2) e.rep e.grad ![p] ![p] ![]
            (fun _ => t.1) (fun _ => t.2.1) ![]).sum := by
    rw [hsel]
    refine congrArg ((1/I) * ·) ?_
    have hc := chosen_formula Sigma.table T₀ Sigma.complete hinv {P with ε} (leptonFlavors P H)
      (cleared D 2) ![p] ![p] ![] (by simp) ![t.1] ![t.2.1] ![]
    have e1 : (![t.1] : Fin 1 → Fin 4) = fun _ => t.1 := by ext i; fin_cases i; rfl
    have e2 : (![t.2.1] : Fin 1 → Fin 4) = fun _ => t.2.1 := by ext i; fin_cases i; rfl
    rw [e1,e2] at hc
    refine Eq.trans ?_ hc
    rw [← e1,← e2]
  simp only [heq]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun N hN => ?_)
  by_cases hn : N = 1
  · subst N
    rw [h1,hz]
    have ha (ε : ℝ) : contractionValue {P with ε} (leptonFlavors P H) (cleared D 2)
        itemS073.rep itemS073.grad ![p] ![p] ![] (fun _ => t.1) (fun _ => t.2.1) ![] = 0 :=
      at_cleared {P with ε} (leptonFlavors P H) D itemS073.rep itemS073.grad ⟨0,by decide⟩ _ _ _ _ _ _
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,mul_zero,add_zero]
    exact tendsto_const_nhds
  · exact self_readings_list (hl N hN hn) (hgrade N hN) hp hd he hb t

/-- Assemble the limits of the non-tree vertex rows. -/
theorem block_vertex_family
    (ht : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ), (G₁ C ∨ N = 1) ↔ T₁ C)
    (hr : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ), G₁ C → G₁ (relabelK π hκ C))
    (hosts : ℕ → List Host) (h1 : chosen Gamma.table T₁ 1 = [itemG251]) (hz : hosts 1 = [])
    (hl : ∀ N ∈ Finset.range 8, N ≠ 1 → VertexList (chosen Gamma.table T₁ N) (hosts N))
    (hgrade : ∀ N ∈ Finset.range 8, ∀ B ∈ hosts N, ∀ i, (B.A i).grade ≤ 1)
    (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (hq : VertexCone P (leptonFlavors P H) p p) (t : Ends) :
    selectedVertex P (leptonFlavors P H) (cleared D 2) (withTree G₁) p p t.2.2 t.1 t.2.1 = (1/I) *
      ∑ N ∈ Finset.range 8, ((hosts N).map (blockValue P H E p t)).sum := by
  have hbelow := BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)
  have hs := selectedVertex_tendsto hp.share_admissible hbelow (withTree_proper G₁).irreducible hq t.2.2 t.1 t.2.1
  refine tendsto_nhds_unique hs ?_
  have hsel : (withTree G₁ : Selection 1 1) = fun {N _} C _ => IsOnePI C ∧ T₁ C := by
    funext N κ C g
    exact propext (and_congr_right fun _ => ht C)
  have hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ), T₁ C → T₁ (relabelK π hκ C) :=
    fun π hκ C hC => (ht _).mp (((ht C).mpr hC).imp (hr π hκ C) id)
  have heq (ε : ℝ) : familyVertex {P with ε} (leptonFlavors P H) (cleared D 2) (withTree G₁)
      7 p p t.2.2 t.1 t.2.1 = (1/I) * ∑ N ∈ Finset.range 8, ((chosen Gamma.table T₁ N).map
        fun e => (fermionSign e.rep : ℂ) * contractionValue {P with ε} (leptonFlavors P H)
          (cleared D 2) e.rep e.grad (fun _ => p) (fun _ => p) (fun _ => p-p)
            (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum := by
    rw [hsel]
    exact congrArg ((1/I) * ·) (chosen_formula Gamma.table T₁ Gamma.complete hinv {P with ε}
      (leptonFlavors P H) (cleared D 2) _ _ _ (by simp) _ _ _)
  refine Tendsto.congr (fun ε => (heq ε).symm) ?_
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun N hN => ?_)
  by_cases hn : N = 1
  · subst N
    rw [h1,hz]
    have ha (ε : ℝ) : contractionValue {P with ε} (leptonFlavors P H) (cleared D 2)
        itemG251.rep itemG251.grad (fun _ => p) (fun _ => p) (fun _ => p-p)
          (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) = 0 :=
      at_cleared {P with ε} (leptonFlavors P H) D itemG251.rep itemG251.grad ⟨0,by decide⟩ _ _ _ _ _ _
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,mul_zero,add_zero]
    exact tendsto_const_nhds
  · exact vertex_readings_list (hl N hN hn) (hgrade N hN) hp hd he hb t

end
end QED.FourLoop.MuonTau

end
