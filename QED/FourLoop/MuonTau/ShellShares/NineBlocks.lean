module

public import QED.FourLoop.MuonTau.ShellShares.RowAssembly
public import QED.FourLoop.Shares.Forms

/-! The four selected limit sums over the nine certified hosts and their
integrability at subthreshold rest momenta. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own BlockedBelow reach VertexCone)
open Graded (leptonRep)
open OrderNine (Ct lower)
open OrderNine.Campaign.Source
open ChainPilot ChainPilot.Marked ChainPilot.Marked.Coil
open Mixed (Ends Piece)
open PowerCounting PowerCounting.Detour
open ChainProof.RepsIntBB
open Numerical.Level (cleared)
open Shares
open Minkowski (dot)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct} {p : Momentum}

private theorem gradesSelfA (N : ℕ) (hN : N ∈ Finset.range 7) :
    ∀ B ∈ ones selfOne N, ∀ i, (B.A i).grade ≤ 1 := by
  have h := Finset.mem_range.mp hN
  have hf : List.Forall (fun B => ∀ i, (B.A i).grade ≤ 1) (ones selfOne N) := by
    interval_cases N <;> decide +kernel
  exact List.forall_iff_forall_mem.mp hf

private theorem gradesSelfC (N : ℕ) (hN : N ∈ Finset.range 7) :
    ∀ B ∈ twos selfTwo N, ∀ i, (B.A i).grade ≤ 1 := by
  have h := Finset.mem_range.mp hN
  have hf : List.Forall (fun B => ∀ i, (B.A i).grade ≤ 1) (twos selfTwo N) := by
    interval_cases N <;> decide +kernel
  exact List.forall_iff_forall_mem.mp hf

private theorem gradesVertexA (N : ℕ) (hN : N ∈ Finset.range 8) :
    ∀ B ∈ onesV N, ∀ i, (B.A i).grade ≤ 1 := by
  have h := Finset.mem_range.mp hN
  have hf : List.Forall (fun B => ∀ i, (B.A i).grade ≤ 1) (onesV N) := by
    interval_cases N <;> decide +kernel
  exact List.forall_iff_forall_mem.mp hf

private theorem gradesVertexC (N : ℕ) (hN : N ∈ Finset.range 8) :
    ∀ B ∈ twosV N, ∀ i, (B.A i).grade ≤ 1 := by
  have h := Finset.mem_range.mp hN
  have hf : List.Forall (fun B => ∀ i, (B.A i).grade ≤ 1) (twosV N) := by
    interval_cases N <;> decide +kernel
  exact List.forall_iff_forall_mem.mp hf

private theorem onesV_sum (φ : Host → ℂ) :
    ∑ N ∈ Finset.range 8, ((onesV N).map φ).sum = ∑ k, φ (vertexOne (Mixed.second k)) := by
  have hr : ∑ k, φ (vertexOne (Mixed.second k)) = φ (vertexOne .VA)+φ (vertexOne .VB)+
      φ (vertexOne .VC)+φ (vertexOne .G0)+φ (vertexOne .G1)+φ (vertexOne .F0)+φ (vertexOne .F1)+
      φ (vertexOne (.tree 1 0))+φ (vertexOne (.tree 1 1)) :=
    (Fin.sum_univ_castSucc _).trans (congrArg (· + _) (Fin.sum_univ_eight _))
  rw [hr]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  change (0:ℂ)+0+0+0+0+(φ (vertexOne (.tree 1 1))+(φ (vertexOne (.tree 1 0))+0))+
    (φ (vertexOne .G1)+(φ (vertexOne .G0)+0))+(φ (vertexOne .F0)+(φ (vertexOne .F1)+0))+
    (φ (vertexOne .VA)+(φ (vertexOne .VB)+(φ (vertexOne .VC)+0))) = _
  ring

private theorem twos_sum (φ : Host → ℂ) :
    ∑ N ∈ Finset.range 7, ((twos selfTwo N).map φ).sum =
      ∑ k, ∑ l, φ (selfTwo (Mixed.first k) (Mixed.first l)) := by
  rw [nine fun A B => φ (selfTwo A B)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  change (0:ℂ)+0+0+0+0+
    (φ (selfTwo (.tree 0 0) (.tree 0 1))+(φ (selfTwo (.tree 0 1) (.tree 0 1))+
      (φ (selfTwo (.tree 0 0) (.tree 0 0))+(φ (selfTwo (.tree 0 1) (.tree 0 0))+0))))+
    (φ (selfTwo (.tree 0 0) .bubble)+(φ (selfTwo .bubble (.tree 0 1))+
      (φ (selfTwo (.tree 0 1) .bubble)+(φ (selfTwo .bubble (.tree 0 0))+0))))+
    (φ (selfTwo .bubble .bubble)+0) = _
  ring

private theorem twosV_sum (φ : Host → ℂ) :
    ∑ N ∈ Finset.range 8, ((twosV N).map φ).sum =
      ∑ k, ∑ l, φ (vertexTwo (Mixed.first k) (Mixed.first l)) := by
  rw [nine fun A B => φ (vertexTwo A B)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  change (0:ℂ)+0+0+0+0+0+
    (φ (vertexTwo (.tree 0 1) (.tree 0 1))+(φ (vertexTwo (.tree 0 0) (.tree 0 1))+
      (φ (vertexTwo (.tree 0 1) (.tree 0 0))+(φ (vertexTwo (.tree 0 0) (.tree 0 0))+0))))+
    (φ (vertexTwo (.tree 0 0) .bubble)+(φ (vertexTwo (.tree 0 1) .bubble)+
      (φ (vertexTwo .bubble (.tree 0 1))+(φ (vertexTwo .bubble (.tree 0 0))+0))))+
    (φ (vertexTwo .bubble .bubble)+0) = _
  ring

theorem selfA_block_sum (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (hq : -(reach P (leptonFlavors P H)) ^ 2 < dot p p) (t : Ends) :
    selectedSelf P (leptonFlavors P H) (cleared D 2) selfA p t.1 t.2.1 =
      (1 / I) * ∑ k, blockValue P H E p t (selfOne (Mixed.second k)) := by
  rw [← ones_sum selfOne (blockValue P H E p t)]
  exact block_self_family (fun C => or_congr_left (test_selfA C))
    (fun π hκ C h => twoLoop_relabel π hκ h) (ones selfOne) selfA_1 rfl list_selfA gradesSelfA hp hd he hb hq t

theorem vertexA_block_sum (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (hq : VertexCone P (leptonFlavors P H) p p) (t : Ends) :
    selectedVertex P (leptonFlavors P H) (cleared D 2) vertexA p p t.2.2 t.1 t.2.1 =
      (1 / I) * ∑ k, blockValue P H E p t (vertexOne (Mixed.second k)) := by
  rw [← onesV_sum (blockValue P H E p t)]
  exact block_vertex_family (fun C => or_congr_left (test_vertexA C))
    (fun π hκ C h => ChainProof.SetALink.isSetA_relabelK π hκ h) onesV vertexA_1 rfl
    list_vertexA gradesVertexA hp hd he hb hq t

theorem selfC_block_sum (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (hq : -(reach P (leptonFlavors P H)) ^ 2 < dot p p) (t : Ends) :
    selectedSelf P (leptonFlavors P H) (cleared D 2) selfC p t.1 t.2.1 =
      (1 / I) * ∑ k, ∑ l, blockValue P H E p t (selfTwo (Mixed.first k) (Mixed.first l)) := by
  rw [← twos_sum (blockValue P H E p t)]
  exact block_self_family (fun C => or_congr_left (test_selfC C))
    (fun π hκ C h => chain_relabel π hκ h) (twos selfTwo) selfC_1 rfl list_selfC gradesSelfC hp hd he hb hq t

theorem vertexC_block_sum (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
    (hb : |p 0| < P.m) (hq : VertexCone P (leptonFlavors P H) p p) (t : Ends) :
    selectedVertex P (leptonFlavors P H) (cleared D 2) vertexC p p t.2.2 t.1 t.2.1 =
      (1 / I) * ∑ k, ∑ l, blockValue P H E p t (vertexTwo (Mixed.first k) (Mixed.first l)) := by
  rw [← twosV_sum (blockValue P H E p t)]
  exact block_vertex_family (fun C => or_congr_left (test_vertexC C))
    (fun π hκ C h => ChainProof.Enum.isVPChain_relabelK π hκ h) twosV vertexC_1 rfl
    list_vertexC gradesVertexC hp hd he hb hq t

/-- A contour host whose inner variables can be separated and integrated. -/
structure BlockReady (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct)
    (B : Host) (p : Momentum) (t : Ends) : Prop where
  int : Integrable (blockFull P H E B p p t ∘ point 0)
  tidy : Tidy B
  split : Function.Bijective (branches B)
  count : B.l = B.s + ∑ i, (B.A i).d

private theorem readySelf {N : ℕ} {e : Entry 1 0 6 N} {B : Host}
    (h : SelfServed e B) (ht : Tidy B) (hg : ∀ i, (B.A i).grade ≤ 1) (hp : Physical P H)
    (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b)) (hb : |p 0| < P.m) (t : Ends) :
    BlockReady P H E B p t := by
  refine ⟨(block_self_graph h ht hg hp (own_clear_lower hd)
    (BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)) he hb t).1, ht,
    h.choose_spec.1.split, h.choose_spec.1.count⟩

private theorem readyVertex {N : ℕ} {e : Entry 1 1 7 N} {B : Host}
    (h : VertexServed e B) (ht : Tidy B) (hg : ∀ i, (B.A i).grade ≤ 1) (hp : Physical P H)
    (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b)) (hb : |p 0| < P.m) (t : Ends) :
    BlockReady P H E B p t := by
  refine ⟨(block_vertex_graph h ht hg hp (own_clear_lower hd)
    (BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)) he ⟨hb,hb⟩ t).1, ht,
    h.choose_spec.1.split, h.choose_spec.1.count⟩

private theorem oneSelf_grade : ∀ k, ∀ i : Fin (selfOne (Mixed.second k)).r,
    ((selfOne (Mixed.second k)).A i).grade ≤ 1 := by decide +kernel
private theorem oneVertex_grade : ∀ k, ∀ i : Fin (vertexOne (Mixed.second k)).r,
    ((vertexOne (Mixed.second k)).A i).grade ≤ 1 := by decide +kernel
private theorem twoSelf_grade : ∀ k l, ∀ i : Fin (selfTwo (Mixed.first k) (Mixed.first l)).r,
    ((selfTwo (Mixed.first k) (Mixed.first l)).A i).grade ≤ 1 := by decide +kernel
private theorem twoVertex_grade : ∀ k l, ∀ i : Fin (vertexTwo (Mixed.first k) (Mixed.first l)).r,
    ((vertexTwo (Mixed.first k) (Mixed.first l)).A i).grade ≤ 1 := by decide +kernel

variable (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
variable (hb : |p 0| < P.m) (t : Ends)
include hp hd he hb

theorem selfA_block_ready (k : Fin 9) : BlockReady P H E (selfOne (Mixed.second k)) p t := by
  have hg := oneSelf_grade k
  have ht := tidy_one k
  fin_cases k <;> first
    | exact readySelf pathS053 ht hg hp hd he hb t
    | exact readySelf pathS056 ht hg hp hd he hb t
    | exact readySelf pathS054 ht hg hp hd he hb t
    | exact readySelf pathS025 ht hg hp hd he hb t
    | exact readySelf pathS021 ht hg hp hd he hb t
    | exact readySelf pathS020 ht hg hp hd he hb t
    | exact readySelf pathS022 ht hg hp hd he hb t
    | exact readySelf pathS010 ht hg hp hd he hb t
    | exact readySelf pathS002 ht hg hp hd he hb t

theorem vertexA_block_ready (k : Fin 9) : BlockReady P H E (vertexOne (Mixed.second k)) p t := by
  have hg := oneVertex_grade k
  have ht := tidy_vertex_one k
  fin_cases k <;> first
    | exact readyVertex pathG136 ht hg hp hd he hb t
    | exact readyVertex pathG138 ht hg hp hd he hb t
    | exact readyVertex pathG139 ht hg hp hd he hb t
    | exact readyVertex pathG066 ht hg hp hd he hb t
    | exact readyVertex pathG049 ht hg hp hd he hb t
    | exact readyVertex pathG048 ht hg hp hd he hb t
    | exact readyVertex pathG051 ht hg hp hd he hb t
    | exact readyVertex pathG024 ht hg hp hd he hb t
    | exact readyVertex pathG008 ht hg hp hd he hb t

theorem selfC_block_ready (k l : Fin 3) : BlockReady P H E (selfTwo (Mixed.first k) (Mixed.first l)) p t := by
  have hg := twoSelf_grade k l
  have ht := tidy_two k l
  fin_cases k <;> fin_cases l <;> first
    | exact readySelf pathS055 ht hg hp hd he hb t
    | exact readySelf pathS047 ht hg hp hd he hb t
    | exact readySelf pathS024 ht hg hp hd he hb t
    | exact readySelf pathS023 ht hg hp hd he hb t
    | exact readySelf pathS011 ht hg hp hd he hb t
    | exact readySelf pathS003 ht hg hp hd he hb t
    | exact readySelf pathS026 ht hg hp hd he hb t
    | exact readySelf pathS012 ht hg hp hd he hb t
    | exact readySelf pathS004 ht hg hp hd he hb t

theorem vertexC_block_ready (k l : Fin 3) : BlockReady P H E (vertexTwo (Mixed.first k) (Mixed.first l)) p t := by
  have hg := twoVertex_grade k l
  have ht := tidy_vertex_two k l
  fin_cases k <;> fin_cases l <;> first
    | exact readyVertex pathG137 ht hg hp hd he hb t
    | exact readyVertex pathG062 ht hg hp hd he hb t
    | exact readyVertex pathG111 ht hg hp hd he hb t
    | exact readyVertex pathG050 ht hg hp hd he hb t
    | exact readyVertex pathG022 ht hg hp hd he hb t
    | exact readyVertex pathG006 ht hg hp hd he hb t
    | exact readyVertex pathG052 ht hg hp hd he hb t
    | exact readyVertex pathG020 ht hg hp hd he hb t
    | exact readyVertex pathG004 ht hg hp hd he hb t

end
end QED.FourLoop.MuonTau

end
