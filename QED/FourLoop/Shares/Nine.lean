/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Limits
public import QED.FourLoop.SetTwo.PanelCombine
import QED.ChainProof.SetALinkSum
import QED.ChainProof.EnumVertex

/-!
# The hosts of the four families, and their photon lines

Each family is the sum over its nine hosts; the hosts differ only in the insertion on the photon, so
the sum is one one-loop integrand with the total insertion.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine QED.OrderNine.Campaign.Source
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
open QED.Numerical.Level (cleared)
noncomputable section

variable {P : Params} {D : Ct} {p : Momentum}

theorem tidy_one : ∀ k, Tidy (selfOne (Mixed.second k)) := by decide +kernel
theorem tidy_vertex_one : ∀ k, Tidy (vertexOne (Mixed.second k)) := by decide +kernel
theorem tidy_two : ∀ k l, Tidy (selfTwo (Mixed.first k) (Mixed.first l)) := by decide +kernel
theorem tidy_vertex_two : ∀ k l, Tidy (vertexTwo (Mixed.first k) (Mixed.first l)) := by
  decide +kernel

abbrev ones (F : Piece → Host) : ℕ → List Host
  | 3 => [F (.tree 1 1),F (.tree 1 0)]
  | 4 => [F .G1,F .G0]
  | 5 => [F .F0,F .F1]
  | 6 => [F .VA,F .VC,F .VB]
  | _ => []

theorem list_selfA (N : ℕ) (hN : N ∈ Finset.range 7) (h : N ≠ 1) :
    SelfList (chosen Sigma.table InSelfA N) (ones selfOne N) := by
  have h7 := Finset.mem_range.mp hN
  unfold SelfList
  interval_cases N
  · rw [selfA_0]; exact .nil
  · exact absurd rfl h
  · rw [selfA_2]; exact .nil
  · rw [selfA_3]; exact .cons ⟨pathS002,tidy_one 8⟩ (.cons ⟨pathS010,tidy_one 7⟩ .nil)
  · rw [selfA_4]; exact .cons ⟨pathS021,tidy_one 4⟩ (.cons ⟨pathS025,tidy_one 3⟩ .nil)
  · rw [selfA_5]; exact .cons ⟨pathS020,tidy_one 5⟩ (.cons ⟨pathS022,tidy_one 6⟩ .nil)
  · rw [selfA_6]
    exact .cons ⟨pathS053,tidy_one 0⟩ (.cons ⟨pathS054,tidy_one 2⟩
      (.cons ⟨pathS056,tidy_one 1⟩ .nil))

theorem ones_sum (F : Piece → Host) (φ : Host → ℂ) :
    ∑ N ∈ Finset.range 7, ((ones F N).map φ).sum = ∑ k, φ (F (Mixed.second k)) := by
  have hr : ∑ k, φ (F (Mixed.second k)) = φ (F .VA)+φ (F .VB)+φ (F .VC)+φ (F .G0)+φ (F .G1)+
      φ (F .F0)+φ (F .F1)+φ (F (.tree 1 0))+φ (F (.tree 1 1)) :=
    (Fin.sum_univ_castSucc _).trans (congrArg (· + _) (Fin.sum_univ_eight _))
  rw [hr]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  change (0:ℂ)+0+0+0+(φ (F (.tree 1 1))+(φ (F (.tree 1 0))+0))+
    (φ (F .G1)+(φ (F .G0)+0))+(φ (F .F0)+(φ (F .F1)+0))+
    (φ (F .VA)+(φ (F .VC)+(φ (F .VB)+0))) = _
  ring

theorem selfA_sum (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m)
    (hq : -(P.m+collar P)^2 < Minkowski.dot p p) (t : Ends) :
    selfAt P (cleared D 2) selfA p t.1 t.2.1 = (1/I) *
      ∑ k, atZero P (cleared D 2) (selfOne (Mixed.second k)) p p t 0 := by
  rw [← ones_sum selfOne (fun H => atZero P (cleared D 2) H p p t 0)]
  exact self_family (fun C => or_congr_left (test_selfA C))
    (fun π hκ C h => twoLoop_relabel π hκ h) (ones selfOne) selfA_1 rfl list_selfA hp hd hb hq t

/-- The vertex rows carry one more `gauge` vertex. -/
abbrev onesV : ℕ → List Host
  | 4 => [vertexOne (.tree 1 1),vertexOne (.tree 1 0)]
  | 5 => [vertexOne .G1,vertexOne .G0]
  | 6 => [vertexOne .F0,vertexOne .F1]
  | 7 => [vertexOne .VA,vertexOne .VB,vertexOne .VC]
  | _ => []

theorem list_vertexA (N : ℕ) (hN : N ∈ Finset.range 8) (h : N ≠ 1) :
    VertexList (chosen Gamma.table InVertexA N) (onesV N) := by
  have h7 := Finset.mem_range.mp hN
  unfold VertexList
  interval_cases N
  · rw [vertexA_0]; exact .nil
  · exact absurd rfl h
  · rw [vertexA_2]; exact .nil
  · rw [vertexA_3]; exact .nil
  · rw [vertexA_4]
    exact .cons ⟨pathG008,tidy_vertex_one 8⟩ (.cons ⟨pathG024,tidy_vertex_one 7⟩ .nil)
  · rw [vertexA_5]
    exact .cons ⟨pathG049,tidy_vertex_one 4⟩ (.cons ⟨pathG066,tidy_vertex_one 3⟩ .nil)
  · rw [vertexA_6]
    exact .cons ⟨pathG048,tidy_vertex_one 5⟩ (.cons ⟨pathG051,tidy_vertex_one 6⟩ .nil)
  · rw [vertexA_7]
    exact .cons ⟨pathG136,tidy_vertex_one 0⟩ (.cons ⟨pathG138,tidy_vertex_one 1⟩
      (.cons ⟨pathG139,tidy_vertex_one 2⟩ .nil))

theorem vertexA_sum (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m)
    (hq : Network.VertexRegion P p p) (t : Ends) :
    vertexAt P (cleared D 2) vertexA p t.2.2 t.1 t.2.1 = (1/I) *
      ∑ k, atZero P (cleared D 2) (vertexOne (Mixed.second k)) p p t 0 := by
  let φ := fun H => atZero P (cleared D 2) H p p t 0
  have hr : ∑ k, φ (vertexOne (Mixed.second k)) = φ (vertexOne .VA)+φ (vertexOne .VB)+
      φ (vertexOne .VC)+φ (vertexOne .G0)+φ (vertexOne .G1)+φ (vertexOne .F0)+φ (vertexOne .F1)+
      φ (vertexOne (.tree 1 0))+φ (vertexOne (.tree 1 1)) :=
    (Fin.sum_univ_castSucc _).trans (congrArg (· + _) (Fin.sum_univ_eight _))
  have he : ∑ N ∈ Finset.range 8, ((onesV N).map φ).sum = ∑ k, φ (vertexOne (Mixed.second k)) := by
    rw [hr]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    change (0:ℂ)+0+0+0+0+(φ (vertexOne (.tree 1 1))+(φ (vertexOne (.tree 1 0))+0))+
      (φ (vertexOne .G1)+(φ (vertexOne .G0)+0))+(φ (vertexOne .F0)+(φ (vertexOne .F1)+0))+
      (φ (vertexOne .VA)+(φ (vertexOne .VB)+(φ (vertexOne .VC)+0))) = _
    ring
  rw [← he]
  exact vertex_family (fun C => or_congr_left (test_vertexA C))
    (fun π hκ C h => QED.ChainProof.SetALink.isSetA_relabelK π hκ h) onesV vertexA_1 rfl
    list_vertexA hp hd hb hq t

abbrev twos (F : Piece → Piece → Host) : ℕ → List Host
  | 4 => [F (.tree 0 0) (.tree 0 1),F (.tree 0 1) (.tree 0 1),F (.tree 0 0) (.tree 0 0),
      F (.tree 0 1) (.tree 0 0)]
  | 5 => [F (.tree 0 0) .bubble,F .bubble (.tree 0 1),F (.tree 0 1) .bubble,F .bubble (.tree 0 0)]
  | 6 => [F .bubble .bubble]
  | _ => []

theorem nine (φ : Piece → Piece → ℂ) : ∑ k, ∑ l, φ (Mixed.first k) (Mixed.first l) =
    φ .bubble .bubble+φ .bubble (.tree 0 0)+φ .bubble (.tree 0 1)+
      (φ (.tree 0 0) .bubble+φ (.tree 0 0) (.tree 0 0)+φ (.tree 0 0) (.tree 0 1))+
      (φ (.tree 0 1) .bubble+φ (.tree 0 1) (.tree 0 0)+φ (.tree 0 1) (.tree 0 1)) := by
  simp only [Fin.sum_univ_three]
  rfl

theorem list_selfC (N : ℕ) (hN : N ∈ Finset.range 7) (h : N ≠ 1) :
    SelfList (chosen Sigma.table InSelfC N) (twos selfTwo N) := by
  have h7 := Finset.mem_range.mp hN
  unfold SelfList
  interval_cases N
  · rw [selfC_0]; exact .nil
  · exact absurd rfl h
  · rw [selfC_2]; exact .nil
  · rw [selfC_3]; exact .nil
  · rw [selfC_4]
    exact .cons ⟨pathS003,tidy_two 1 2⟩ (.cons ⟨pathS004,tidy_two 2 2⟩
      (.cons ⟨pathS011,tidy_two 1 1⟩ (.cons ⟨pathS012,tidy_two 2 1⟩ .nil)))
  · rw [selfC_5]
    exact .cons ⟨pathS023,tidy_two 1 0⟩ (.cons ⟨pathS024,tidy_two 0 2⟩
      (.cons ⟨pathS026,tidy_two 2 0⟩ (.cons ⟨pathS047,tidy_two 0 1⟩ .nil)))
  · rw [selfC_6]; exact .cons ⟨pathS055,tidy_two 0 0⟩ .nil

theorem selfC_sum (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m)
    (hq : -(P.m+collar P)^2 < Minkowski.dot p p) (t : Ends) :
    selfAt P (cleared D 2) selfC p t.1 t.2.1 = (1/I) *
      ∑ k, ∑ l, atZero P (cleared D 2) (selfTwo (Mixed.first k) (Mixed.first l)) p p t 0 := by
  let φ := fun H => atZero P (cleared D 2) H p p t 0
  have he : ∑ N ∈ Finset.range 7, ((twos selfTwo N).map φ).sum =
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
  rw [← he]
  exact self_family (fun C => or_congr_left (test_selfC C))
    (fun π hκ C h => chain_relabel π hκ h) (twos selfTwo) selfC_1 rfl list_selfC hp hd hb hq t

abbrev twosV : ℕ → List Host
  | 5 => [vertexTwo (.tree 0 1) (.tree 0 1),vertexTwo (.tree 0 0) (.tree 0 1),
      vertexTwo (.tree 0 1) (.tree 0 0),vertexTwo (.tree 0 0) (.tree 0 0)]
  | 6 => [vertexTwo (.tree 0 0) .bubble,vertexTwo (.tree 0 1) .bubble,
      vertexTwo .bubble (.tree 0 1),vertexTwo .bubble (.tree 0 0)]
  | 7 => [vertexTwo .bubble .bubble]
  | _ => []

theorem list_vertexC (N : ℕ) (hN : N ∈ Finset.range 8) (h : N ≠ 1) :
    VertexList (chosen Gamma.table InVertexC N) (twosV N) := by
  have h7 := Finset.mem_range.mp hN
  unfold VertexList
  interval_cases N
  · rw [vertexC_0]; exact .nil
  · exact absurd rfl h
  · rw [vertexC_2]; exact .nil
  · rw [vertexC_3]; exact .nil
  · rw [vertexC_4]; exact .nil
  · rw [vertexC_5]
    exact .cons ⟨pathG004,tidy_vertex_two 2 2⟩ (.cons ⟨pathG006,tidy_vertex_two 1 2⟩
      (.cons ⟨pathG020,tidy_vertex_two 2 1⟩ (.cons ⟨pathG022,tidy_vertex_two 1 1⟩ .nil)))
  · rw [vertexC_6]
    exact .cons ⟨pathG050,tidy_vertex_two 1 0⟩ (.cons ⟨pathG052,tidy_vertex_two 2 0⟩
      (.cons ⟨pathG062,tidy_vertex_two 0 2⟩ (.cons ⟨pathG111,tidy_vertex_two 0 1⟩ .nil)))
  · rw [vertexC_7]; exact .cons ⟨pathG137,tidy_vertex_two 0 0⟩ .nil

theorem vertexC_sum (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m)
    (hq : Network.VertexRegion P p p) (t : Ends) :
    vertexAt P (cleared D 2) vertexC p t.2.2 t.1 t.2.1 = (1/I) *
      ∑ k, ∑ l, atZero P (cleared D 2) (vertexTwo (Mixed.first k) (Mixed.first l)) p p t 0 := by
  let φ := fun H => atZero P (cleared D 2) H p p t 0
  have he : ∑ N ∈ Finset.range 8, ((twosV N).map φ).sum =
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
  rw [← he]
  exact vertex_family (fun C => or_congr_left (test_vertexC C))
    (fun π hκ C h => QED.ChainProof.Enum.isVPChain_relabelK π hκ h) twosV vertexC_1 rfl
    list_vertexC hp hd hb hq t

end
end QED.FourLoop.Shares
end
