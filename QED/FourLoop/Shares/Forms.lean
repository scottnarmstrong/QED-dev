/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Reading
public import QED.FourLoop.SetTwo.SecondVPIntegral
public import QED.FourLoop.SetTwo.TubeDevice

/-!
# The four families as dressed one-loop integrals

The photon carries the total insertion: the continued fourth-order polarization for the families
of group II(a), the square of the continued second-order one for those of group II(c).
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Ends)
open Complex QED.Dirac QED.ChainProof.RepsIntBB QED.PowerCounting MeasureTheory Filter Topology
open QED.PowerCounting.Detour (point)
open QED.Numerical.Level (cleared)
open Panel (low high)
open Tube (oneLoop strip)
open Tube.Second (value threshold)
noncomputable section

variable {P : Params} {D : Ct} {p : Momentum}

theorem forall_right {α β : Type*} {r : α → β → Prop} {l : List α} {k : List β}
    (h : List.Forall₂ r l k) {b : β} (hb : b ∈ k) : ∃ a, r a b := by
  induction h with
  | nil => simp at hb
  | cons h _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_,h⟩
    · exact ih hb

/-- What a host has to provide for its contour integral. -/
structure Ready (P : Params) (D : Ct) (H : Host) (p : Momentum) (t : Ends) : Prop where
  int : Integrable (Coil.full P D H p p t ∘ point 0)
  tidy : Tidy H
  split : Function.Bijective (branches H)
  count : H.l = H.s + ∑ i, (H.A i).d

theorem Ready.replace {H : Host} {t : Ends} (h : Ready P D H p t) {U : Device}
    (hu : ∀ x i, Good P D U (H.A i) (Straight.mark H p p x i)) :
    Integrable (Straight.placed P D H p p t U) ∧
    atZero P D H p p t 0 = zeta^H.s * ∫ x, Straight.placed P D H p p t U x :=
  Straight.replace h.split h.tidy (.of_forall hu) h.count h.int

theorem selfA_ready (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m) (t : Ends) (k : Fin 9) :
    Ready P D (selfOne (Mixed.second k)) p t := by
  have h : ∃ N ∈ Finset.range 7, N ≠ 1 ∧ selfOne (Mixed.second k) ∈ ones selfOne N := by
    fin_cases k
    · exact ⟨6,by decide,by decide,List.mem_cons_self⟩
    · exact ⟨6,by decide,by decide,.tail _ (.tail _ (.head _))⟩
    · exact ⟨6,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨4,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨4,by decide,by decide,.head _⟩
    · exact ⟨5,by decide,by decide,.head _⟩
    · exact ⟨5,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨3,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨3,by decide,by decide,.head _⟩
  obtain ⟨N,hN,h1,hm⟩ := h
  obtain ⟨e,he,ht⟩ := forall_right (list_selfA N hN h1) hm
  exact ⟨(self_graph he ht hp hb hd t).1,ht,he.choose_spec.1.split,he.choose_spec.1.count⟩

theorem vertexA_ready (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m) (t : Ends)
    (k : Fin 9) :
    Ready P D (vertexOne (Mixed.second k)) p t := by
  have h : ∃ N ∈ Finset.range 8, N ≠ 1 ∧ vertexOne (Mixed.second k) ∈ onesV N := by
    fin_cases k
    · exact ⟨7,by decide,by decide,.head _⟩
    · exact ⟨7,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨7,by decide,by decide,.tail _ (.tail _ (.head _))⟩
    · exact ⟨5,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨5,by decide,by decide,.head _⟩
    · exact ⟨6,by decide,by decide,.head _⟩
    · exact ⟨6,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨4,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨4,by decide,by decide,.head _⟩
  obtain ⟨N,hN,h1,hm⟩ := h
  obtain ⟨e,he,ht⟩ := forall_right (list_vertexA N hN h1) hm
  exact ⟨(vertex_graph he ht hp ⟨hb,hb⟩ hd t).1,ht,he.choose_spec.1.split,
    he.choose_spec.1.count⟩

theorem selfC_ready (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m) (t : Ends)
    (k l : Fin 3) :
    Ready P D (selfTwo (Mixed.first k) (Mixed.first l)) p t := by
  have h : ∃ N ∈ Finset.range 7, N ≠ 1 ∧
      selfTwo (Mixed.first k) (Mixed.first l) ∈ twos selfTwo N := by
    fin_cases k <;> fin_cases l
    · exact ⟨6,by decide,by decide,.head _⟩
    · exact ⟨5,by decide,by decide,.tail _ (.tail _ (.tail _ (.head _)))⟩
    · exact ⟨5,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨5,by decide,by decide,.head _⟩
    · exact ⟨4,by decide,by decide,.tail _ (.tail _ (.head _))⟩
    · exact ⟨4,by decide,by decide,.head _⟩
    · exact ⟨5,by decide,by decide,.tail _ (.tail _ (.head _))⟩
    · exact ⟨4,by decide,by decide,.tail _ (.tail _ (.tail _ (.head _)))⟩
    · exact ⟨4,by decide,by decide,.tail _ (.head _)⟩
  obtain ⟨N,hN,h1,hm⟩ := h
  obtain ⟨e,he,ht⟩ := forall_right (list_selfC N hN h1) hm
  exact ⟨(self_graph he ht hp hb hd t).1,ht,he.choose_spec.1.split,he.choose_spec.1.count⟩

theorem vertexC_ready (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m) (t : Ends)
    (k l : Fin 3) :
    Ready P D (vertexTwo (Mixed.first k) (Mixed.first l)) p t := by
  have h : ∃ N ∈ Finset.range 8, N ≠ 1 ∧
      vertexTwo (Mixed.first k) (Mixed.first l) ∈ twosV N := by
    fin_cases k <;> fin_cases l
    · exact ⟨7,by decide,by decide,.head _⟩
    · exact ⟨6,by decide,by decide,.tail _ (.tail _ (.tail _ (.head _)))⟩
    · exact ⟨6,by decide,by decide,.tail _ (.tail _ (.head _))⟩
    · exact ⟨6,by decide,by decide,.head _⟩
    · exact ⟨5,by decide,by decide,.tail _ (.tail _ (.tail _ (.head _)))⟩
    · exact ⟨5,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨6,by decide,by decide,.tail _ (.head _)⟩
    · exact ⟨5,by decide,by decide,.tail _ (.tail _ (.head _))⟩
    · exact ⟨5,by decide,by decide,.head _⟩
  obtain ⟨N,hN,h1,hm⟩ := h
  obtain ⟨e,he,ht⟩ := forall_right (list_vertexC N hN h1) hm
  exact ⟨(vertex_graph he ht hp ⟨hb,hb⟩ hd t).1,ht,he.choose_spec.1.split,
    he.choose_spec.1.count⟩

/-! ### The insertions on the contour -/

theorem second_good (hp : Regulated P) (hd : lower P D) (A : Piece) (x : E 1) :
    Good P D (value P D 0) A (along x) := by
  rw [along_eq]
  refine Tube.Second.good hp hd A ?_ _
  have h := Tube.in_strip (m:=threshold P) (t:=x 0 0) (s:=0)
    (by simpa using half_pos (Tube.Second.threshold_pos hp))
  simpa using h

theorem first_good (hp : Regulated P) (k : Fin 3) (x : E 1) :
    Good P D (oneLoop P D) (Mixed.first k) (along x) := by
  fin_cases k
  · have h := Tube.bubble hp D (-(Fin.tail (x 0))) (z:=zeta*((-(x 0 0):ℝ):ℂ)) (by
      have h := Tube.in_strip (m:=P.m) (t:=-(x 0 0)) (s:=0) (by simpa using half_pos hp.hm)
      simpa using h)
    have he : along x = -(mk (zeta*((-(x 0 0):ℝ):ℂ)) (-(Fin.tail (x 0)))) := by
      rw [along_eq,mk_neg,neg_neg]
      push_cast
      rw [mul_neg,neg_neg]
    rw [he]
    exact h
  · exact Tube.tree P D _ 0 0
  · exact Tube.tree P D _ 0 1

/-! ### Assembly -/

section
variable (hp : Regulated P) (hd : lower P D)
include hp hd

theorem selfA_form : SelfForm P (cleared D 2) selfA
    (once P (high (value P (cleared D 2) 0))) := by
  intro w hw i j
  have hd' := clear_lower hd
  have hs : |still w 0| < P.m := hw
  have h (k : Fin 9) := (selfA_ready hp hd' hs (i,j,0) k).replace
    (U:=value P (cleared D 2) 0) fun x l => by
      have hf : Straight.mark (selfOne (Mixed.second k)) (still w) (still w) x l = along x := by
        obtain rfl : l = 0 := Subsingleton.elim (α:=Fin 1) _ _
        exact feed_row (still w) _ x _ rfl
      rw [hf]
      exact second_good hp hd' _ x
  have hx := selfA_sum hp hd hs (inside_rest hp hw) (i,j,0)
  simp only [← self_placed (P:=P) (D:=cleared D 2) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1,?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (h k).2.trans (congrArg (· * _) (pow_one _))

theorem vertexA_form : VertexForm P (cleared D 2) vertexA
    (once P (high (value P (cleared D 2) 0))) := by
  intro w hw i j
  have hd' := clear_lower hd
  have hs : |still w 0| < P.m := hw
  have h (k : Fin 9) := (vertexA_ready hp hd' hs (i,j,0) k).replace
    (U:=value P (cleared D 2) 0) fun x l => by
      have hf : Straight.mark (vertexOne (Mixed.second k)) (still w) (still w) x l = along x := by
        obtain rfl : l = 0 := Subsingleton.elim (α:=Fin 1) _ _
        exact feed_row (still w) _ x _ rfl
      rw [hf]
      exact second_good hp hd' _ x
  have hx := vertexA_sum hp hd hs (region_rest hp hw.le) (i,j,0)
  simp only [← vertex_placed (P:=P) (D:=cleared D 2) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1,?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (h k).2.trans (congrArg (· * _) (pow_one _))

theorem selfC_form : SelfForm P (cleared D 2) selfC
    (twice P (low (oneLoop P (cleared D 2)))) := by
  intro w hw i j
  have hd' := clear_lower hd
  have hs : |still w 0| < P.m := hw
  have h (k l : Fin 3) := (selfC_ready hp hd' hs (i,j,0) k l).replace
    (U:=oneLoop P (cleared D 2)) fun x n => by
      have hf : Straight.mark (selfTwo (Mixed.first k) (Mixed.first l)) (still w) (still w) x n =
          along x := by
        revert n
        exact Fin.forall_fin_two.mpr
          ⟨feed_row (still w) _ x _ rfl,feed_row (still w) _ x _ rfl⟩
      rw [hf]
      revert n
      exact Fin.forall_fin_two.mpr ⟨fun _ => first_good hp k x,fun _ => first_good hp l x⟩
  have hx := selfC_sum hp hd hs (inside_rest hp hw) (i,j,0)
  simp only [← self_placed_two (P:=P) (D:=cleared D 2) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1,?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (h k l).1,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (h k l).2.trans (congrArg (· * _) (pow_one _))

theorem vertexC_form : VertexForm P (cleared D 2) vertexC
    (twice P (low (oneLoop P (cleared D 2)))) := by
  intro w hw i j
  have hd' := clear_lower hd
  have hs : |still w 0| < P.m := hw
  have h (k l : Fin 3) := (vertexC_ready hp hd' hs (i,j,0) k l).replace
    (U:=oneLoop P (cleared D 2)) fun x n => by
      have hf : Straight.mark (vertexTwo (Mixed.first k) (Mixed.first l)) (still w) (still w) x n =
          along x := by
        revert n
        exact Fin.forall_fin_two.mpr
          ⟨feed_row (still w) _ x _ rfl,feed_row (still w) _ x _ rfl⟩
      rw [hf]
      revert n
      exact Fin.forall_fin_two.mpr ⟨fun _ => first_good hp k x,fun _ => first_good hp l x⟩
  have hx := vertexC_sum hp hd hs (region_rest hp hw.le) (i,j,0)
  simp only [← vertex_placed_two (P:=P) (D:=cleared D 2) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1,?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (h k l).1,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (h k l).2.trans (congrArg (· * _) (pow_one _))

end
end
end QED.FourLoop.Shares
end
