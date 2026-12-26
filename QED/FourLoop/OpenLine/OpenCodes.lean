/-
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetEEnumMain
import Mathlib.Tactic.FinCases

/-!
# One positive integer per vertex on an open electron line

The entries are the individual graded powers of the coupling. This encodes
levels on arbitrarily many counterterm vertices, including repeated kinds.
-/

@[expose] public section
namespace QED.OpenCatalogue
open WickModel ChainProof.SetCLink GradedProof.VP2

variable {N K : ℕ} {κ : Fin N → Wick.VertexKind}

def kind (d : ℕ) : Wick.VertexKind :=
  if d=1 then .gauge else if d%2=0 then .fermionCt else .gaugeCt

def kinds (w : Fin N → ℕ) : Fin N → Wick.VertexKind := kind ∘ w
def grad (w : Fin N → ℕ) : Graded.Grading (kinds w) := fun t => w t.1 / 2 - 1
def charge (k : Wick.VertexKind) (n : ℕ) := k.order + if k = .gauge then 0 else 2*n

def cost (g : Graded.Grading κ) (i : Fin N) :=
  (κ i).order + if h : κ i ≠ .gauge then 2*g ⟨i,h⟩ else 0

theorem sum_cost (g : Graded.Grading κ) : ∑ i, cost g i = Graded.gradedOrder κ g := by
  rw [Graded.gradedOrder]
  simp only [cost,Finset.sum_add_distrib]
  congr 1
  let f (i : Fin N) := if h : κ i ≠ .gauge then 2*g ⟨i,h⟩ else 0
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => κ i ≠ .gauge) f]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {t // ¬κ t ≠ .gauge} => f i)
      (fun i _ => dite_eq_right i.2),add_zero]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.2

theorem positive (g : Graded.Grading κ) (i : Fin N) : 0 < cost g i := by
  have h : 0 < (κ i).order := by cases κ i <;> decide
  unfold cost
  omega

theorem kind_ne (w : Fin N → ℕ) (i : Fin N) : kinds w i ≠ .photonCt := by
  simp only [kinds,Function.comp_apply,kind]
  split_ifs <;> decide

theorem kind_cost (hk : ∀ t, κ t ≠ .photonCt) (g : Graded.Grading κ) :
    kinds (cost g) = κ := by
  funext t
  change kind (cost g t) = κ t
  by_cases h : κ t = .gauge
  · simp [cost,h,Wick.VertexKind.order,kind]
  have hu := hk t
  rw [cost,dite_eq_left h]
  generalize g ⟨t,h⟩ = n
  revert hu h
  cases κ t <;> simp [Wick.VertexKind.order,kind] <;> omega

theorem determined {g g' : Graded.Grading κ} (h : cost g = cost g') : g = g' := by
  funext t
  have he := congrFun h t.1
  simp only [cost,dite_eq_left t.2] at he
  change (κ t.1).order + 2*g t = (κ t.1).order + 2*g' t at he
  omega

theorem cost_grad {w : Fin N → ℕ} (h : ∀ i, 0 < w i) : cost (grad w) = w := by
  funext t
  have hp := h t
  have hd : cost (grad w) t = charge (kind (w t)) (w t / 2 - 1) := by
    rw [cost,charge]
    by_cases he : kinds w t = .gauge
    · rw [dite_eq_right (not_not.mpr he),ite_eq_left (show kind (w t) = .gauge from he)]
      rfl
    · rw [dite_eq_left he,ite_eq_right (show kind (w t) ≠ .gauge from he)]
      rfl
  rw [hd,kind]
  split_ifs <;> simp [charge,Wick.VertexKind.order] <;> omega

theorem valid_grade {w : Fin N → ℕ} (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = K) :
    Graded.gradedOrder (kinds w) (grad w) = K := by rw [← sum_cost,cost_grad hw,hs]

theorem cost_map {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
    (hk : ∀ t, κ' (π t) = κ t) (g : Graded.Grading κ) (t : Fin N) :
    cost (gradMap π hk g) (π t) = cost g t := by
  by_cases h : κ t ≠ .gauge
  · have h' : κ' (π t) ≠ .gauge := by rwa [hk]
    rw [cost,cost,dite_eq_left h',dite_eq_left h,hk]
    have e : (ctMap π hk).symm ⟨π t,h'⟩ = ⟨t,h⟩ := Subtype.ext (π.symm_apply_apply t)
    rw [gradMap,e]
  have h' : ¬κ' (π t) ≠ .gauge := by rwa [hk]
  rw [cost,cost,dite_eq_right h',dite_eq_right h,hk]

/-- Positive compositions of K in N parts. -/
def codes : (N K : ℕ) → List (Fin N → ℕ)
  | 0, K => if K=0 then [Fin.elim0] else []
  | N+1, K => (List.range K).flatMap fun n =>
      (codes N (K-(n+1))).map fun w => Fin.cons (n+1) w

theorem mem_codes (w : Fin N → ℕ) :
    w ∈ codes N K ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = K := by
  induction N generalizing K with
  | zero =>
    have he : w = Fin.elim0 := funext fun t => t.elim0
    by_cases h : K=0 <;> simp [codes,h,he,eq_comm]
  | succ N ih =>
    rw [codes,List.mem_flatMap,Fin.sum_univ_succ]
    constructor
    · rintro ⟨n,hn,hw⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      obtain ⟨hp,hs⟩ := (ih u).mp hu
      rw [List.mem_range] at hn
      simp only [Fin.cons_zero,Fin.cons_succ,hs]
      refine ⟨?_,by omega⟩
      exact Fin.cases (by simp) (fun i => by simpa using hp i)
    · rintro ⟨hp,he⟩
      have h := hp 0
      refine ⟨w 0-1,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
      refine ⟨fun t => w t.succ,(ih _).mpr ⟨fun i => hp _,by omega⟩,?_⟩
      rw [Nat.sub_add_cancel h]
      exact Fin.cons_self_tail w

theorem nodup_codes (N K : ℕ) : (codes N K).Nodup := by
  induction N generalizing K with
  | zero => by_cases h : K=0 <;> simp [codes,h]
  | succ N ih =>
    rw [codes,List.nodup_flatMap]
    refine ⟨fun i _ => List.Nodup.map ?_ (ih _), List.nodup_range.imp ?_⟩
    · intro f g e
      exact funext fun t => by simpa using congrFun e t.succ
    · intro i j ne
      refine List.disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨v,_,he⟩ := List.mem_map.mp hw'
      exact ne (by simpa [eq_comm] using congrFun he 0)

end QED.OpenCatalogue
end
