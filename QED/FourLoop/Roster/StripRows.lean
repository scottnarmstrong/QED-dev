/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripUniform
public import QED.FourLoop.Roster.SourceSheet
public import QED.FourLoop.Roster.CampaignLive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Representing a reduced row and every local factor separately
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}


open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open QED.OrderNine.Campaign
open scoped QED.TwoLoop.Enumeration


structure Core where
  size : ℕ
  row : RepC size
  valid : IsOnePI row.rep

def Core.key (r : Core) := code r.row
def Core.grade (r : Core) := gradedOrder r.row.kinds r.row.grad
def Core.gauges (r : Core) := ((List.finRange r.size).filter (fun i => r.row.kinds i == .gauge)).length

def reduced (r : RepC N) : RepC N := ⟨gKinds r.kinds,toGK r.rep,erase r.grad⟩

def labels (g : Grading κ) :=
  ((List.finRange N).filter fun t => κ t == .gaugeCt).map (level g)

def marked (r : RepC N) : Bool := decide (∃ t, r.kinds t = .gaugeCt)

theorem marked_iff (r : RepC N) : marked r = true ↔ ∃ t, r.kinds t = .gaugeCt := by
  exact decide_eq_true_iff

theorem descends {r : RepC N} (h : marked r = true) :
    gradedOrder (reduced r).kinds (reduced r).grad < gradedOrder r.kinds r.grad := by
  have h' := (lower_iff r.grad).mpr ((marked_iff r).mp h)
  have hd := degree r.grad
  change gradedOrder (gKinds r.kinds) (erase r.grad) < _
  omega

def scalar (e : ℝ) (D : Counterterms F) (f : F) (v : List ℕ) :=
  (v.map fun j => (delta e D f j : ℂ)).prod

theorem labels_product (e : ℝ) (D : Counterterms F) (f : F) (g : Grading κ) :
    multiplier e D g f = scalar e D f (labels g) := by
  have h : (List.finRange N).toFinset = Finset.univ := by ext; simp
  rw [multiplier,← h,List.prod_toFinset _ (List.nodup_finRange _),scalar,labels]
  clear h
  generalize List.finRange N = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,ih]
    by_cases hx : κ x = .gaugeCt <;> simp [multiple,hx]

abbrev Request := ℕ × List ℕ

def identify (r : RepC N) := (code (reduced r),labels r.grad)

def ref (B : ℕ → Core) (q : Request) := ((B q.1).key,q.2)

def term (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) (r : RepC N) :=
  (fermionSign r.rep:ℂ) * Graded.contractionValue P (OrderNine.flavors P) D r.rep r.grad
    (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => a) (fun _ => b) (fun _ => μ)

theorem same (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4)
    {r : RepC N} (h : IsOnePI r.rep) (z : Core) (he : code r = z.key) :
    term P D p' p μ a b r = term P D p' p μ a b z.row := by
  rcases z with ⟨m,s,hs⟩
  change code r = code s at he
  have hn := congrArg List.length he
  rw [code,code,signature,signature,List.length_map,List.length_map,full h,full hs] at hn
  subst m
  obtain ⟨π,hκ,hc,hg⟩ := (identifies h hs).mp he
  simp only [term,hc,hg,fermionSign_relabelK]
  rw [contractionValue_relabelK _ _ _ _ _ h _ (by simp)]

end
end QED.OrderNine.VertexReduction
end
