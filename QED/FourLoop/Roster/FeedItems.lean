/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedAux
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact multiplicities for lifting ordinary two-loop graphs
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


structure Item (nf na : ℕ) where
  base : Skeleton nf na
  level : ℕ
  word : List ℕ

def Item.id (u : Item nf na) := (u.base.key,u.level,u.word)

def plain (r : Row nf na k) :=
  decide (labels r.2.grad = [] ∧ ∀ t, r.2.grad t = 0)

def mainRows (T : Table nf na k) := (rows T).filter plain
def extraRows (T : Table nf na k) := (rows T).filter fun r => !(plain r)

def generated (r : Row nf na k) : Item nf na :=
  let w := labels r.2.grad
  ⟨skeleton r,if w = [] then 1 else 0,w⟩

def expanded (m : ℕ) (r : Row nf na k) : List (Item nf na) :=
  let z := skeleton r
  if labels r.2.grad = [] then
    if pure z then List.replicate (2*(m+2)) ⟨z,0,[0]⟩
    else List.replicate (2*m) ⟨z,0,[0]⟩ ++ List.replicate 2 ⟨z,1,[]⟩
  else List.replicate 2 ⟨z,0,[1]⟩ ++ List.replicate (m-1) ⟨z,0,[0,0]⟩

def High (r : Row nf na k) := ∀ i, erase r.2.grad i = (generated r).level
def Low (r : Row nf na k) :=
  (∀ i, erase r.2.grad i = 0) ∧
  (labels r.2.grad = [] ∨ labels r.2.grad = [0] ∧ pure (skeleton r))

instance (r : Row nf na k) : Decidable (High r) := by unfold High; infer_instance
instance (r : Row nf na k) : Decidable (Low r) := by unfold Low; infer_instance

variable (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (X : External nf na)

def price (u : Item nf na) :=
  scalar P.e D Φ.openLine u.word * amount P Φ (patch P.e D u.level) X u.base

theorem same_price [Rooted nf na] (u v : Item nf na) (h : u.id = v.id) :
    price P Φ D X u = price P Φ D X v := by
  obtain ⟨hk,h'⟩ := Prod.mk.inj h
  obtain ⟨hl,hw⟩ := Prod.mk.inj h'
  rw [price,price,hl,hw,keyed P Φ _ X hk]

theorem charges_match (hd : Common D 3) (hk : k ≤ 7) {r : Row nf na k} (hr : High r) :
    value P Φ D X r = price P Φ D X (generated r) :=
  step P Φ D X hk hd _ hr

def x := VertexReduction.delta P.e D Φ.openLine 0

def combine (m : ℕ) (u v w : ℂ) : ℂ :=
  ((2*x P Φ D - 1 : ℝ) : ℂ)*u + (((m:ℝ)*x P Φ D : ℝ) : ℂ)*v + w

theorem lift_price (m : ℕ) (hd : Common D 3) (hk : k ≤ 7)
    {r : Row nf na k} (hr : Low r) :
    ((expanded m r).map (price P Φ D X)).sum = 2 * combine P Φ D m
      (value P Φ (cleared off 1) X r)
      (value P Φ (cleared (ordinary P.e D) 1) X r)
      (value P Φ (cleared (shifted m P.e D) 1) X r) := by
  obtain ⟨he,h⟩ := hr
  rw [step P Φ _ X hk off_common 0 he,step P Φ _ X hk (ordinary_common _ _) 0 he,
    step P Φ _ X hk (shifted_common _ _ _ hd) 0 he,off_patch,ordinary_patch,shifted_patch]
  rcases h with h|⟨h,hp⟩
  · rw [expanded,h,ite_eq_left rfl]
    by_cases hp : pure (skeleton r)
    · simp only [ite_eq_left hp,List.map_replicate,List.sum_replicate,nsmul_eq_mul,
        price,combine,scalar,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        one_mul,x,independent P Φ off X hp (patch P.e D 0),
        independent P Φ (patch P.e D 1) X hp (patch P.e D 0)]
      push_cast
      ring
    · simp only [ite_eq_right hp,List.map_append,List.sum_append,List.map_replicate,
        List.sum_replicate,nsmul_eq_mul,price,combine,scalar,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,one_mul,x,off_amount P Φ X hp]
      push_cast
      ring
  · rw [expanded,h,ite_eq_right (by decide),off_zero,ordinary_zero,shifted_one]
    simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,price,combine,zero_mul,
      independent P Φ (patch P.e D 1) X hp (patch P.e D 0)]
    push_cast
    ring

end
end QED.OrderNine.Campaign.Source.Reduction
end
