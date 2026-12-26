/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripMap
public import QED.FourLoop.Roster.CampaignIntegrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusing one signed response with all the original integration obligations
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


open ChainPilot

abbrev OK (r : RepC N) (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) :=
  VertexReduction.Regular P (OrderNine.flavors P) D r.rep r.grad
    (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => a) (fun _ => b) (fun _ => μ)

structure Serves (z : Core) (f : Response) : Prop where
  evaluates : ∀ {P : Params} {D : Ct}, Mixed.PositiveData P D →
    ∀ (p' p : Momentum) (μ a b : Fin 4),
      OK z.row P D p' p μ a b ∧
      term P D p' p μ a b z.row = f P D p' p μ a b

def share (x : List ℕ) (f : Response) : Response :=
  fun P D p' p μ a b => scalar P.e D (OrderNine.flavors P).openLine x * f P D p' p μ a b

theorem reg_same {P : Params} {D : Ct} {p' p : Momentum} {μ a b : Fin 4}
    {z : Core} {r : RepC N} (hi : IsOnePI r.rep) (he : code r = z.key)
    (h : OK z.row P D p' p μ a b) : OK r P D p' p μ a b := by
  rcases z with ⟨m,s,hs⟩
  change code r = code s at he
  have hn := congrArg List.length he
  rw [code,code,signature,signature,List.length_map,List.length_map,
    full hi,full hs] at hn
  subst m
  obtain ⟨π,hκ,hc,hg⟩ := (identifies hs hi).mp he.symm
  unfold OK VertexReduction.Regular
  rw [hc,hg]
  exact jointEnergyFirstIntegrable_relabelK_graded (OrderNine.flavors P) P D
    π hκ hs s.grad (by simp) _ _ _ h

theorem reuse {E : Campaign.Entry N} {z : Core} {f : Response} (h : Serves z f)
    (hn : 4 ≤ N) (he : code (reduced E.row) = z.key) :
    Bridge E (share (labels E.row.grad) f) := by
  have hi : IsOnePI (reduced E.row).rep := (irreducible _).mpr E.irreducible
  constructor
  · intro P D hp p' p μ a b
    have ha := (h.evaluates hp p' p μ a b).1
    have hu : Constant (OrderNine.flavors P) D E.row.rep E.row.grad :=
      uniform (VertexReduction.common hp.ren) (by rw [E.degree]; omega) _
    have hx : OK (reduced E.row) P D p' p μ a b :=
      reg_same (r:=reduced E.row) (z:=z) hi he ha
    have hr : OK E.row P D p' p μ a b := (reduction P (OrderNine.flavors P) D
      (fun _ => a) (fun _ => b) (fun _ => μ) E.irreducible hu (by simp)
      (pOut:=fun _ => p') (pIn:=fun _ => p) (kIn:=fun _ => p'-p)).2 hx
    exact hr
  · intro P D hp p' p μ a b
    have hu : Constant (OrderNine.flavors P) D E.row.rep E.row.grad :=
      uniform (VertexReduction.common hp.ren) (by rw [E.degree]; omega) _
    rw [share,← (h.evaluates hp p' p μ a b).2,← same P D p' p μ a b hi z he,← labels_product]
    rw [Mixed.signed,term,reduced]
    simp only [sign,(reduction P _ D (fun _ => a) (fun _ => b) (fun _ => μ) E.irreducible hu
      (pOut:=fun _ => p') (pIn:=fun _ => p) (kIn:=fun _ => p'-p) (by simp)).1]
    ring

end
end QED.OrderNine.Campaign.Charge
end
