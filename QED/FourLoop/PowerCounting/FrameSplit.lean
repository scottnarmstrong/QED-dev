/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameLegs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributing label sums and products over all line endpoints
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

namespace Split

variable {E U V : Type} {a : E → V} {f : U → V}

def position (H : Split a f) : E ⊕ U ≃ V :=
  Equiv.ofBijective (Sum.elim a f) (by
    constructor
    · rintro (i|x) (j|y) h
      · exact congrArg Sum.inl (H.outer h)
      · exact (H.disj i y h).elim
      · exact (H.disj j x h.symm).elim
      · exact congrArg Sum.inr (H.inj h)
    · intro v
      rcases H.all v with ⟨i,h⟩|⟨u,h⟩
      · exact ⟨.inl i,h⟩
      · exact ⟨.inr u,h⟩)

theorem prod [Fintype E] [Fintype U] [Fintype V] (H : Split a f) (g : V → ℂ) :
    (∏ v, g v) = (∏ i, g (a i)) * ∏ u, g (f u) := by
  rw [← H.position.prod_comp g,Fintype.prod_sum_type]
  rfl

theorem extend (H : Split a f) (i : E → Idx) (g : U → Idx) :
    ∃ w : V → Idx, (fun j => w (a j)) = i ∧ ∀ u, w (f u) = g u := by
  let p := Sum.elim i g
  have hv (x) := congrArg p (H.position.symm_apply_apply x)
  exact ⟨fun v => p (H.position.symm v),funext fun j => hv (.inl j),fun u => hv (.inr u)⟩

theorem ext (H : Split a f) {x y : V → Idx} (ha : (fun j => x (a j)) = (fun j => y (a j)))
    (hf : ∀ u, x (f u) = y (f u)) : x = y := by
  funext v
  rcases H.all v with ⟨i,rfl⟩|⟨u,rfl⟩
  · exact congrFun ha i
  · exact hf u
end Split

abbrev Pins (nf na : ℕ) := (Fin nf → Idx) × (Fin nf → Idx) × (Fin na → Idx)
abbrev Pair := Idx × Idx
abbrev LabelsAt (C : Contraction nf na κ) :=
  Pins nf na × (FermionLine C → Pair) × (PhotonLine C → Pair)

variable (H : Legs C)

def pins (x : Index κ) : Pins nf na := (fun i => x.1 (H.a i),fun i => x.2.1 (H.b i),fun i => x.2.2 (H.c i))
def spinPorts (x : Index κ) (f : FermionLine C) : Pair := (x.2.1 f.1,x.1 f.tail)
def lightPorts (x : Index κ) (g : PhotonLine C) : Pair := (x.2.2 g.1,x.2.2 g.head)

def project (x : Index κ) : LabelsAt C := (pins H x,spinPorts x,lightPorts x)

theorem project_bijective : Function.Bijective (project H) := by
  constructor
  · intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ f := congrFun (congrArg (fun z => z.2.1) h) f
    have h₃ g := congrFun (congrArg (fun z => z.2.2) h) g
    refine Prod.ext ((left_split H).ext (congrArg Prod.fst h₁)
      (fun f => congrArg Prod.snd (h₂ f))) (Prod.ext ((right_split H).ext
      (congrArg (fun z => z.2.1) h₁) (fun f => congrArg Prod.fst (h₂ f))) ?_)
    refine (light_split H).ext (congrArg (fun z : Pins nf na => z.2.2) h₁) ?_
    rintro (g|g)
    · exact congrArg Prod.snd (h₃ g)
    · exact congrArg Prod.fst (h₃ g)
  · rintro ⟨⟨i,j,k⟩,s,l⟩
    obtain ⟨a,ha,ha'⟩ := (left_split H).extend i (fun f => (s f).2)
    obtain ⟨b,hb,hb'⟩ := (right_split H).extend j (fun f => (s f).1)
    obtain ⟨c,hc,hc'⟩ := (light_split H).extend k
      (Sum.elim (fun g => (l g).2) (fun g => (l g).1))
    exact ⟨(a,b,c),Prod.ext (Prod.ext ha (Prod.ext hb hc)) (Prod.ext
      (funext fun f => Prod.ext (hb' f) (ha' f))
      (funext fun g => Prod.ext (hc' (.inr g)) (hc' (.inl g))))⟩

def byEndpoints : Index κ ≃ LabelsAt C := Equiv.ofBijective _ (project_bijective H)

end
end QED.PowerCounting.Frame
end
