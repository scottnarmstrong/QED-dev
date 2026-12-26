/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarVanishing
public import QED.FourLoop.PowerCounting.OriginReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connecting each marked contraction to the fixed-regulator source value
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.OrderNine.Campaign.Source.Reduction.Lines

abbrev Input := Reduction.Row 0 2 6

def priceOf (P : Params) (D : Ct) (r : Input) :=
  source0 P D (photonArgs 0 2 2) r

def bill (P : Params) (D : Ct) (L : List Input) := (L.map (priceOf P D)).sum

def phase (t s : ℕ) : ℂ := (((-1:ℤ)^(s+1) : ℤ):ℂ) * RealForm.wick (t+1)

def Placed (B : Env t G d s) (r : Input) (w : Word t G) :=
  Represents r.2 B w ∧ 0 < w.length

theorem read_price (P : Params) (D : Ct) (r : Input) :
    priceOf P D r = (r.2.sign:ℂ) *
      Plane.entry P (cleared D 2) r.2.rep r.2.grad 0 0 0 active := by
  have hk : (![0,-(0:Vec)] : Fin 2 → Vec) = 0 := by
    funext i
    fin_cases i <;> simp
  have hu : (![2,2] : Fin 2 → Idx) = fun _ => 2 := by
    funext i
    fin_cases i <;> rfl
  simp only [priceOf,source0,photonArgs,hk,hu,Plane.entry,active]
  simp only [
    Subsingleton.elim (![] : Fin 0 → Vec) 0,Subsingleton.elim (![] : Fin 0 → Idx) 0]

theorem read_one (hp : Regulated P) (hd : OrderNine.lower P D) {r : Input} (h : Placed B r w) :
    Integrable (total P (cleared D 2) B w) ∧
    priceOf P D r = phase t s * ∫ x, total P (cleared D 2) B w x := by
  obtain ⟨⟨hn,hr,X,hx⟩,hl⟩ := h
  have he := hx.evaluation hl hp (.of_one r.2.irreducible (by decide))
    (lower_sources hd r.2.irreducible (r.2.degree.le.trans (by decide)) _)
    (r.2.counted.trans hn)
  have ht : expanded P (cleared D 2) 0 B w rotate = total P (cleared D 2) B w :=
    funext fun x => contracted _ _ _ _ _ hl
  rw [ht] at he
  exact ⟨he.1,by rw [read_price,hr,he.2,phase,mul_assoc]⟩

theorem read_all (hp : Regulated P) (hd : OrderNine.lower P D)
    {A : Words t G} {R : List Input} (h : List.Forall₂ (Placed B) R A) :
    Integrable (groupValue P (cleared D 2) B A) ∧
    bill P D R = phase t s * ∫ x, groupValue P (cleared D 2) B A x := by
  induction h with
  | nil =>
    refine ⟨integrable_zero _ _ _,?_⟩
    simp [bill,zero_group]
  | @cons r w R A h _ ih =>
    obtain ⟨ha,hb⟩ := read_one hp hd h
    refine ⟨ha.add ih.1,?_⟩
    have he : bill P D (r::R) = priceOf P D r + bill P D R := by
      simp [bill]
    simp only [he,cons_group,integral_add ha ih.1,hb,ih.2,mul_add]

theorem group_zero (hp : Regulated P) (hd : OrderNine.lower P D)
    {A : Words t G} {L : List (Words t G)} {R : List Input}
    (h : List.Forall₂ (Placed B) R A) (hs : Schedule A L) : bill P D R = 0 := by
  obtain ⟨hi,he⟩ := read_all hp hd h
  rw [he,vanishing hp (cleared_uniform hd _) hs hi,mul_zero]

theorem all_inputs (P : Params) (D : Ct) :
    Origin.block P D lightInputs = (1/I) * bill P D (mainRows Pi.table) := by
  have hx (r) (hr : r ∈ mainRows Pi.table) : r.2.serial ∈ lightInputs :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hr)
  rw [Origin.block,photonBlock,List.filter_eq_self.mpr (fun _ h => decide_eq_true (hx _ h))]
  rfl

end
end QED.PowerCounting.Polarization
end
