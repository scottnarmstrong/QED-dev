/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEven

/-!
# Finite Wick contractions with the denominator at rest
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetEFixed (EntryLim VertexFun)
variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)

variable (μ i j : Fin 4)

def term (y w : PairArgs) :=
  let B := sys O Q d side e
  kernelFn B.α B.M (atPair side e y) (atPair side e w) (P O Q U d side (w 0) (w 1) μ i j)

def held (y w : PairArgs) :=
  let B := sys O Q d side e
  panel B.α B.M (atPair side e y) (atPair side e w) (P O Q U d side (w 0) (w 1) μ i j)

def density (w : PairArgs) :=
  let B := sys O Q d side e
  contracted B.α B.M (atPair side e (base Q.m)) (atPair side e w)
    (P O Q U d side (w 0) (w 1) μ i j)

variable (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
  {b : Fin L → ℝ} (hb : Safe Q b)
include h ho hl hb

theorem hold (w : PairArgs) :
    (∀ᶠ y in 𝓝 (base Q.m), Integrable (term O Q U d side e μ i j y w) (domain t L)) ∧
    DifferentiableAt ℝ (fun y => held O Q U d side e μ i j y w) (base Q.m) := by
  obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
  let W := Motion.shifted O Q (row d) side (w 0) (w 1)
  let B := sys O Q d side e
  have hs := span O Q d side e ho
  exact panel_diff B.α B.M (atPair side e w) (P O Q U d side (w 0) (w 1) μ i j)
    (y₀:=base Q.m) (linear_offset side e) hs hc hv
    (eucl_majorant (sorted W e) (grows O Q U W e μ i j) (count O W e (h.power d O Q side ho hl)) hs hc)

theorem density_integral (w : PairArgs) :
    IntegrableOn (density O Q U d side e μ i j w) (simplexSet t) ∧
    held O Q U d side e μ i j (base Q.m) w =
      ∫ x in simplexSet t, density O Q U d side e μ i j w x := by
  obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
  let W := Motion.shifted O Q (row d) side (w 0) (w 1)
  let B := sys O Q d side e
  have hd := (grows O Q U W e μ i j).1
  exact contract_panel B.α B.M (atPair side e (base Q.m)) (atPair side e w)
    (P O Q U d side (w 0) (w 1) μ i j) (span O Q d side e ho)
    (fun x hx hu => hc.trans_le (hv x hx hu))
    ((Nat.add_le_add_right hd _).trans_lt (strict O e h hl))
    ((hold O Q U d side e μ i j h ho hl hb w).1.self_of_nhds)

theorem held_stationary (w : PairArgs) (a : Fin 3) :
    HasDerivAt (fun s => held O Q U d side e μ i j (path Q.m a s) w) 0 0 := by
  let B := sys O Q d side e
  exact held_deriv side e B.α B.M (atPair side e w) (P O Q U d side (w 0) (w 1) μ i j) Q.m a
    (hold O Q U d side e μ i j h ho hl hb w).2

end Shell

end
end QED.OpenCatalogue.Routing
end
