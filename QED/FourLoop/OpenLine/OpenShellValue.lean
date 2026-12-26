/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenGrows
public import QED.FourLoop.OpenLine.OpenLimit
public import QED.FourLoop.OpenLine.OpenPower
public import QED.ChainProof.SetEThreeCov

/-!
# All-transfer parametric representatives of the ordered entry limits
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetEFixed (EntryLim VertexFun)
open SetEThree (KernelInt integrable_kernel_of_majorant)
variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)
variable {ext : Line C → Fin 2 → ℤ}

def P (p' p : Vec) := polynomial O Q U (Motion.shifted O Q (row d) side p' p)
def value (p' p : Vec) (μ : Fin 4) : Spin :=
  let T := sys O Q d side e
  Matrix.of fun i j => pvL T.α (offset side e p' p) T.M (P O Q U d side p' p μ i j)

theorem real_eq (r : Route O ext side) (p' p : Vec) (μ i j : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (ℓ : Fin L → Vec) :
    let T := lines O Q d side e p' p
    loopParamEval (P O Q U d side p' p μ i j) ℓ * ∏ k, (lineDenom T.α T.q T.M ε k ℓ)⁻¹ =
      Motion.ordered O Q U (row d) ext ε ℓ p' p μ i j := by
  intro T
  let S := Motion.shifted O Q (row d) side p' p
  have hh := Motion.rational (ρ:=row d) Q U p' p r 0 ε 0 ℓ μ i j (Motion.nonzero S 0 ε 0 hε ℓ)
  simp only [zero_div,zero_smul,add_zero,sub_zero,Complex.ofReal_zero] at hh
  rw [hh,ProjLines.ratF]
  congr 1
  · exact evaluate O Q U S μ i j (fun i => cx (ℓ i))
  · simp only [real_den]
    exact e.prod_comp (fun k => (S.den 0 ε 0 (fun i => cx (ℓ i)) k)⁻¹)

def Pos (p' p : Vec) (c : ℝ) : Prop :=
  let T := sys O Q d side e
  ∀ x ∈ simplexSet t, symanzikU T.α (simplexPoint x) ≠ 0 →
    c ≤ symanzikV T.α (offset side e p' p) T.M (simplexPoint x)

theorem gap (h : Standard C) (ho : O.phot = d) {b : Fin L → ℝ} (hb : Safe Q b)
    {p' p : Vec} (hp : IsPairQ Q.m p' p) :
    ∃ c, 0 < c ∧ Pos O Q d side e p' p c := by
  obtain ⟨c,hc,hv⟩ := uniform O Q d side e h ho hb
  refine ⟨c,hc,fun x hx => ?_⟩
  have hz := simplexPoint_mem_stdSimplex hx
  exact hv p' p hp.1 hp.2.1 hp.2.2.2.2.le _ hz.1 hz.2

theorem kernel (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
    {p' p : Vec} {c : ℝ} (hc : 0 < c) (hv : Pos O Q d side e p' p c) (μ i j : Fin 4) :
    let T := sys O Q d side e
    KernelInt T.α (offset side e p' p) T.M (P O Q U d side p' p μ i j) := by
  let S := Motion.shifted O Q (row d) side p' p
  have hs := span O Q d side e ho
  exact integrable_kernel_of_majorant hs hc hv
    (eucl_majorant (sorted S e) (grows O Q U S e μ i j)
      (count O S e (h.power d O Q side ho hl)) hs hc)

theorem entry (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
    (r : Route O ext side) {p' p : Vec} {c : ℝ} (hc : 0 < c) (hv : Pos O Q d side e p' p c) :
    EntryLim (Motion.inputs O Q U (row d) ext) p' p (value O Q U d side e p' p) := by
  intro μ i j
  let S := Motion.shifted O Q (row d) side p' p
  have hs := span O Q d side e ho
  have hw := word_limit (sorted S e) (grows O Q U S e μ i j)
    (count O S e (h.power d O Q side ho hl)) (strict O e h hl) hs hc hv
  refine hw.2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact congrArg (jointEnergyFirstIntegral L) (funext (real_eq O Q U d side e r p' p μ i j ε hε))

end Shell

end
end QED.OpenCatalogue.Routing
end
