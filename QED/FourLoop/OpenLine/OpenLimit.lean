/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenRational

/-!
# Removal of the Feynman prescription in a full neighborhood of rest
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
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV slashV)
open QED.TwoLoop.Insertion (photonScalar)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Motion
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
  (ρ : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (side : Fin n → Bool)

open SetEFixed (VertexFun EntryLim)

def inputs (ε : ℝ) : VertexFun := fun p' p μ =>
  Matrix.of fun i j => jointEnergyFirstIntegral L fun ℓ => ordered O Q U ρ ext ε ℓ p' p μ i j

def limit (X : ℝ → VertexFun) : VertexFun := fun p' p μ =>
  Matrix.of fun i j => limUnder (𝓝[>] 0) (fun ε => X ε p' p μ i j)

theorem atRest : shifted O Q ρ side (restMomentum Q.m) (restMomentum Q.m) =
    projLines O Q ρ side := by simp [shifted,projLines]

variable {O Q ρ side ext} {b : Fin L → ℝ}
theorem near (hb : (projLines O Q ρ side).Gap b) :
    ∀ᶠ x : Vec × Vec in 𝓝 (restMomentum Q.m,restMomentum Q.m),
      (shifted O Q ρ side x.1 x.2).Gap b := by
  apply eventually_all.mpr
  intro i
  let f := fun x : Vec × Vec => (shifted O Q ρ side x.1 x.2).off b i ^ 2
  have hc : Continuous f := by
    rcases i with i|c
    · simp only [f,shifted,ProjLines.off,Sum.elim_inl]
      cases side i <;> simp <;> fun_prop
    · simp only [f,shifted,ProjLines.off,Sum.elim_inr]
      exact continuous_const
  have hi : f (restMomentum Q.m,restMomentum Q.m) < (projLines O Q ρ side).M i ^ 2 := by
    simpa only [f,atRest] using hb i
  exact (hc.tendsto _).eventually_lt_const hi

theorem entry (T : Route O ext side)
    (hd : (projLines O Q ρ side).PowerCount (projDeg κ O))
    (p' p : Vec) (hb : (shifted O Q ρ side p' p).Gap b) (μ i j : Lor) :
    let S := shifted O Q ρ side p' p
    let P := poly O Q U S 0 μ i j
    (Integrable fun ℓ => S.ratF 0 P 0 0 (shiftPt I b ℓ)) ∧
    Tendsto (fun ε => inputs O Q U ρ ext ε p' p μ i j) (𝓝[>] 0)
      (𝓝 (I ^ L * ∫ ℓ, S.ratF 0 P 0 0 (shiftPt I b ℓ))) := by
  intro S P
  have hd' : S.PowerCount (projDeg κ O) := hd
  have hn : S.Numer 0 P (projDeg κ O) := numer O Q U S 0 μ i j
  refine ⟨(ProjLines.hasDerivAt_ratF hn hd' hb).1,?_⟩
  have ht := (ProjLines.tendsto_ratF hn hd' hb).self_of_nhds
  rw [Complex.ofReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [inputs,Matrix.of_apply]
  congr 1
  funext ℓ
  simpa only [zero_div,zero_smul,add_zero,sub_zero,Complex.ofReal_zero] using
    (rational Q U p' p T 0 ε 0 ℓ μ i j (nonzero S 0 ε 0 hε ℓ)).symm

theorem removed (T : Route O ext side)
    (hd : (projLines O Q ρ side).PowerCount (projDeg κ O))
    (hb : (projLines O Q ρ side).Gap b) :
    ∀ᶠ x : Vec × Vec in 𝓝 (restMomentum Q.m,restMomentum Q.m),
      EntryLim (inputs O Q U ρ ext) x.1 x.2 (limit (inputs O Q U ρ ext) x.1 x.2) := by
  filter_upwards [near hb] with x hx μ i j
  obtain ⟨_,ht⟩ := entry U T hd x.1 x.2 hx μ i j
  rw [limit,Matrix.of_apply,ht.limUnder_eq]
  exact ht

end Motion

end
end QED.OpenCatalogue.Routing
end
