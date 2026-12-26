/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenWordLimit

/-!
# Polynomial realization of an affine spin numerator for arbitrary loop count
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

abbrev Moment (L : ℕ) := Fin L → Fin 4 → ℂ
abbrev PSpace (L : ℕ) := MvPolynomial (Fin L × Fin 4) ℂ

def Formal (d : ℕ) (f : Moment L → ℂ) : Prop :=
  ∃ P : PSpace L, P.totalDegree ≤ d ∧ ∀ z, MvPolynomial.eval (Function.uncurry z) P = f z

namespace Formal
open MvPolynomial
variable {d r : ℕ} {f g : Moment L → ℂ}

theorem const (c : ℂ) : Formal (L:=L) d (fun _ => c) :=
  ⟨C c,by simp,by simp⟩

theorem add (hf : Formal d f) (hg : Formal d g) : Formal d (fun z => f z + g z) := by
  obtain ⟨P,hp,ep⟩ := hf
  obtain ⟨Q,hq,eq⟩ := hg
  exact ⟨P+Q,(totalDegree_add ..).trans (max_le hp hq),by simp [ep,eq]⟩

theorem mul (hf : Formal d f) (hg : Formal r g) : Formal (d+r) (fun z => f z * g z) := by
  obtain ⟨P,hp,ep⟩ := hf
  obtain ⟨Q,hq,eq⟩ := hg
  exact ⟨P*Q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),by simp [ep,eq]⟩

theorem left (c : ℂ) (hf : Formal d f) : Formal d (fun z => c * f z) := by
  simpa only [zero_add] using (const (d:=0) c).mul hf

theorem right (hf : Formal d f) (c : ℂ) : Formal d (fun z => f z * c) :=
  hf.mul (const (d:=0) c)

theorem sum {ι : Type} [Fintype ι] {F : ι → Moment L → ℂ} (h : ∀ i, Formal d (F i)) :
    Formal d (fun z => ∑ i, F i z) := by
  choose P hp ep using h
  exact ⟨∑ i, P i,totalDegree_finsetSum_le fun i _ => hp i,fun z => by simp [ep]⟩

theorem coord {ι : Type} (S : ProjLines L ι) (i : ι) (μ : Fin 4) :
    Formal 1 (fun z => S.qx 0 0 z i μ) := by
  simp only [ProjLines.qx,zero_mul,add_zero]
  refine (sum fun k => left _ ?_).add (const _)
  exact ⟨X (k,μ),by simp,by simp⟩
end Formal

def FormalM (d : ℕ) (f : Moment L → Spin) : Prop :=
  ∀ i j, Formal d (fun z => f z i j)

namespace FormalM
variable {d r : ℕ} {f g : Moment L → Spin}

theorem const (M : Spin) : FormalM (L:=L) d (fun _ => M) := fun _ _ => Formal.const _

theorem mul (hf : FormalM d f) (hg : FormalM r g) : FormalM (d+r) (fun z => f z * g z) :=
  fun i j => Formal.sum fun k => (hf i k).mul (hg k j)

theorem slash {ι : Type} (S : ProjLines L ι) (i : ι) (x y : ℂ) :
    FormalM 1 (fun z => x • slashV (S.qx 0 0 z i) + y • 1) := by
  intro k l
  simp only [slashV,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  exact ((Formal.sum fun μ => (Formal.sum fun ν => (Formal.coord S i ν).left _).right _).left _).add
    (Formal.const _)

theorem ordered : ∀ (n : ℕ) {G : Moment L → Fin (n+1) → Spin} {E : Moment L → Fin n → Spin}
    {w : Fin (n+1) → ℕ} {v : Fin n → ℕ}, (∀ i, FormalM (w i) (fun z => G z i)) →
      (∀ i, FormalM (v i) (fun z => E z i)) →
      FormalM (∑ i, w i + ∑ i, v i) (fun z => lineProd n (G z) (E z))
  | 0, _, _, _, _, hg, _ => by simpa [lineProd] using hg 0
  | n+1, _, _, w, v, hg, he => by
    have h := ((ordered n (fun i => hg i.succ) (fun i => he i.succ)).mul (he 0)).mul (hg 0)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=v)]
    rw [show w 0 + ∑ i : Fin (n+1), w i.succ + (v 0 + ∑ i : Fin n, v i.succ) =
      ∑ i : Fin (n+1), w i.succ + ∑ i : Fin n, v i.succ + v 0 + w 0 by omega]
    exact h

end FormalM

end Shell

end
end QED.OpenCatalogue.Routing
end
