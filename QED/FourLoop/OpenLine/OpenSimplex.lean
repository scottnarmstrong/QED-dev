/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSampleBudget

/-!
# A simplex-only formula for every nontree term of the open family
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound
open SetEFixed (VertexFun EntryLim)
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)

open QED.Integration.Feynman (simplexSet)

theorem all_layers :
    openLine P Φ D = fun ε => (1/I) • ∑ n : Fin 9, Grades.layer P Φ D n ε := by
  have hall : allInputs (Index.physical P Φ) = Grades.layer P Φ D 8 := by
    funext ε p' p μ
    ext i j
    rw [Grades.layer,Matrix.of_apply,bare_eq]
    rfl
  rw [family_formula,hall]
  funext ε
  have hz (f : ℕ → VertexFun) : (∑ n : Fin 9, f n) = (∑ n : Fin 8, f n) + f 8 := by
    rw [Fin.sum_univ_castSucc]
    rfl
  exact congrArg (fun V : VertexFun => (1/I) • V) (hz (fun n => Grades.layer P Φ D n ε)).symm

namespace Grades

def polyDensity (hn : 0 < n) (s : Item n) : (Fin (dim s) → ℝ) → ℂ :=
  let h := std s
  Shell.pauli (layout hn s) (Index.physical P Φ) (Levels.localParams P Φ D (item s).grad)
    h.numbering (h.side (layout hn s)) (indices hn s)

def simplexLayer (n : ℕ) : ℂ :=
  if hn : 0 < n then ∑ s : Item n, ∫ x in simplexSet (dim s), polyDensity P Φ D hn s x else 0

abbrev NonTree := Σ j : Fin 8, Item (j.val+1)

abbrev dimension (x : NonTree) := dim x.2
def samples (x : NonTree) := Shell.bound (layout (Nat.succ_pos _) x.2) + 1

def contribution (s : NonTree) (x : Fin (dimension s) → ℝ) :=
  normalized P.e (polyDensity P Φ D (Nat.succ_pos _) s.2 x)

def combined : ℂ :=
  ∑ s : NonTree, ∫ x in simplexSet (dimension s), contribution P Φ D s x

theorem sizes (s : NonTree) : dimension s ≤ 15 ∧ samples s ≤ 9 :=
  ⟨dim_le (Nat.succ_pos _) s.1.isLt _,Nat.succ_le_succ (deg_le (Nat.succ_pos _) _)⟩

variable (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

theorem physical (hn : 0 < n) (s : Item n) :
    IntegrableOn (polyDensity P Φ D hn s) (simplexSet (dim s)) ∧
    Soft (Φ.mass Φ.openLine) (onEntry P Φ D (item s).rep (item s).grad)
      (∫ x in simplexSet (dim s), polyDensity P Φ D hn s x) := by
  let h := std s
  let O := layout hn s
  let Q := Index.physical P Φ
  rw [h.motion P Φ D h.numbering O (item s).grad]
  exact Shell.physical O Q (Levels.localParams P Φ D (item s).grad) h.numbering _ (indices hn s)
    h (layout_phot hn s) (h.loop_pos hn) (tilt_safe Q hm hg hu _) (h.route O)

theorem layer_rule (n : ℕ) :
    Soft (Φ.mass Φ.openLine) (Grades.layer P Φ D n) (simplexLayer P Φ D n) := by
  by_cases hn : 0 < n
  · rw [layer_eq,simplexLayer,dite_eq_left hn]
    exact Soft.sum (Y:=fun s => onEntry P Φ D (item s).rep (item s).grad)
      fun s => (physical P Φ D hm hg hu hn s).2
  · simpa only [simplexLayer,subtotal,dite_eq_right hn] using layer_soft P Φ D hm hg hu n

theorem integrable (s : NonTree) :
    IntegrableOn (contribution P Φ D s) (simplexSet (dimension s)) :=
  ((((physical P Φ D hm hg hu (Nat.succ_pos _) s.2).1).const_mul (1/I)).const_mul unit4).div_const _

theorem formula (he : P.e ≠ 0) : result P Φ D = combined P Φ D := by
  have h : Soft (Φ.mass Φ.openLine) (openLine P Φ D)
      ((1/I) * ∑ n : Fin 9, simplexLayer P Φ D n) := by
    rw [all_layers]
    exact Soft.smul _ (Soft.sum (Y:=fun n : Fin 9 => Grades.layer P Φ D n)
      fun n => layer_rule P Φ D hm hg hu n)
  obtain ⟨v,⟨hv,hr⟩,-⟩ := projection P Φ D hm he hg hu
  rw [← hr,hv.unique h,Fin.sum_univ_succ,combined,Fintype.sum_sigma]
  simp only [Fin.val_zero,Fin.val_succ,simplexLayer,lt_self_iff_false,dite_false,
    Nat.succ_pos,dite_true,zero_add,dimension,contribution,normalized,unit4,
    Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  rw [integral_div,integral_const_mul,integral_const_mul]

end Grades

end
end QED.OpenCatalogue.Routing
end
