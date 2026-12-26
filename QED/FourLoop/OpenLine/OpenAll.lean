/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenGradeSum
public import QED.FourLoop.OpenLine.OpenEuclidean

/-!
# From the graded order-nine open family to the sum of its soft integrals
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

theorem Soft.add {m : ℝ} {X Y : ℝ → VertexFun} {x y : ℂ} (hx : Soft m X x) (hy : Soft m Y y) :
    Soft m (fun ε => X ε + Y ε) (x+y) := by
  have h (i : Fin 2) : Soft m (![X,Y] i) (![x,y] i) := by
    fin_cases i
    · exact hx
    · exact hy
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using Soft.sum h

def openLine (ε : ℝ) :
    VertexFun := Graded.familyVertex {P with ε:=ε} Φ D
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9

def counterterms := ∑ n : Fin 8, Grades.subtotal P Φ D n

theorem family_formula :
    openLine P Φ D = fun ε => (1/I) •
      ((∑ n : Fin 8, Grades.layer P Φ D n ε) + allInputs (Index.physical P Φ) ε) := by
  funext ε p' p μ
  ext i j
  simp only [openLine,in_parents,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
    Pi.add_apply,Matrix.add_apply,Finset.sum_apply,Matrix.sum_apply,Grades.layer,allInputs]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

def softValue :=
  let Q := Index.physical P Φ
  (1/I) * (counterterms P Φ D + linkProj Q.m (allAfter Q))

theorem open_soft (hm : 0 < Φ.mass Φ.openLine) (he : P.e ≠ 0) (hg : 0 < P.mγ) (hu : 0 < P.Λ) :
    Soft (Φ.mass Φ.openLine) (openLine P Φ D) (softValue P Φ D) := by
  let Q := Index.physical P Φ
  have hct : Soft (Φ.mass Φ.openLine) (fun ε => ∑ n : Fin 8, Grades.layer P Φ D n ε)
      (counterterms P Φ D) :=
    Soft.sum (Y:=fun n : Fin 8 => Grades.layer P Φ D n)
      fun n => Grades.layer_soft P Φ D hm hg hu n
  have hx := bare_parametric Q he hm hg hu
  have hb : Soft (Φ.mass Φ.openLine) (allInputs Q) (linkProj Q.m (allAfter Q)) :=
    ⟨allAfter Q,hx.1,hx.2.1,rfl⟩
  rw [family_formula]
  exact Soft.smul _ (hct.add hb)

def result :=
  let m := Φ.mass Φ.openLine
  normalized P.e (counterterms P Φ D) + allParametric (P.mγ/m) (P.Λ/m) / unit4

theorem projection (hm : 0 < Φ.mass Φ.openLine) (he : P.e ≠ 0) (hg : 0 < P.mγ)
    (hu : 0 < P.Λ) :
    ∃! v : ℂ, Soft (Φ.mass Φ.openLine) (openLine P Φ D) v ∧
      256 * (π:ℂ)^8 * v / (P.e:ℂ)^9 = result P Φ D := by
  let h := open_soft P Φ D hm he hg hu
  refine ⟨_,⟨h,?_⟩,fun _ hh => hh.1.unique h⟩
  let Q := Index.physical P Φ
  have hv : unit4 * normalized P.e (linkProj Q.m (allAfter Q)) =
      allParametric (P.mγ/Φ.mass Φ.openLine) (P.Λ/Φ.mass Φ.openLine) :=
    (bare_parametric Q he hm hg hu).2.2.2.2
  rw [result,← hv,mul_div_cancel_left₀ _ unit4_ne]
  simp only [normalized,softValue,unit4,mul_add,add_div,Q]


end
end QED.OpenCatalogue.Routing
end
