/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenVertex
public import QED.FourLoop.OpenLine.OpenCount6
public import QED.FourLoop.OpenLine.OpenCount7
public import QED.FourLoop.OpenLine.OpenCount8
public import QED.FourLoop.OpenLine.OpenCount9

/-!
# Counting the terms in the actual open graded vertex

The six columns are total, and the numbers with 1, 3, 5, 7, 9 photon
vertices. In this selection there are no photon counterterms. There are
two more half-edges per internal photon and one external half-edge.
-/

@[expose] public section
namespace QED.OpenCatalogue
open WickModel Complex

abbrev Record := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def report (rows : List Record) : Record :=
  rows.foldr (fun a b => (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,
    a.2.2.2.1+b.2.2.2.1,a.2.2.2.2.1+b.2.2.2.2.1,a.2.2.2.2.2+b.2.2.2.2.2))
    (0,0,0,0,0,0)

def census (K : ℕ) := report ((List.range (K+1)).map (tally K))

theorem census_nine : census 9 = (1512,1,49,294,650,518) := by
  have he : List.range (9+1) = [0,1,2,3,4,5,6,7,8,9] := by decide +kernel
  rw [census,he]
  simp only [List.map_cons,List.map_nil,count0,count1,count2,count3,count4,count5,
    count6,count7,count8,count9]
  rfl

theorem census_seven : census 7 = (122,1,17,54,50,0) := by decide +kernel

theorem first_count (K : ℕ) :
    (census K).1 = ∑ N ∈ Finset.range (K+1), (entries K N).length := by
  have he (l : List ℕ) :
      (report (l.map (tally K))).1 = (l.map fun N => (entries K N).length).sum := by
    induction l with
    | nil => rfl
    | cons n l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,← ih]
      rfl
  rw [census,he,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem size : (∑ N ∈ Finset.range 10, (entries 9 N).length) = 1512 ∧
    (entries 9 9).length = 518 :=
  ⟨(first_count 9).symm.trans (congrArg Prod.fst census_nine),congrArg Prod.fst count9⟩

/-- The 1,512-term expression before any regulators are removed. The original
counterterms are kept as arguments. Their partition is a later operation. -/
theorem order_nine (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range 10,
        ((entries 9 N).map fun R =>
          Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum :=
  vertex (by decide) P Φ D p' p μ

end QED.OpenCatalogue
end
