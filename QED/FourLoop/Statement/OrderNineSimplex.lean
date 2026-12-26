/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineOffset
public import QED.FourLoop.OpenLine.OpenSimplex
public import QED.FourLoop.Statement.OrderNineNumerical

/-!
# Only simplex integrals remain on the open electron line
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section


open OpenCatalogue OpenCatalogue.Routing
open QED.Integration.Feynman (simplexSet)
open MeasureTheory

theorem integrals_count : Fintype.card Grades.NonTree = 1511 := by
  have step (f : ℕ → ℕ) (ha : f 0 = 0) (hb : f 1 = 1)
      (hc : ∑ j ∈ Finset.range 10, f j = 1512) :
      (∑ j : Fin 8, f (j.val+1+1)) = 1511 := by
    rw [show 10 = 9+1 from rfl,Finset.sum_range_succ',show 9 = 8+1 from rfl,
      Finset.sum_range_succ',ha,hb,← Fin.sum_univ_eq_sum_range] at hc
    omega
  rw [Fintype.card_sigma]
  simp only [Grades.Item,Fintype.card_fin]
  exact step (fun j => (entries 9 j).length) (congrArg Prod.fst count0) (congrArg Prod.fst count1)
    OpenCatalogue.size.1

def integrand (P : Params) (D : Ct) := Grades.contribution P (flavors P) D
def integrals (P : Params) (D : Ct) := ∑ s : Grades.NonTree,
  ∫ x in simplexSet (Grades.dimension s), integrand P D s x

theorem simplex_formula {P : Params} (h : Regulated P) (D : Ct) :
    (∀ s : Grades.NonTree, Grades.dimension s ≤ 15 ∧ Grades.samples s ≤ 9 ∧
      IntegrableOn (integrand P D s) (simplexSet (Grades.dimension s))) ∧
    openValue P D = integrals P D := by
  refine ⟨fun s => ⟨(Grades.sizes s).1,(Grades.sizes s).2,?_⟩,?_⟩
  · exact Grades.integrable P (flavors P) D h.hm h.hγ h.hΛ s
  · exact Grades.formula P (flavors P) D h.hm h.hγ h.hΛ h.he

def Joined (B r : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, lower X D ∧ ∃ s a c b, Sources X D s a c b ∧
      let E := canonical X D s a c b
      At otherSector ((B:ℂ) - integrals X E) (η+r) X E

theorem joined_iff {B r : ℝ} : Joined B r ↔ Offset B r := by
  constructor <;> intro h P he hm η hη
  · apply Cutoffs.zip (regulated he hm) (h P he hm η hη)
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,hq⟩
    refine ⟨D,hd,s,a,c,b,hs,?_⟩
    simpa only [(simplex_formula hx _).2] using hq
  · apply Cutoffs.zip (regulated he hm) (h P he hm η hη)
    rintro X _ _ hx ⟨D,hd,s,a,c,b,hs,hq⟩
    refine ⟨D,hd,s,a,c,b,hs,?_⟩
    simpa only [(simplex_formula hx _).2] using hq

theorem window_iff_joined {A r : ℝ} : Window A r ↔ Joined (A-knownValue) r := by
  rw [joined_iff,window_iff_offset]

theorem joined_pass (ex : ∀ ε : ℝ, 0 < ε → ∃ a : ℚ, Joined a ε)
    (h : Joined (-1.9284479) 0.00000049) :
    Enclosed (-1.91224625) (-1.91224525) 0.000001 := by
  apply second_pass _ (offset_iff.mp (joined_iff.mp h))
  intro ε he
  obtain ⟨a,ha⟩ := ex ε he
  exact ⟨a,offset_iff.mp (joined_iff.mp ha)⟩

end
end QED.OrderNine
end
