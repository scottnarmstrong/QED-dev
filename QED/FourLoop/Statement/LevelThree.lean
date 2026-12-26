/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelDomain

/-!
# Sixth-order counterterms for the four-loop problem

The source at the next order is evaluated at vanishing level two.
The self-energy value and slope, charge coefficient, and photon
coefficient are real numbers, at fixed cutoffs.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded
namespace QED.OrderNine
noncomputable section

open ChainProof.SetANestedAt

/-- This is the new analytic input at a regulator choice. -/
def Sources (P : Params) (D : Ct) (s a c b : ℝ) : Prop :=
  SelfData P (flavors P) (cleared D 2) 3 electron s a ∧
  ChargeData P (flavors P) (cleared D 2) 3 electron c ∧
  PhotonData P (flavors P) (cleared D 2) 3 b

def coeffs (P : Params) (s a c b : ℝ) : Coeffs Fields :=
  (fun _ => (-c/P.e^7, a/P.e^6, (s+a*P.m)/(P.e^6 * P.m)), -b/P.e^6)

/-- Zero level three for convenience. Only levels 0 through 3 can enter
the order-nine vertex. -/
def canonical (P : Params) (D : Ct) (s a c b : ℝ) : Ct :=
  cleared (replaceAt D 2 (coeffs P s a c b)) 3

theorem d₁_canonical (P : Params) (D : Ct) (s a c b : ℝ) (f : Fields) :
    (canonical P D s a c b).d₁ f 3 = 0 := rfl

variable {P : Params} {D E : Ct} {s a c b : ℝ}

def constantReadings (s a c b : ℝ) : Readings Fields :=
  ⟨fun _ => s,fun _ => a,fun _ => c,b⟩

theorem Sources.inputs (h : Sources P D s a c b) :
    Inputs P (flavors P) D leptonRep 2 (constantReadings s a c b) := by
  refine ⟨fun f hf => ?_,h.2.2⟩
  rw [rep_eq] at hf
  subst f
  exact ⟨h.1,h.2.1⟩

theorem solution_eq (P : Params) (s a c b : ℝ) :
    solution P (flavors P) leptonRep 2 (constantReadings s a c b) = coeffs P s a c b := by
  simp only [solution,constantReadings,rep_eq]
  rfl

theorem Sources.equations (h : Sources P D s a c b) (hp : Regulated P) (hd : lower P D)
    (z : Coeffs Fields) :
    through P (replaceAt D 2 z) ↔
      (∀ f, z.1 f = z.1 electron) ∧
      (P.e^6 * (z.1 electron).2.1 = a ∧
        P.e^6 * (z.1 electron).2.2 * P.m = s + a * P.m) ∧
      c + P.e^7 * (z.1 electron).1 = 0 ∧ P.e^6 * z.2 = -b := by
  have hh := Inputs.affine (k:=1) h.inputs hp.fixed hd z
  unfold through
  rw [hh]
  constructor
  · rintro ⟨hc,hf,hb⟩
    obtain ⟨hs,hv⟩ := hf electron rfl
    exact ⟨fun f => (hc f).trans (congrArg z.1 (rep_eq f)),hs,hv,hb⟩
  · rintro ⟨hc,hs,hv,hb⟩
    refine ⟨fun f => (hc f).trans (congrArg z.1 (rep_eq f).symm),fun f hf => ?_,hb⟩
    rw [rep_eq] at hf
    subst f
    exact ⟨hs,hv⟩

theorem Sources.solve (h : Sources P D s a c b) (hp : Regulated P) (hd : lower P D)
    (z : Coeffs Fields) :
    through P (replaceAt D 2 z) ↔ z = coeffs P s a c b := by
  rw [← solution_eq]
  exact Inputs.solve (k:=1) h.inputs hp.he hp.fixed GradedProof.RPi4.leptonRep_idem hd z

theorem Sources.renorm (h : Sources P D s a c b) (hp : Regulated P) (hd : lower P D) :
    through P (canonical P D s a c b) :=
  (isRenormalizedThrough_congr (below _ 3 0) P _ _).mpr ((h.solve hp hd _).mpr rfl)

theorem Regulated.sources (h : Regulated P) (hd : lower P D) (he : through P E) :
    ∃ s a c b, Sources P D s a c b := by
  obtain ⟨u,hu⟩ := recover (k:=1) he (h.agree hd he.lower)
  exact ⟨u.value electron,u.slope electron,u.charge electron,u.photon,
    (hu.1 electron rfl).1,(hu.1 electron rfl).2,hu.2⟩

theorem through_iff_sources (h : Regulated P) (hd : lower P D) :
    (∃ E, through P E) ↔ (∃ s a c b, Sources P D s a c b) := by
  constructor
  · rintro ⟨E,he⟩
    exact h.sources hd he
  · rintro ⟨s,a,c,b,hs⟩
    exact ⟨_,hs.renorm h hd⟩

theorem extension_three_iff (h : Regulated P) (hd : lower P D) :
    (∃! z : Coeffs Fields, through P (D.withLevel 2 z.1 z.2)) ↔
    (∃ s a c b, Sources P D s a c b) := by
  constructor
  · rintro ⟨z,hz,_⟩
    exact h.sources hd hz
  · rintro ⟨s,a,c,b,hs⟩
    exact ⟨_,(hs.solve h hd _).mpr rfl,fun z hz => (hs.solve h hd z).mp hz⟩

end
end QED.OrderNine
end
