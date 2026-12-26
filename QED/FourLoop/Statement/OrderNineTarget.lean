/-
Released under Apache 2.0.
The quantifiers follow QED/Frozen/ThreeLoop/VertexOrderSevenPauliLimit.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.OneLoop.IsFormFactorPair
public import QED.Algebra.Minkowski
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A proposed target for the order-nine proper vertex

No theorem asserting the value of the ninth-order vertex is assumed or
proved in this module. We prove that such a specification would pick
out a unique number, even without assuming uniqueness of counterterms.
-/

@[expose] public section

open QED.WickModel (Params IsOnePI)
namespace QED.OrderNine

abbrev Fields := Fin 3 ⊕ Fin 0 × Fin 3
abbrev Ct := Graded.Counterterms Fields
abbrev Momentum := Fin 4 → ℝ
abbrev Vertex := Fin 4 → Matrix (Fin 4) (Fin 4) ℂ

noncomputable def flavors (P : Params) :=
  Lepton.leptonFlavors P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)

def through (P : Params) (D : Ct) : Prop :=
  Graded.IsRenormalizedThrough P (flavors P) D Graded.leptonRep 3

def limit (P : Params) (D : Ct) (p' p : Momentum) (V : Vertex) : Prop :=
  Graded.IsFamilyVertexLimit P (flavors P) D (fun C _ => IsOnePI C) 9 p' p V

noncomputable def observable (P : Params) (F : ℂ × ℂ) :=
  256 * (Real.pi : ℂ)^8 * F.2 / (P.e : ℂ)^8

def test (P : Params) (p' p : Momentum) (V : Vertex) (G : ℂ → Prop) : Prop :=
  (∃ F, OneLoop.IsFormFactorPair P.e P.m p' p V F) ∧
    ∀ F, OneLoop.IsFormFactorPair P.e P.m p' p V F → G (observable P F)

def shell (m Q : ℝ) (p' p : Momentum) : Prop :=
  Minkowski.dot p' p' = -m^2 ∧ Minkowski.dot p p = -m^2 ∧
    0 < p' 0 ∧ 0 < p 0 ∧ 0 < Minkowski.dot (p'-p) (p'-p) ∧ Minkowski.dot (p'-p) (p'-p) < Q

def control (P : Params) (G : ℂ → Prop) : Prop :=
  (∃ D, through P D) ∧
    ∀ D, through P D → ∃ Q > 0, ∀ p' p, shell P.m Q p' p →
      (∃ V, limit P D p' p V) ∧ ∀ V, limit P D p' p V → test P p' p V G

def eventual (P : Params) (G : ℂ → Prop) : Prop :=
  ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P.m < M₁ → P.m < M₂ → RM < M₁ → RM < M₂ →
    1 + c₁ + c₂ = 0 → P.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
    ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
      control { P with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } G

/-- A radius budget is separate from the arbitrarily small regulator error. -/
def Window (A radius : ℝ) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    eventual P (fun z => ‖z - (A:ℂ)‖ < η + radius)

/-- The proposed exact coefficient statement. -/
def Target (A : ℝ) : Prop := Window A 0

theorem pair {m Q R : ℝ} (hm : 0 < m) (hQ : 0 < Q) (hR : 0 < R) :
    ∃ p' p, shell m Q p' p ∧ shell m R p' p := by
  let u := min Q R/2
  have hu : 0 < u := by unfold u; positivity
  have hl : u < Q := lt_of_lt_of_le (half_lt_self (lt_min hQ hR)) (min_le_left _ _)
  have hr : u < R := lt_of_lt_of_le (half_lt_self (lt_min hQ hR)) (min_le_right _ _)
  let t := Real.sqrt u / 2
  let E := Real.sqrt (m^2+t^2)
  have ht : t^2 = u/4 := by rw [show t = Real.sqrt u / 2 by rfl,div_pow,Real.sq_sqrt hu.le]; ring
  have he : 0 < E := by unfold E; positivity
  have he' : E^2 = m^2+t^2 := Real.sq_sqrt (by positivity)
  let v : Momentum := ![E,t,0,0]
  let w : Momentum := ![E,-t,0,0]
  have hv : Minkowski.dot v v = -m^2 := by rw [Minkowski.dot_eq]; simp [v]; nlinarith
  have hw : Minkowski.dot w w = -m^2 := by rw [Minkowski.dot_eq]; simp [w]; nlinarith
  have hd : Minkowski.dot (v-w) (v-w) = u := by rw [Minkowski.dot_eq]; simp [v,w]; nlinarith
  exact ⟨v,w,⟨hv,hw,he,he,hd.symm ▸ hu,hd.symm ▸ hl⟩,⟨hv,hw,he,he,hd.symm ▸ hu,hd.symm ▸ hr⟩⟩

theorem common {P : Params} (hm : 0 < P.m) {G H : ℂ → Prop}
    (hG : eventual P G) (hH : eventual P H) : ∃ z, G z ∧ H z := by
  obtain ⟨a,ha⟩ := hG
  obtain ⟨b,hb⟩ := hH
  obtain ⟨M,h⟩ := exists_gt (max P.m (max a b))
  have hM := lt_of_le_of_lt (le_max_left _ _) h
  obtain ⟨haM,hbM⟩ := max_lt_iff.mp (lt_of_le_of_lt (le_max_right _ _) h)
  have h0 := hm.trans hM
  let c := (P.m^2-4*M^2)/(3*M^2)
  let d := (M^2-P.m^2)/(3*M^2)
  have hc : 1+c+d = 0 := by unfold c d; field_simp; ring
  have hd : P.m^2+c*M^2+d*(2*M)^2 = 0 := by unfold c d; field_simp; ring
  obtain ⟨δ,hδ,R,hR⟩ := ha M (2*M) c d hM (by linarith) haM (by linarith) hc hd
  obtain ⟨δ',hδ',R',hR'⟩ := hb M (2*M) c d hM (by linarith) hbM (by linarith) hc hd
  obtain ⟨mγ,hγ,hγ'⟩ := exists_between (lt_min hδ hδ')
  obtain ⟨Λ,hΛ⟩ := exists_gt (max 0 (max R R'))
  obtain ⟨hΛ0,hΛ'⟩ := max_lt_iff.mp hΛ
  obtain ⟨⟨D,hD⟩,hx⟩ := hR mγ Λ hγ hΛ0 (lt_min_iff.mp hγ').1 (max_lt_iff.mp hΛ').1
  obtain ⟨_,hy⟩ := hR' mγ Λ hγ hΛ0 (lt_min_iff.mp hγ').2 (max_lt_iff.mp hΛ').2
  obtain ⟨Q,hQ,hp⟩ := hx D hD
  obtain ⟨Q',hQ',hp'⟩ := hy D hD
  obtain ⟨v,w,hvw,hvw'⟩ := pair hm hQ hQ'
  obtain ⟨⟨V,hV⟩,h₁⟩ := hp v w hvw
  obtain ⟨⟨F,hF⟩,h₂⟩ := h₁ V hV
  exact ⟨_,h₂ F hF,((hp' v w hvw').2 V hV).2 F hF⟩

def unit : Params := ⟨1,0,0,0,0,1,1,1,1,1,1,0,0⟩

theorem overlap {A B a b : ℝ} (h : Window A a) (g : Window B b) :
    dist A B ≤ a+b := by
  by_contra! hlt
  let η := (dist A B-(a+b))/3
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨z,hz,hz'⟩ := common (P := unit) one_pos (h unit one_ne_zero one_pos η hη)
    (g unit one_ne_zero one_pos η hη)
  have ht := dist_triangle (A:ℂ) z (B:ℂ)
  rw [dist_eq_norm (A:ℂ) (B:ℂ),← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm,
    dist_comm (A:ℂ),dist_eq_norm z _,dist_eq_norm z _] at ht
  dsimp [η] at hz hz'
  linarith

theorem unique {A B : ℝ} (h : Target A) (g : Target B) : A = B :=
  dist_le_zero.mp (by simpa using overlap h g)

end QED.OrderNine
end
