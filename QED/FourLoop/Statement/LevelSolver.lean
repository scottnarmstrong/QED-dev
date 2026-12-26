/-
Adapted from QED-dev, GradedProof by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A triangular counterterm solver for any additional level

At order n = k+2 the new counterterm level is k+1. Compute the three
limits at zero new coefficients. The formula below recovers the unique
extension through order n. No external-shell condition is imposed on a
regulator flavour that is not its own representative.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
namespace QED.Numerical.Level
noncomputable section

open ChainProof.SetANestedAt
variable {F : Type} [Fintype F] [DecidableEq F] {k : ℕ}
variable {P : Params} {Φ : Lepton.Flavors F} {D E : Counterterms F} {rep : F → F}

abbrev Coeffs (F : Type) := (F → ℝ × ℝ × ℝ) × ℝ

def atLevel (D : Counterterms F) (q : ℕ) : Coeffs F :=
  (fun f => (D.d₁ f q,D.d₂ f q,D.dm f q), D.d₃ q)

def replaceAt (D : Counterterms F) (q : ℕ) (x : Coeffs F) := D.withLevel q x.1 x.2

def cleared (D : Counterterms F) (q : ℕ) := replaceAt D q 0

omit [Fintype F] [DecidableEq F] in
theorem below (D : Counterterms F) (q : ℕ) (x : Coeffs F) : Agree (replaceAt D q x) D q :=
  ⟨fun _ _ h => by simp [replaceAt, Counterterms.withLevel, h.ne],
   fun _ h => by simp [replaceAt, Counterterms.withLevel, h.ne]⟩

omit [Fintype F] [DecidableEq F] in
theorem below_symm {q : ℕ} (h : Agree D E q) : Agree E D q :=
  ⟨fun f t ht => ⟨(h.1 f t ht).1.symm, (h.1 f t ht).2.1.symm, (h.1 f t ht).2.2.symm⟩,
   fun t ht => (h.2 t ht).symm⟩

omit [Fintype F] [DecidableEq F] in
theorem below_trans {B : Counterterms F} {q : ℕ} (h : Agree D E q) (g : Agree E B q) :
    Agree D B q :=
  ⟨fun f t ht => ⟨(h.1 f t ht).1.trans (g.1 f t ht).1,
    (h.1 f t ht).2.1.trans (g.1 f t ht).2.1, (h.1 f t ht).2.2.trans (g.1 f t ht).2.2⟩,
    fun t ht => (h.2 t ht).trans (g.2 t ht)⟩

omit [Fintype F] [DecidableEq F] in
theorem replace_read {q : ℕ} (h : Agree D E q) :
    Agree (replaceAt D q (atLevel E q)) E (q+1) := by
  constructor
  · intro f i hi
    by_cases hq : i = q
    · simp [replaceAt,atLevel, Counterterms.withLevel, hq]
    · exact (below_trans (below _ _ _) h).1 f i (by omega)
  · intro i hi
    by_cases hq : i = q
    · simp [replaceAt,atLevel, Counterterms.withLevel, hq]
    · exact (below_trans (below _ _ _) h).2 i (by omega)

theorem prev {r q : ℕ} (h : IsRenormalizedThrough P Φ D rep q) (hr : r ≤ q) :
    IsRenormalizedThrough P Φ D rep r :=
  ⟨fun f t ht => h.1 f t (ht.trans_le hr),fun j hj hj' => h.2 j hj (hj'.trans hr)⟩

structure Readings (F : Type) where
  value : F → ℝ
  slope : F → ℝ
  charge : F → ℝ
  photon : ℝ

/-- The three physical limits at the coefficients of the previous orders. -/
def Inputs (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (rep : F → F) (q : ℕ) (u : Readings F) : Prop :=
  (∀ f, rep f = f →
    SelfData P Φ (cleared D q) (q+1) f (u.value f) (u.slope f) ∧
    ChargeData P Φ (cleared D q) (q+1) f (u.charge f)) ∧
  PhotonData P Φ (cleared D q) (q+1) u.photon

def solution (P : Params) (Φ : Lepton.Flavors F) (rep : F → F)
    (q : ℕ) (u : Readings F) : Coeffs F :=
  (fun f => (-u.charge (rep f) / P.e^(2*(q+1)+1), u.slope (rep f) / P.e^(2*(q+1)),
    (u.value (rep f) + u.slope (rep f) * Φ.mass (rep f)) /
      (P.e^(2*(q+1)) * Φ.mass (rep f))), -u.photon / P.e^(2*(q+1)))

def Equations (P : Params) (Φ : Lepton.Flavors F) (rep : F → F)
    (q : ℕ) (u : Readings F) (z : Coeffs F) : Prop :=
  (∀ f, z.1 f = z.1 (rep f)) ∧
  (∀ f, rep f = f →
    (P.e^(2*(q+1)) * (z.1 f).2.1 = u.slope f ∧
      P.e^(2*(q+1)) * (z.1 f).2.2 * Φ.mass f = u.value f + u.slope f * Φ.mass f) ∧
      u.charge f + P.e^(2*(q+1)+1) * (z.1 f).1 = 0) ∧
  P.e^(2*(q+1)) * z.2 = -u.photon

variable {u : Readings F}

omit [Fintype F] [DecidableEq F] in
theorem equations_iff {q : ℕ} (he : P.e ≠ 0) (hm : ∀ f, rep f = f → 0 < Φ.mass f)
    (hr : ∀ f, rep (rep f) = rep f) (z : Coeffs F) :
    Equations P Φ rep q u z ↔ z = solution P Φ rep q u := by
  have he₀ : P.e^(2*(q+1)) ≠ 0 := pow_ne_zero _ he
  have he₁ : P.e^(2*(q+1)+1) ≠ 0 := pow_ne_zero _ he
  constructor
  · rintro ⟨hc,hf,hp⟩
    refine Prod.ext (funext fun f => ?_) ?_
    · rw [hc f]
      obtain ⟨⟨e1,e2⟩,e3⟩ := hf (rep f) (hr f)
      have hM := (hm _ (hr f)).ne'
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [solution] <;> field_simp <;> linarith
    · simp only [solution]
      field_simp
      linarith
  · rintro rfl
    refine ⟨fun f => by simp only [solution,hr],fun f hf => ?_,?_⟩
    · have hM := (hm f hf).ne'
      simp only [solution,hf]
      refine ⟨⟨by field_simp,by field_simp⟩,by field_simp; ring⟩
    · simp only [solution]
      field_simp

end
end QED.Numerical.Level
end
