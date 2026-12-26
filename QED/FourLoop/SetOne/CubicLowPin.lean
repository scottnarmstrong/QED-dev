/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCRegKKQ.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCRegKKQ
public import QED.FourLoop.SetOne.CubicLowCov

/-!
# Pinched terms with arbitrary positive mass
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open QED.ChainProof
open Complex MeasureTheory Set
open QED.WickModel (Params)

open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.TwoLoop.ClassIntegrable (RefinedBoundMat)
open QED.Integration.TwoLoop (RefinedBound)
section Part

variable {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} {w : ℝ → ℂ} {x : ℝ}
  (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
  (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
  (ht : 0 < t) (hw : IntegrableOn w (Ioo 0 1)) (hx : x ∈ Ioo (0 : ℝ) 1)
include hm hγ hγΛ hp hp' hq ht hw hx

/-- **One scalar of the second step**: the pinched value of the term `(k_{d'}² + m²) N`, `N` the
chain with `1` at both ends and the lines `d`, `d'` deleted, is the doubly pinched value
`Q(i, d, d')`; the family has a dispersive limit. -/
theorem kkLimX_partPos {d d' : Fin 4} (hd : d ≠ d') (hok : QOk i d d') (μ a b : Fin 4) :
    KKVal w (kkPart i R p p' t d d' μ a b) ∧ kkLimX (kkPart i R p p' t d d' μ a b) x =
      kkQ i R p p' t d d' μ a b x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hok
  obtain ⟨s₈, s₉, s₇, sf⟩ := q_shape d d' hd
  set K := (Finset.univ.erase d).erase d'
  set G : (Fin 2 → Fin 4 → ℝ) → ℂ := fun ℓ => kNi i R p p' .one .one K μ ℓ a b
  have hK := card_erase_erase_le d d' hd
  have hP : IsLoopPoly 2 4 G :=
    isLoopPolyMat_kNum _ _ _ _ _ _ _ _ _ μ (by simpa [kSlotD] using hK.trans (by norm_num)) a b
  have hB : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ))
      (kSet .one .one K) 4 G :=
    refinedBoundMat_kNum _ _ _ _ _ _ _ _ _ μ (by simp [kSlotS])
      (by simpa [kSlotD] using hK.trans (by norm_num)) a b
  have hP2 : IsLoopPoly 2 4 fun ℓ => G ℓ * elemSq (repBClass i) (repBSlot i) p p' ℓ :=
    (isLoopPolyMat_kNum_one_one _ _ _ _ _ _ μ hK a b).mul (isLoopPoly_elemSq _ _ p p')
  have hB2 : RefinedBound (unitMMatrix (repBClass i) (repBSlot i) (![1, 1] : Fin 2 → ℝ))
      (kSet .one .one K ∪ {8, 9}) 4 fun ℓ => G ℓ * elemSq (repBClass i) (repBSlot i) p p' ℓ :=
    (refinedBoundMat_kNum_one_one _ _ _ _ _ _ μ hK a b).mul (refinedBound_elemSq _ _ p p')
      (by
        refine Finset.disjoint_left.2 fun q hq hq' => ?_
        simp only [kSet, kSlotS, Finset.union_empty, Finset.mem_image] at hq
        obtain ⟨j, -, rfl⟩ := hq
        revert hq'
        revert j
        decide)
  have vQ := kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw le_rfl h₁ hP2 hB2
  have v₈ := kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw le_rfl h₂ hP hB
  have v₈' := kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw le_rfl h₃ hP hB
  have v₉ := kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) h₄ hP hB
  have hS := (v₈.add (v₈'.const_mul (-1))).add (v₉.const_mul (-((R.Λ ^ 2 : ℝ) : ℂ)))
  have hR := hS.coef (fun ε => (ε : ℂ) * I) tendsto_ofReal_mul_I (A := 1)
    fun ε hε hε1 => by simpa [abs_of_pos hε] using hε1
  have key : ∀ ε : ℝ, 0 < ε → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ ℓ,
      kkT i R p p' t (qι d d') (fun ℓ => G ℓ * elemSq (repBClass i) (repBSlot i) p p' ℓ) ε x ℓ +
        (ε : ℂ) * I * (kkT i R p p' t (pinι₈ d) G ε x ℓ + -1 * kkT i R p p' t (qι d d') G ε x ℓ +
          -((R.Λ ^ 2 : ℝ) : ℂ) * kkT i R p p' t (pinι₉ d) G ε x ℓ) =
      kkT i R p p' t (pinι₈ d) (fun ℓ => kSc (repBClass i) (repBSlot i) R.m p p' ℓ d' * G ℓ)
          ε x ℓ -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkT i R p p' t (pinι₉ d)
          (fun ℓ => kSc (repBClass i) (repBSlot i) R.m p p' ℓ d' * G ℓ) ε x ℓ :=
    fun ε hε x _ ℓ => by
      have e₁ := kkT_scalar (i := i) (R := R) (p := p) (p' := p') (t := t) (pinι₈ d)
        (qPos₈ d d') G hε.ne' x ℓ
      have e₂ := kkT_scalar (i := i) (R := R) (p := p) (p' := p') (t := t) (pinι₉ d)
        (qPos d d') G hε.ne' x ℓ
      have e₃ := kkT_scalar (i := i) (R := R) (p := p) (p' := p') (t := t) (qι d d') 7 G
        hε.ne' x ℓ
      have e₄ := kkT_sq (i := i) (R := R) (p := p) (p' := p') (t := t) (qι d d') 7 s₇ G ε x ℓ
      rw [s₈] at e₁
      rw [s₉] at e₂
      change _ = kkT i R p p' t (qι d d') G ε x ℓ + _ at e₂
      rw [sf] at e₁
      have e₅ : (fun ℓ => kSc (repBClass i) (repBSlot i) R.m p p' ℓ d' * G ℓ) =
          fun ℓ => G ℓ * kkA i R p p' (eIdx d') ℓ := funext fun ℓ => by rw [kSc_eq_kkA, mul_comm]
      rw [e₅, e₁, e₂, e₄, e₃]
      ring
  refine ⟨(vQ.add hR).congr key, ?_⟩
  unfold kkPart
  rw [← KKVal.limX_congr key hx, KKVal.limX_add vQ hR hx,
    KKVal.limX_coef _ tendsto_ofReal_mul_I hS hx, zero_mul, add_zero]
  rfl

end Part
section Pin

variable {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t : ℝ} {w : ℝ → ℂ} {x : ℝ}
  (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
  (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
  (ht : 0 < t) (hw : IntegrableOn w (Ioo 0 1)) (hx : x ∈ Ioo (0 : ℝ) 1)
include hm hγ hγΛ hp hp' hq ht hw hx

/-- **The value of the family `kkPinF`** with dispersive limits of its two terms. -/
theorem kkVal_pinFPos {d : Fin 4} {Y : KSlot} (hY : kSlotD Y ≤ 1)
    (h₈ : KKOk i (pinι₈ d) (kSet .one Y (Finset.univ.erase d)))
    (h₉ : KKOk i (pinι₉ d) (kSet .one Y (Finset.univ.erase d))) (μ a b : Fin 4) :
    KKVal w (kkPinF i R p p' t d Y μ a b) ∧ kkLimX (kkPinF i R p p' t d Y μ a b) x =
      kkLimX (kkT i R p p' t (pinι₈ d)
          fun ℓ => kNi i R p p' .one Y (Finset.univ.erase d) μ ℓ a b) x -
        ((R.Λ ^ 2 : ℝ) : ℂ) * kkLimX (kkT i R p p' t (pinι₉ d)
          fun ℓ => kNi i R p p' .one Y (Finset.univ.erase d) μ ℓ a b) x := by
  have hd : kSlotD .one + kSlotD Y + (Finset.univ.erase d).card ≤ 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    show 0 + kSlotD Y + (4 - 1) ≤ 4
    omega
  have hS : Disjoint (kSlotS .one) (kSlotS Y) := by simp [kSlotS]
  have hP := isLoopPolyMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .one Y
    (Finset.univ.erase d) μ hd a b
  have hB := refinedBoundMat_kNum (kPermD i) (repBClass i) (repBSlot i) R.m p p' .one Y
    (Finset.univ.erase d) μ hS hd a b
  have v₈ := kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw le_rfl h₈ hP hB
  have v₉ := kkVal_kkTPos hm hγ hγΛ hp hp' hq ht hw (by norm_num) h₉ hP hB
  refine ⟨v₈.add (v₉.const_mul _), ?_⟩
  unfold kkPinF
  rw [KKVal.limX_add v₈ (v₉.const_mul _) hx, KKVal.limX_const_mul _ v₉ hx]
  ring

/-- **A pinched value at an internal other end** `kOthD i = j + 1`:
`P(i, d) = σ (Q(i, d, j + 1) - Q(i, d, j))`. -/
theorem kkPin_eq_intPos {d : Fin 4} (j : Fin 3) (hj : kOthD i = j.succ.castSucc)
    (h₁ : j.succ ≠ d) (h₂ : j.castSucc ≠ d) (hok : POk i d) (hq₁ : QOk i d j.succ)
    (hq₂ : QOk i d j.castSucc) (μ a b : Fin 4) :
    kkPin i R p p' t d μ a b x = ((kSgnO i : ℤ) : ℂ) *
      (kkQ i R p p' t d j.succ μ a b x - kkQ i R p p' t d j.castSucc μ a b x) := by
  obtain ⟨-, e⟩ := kkVal_pinFPos hm hγ hγΛ hp hp' hq ht hw hx (by simp [kSlotD]) hok.1 hok.2 μ a b
  obtain ⟨u₁, l₁⟩ := kkLimX_partPos hm hγ hγΛ hp hp' hq ht hw hx h₁.symm hq₁ μ a b
  obtain ⟨u₂, l₂⟩ := kkLimX_partPos hm hγ hγΛ hp hp' hq ht hw hx h₂.symm hq₂ μ a b
  rw [kkPin, ← e, KKVal.limX_congr (H₁ := fun ε x ℓ => ((kSgnO i : ℤ) : ℂ) *
      (kkPart i R p p' t d j.succ μ a b ε x ℓ + -1 * kkPart i R p p' t d j.castSucc μ a b ε x ℓ))
      (fun ε _ x _ ℓ => ?_) hx,
    KKVal.limX_const_mul _ (u₁.add (u₂.const_mul (-1))) hx,
    KKVal.limX_add u₁ (u₂.const_mul _) hx, KKVal.limX_const_mul _ u₂ hx, l₁, l₂]
  · ring
  have hN := congrFun (congrFun (kNi_pin_ward_int i p p' ℓ R d μ j hj h₁ h₂) a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hN
  simp only [kkPinF, kkPart, kkT, hN]
  ring

/-- **A pinched value at the outgoing other end** `kOthD i = 4`:
`P(i, d) = σ (E(i, d) - Q(i, d, 3))`, `E` the end term with `2m - A(p')`. -/
theorem kkPin_eq_outPos {d : Fin 4} (hO : kOthD i = 4) (h₃ : (3 : Fin 4) ≠ d) (hok : POk i d)
    (he : EOk i d .out) (hq₃ : QOk i d 3) (μ a b : Fin 4) :
    kkPin i R p p' t d μ a b x = ((kSgnO i : ℤ) : ℂ) *
      (kkEnd i R p p' t d .out μ a b x - kkQ i R p p' t d 3 μ a b x) := by
  obtain ⟨-, e⟩ := kkVal_pinFPos hm hγ hγΛ hp hp' hq ht hw hx (by simp [kSlotD]) hok.1 hok.2 μ a b
  obtain ⟨o, eo⟩ := kkVal_pinFPos hm hγ hγΛ hp hp' hq ht hw hx (by simp [kSlotD]) he.1 he.2 μ a b
  obtain ⟨u₃, l₃⟩ := kkLimX_partPos hm hγ hγΛ hp hp' hq ht hw hx h₃.symm hq₃ μ a b
  rw [kkPin, ← e, kkEnd, ← eo, KKVal.limX_congr (H₁ := fun ε x ℓ => ((kSgnO i : ℤ) : ℂ) *
      (kkPinF i R p p' t d .out μ a b ε x ℓ + -1 * kkPart i R p p' t d 3 μ a b ε x ℓ))
      (fun ε _ x _ ℓ => ?_) hx,
    KKVal.limX_const_mul _ (o.add (u₃.const_mul (-1))) hx,
    KKVal.limX_add o (u₃.const_mul _) hx, KKVal.limX_const_mul _ u₃ hx, l₃]
  · ring
  have hN := congrFun (congrFun (kNi_pin_ward_out i p p' ℓ R d μ hO h₃) a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hN
  simp only [kkPinF, kkPart, kkT, hN]
  ring

/-- **A pinched value at the incoming other end** `kOthD i = 0`:
`P(i, d) = σ (E(i, d) + Q(i, d, 0))`, `E` the end term with `A(p) - 2m`. -/
theorem kkPin_eq_inPos {d : Fin 4} (hO : kOthD i = 0) (h₀ : (0 : Fin 4) ≠ d) (hok : POk i d)
    (he : EOk i d .inn) (hq₀ : QOk i d 0) (μ a b : Fin 4) :
    kkPin i R p p' t d μ a b x = ((kSgnO i : ℤ) : ℂ) *
      (kkEnd i R p p' t d .inn μ a b x + kkQ i R p p' t d 0 μ a b x) := by
  obtain ⟨-, e⟩ := kkVal_pinFPos hm hγ hγΛ hp hp' hq ht hw hx (by simp [kSlotD]) hok.1 hok.2 μ a b
  obtain ⟨o, eo⟩ := kkVal_pinFPos hm hγ hγΛ hp hp' hq ht hw hx (by simp [kSlotD]) he.1 he.2 μ a b
  obtain ⟨u₀, l₀⟩ := kkLimX_partPos hm hγ hγΛ hp hp' hq ht hw hx h₀.symm hq₀ μ a b
  rw [kkPin, ← e, kkEnd, ← eo, KKVal.limX_congr (H₁ := fun ε x ℓ => ((kSgnO i : ℤ) : ℂ) *
      (kkPinF i R p p' t d .inn μ a b ε x ℓ + kkPart i R p p' t d 0 μ a b ε x ℓ))
      (fun ε _ x _ ℓ => ?_) hx,
    KKVal.limX_const_mul _ (o.add u₀) hx, KKVal.limX_add o u₀ hx, l₀]
  have hN := congrFun (congrFun (kNi_pin_ward_in i p p' ℓ R d μ hO h₀) a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hN
  simp only [kkPinF, kkPart, kkT, hN]
  ring

end Pin

end QED.ChainPilot.Cubic.Long
end
