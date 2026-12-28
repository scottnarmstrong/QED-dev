/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceShareData
public import QED.FourLoop.SetFour.TraceColsLine
public import QED.FourLoop.SetFour.TraceColsMap
public import QED.FourLoop.SetFour.TraceSteps

/-!
# The data of the traces of group IV(b) belong to vectors

* `vecS`: the vector of a momentum, for five vectors `u` in place of the five momenta;
  `sum_vecS`, `pair_vecS`: its scalar products are those of `dotMom`;
* `isData_share`: **the data `shareData` belong to these vectors**, in the sense of `IsData`;
* `map_shareData`, `map_shareDot`, `base_startC`: the data, the scalar products and the start under
  a map of rings.
-/

@[expose] public section

open Finset

open QED.FourLoop.LoopB.Link QED.FourLoop.TraceModel

namespace QED.FourLoop.TraceBlade.Code

section Vectors

variable {R : Type*} [CommRing R] {D : ℕ} (u : Fin 5 → Fin D → R)

/-- The vector of the momentum `q`, for the vectors `u` of the five momenta. -/
def vecS (q : Mom) : Fin D → R := ∑ a, (q a : R) • u a

theorem vecS_zero : vecS u 0 = 0 := by simp [vecS]

theorem vecS_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (q : ι → Mom) :
    vecS u (∑ i ∈ s, c i • q i) = ∑ i ∈ s, (c i : R) • vecS u (q i) := by
  simp only [vecS, smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, sum_smul]
  exact sum_comm

/-- **The scalar product of two vectors** is the one of the momenta. -/
theorem sum_vecS (a b : Mom) :
    ∑ μ, vecS u a μ * vecS u b μ = dotMom (fun a b => ∑ μ, u a μ * u b μ) a b := by
  have h (μ : Fin D) : vecS u a μ * vecS u b μ =
      ∑ i, ∑ j, (a i : R) * (b j : R) * (u i μ * u j μ) := by
    simp only [vecS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm ..
  simp only [h, dotMom, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem pair_vecS (u : Fin 5 → Fin D → ℂ) (a b : Mom) :
    pair (vecS u) a b = dotMom (fun a b => ∑ μ, u a μ * u b μ) a b := sum_vecS u a b

/-- The vector with the right components belongs to the momentum. -/
theorem isVect_share {E : Fin 3} {c : List ℤ} {v : Mom} (h : ofCo E c = v) :
    IsVect (fun i => if h : i < 5 then vecS u (genS E ⟨i, h⟩) else 0)
      (vectS E (fun a b => ∑ μ, u a μ * u b μ) c v) (vecS u v) where
  comp := by
    rw [← h, ofCo, vecS_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (Fin.sum_univ_eq_sum_range
      (fun i => ((c.getD i 0 : ℤ) : R) • if h : i < 5 then vecS u (genS E ⟨i, h⟩) else 0) 5)
    rw [dite_eq_left i.is_lt]
  prod := by
    intro j hj
    simp only [vectS, dite_eq_left hj, sum_vecS]

theorem ofCo_unit : ∀ (E : Fin 3) (i : Fin 5),
    ofCo E ((List.range 5).map fun j => if j = i.val then 1 else 0) = genS E i := by
  decide +kernel

/-- **The data belong to the vectors.** -/
theorem isData_share (E : Fin 3) (M : R) (x : ℕ → R) :
    let G := fun a b => ∑ μ, u a μ * u b μ
    IsData (fun i => if h : i < 5 then vecS u (genS E ⟨i, h⟩) else 0)
      (fun z => vecS u (letterMom E z)) (fun i => vecS u (momS E i)) (shareDot E G)
      (shareData E (D : R) M G x) where
  dim := rfl
  basis := by
    intro i hi
    simp only [shareData, dite_eq_left hi]
    exact isVect_share u (ofCo_unit E ⟨i, hi⟩)
  k1 := isVect_share u (ofCo_letter E 1 (by decide))
  k3 := isVect_share u (ofCo_letter E 3 (by decide))
  pv := isVect_share u (ofCo_letter E 5 (by decide))
  line := fun i hi => isVect_share u (ofCo_line E i hi)
  prod := fun i _ z _ => (sum_vecS u (momS E i) (letterMom E z)).symm

end Vectors

/-! ### Maps of rings -/

section Maps

variable {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (E : Fin 3)
  (G : Fin 5 → Fin 5 → C)

theorem map_dotMom (v w : Mom) :
    φ (dotMom G v w) = dotMom (fun a b => φ (G a b)) v w := by
  simp only [dotMom, map_sum, map_mul, map_intCast]

theorem map_vectS (c : List ℤ) (v : Mom) :
    (vectS E G c v).base φ = vectS E (fun a b => φ (G a b)) c v := by
  refine congrArg (Vect.mk _) (funext fun j => ?_)
  simp only [vectS]
  split_ifs
  · exact map_dotMom φ G v _
  · exact map_zero φ

theorem map_shareDot (i z : ℕ) :
    φ (shareDot E G i z) = shareDot E (fun a b => φ (G a b)) i z := map_dotMom φ G _ _

theorem map_shareData (d M : C) (x : ℕ → C) : (shareData E d M G x).map φ =
    shareData E (φ d) (φ M) (fun a b => φ (G a b)) fun i => φ (x i) := by
  have h (i : ℕ) : (if h : i < 5 then vectS E G ((List.range 5).map fun j => if j = i then 1 else 0)
      (genS E ⟨i, h⟩) else ⟨0, 0⟩ : Vect C).base φ = if h : i < 5 then
        vectS E (fun a b => φ (G a b)) ((List.range 5).map fun j => if j = i then 1 else 0)
          (genS E ⟨i, h⟩) else ⟨0, 0⟩ := by
    split_ifs
    · exact map_vectS φ E G _ _
    · exact congrArg (Vect.mk _) (funext fun _ => map_zero φ)
  have h1 := map_vectS φ E G
  unfold Vect.base at h h1
  simp only [shareData, Data.map, h, h1]

theorem base_startC (S : Finset (Fin 27)) (r : Fin 27 → ℕ) (c : Fin 27 → C) :
    (startC S r c).base φ = startC S r fun w => φ (c w) := by
  have h : baseC φ (∑ w ∈ S, .single (r w) (.single 0 (4 * c w))) =
      ∑ w ∈ S, .single (r w) (.single 0 (4 * φ (c w))) := by
    rw [map_sum]
    exact sum_congr rfl fun w _ => by
      rw [baseC_single, baseS_single, map_mul, map_ofNat]
  exact congrArg₂ (fun a b => (⟨a, b, b, b⟩ : Quad C')) h (map_zero (baseC φ))

end Maps

end QED.FourLoop.TraceBlade.Code

end
