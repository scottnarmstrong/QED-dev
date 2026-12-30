/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixReuse
public import QED.Build478.MatrixPacked

/-! # Link product targets to the stored reduced numerator rows -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open Polynomial
open QED.Algebra.RowCert (Pol2 py)
open QED.Algebra.RatCert.Replay (LimitRow)

noncomputable section

variable {w z : Nat} {A : Bank} {c : Bound} {x : Nat} {p : Pol2}

/-- A depth-one reading depends only on the h-constant coefficient. -/
theorem constant_read {p' : Pol2} (h : Reads ⟨w,z,1⟩ (c.code x) p)
    (he : p.coeff 0 = p'.coeff 0) : Reads ⟨w,z,1⟩ (c.code x) p' := by
  intro hq hc
  obtain ⟨u,hu,bu,eu⟩ := h hq hc
  refine ⟨u,?_,bu,eu⟩
  rw [py, X_pow_dvd_iff] at hu ⊢
  intro i hi
  have hi' : i = 0 := by change i < 1 at hi; omega
  subst i
  rw [coeff_sub, ← he, ← coeff_sub]
  exact hu 0 Nat.one_pos

/-- A cancelled factor is needed only at h = 0 in the final product position. -/
theorem reduced_read (h : Reads ⟨w,z,1⟩ (c.code x) p)
    {gap : Den} {u : Pol2} {k : Nat} {y : ℤ[X]}
    (hg : gap.pol A = py ^ k * u) (hy : p.coeff 0 = u.coeff 0 * y) :
    Reads ⟨w,z,1+k⟩ (c.code (x <<< (w*z*k))) (gap.pol A * Polynomial.C y) := by
  rw [hg, mul_assoc (py ^ k)]
  apply read_last
  apply constant_read h
  rw [hy, coeff_mul_C]

/-- Removing every dimension factor leaves the regular part of a denominator. -/
def Den.regularPart (D : Den) : Den := ⟨D.k, D.ids.filter (· != 20)⟩

theorem split_regular (A : Bank) (D : Den) :
    D.pol A = py ^ D.pole * (Den.regularPart D).pol A := by
  rcases D with ⟨k,ids⟩
  induction ids with
  | nil => simp [Den.pol, Den.pole, Den.regularPart]
  | cons i ids ih =>
    have hs (L : List Nat) :
        (Den.mk k (i :: L)).pol A = (A.f i).pol * (Den.mk k L).pol A := by

      simp only [Den.pol, List.map_cons, List.prod_cons]
      ac_rfl
    rw [hs ids, ih]
    by_cases hi : i = 20
    · subst i
      simp [Den.pole, Den.regularPart, A.dim, pow_succ', mul_assoc]
    · have hb : (i != 20) = true := bne_iff_ne.mpr hi
      simp only [Den.pole, Den.regularPart, List.count_cons, beq_iff_eq, hi, ite_false,
        Nat.add_zero, List.filter_cons, hb, ite_true]
      rw [hs]
      ac_rfl

/-- The target reading uses the actual numerator of the checked sparse row. -/
def targetCode (g : Grid) (A : Bank) (gap : Den) (Y : LimitRow) (k : Nat) : Code :=
  scale g A (Den.regularPart gap) ((MatrixCheck.packedNum Y 10 k).read g)

theorem read_target {A : Bank} {Y : LimitRow} {N k w n x : Nat} {c : Bound} {gap : Den}
    (hn : Y.n < 2^10) (hy : checkRowColumns N Y = true)
    (h : compare ⟨w,n,1⟩ c x (targetCode ⟨w,n,1⟩ A gap Y k) = true) :
    Reads ⟨w,n,1+gap.pole⟩ (c.code (x <<< (w*n*gap.pole)))
      (gap.pol A * C (Y.numerator k)) := by
  apply reduced_read (compare_sound (library.scale_reads A (Den.regularPart gap)
    (library.num_reads ⟨w,n,1⟩ (MatrixCheck.packedNum Y 10 k))) h) (split_regular A gap)
  change Polynomial.constantCoeff (_ * _) = _
  rw [map_mul]
  change _ * ((MatrixCheck.packedNum Y 10 k).pol).coeff 0 = _
  rw [MatrixCheck.packedNum_coeff hn hy]
  rfl

/-- A missing sparse entry has a zero target without a denominator scaling. -/
def hasLimit (Y : LimitRow) (k : Nat) : Bool :=
  let j := firstEntry Y k 10
  Nat.blt j Y.n && Y.column j == k

theorem missingLimit {Y : LimitRow} {N k : Nat} (hn : Y.n < 2^10)
    (hy : checkRowColumns N Y = true) (he : ¬hasLimit Y k = true) : Y.numerator k = 0 := by
  have hz : MatrixCheck.packedNum Y 10 k = MatrixCheck.zeroNum := by
    change ¬ ((Nat.blt (firstEntry Y k 10) Y.n &&
      Y.column (firstEntry Y k 10) == k) = true) at he
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at he
    simp only [MatrixCheck.packedNum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, he,
      ite_false]
  rw [← MatrixCheck.packedNum_coeff hn hy, hz, MatrixCheck.zeroNum_coeff]

def targetCheck (w n : Nat) (A : Bank) (gap : Den) (Y : LimitRow) (k : Nat)
    (c : Bound) (x : Nat) : Bool :=
  if hasLimit Y k then compare ⟨w,n,1⟩ c x (targetCode ⟨w,n,1⟩ A gap Y k)
  else x == 0

theorem read_target_fast {A : Bank} {Y : LimitRow} {N k w n x : Nat}
    {c : Bound} {gap : Den} (hn : Y.n < 2^10) (hy : checkRowColumns N Y = true)
    (h : targetCheck w n A gap Y k c x = true) :
    Reads ⟨w,n,1+gap.pole⟩ (c.code (x <<< (w*n*gap.pole)))
      (gap.pol A * C (Y.numerator k)) := by
  unfold targetCheck at h
  split at h
  · exact read_target hn hy h
  · rename_i he
    have hx : x = 0 := Nat.beq_eq.mp h
    have hy0 := missingLimit hn hy he
    rw [hx, hy0, Polynomial.C_0, mul_zero]
    intro _ _
    exact ⟨0,by simp, QED.Algebra.RatCert.Bd.zero _ _ _,by simp [Grid.eval, Bound.code]⟩

def gapCheck (w n : Nat) (A : Bank) (base : Den) (b : Bound) (x : Nat) : Bool :=
  let g : Grid := ⟨w,n,1⟩
  compare g b x (scale g A (Den.regularPart base) (Num.one.read g))

theorem gapReading {w n x : Nat} {A : Bank} {base : Den} {b : Bound}
    (h : gapCheck w n A base b x = true) :
    Reads ⟨w,n,1⟩ (b.code x) ((Den.regularPart base).pol A) := by
  have hr := compare_sound (library.scale_reads A (Den.regularPart base)
    (library.num_reads ⟨w,n,1⟩ Num.one)) h
  simpa only [Num.pol, mul_one] using hr

def targetFromGap (w n : Nat) (a : Code) (Y : LimitRow) (k : Nat)
    (c : Bound) (x : Nat) : Bool :=
  let g : Grid := ⟨w,n,1⟩
  if hasLimit Y k then compare g c x (Code.mul g a ((MatrixCheck.packedNum Y 10 k).read g))
  else x == 0

/-- The regular cofactor is read once for every target of the cut row on this grid. -/
theorem targetFromGap_sound {w n N k x : Nat} {A : Bank} {D : Den}
    {c : Bound} {a : Code} {Y : LimitRow} {u : Pol2}
    (hu : D.pol A = py ^ D.pole * u) (hr : Reads ⟨w,n,1⟩ a u)
    (hn : Y.n < 2^10) (hy : checkRowColumns N Y = true)
    (h : targetFromGap w n a Y k c x = true) :
    Reads ⟨w,n,1+D.pole⟩ (c.code (x <<< (w*n*D.pole))) (D.pol A * C (Y.numerator k)) := by
  unfold targetFromGap at h
  split at h
  · apply reduced_read (compare_sound
      (library.mul_reads hr (library.num_reads _ (MatrixCheck.packedNum Y 10 k))) h) hu
    change Polynomial.constantCoeff (_ * _) = _
    rw [map_mul]
    change _ * ((MatrixCheck.packedNum Y 10 k).pol).coeff 0 = _
    rw [MatrixCheck.packedNum_coeff hn hy]
    rfl
  · rename_i he
    have hx : x = 0 := Nat.beq_eq.mp h
    have hy0 := missingLimit hn hy he
    rw [hx, hy0, Polynomial.C_0, mul_zero]
    intro _ _
    exact ⟨0,by simp,QED.Algebra.RatCert.Bd.zero _ _ _,by simp [Grid.eval, Bound.code]⟩

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
