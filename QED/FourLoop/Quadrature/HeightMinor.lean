/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightFloor
public import QED.FourLoop.Quadrature.SlopeSymanzik
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative determinant estimates for integral loop rows
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
namespace QFT.Slopes
noncomputable section

variable {n L : ℕ}

section
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J] {c : ℝ}
variable {w : Point n → ι → ℝ}

def IntegralRows (B : Matrix ι J ℝ) := ∀ i j, ∃ z : ℤ, B i j = z

omit [Fintype ι] in
theorem IntegralRows.minor {B : Matrix ι J ℝ} (hb : IntegralRows B) (f : J → ι) :
    ∃ z : ℤ, (B.submatrix f id).det = z := by
  choose a ha using hb
  let D : Matrix J J ℤ := Matrix.of fun i j => a (f i) j
  have he : B.submatrix f id = (Int.castRingHom ℝ).mapMatrix D := by
    ext i j
    exact ha (f i) j
  exact ⟨D.det,by rw [he,← RingHom.map_det];rfl⟩

theorem multiplier {x : ℝ} (hx : 0 ≤ x) (hz : ∃ z : ℤ, x = z) :
    Floor 0 1 (fun _ : Point n => x) := by
  obtain ⟨z,rfl⟩ := hz
  rcases hx.eq_or_lt with h|h
  · rw [←h]
    exact Floor.zero _ _ one_pos
  · have hh : (1:ℝ) ≤ z := by
      have := (show (0:ℤ)<z by exact_mod_cast h)
      exact_mod_cast (show (1:ℤ) ≤ z by omega)
    exact (Floor.const h).restrict one_pos hh

theorem gram_floor (hw : ∀ i, Floor 1 c (fun x => w x i)) (hc : 0 < c)
    {B : Matrix ι J ℝ} (hb : IntegralRows B) :
    Floor (Fintype.card J) (c^(Fintype.card J)/(Fintype.card J).factorial)
      (fun x => (sdWeightedGram (w x) B B).det) := by
  apply Floor.unscale (by positivity)
  simp only [sd_factorial_det_weightedGram,mul_assoc,←pow_two]
  apply Floor.sum _ (by positivity)
  intro f _
  have hp := Floor.prod Finset.univ (fun j _ => hw (f j))
  rw [Finset.card_univ] at hp
  obtain ⟨z,hz⟩ := hb.minor f
  have hm := multiplier (n:=n) (sq_nonneg ((B.submatrix f id).det))
    ⟨z^2,by rw [hz];push_cast;rfl⟩
  simpa only [Nat.add_zero,mul_one] using hp.mul hm

theorem gap_floor (hw : ∀ i, Floor 1 c (fun x => w x i)) (hc : 0 < c)
    {B D : Matrix ι J ℝ} (hb : IntegralRows B) (hd : IntegralRows D)
    (h : ∀ f : J → ι, (D.submatrix f id).det ^ 2 ≤ (B.submatrix f id).det ^ 2) :
    Floor (Fintype.card J) (c^(Fintype.card J)/(Fintype.card J).factorial)
      (fun x => (sdWeightedGram (w x) B B).det - (sdWeightedGram (w x) D D).det) := by
  apply Floor.unscale (by positivity)
  simp only [mul_sub,sd_factorial_det_weightedGram,←Finset.sum_sub_distrib,mul_assoc,←pow_two]
  apply Floor.sum _ (by positivity)
  intro f _
  have hp := Floor.prod Finset.univ (fun j _ => hw (f j))
  rw [Finset.card_univ] at hp
  obtain ⟨u,hu⟩ := hb.minor f
  obtain ⟨v,hv⟩ := hd.minor f
  have hm := multiplier (n:=n) (sub_nonneg.mpr (h f))
    ⟨u^2-v^2,by rw [hu,hv];push_cast;rfl⟩
  exact (show Floor (Fintype.card J) (c^(Fintype.card J)) _ from
    (by simpa only [Nat.add_zero,mul_one] using hp.mul hm)).congr fun _ _ => mul_sub _ _ _

end

def baseU (L : ℕ) : ℝ := 1 / L.factorial
def baseShift (L : ℕ) : ℝ := (1/2)^(L+1)/(L+1).factorial

theorem u_floor (a : Rows n L) (ha : IntegralRows (Matrix.of a)) :
    Floor L (baseU L) (u a) := by
  have hp := gram_floor (w:=simplexPoint) Floor.coord one_pos ha
  rw [Fintype.card_fin,one_pow] at hp
  refine hp.congr ?_
  intro x _
  rw [u,symanzikU]
  apply congrArg Matrix.det
  ext j k
  simp only [sdWeightedGram,Matrix.of_apply,symanzikMatrix]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end QFT.Slopes
end
