/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CubaturePatch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A universal finite grid with a power of the requested bit count many boxes
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MeasureTheory QFT.Slopes
namespace QFT.Cubature
noncomputable section

variable {n k r d e : ℕ} {x y : Point n} {g : Point n → ℝ} {f : Point n → ℂ}
variable {B a C : ℝ} {p q : Terms n}

def steps (d : ℕ) := 2*(d+1)
def length (d k m : ℕ) := steps d*(m*k)
def tick (d L j : ℕ) : ℝ := factor d ^ j / factor d ^ L
abbrev Cell (n d k m : ℕ) := Fin n → Fin (2 * length d k m)

theorem cell_count (n d k m : ℕ) : Fintype.card (Cell n d k m) = (4*(d+1)*k*m)^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,length,steps]
  congr 1
  ring

theorem doubles (d : ℕ) : 2 ≤ factor d ^ steps d := by
  have hw := width_pos d
  have hu : -2 ≤ 1 / width d := by linarith [one_div_pos.mpr hw]
  have h := one_add_mul_le_pow hu (steps d)
  rw [show (steps d : ℝ) = width d by simp [steps,width]] at h
  rw [mul_one_div,div_self hw.ne'] at h
  rw [factor]
  norm_num at h ⊢
  exact h

theorem high (d k m : ℕ) : (2:ℝ)^(m*k) ≤ factor d ^ length d k m := by
  rw [length,pow_mul (factor d)]
  exact pow_le_pow_left₀ (by norm_num) (doubles d) _

theorem fpos (d : ℕ) : 0 < factor d := lt_trans zero_lt_one (factor_gt d)
theorem tick_pos (d L j : ℕ) : 0 < tick d L j :=
  div_pos (pow_pos (fpos _) _) (pow_pos (fpos _) _)

theorem tick_mono (d L : ℕ) : Monotone (tick d L) := fun _ _ h =>
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (factor_gt _).le h) (pow_pos (fpos _) _).le

theorem tick_succ (d L j : ℕ) : tick d L (j+1) = factor d * tick d L j := by
  rw [tick,tick,pow_succ',mul_div_assoc]

theorem tick_zero (d k m : ℕ) : tick d (length d k m) 0 ≤ ((1/2:ℝ)^m)^k := by
  rw [tick,pow_zero,one_div,one_div,← pow_mul,inv_pow]
  exact (inv_le_inv₀ (pow_pos (fpos _) _) (by positivity)).mpr (high d k m)

theorem tick_end (d k m : ℕ) :
    (((1/2:ℝ)^m)⁻¹)^k ≤ tick d (length d k m) (2*length d k m) := by
  rw [tick,two_mul,pow_add,mul_div_cancel_right₀ _ (pow_pos (fpos d) _).ne',
    one_div,inv_pow (2:ℝ),inv_inv,← pow_mul]
  exact high d k m

theorem bracket (t : ℕ → ℝ) (u : ℝ) (hu : t 0 < u) (j : ℕ) (hv : u ≤ t j) :
    ∃ i : Fin j, t i.val < u ∧ u ≤ t (i.val+1) := by
  induction j with
  | zero => exact (hu.not_ge hv).elim
  | succ j ih =>
    by_cases h : u ≤ t j
    · obtain ⟨i,h₁,h₂⟩ := ih h
      exact ⟨i.castSucc,h₁,h₂⟩
    · exact ⟨Fin.last j,lt_of_not_ge h,hv⟩

variable {m : ℕ}

def tile (i : Cell n d k m) : Box n where
  lo a := tick d (length d k m) (i a).val
  hi a := tick d (length d k m) ((i a).val+1)
  pos _ := tick_pos ..
  order _ := tick_mono _ _ (Nat.le_succ _)

theorem covers (d : ℕ) (hx : x ∈ core n k ((1/2:ℝ)^m)) :
    ∃ i : Cell n d k m, x ∈ (tile i).region := by
  have hh (a : Fin n) :=
    bracket (tick d (length d k m)) (x a) ((tick_zero d k m).trans_lt (hx a).1) _
      ((hx a).2.trans (tick_end d k m))
  exact ⟨fun a => (hh a).choose,(Box.mem _).mpr fun a => (hh a).choose_spec⟩

theorem precedes {i j : Cell n d k m} (hi : x ∈ (tile i).region) (hj : x ∈ (tile j).region)
    (a : Fin n) : i a ≤ j a := by
  by_contra hn
  have he := tick_mono d (length d k m) (show (j a).val+1 ≤ (i a).val from lt_of_not_ge hn)
  exact (((Box.mem _).mp hi a).1).not_ge ((((Box.mem _).mp hj a).2).trans he)

theorem certificate (k m : ℕ) (hg : Denominator d g) :
    Certificate k d ((1/2:ℝ)^m) g (tile (n:=n) (d:=d) (k:=k) (m:=m))
      (fun i => raw d g (aug (tile i).hi)) (fun _ => m) where
  separate _ _ _ hi hj := funext fun a =>
    le_antisymm (precedes hi hj a) (precedes hj hi a)
  full _ := covers d
  scale _ := Box.valid hg fun _ => (tick_succ ..).le
  depth _ := le_rfl

end
end QFT.Cubature
end
