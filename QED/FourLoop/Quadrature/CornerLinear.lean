/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerMatchA1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A zero at the high endpoint in the vertex chart
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section
open QED.Polylog

theorem vanish_hi {x : ℝ} (hx : x ∈ J) : |source .highLi x| ≤ 11*x := by
  let f (t : ℝ) := Li₂ (t/2-1) + π^2/12
  let g (t : ℝ) := log (2-t/2)/(2-t)
  have hf : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.add _ continuousOn_const
    apply continuousOn_Li₂.comp (f:=fun t => t/2-1) (by fun_prop)
    intro t ht
    constructor <;> dsimp <;> linarith [ht.1,ht.2]
  have hg : ∀ s ∈ J, HasDerivAt f (g s) s := by
    intro s hs
    have hs' : s/2-1 < 0 := by linarith [hs.2]
    have hv : |s/2-1| < 1 := by rw [abs_of_neg hs']; linarith [hs.1]
    have hd := ((hasDerivAt_Li₂ hv hs'.ne).comp s
      (((hasDerivAt_id' s).div_const 2).sub_const 1)).add_const (π^2/12)
    convert hd using 1
    · rfl
    unfold g
    rw [show 1-(s/2-1)=2-s/2 by ring]
    have hp : 0 < 2-s := by linarith [hs.2]
    rw [div_mul_eq_mul_div,div_eq_div_iff hp.ne' hs'.ne]
    ring
  have hsub : Icc (0:ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hx.2.le
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g hx.1 (hf.mono hsub)
    (fun _ ht => hg _ ⟨ht.1,ht.2.trans hx.2⟩)
  have hs' : s ∈ J := ⟨hs.1,hs.2.trans hx.2⟩
  have hz : f 0 = 0 := by norm_num [f,Li₂_neg_one];ring
  rw [sub_zero,hz,sub_zero,eq_div_iff hx.1.ne'] at he
  change |f x| ≤ _
  rw [← he,abs_mul,abs_of_pos hx.1]
  apply mul_le_mul_of_nonneg_right _ hx.1.le
  have hp : 1 ≤ 2-s := by linarith [hs'.2]
  rw [show g s = source .high s/(2-s) by rfl,abs_div,abs_of_pos (one_pos.trans_le hp)]
  exact (div_le_self (abs_nonneg _) hp).trans (source_le .high hs')

def vanishing : Atom → Bool
  | .minus | .dilog | .highLi => true
  | _ => false

theorem vanish_atom {a : Atom} (ha : vanishing a = true) {z : ℝ} (hz : z ∈ J) :
    |source a z| ≤ 11*z := by
  by_cases hb : a = .highLi
  · subst a; exact vanish_hi hz
  have hf : flat a = true ∧ bot 1 (table a) = true := by
    cases a <;> simp only [vanishing,Bool.false_eq_true,not_true_eq_false] at ha hb <;>
      decide +kernel
  have h := cancel hf.2 hz
  rw [pow_one] at h
  have he : |val (table a) z| ≤ 10*z := by
    rw [val,abs_div,abs_of_pos Dpos,div_le_iff₀ Dpos]
    refine h.trans ?_
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hz.1.le
    exact_mod_cast table_mass a
  have h' : 3*tol*z^3 ≤ z := by
    calc
      _ ≤ 1*z^1 := mul_le_mul (by norm_num [tol])
        (pow_le_pow_of_le_one hz.1.le hz.2.le (by decide)) (by have := hz.1;positivity) zero_le_one
      _ = _ := by ring
  linarith only [he,(flat_error hf.1 hz).trans h',
    abs_sub_abs_le_abs_sub (source a z) (val (table a) z)]

def firstOrder : Rows → Bool
  | [] => true
  | t::r => (bot 1 t.coeff || vanishing t.a || vanishing t.b) && firstOrder r

theorem vanish_rows {r : Rows} (hr : firstOrder r = true) {z : ℝ} (hz : z ∈ J) :
    |meaning source z r| ≤ (cost r:ℝ)*(121*z) := by
  induction r with
  | nil => simp [cost,meaning]
  | cons t r ih =>
    simp only [firstOrder,Bool.and_eq_true,Bool.or_eq_true] at hr
    rw [meaning,cost,Int.cast_add,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hr.2))
    rw [abs_mul,abs_mul]
    have hp : (0:ℝ) ≤ Packed.mass t.coeff := by exact_mod_cast Packed.nonneg _
    rcases hr.1 with (h | h) | h
    · refine (mul_le_mul (cancel h hz) (mul_le_mul (source_le t.a hz) (source_le t.b hz)
        (abs_nonneg _) (by norm_num)) (by positivity) (by have := hz.1;positivity)).trans_eq ?_
      ring
    · refine (mul_le_mul (evaluation t.coeff hz) (mul_le_mul (vanish_atom h hz) (source_le t.b hz)
        (abs_nonneg _) (by have := hz.1;positivity)) (by positivity) hp).trans_eq ?_
      ring
    · refine (mul_le_mul (evaluation t.coeff hz) (mul_le_mul (source_le t.a hz) (vanish_atom h hz)
        (abs_nonneg _) (by norm_num)) (by positivity) hp).trans_eq ?_
      ring

theorem vanish_bound {r : Rows} (hr : firstOrder r = true ∧ cost r ≤ 2000000)
    {z : ℝ} (hz : z ∈ J) : |meaning source z r| ≤ 242000000*z :=
  (vanish_rows hr.1 hz).trans ((mul_le_mul_of_nonneg_right
    (show (cost r:ℝ) ≤ 2000000 by exact_mod_cast hr.2) (by have := hz.1; positivity)).trans_eq
    (by ring))

theorem a1_zero {z : ℝ} (hz : z ∈ J) : |A (chart true z)| ≤ 484000000*z*W z := by
  have hd := a1_positive z hz
  rw [show a1.pole = 0 by rfl,pow_zero] at hd
  have hr := vanish_bound (r:=a1.r) (by decide +kernel) hz
  have ht := vanish_bound (r:=a1.t) (by decide +kernel) hz
  have hl : |log (z/2)| ≤ W z := by
    rw [log_div hz.1.ne' (by norm_num),W,add_comm]
    apply (abs_sub _ _).trans
    exact add_le_add le_rfl (by rw [abs_le];constructor <;>
      linarith [MomentBounds.logTwo.1,MomentBounds.logTwo.2])
  have hw : 1 ≤ W z := le_add_of_nonneg_right (abs_nonneg _)
  refine (le_mul_of_one_le_right (abs_nonneg _) hd).trans ?_
  rw [←abs_of_pos (one_pos.trans_le hd),←abs_mul,a1_law _ hz]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (hr.trans (le_mul_of_one_le_right (by have := hz.1; positivity) hw))
    (mul_le_mul hl ht (abs_nonneg _) (Wpos z).le)).trans_eq (by ring)

end
end QFT.Corner
end
