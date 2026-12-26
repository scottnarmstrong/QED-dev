/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerCombine
public import QED.ChainProof.SetCKOneLoop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover the physical conformal variables and the signed spectral density
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Chain QED.ChainProof.SetCK

def mass (d : ℝ) := 4/(1-d^2)
def sigma (d : ℝ) := 2*d/(1-d^2) * ksRho d
def joint (z : ℝ × ℝ) :=
  setCLambda z.1 * (sigma z.2 * (setCKQ z.1 / (setCKQ z.1 + mass z.2)))

theorem joint_meas : Measurable joint := by
  have hd : Measurable ksRho := by
    have := li_meas
    unfold ksRho
    fun_prop
  have := lambda_meas
  unfold joint sigma mass setCKQ
  fun_prop

theorem pulled {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) :
    2/(1+v)^2 * joint (1-u,ksDelta v) = density A B (u,v) := by
  have hp := hu.1
  have hq := hv.1
  have hd : 1-ksDelta v^2 = 4*v/(1+v)^2 := by unfold ksDelta;field_simp;ring
  have hm : mass (ksDelta v) = (1+v)^2/v := by rw [mass,hd]; field_simp
  have hs : setCKQ (1-u) + mass (ksDelta v) = (u+v)*(1+u*v)/(u*v) := by
    rw [hm,setCKQ,sub_sub_cancel];field_simp;ring
  rw [joint]
  dsimp only
  rw [hs,setCKQ,sub_sub_cancel,sigma,ksRho_ksDelta hv,hd,ksDelta,density,
    plusKernel,prodKernel]
  simp only [A,B]
  field_simp
  ring

theorem lift_back {v : ℝ} (h : Has square (density A B) v) : Has square joint v := by
  let mid := fun z : ℝ × ℝ => joint (1-z.1,z.2)
  have hm : Measurable mid := joint_meas.comp
    ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hi : Has square mid v := by
    apply lift_second hm h
    intro r hr hh
    refine reparam (d:=fun t => -2/(1+t)^2) (fun z hz =>
      (hasDerivAt_ksDelta (by linarith [hz.1])).hasDerivWithinAt)
      injOn_ksDelta image_ksDelta ?_ hh
    intro t ht
    have ht' := ht.1
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity)]
    exact pulled hr ht
  apply lift_first joint_meas hi
  intro r _ hh
  have himg : (fun x : ℝ => 1-x) '' J = J := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      constructor <;> linarith [hx.1,hx.2]
    · intro ht
      exact ⟨1-t,by constructor <;> linarith [ht.1,ht.2],by ring⟩
  have hder : ∀ x ∈ J, HasDerivWithinAt (fun t : ℝ => 1-t) (-1) J x :=
    fun x _ => ((hasDerivAt_id' x).const_sub _).hasDerivWithinAt
  exact reparam hder (fun _ _ _ _ h₀ => sub_right_injective h₀) himg
    (fun _ _ => by rw [abs_neg,abs_one,one_mul]) hh

end
end QFT.Corner
end
