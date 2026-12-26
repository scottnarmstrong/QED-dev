/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowSubtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One extra denominator per vanishing mass moment
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open scoped Classical
variable {ι F : Type} [Fintype ι] [Fintype F]

def Cancels (μ : F → ℝ) (w : F → ℂ) (r : ℕ) :=
  ∀ j : ℕ, j < r → ∑ f, w f * (μ f : ℂ)^(2*j) = 0

theorem advance (b : F) {μ : F → ℝ} {w : F → ℂ} {r : ℕ} (h : Cancels μ w (r+1)) :
    Cancels μ (nextWeight b μ w) r := by
  intro j hj
  calc
    _ = (μ b:ℂ)^2 * (∑ f, w f * (μ f:ℂ)^(2*j)) -
        ∑ f, w f * (μ f:ℂ)^(2*(j+1)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [nextWeight,show 2*(j+1)=2+2*j by omega,pow_add]
      ring
    _ = 0 := by rw [h j (by omega),h (j+1) (by omega),mul_zero,sub_zero]

theorem vanishes (b : F) {μ : F → ℝ} {w : F → ℂ} {r : ℕ} (h : Cancels μ w (r+1))
    (a : Labels ι F) (k : Kernels ι F) :
    combination b w ∅ a k = 0 := by
  have h0 : ∑ f, w f = 0 := by simpa using h 0 (Nat.succ_pos r)
  have he (f : F) : poles b ∅ a f = fun i => b::a i := by funext i; simp [poles]
  simp only [combination,he,← Finset.sum_mul,h0,zero_mul]

theorem expand (b : F) (μ : F → ℝ) (r : ℕ) (w : F → ℂ) (hw : Cancels μ w r)
    (S : Finset ι) (a : Labels ι F) :
    Nonempty (Expansion μ (Orders (count a+r)) (combination b w S a)) := by
  induction r generalizing w S a with
  | zero => exact ⟨basic b μ w S a⟩
  | succ r ih =>
    induction S using Finset.induction_on with
    | empty => exact ⟨Expansion.zero (vanishes b hw _)⟩
    | insert i S hi h =>
      obtain ⟨A⟩ := h
      obtain ⟨B⟩ := ih _ (advance b hw) (insert i S) (attach b i a)
      rw [attach_count,show count a+1+r = count a+(r+1) by omega] at B
      exact ⟨(A.add B).eq (reduce b μ w i S hi a)⟩

/-- The hypotheses are the two moment equations, independent of mass separation. -/
structure PV (μ : F → ℝ) (c : F → ℝ) : Prop where
  charge : ∑ f, c f = 0
  mass : ∑ f, c f * μ f ^ 2 = 0

def loop (μ c : F → ℝ) (z : ℕ) (k : Kernels ι F) :=
  ∑ f, ((c f:ℂ) * (μ f : ℂ)^z) * ∏ i, k i f

def Gain (z : ℕ) (d : Labels ι F) :=
  (∀ i, 1 ≤ (d i).length) ∧ 4 ≤ z + 2 * ∑ i, ((d i).length - 1)

theorem gained (b : F) {μ c : F → ℝ} (h : PV μ c) {z : ℕ} (hz : Even z) :
    Nonempty (Expansion μ (Gain z (ι:=ι)) (loop μ c z)) := by
  let w := fun f => (c f:ℂ) * (μ f:ℂ)^z
  let r := 2 - z/2
  have hc : Cancels μ w r := by
    intro j hj
    unfold w
    simp only [mul_assoc,← pow_add]
    have e : z + 2*j = 0 ∨ z + 2*j = 2 := by
      obtain ⟨l,hl⟩ := hz
      unfold r at hj
      omega
    rcases e with he|he
    · simp only [he,pow_zero,mul_one]
      exact_mod_cast h.charge
    · simp only [he]
      exact_mod_cast h.mass
  obtain ⟨A⟩ := expand b μ r w hc (Finset.univ : Finset ι) (fun _ => [])
  refine ⟨(A.mono (Q:=Gain z) ?_).eq ?_⟩
  · rintro d ⟨hd,hr⟩
    simp only [count,List.length_nil,Finset.sum_const_zero,zero_add] at hr
    exact ⟨hd,by unfold r at hr; omega⟩
  · intro k _
    simp [loop,w,combination,listed,poles]

end
end QED.PowerCounting
end
