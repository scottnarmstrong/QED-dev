/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSymanzik

/-!
# A regulator-dependent lower bound uniform over all on-shell pairs
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound
open SetDWard QED.Integration.LoopParam
open Matrix
namespace Shell

variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool)
variable (e : Fin (t+1) ≃ Fields n L)

def offset (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L) (p' p : Vec) :=
  fun i => Sum.elim (fun j => if side j then p' else p) 0 (e i)

theorem off_split (p' p : Vec) : offset side e p' p =
    fun i => mu e i • ((1/2:ℝ) • (p' + p)) + sign side e i • ((1/2:ℝ) • (p' - p)) := by
  funext i μ
  simp only [offset,mu,sign]
  rcases e i with j|j
  · cases h : side j <;> simp [h,mean,weight] <;> ring
  · simp [mean,weight]

theorem off_rest : (sys O Q d side e).q =
    fun i => mu e i • restMomentum Q.m + mu e i • (0:Vec) := by
  funext i
  rw [same]
  simp only [resting,projLines,mu,mean]
  rcases e i with i|j <;> simp

theorem transfer_ge (h : Standard C) (ho : O.phot = d) {p' p : Vec}
    (hp' : Minkowski.dot p' p' = -Q.m ^ 2) (hp : Minkowski.dot p p = -Q.m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    {z : Fin (t+1) → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hU : symanzikU (sys O Q d side e).α z ≠ 0) :
    let S := sys O Q d side e
    symanzikV S.α S.q S.M z ≤ symanzikV S.α (offset side e p' p) S.M z := by
  dsimp only
  have hR := monotone O Q d side e h ho hz hU
  let k := (1/2:ℝ) • (p' - p)
  have hk : 0 ≤ Minkowski.dot k k := by
    simp only [k,Minkowski.dot_eq,Pi.smul_apply,smul_eq_mul] at hq ⊢
    linarith
  have ha : _ + Minkowski.dot k k = _ := sd_pair_average_sq_add_halfDiff_sq Q.m p' p hp' hp
  rw [off_rest,off_split,sd_symanzikV_split _ _ _ _ _ (by simp [Minkowski.dot_eq]),
    sd_symanzikV_split _ _ _ _ _ (K:=k) (sd_pair_average_dot_halfDiff Q.m p' p hp' hp),
    eq_sub_of_add_eq ha]
  rw [show Minkowski.dot (restMomentum Q.m) (restMomentum Q.m) = -Q.m ^ 2 by
    simp [restMomentum,Minkowski.dot_eq,pow_two],
    show Minkowski.dot (0:Vec) 0 = 0 by simp [Minkowski.dot_eq]]
  nlinarith only [mul_nonneg hk (sub_nonneg.2 hR)]

theorem uniform (h : Standard C) (ho : O.phot = d) {b : Fin L → ℝ} (hb : Safe Q b) :
    let S := sys O Q d side e
    ∃ c : ℝ, 0 < c ∧ ∀ p' p : Vec, Minkowski.dot p' p' = -Q.m ^ 2 →
      Minkowski.dot p p = -Q.m ^ 2 → 0 ≤ Minkowski.dot (p' - p) (p' - p) →
      ∀ z : Fin (t+1) → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 → symanzikU S.α z ≠ 0 →
        c ≤ symanzikV S.α (offset side e p' p) S.M z := by
  intro S
  have hg : S.Gap b := by
    intro i
    rw [ProjLines.off,show S.q i = _ from same O Q d side e i]
    exact h.open_gap d O Q side ho hb (e i)
  obtain ⟨c,hc,hl⟩ := ProjLines.exists_pos_le (fun i => sub_pos.mpr (hg i))
  refine ⟨c,hc,fun p' p hp' hp hq z hz hs hu => ?_⟩
  refine le_trans ?_ (transfer_ge O Q d side e h ho hp' hp hq hz hu)
  refine le_trans ?_ (sd_symanzikV_ge_trialEnergy S.α S.q S.M z hz hs hu b)
  rw [← one_mul c,← hs,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hz i)

end Shell

end
end QED.OpenCatalogue.Routing
end
