/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicCoincide
public import QED.FourLoop.SetOne.CubicDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insertion of the third propagator in a linear trace
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
namespace Sample

/-- A trace can depend linearly on the value and slope at each of the
two spectator arguments, with no restriction on the trace coefficients. -/
def Pair (L : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ s t A B C D : ℝ, 0 < s ∧ 0 < t ∧ ∀ R : ℝ → ℝ,
    L R = (A * deriv R s + B * R s) - (C * deriv R t + D * R t)

variable {p q T : ℝ}

private theorem one_site (hp : 0 < p) (hq : 0 < q) {s : ℝ} (hs : 0 < s) (A B : ℝ) :
    ∃ a b : ℝ, ∀ c, 0 < c →
      A*deriv (vpPhotonT 1 p q c) s + B*vpPhotonT 1 p q c s =
        (a*(s+c)+b)/(s+c)^2 := by
  let H := s^2 * photonD p q s^2
  let G := (2 * (p^2 / (s+p^2)) - 2 * (s/(s+q^2))) / s
  refine ⟨A*H*G+B*H,-(A*H),fun c hc => ?_⟩
  rw [(hasDerivAt_vpPhotonT one_pos hp hq hc hs).deriv]
  have e : vpPhotonT 1 p q c s = H/(s+c) := by
    simp only [vpPhotonT,one_pow,mul_one,H,div_mul_eq_mul_div]
  rw [e,one_pow,mul_one]
  dsimp only [G]
  generalize 2 * (p ^ 2 / (s + p ^ 2)) - 2 * (s / (s + q ^ 2)) = d
  field_simp
  ring

theorem Pair.shape {L : (ℝ → ℝ) → ℝ} (h : Pair L) (hp : 0 < p) (hq : 0 < q) :
    Shape (fun c => L (vpPhotonT 1 p q c)) := by
  obtain ⟨s,t,A,B,C,D,hs,ht,e⟩ := h
  obtain ⟨a,b,hA⟩ := one_site hp hq hs A B
  obtain ⟨c,d,hB⟩ := one_site hp hq ht C D
  exact ⟨s,t,a,b,c,d,hs,ht,fun x hx => by simp only [e,hA x hx,hB x hx]⟩

/-- Multiplier `s D(s)` on a resolvent via two divided differences.
The arguments `a,b` are squared photon masses in electron units. -/
def extra (a b T : ℝ) (g : ℝ → ℝ) :=
  b/(b-T)*(g T-g b) - a/(a-T)*(g T-g a)

private theorem one_fraction {s c : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hs : 0 < s) (hn : c ≠ T) :
    c/(c-T)*(1/(s+T)-1/(s+c)) = c/(s+c) * (1/(s+T)) := by
  have h := sub_ne_zero.mpr hn
  field_simp
  ring

theorem line_extra (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (ha : p^2 ≠ T) (hb : q^2 ≠ T) {s : ℝ} (hs : 0 < s) :
    line3 1 p q T s = extra (p^2) (q^2) T (fun c => vpPhotonT 1 p q c s) := by
  have hq := hp.trans_le hpq
  let H := s^2 * photonD p q s^2
  have he (c : ℝ) : vpPhotonT 1 p q c s = (1/(s+c))*H := by
    simp only [vpPhotonT,one_pow,mul_one,H]
    ring
  have hW : s * photonD p q s = q^2/(s+q^2) - p^2/(s+p^2) := by
    unfold photonD
    field_simp
    ring
  rw [original hp hpq hs.le,Same.Third.radial,hW,extra]
  simp only [he,← sub_mul,← mul_assoc]
  rw [one_fraction (sq_pos_of_pos hq) hT hs hb,one_fraction (sq_pos_of_pos hp) hT hs ha]
  ring

theorem slope_extra (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (ha : p^2 ≠ T) (hb : q^2 ≠ T) {s : ℝ} (hs : 0 < s) :
    deriv (line3 1 p q T) s =
      extra (p^2) (q^2) T (fun c => deriv (vpPhotonT 1 p q c) s) := by
  have he : line3 1 p q T =ᶠ[𝓝 s] fun y =>
      extra (p^2) (q^2) T (fun c => vpPhotonT 1 p q c y) :=
    (eventually_gt_nhds hs).mono fun _ hy => line_extra hp hpq hT ha hb hy
  have h (c : ℝ) (hc : 0 < c) := (hasDerivAt_vpPhotonT one_pos hp
    (hp.trans_le hpq) hc hs).differentiableAt.hasDerivAt
  exact (((((h T hT).sub (h (q^2) (sq_pos_of_pos (hp.trans_le hpq)))).const_mul
    (q^2/(q^2-T))).sub (((h T hT).sub (h (p^2) (sq_pos_of_pos hp))).const_mul
      (p^2/(p^2-T)))).congr_of_eventuallyEq he).deriv

theorem Pair.insert {L : (ℝ → ℝ) → ℝ} (h : Pair L)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (ha : p^2 ≠ T) (hb : q^2 ≠ T) :
    L (line3 1 p q T) = extra (p^2) (q^2) T (fun c => L (vpPhotonT 1 p q c)) := by
  obtain ⟨s,t,A,B,C,D,hs,ht,e⟩ := h
  rw [e,line_extra hp hpq hT ha hb hs,line_extra hp hpq hT ha hb ht,
    slope_extra hp hpq hT ha hb hs,slope_extra hp hpq hT ha hb ht]
  simp only [extra,e]
  ring

end Sample

end
end QED.ChainPilot.Cubic
end
