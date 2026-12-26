/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicSites
public import QED.FourLoop.SetOne.CubicPlacements
public import QED.ChainProof.SetCRegBndCoincidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport under the integral and comparison with a one-insertion amplitude
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
namespace Sample

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem extra_integral {a b T : ℝ} {f : ℝ → X → ℝ}
    (hT : Integrable (f T) μ) (ha : Integrable (f a) μ) (hb : Integrable (f b) μ) :
    Integrable (fun x => extra a b T (fun c => f c x)) μ ∧
    extra a b T (fun c => ∫ x, f c x ∂μ) =
      ∫ x, extra a b T (fun c => f c x) ∂μ := by
  have hv := (hT.sub hb).const_mul (b/(b-T))
  have hw := (hT.sub ha).const_mul (a/(a-T))
  refine ⟨hv.sub hw, ?_⟩
  dsimp only [extra]
  simp only [Pi.sub_apply] at hv hw
  rw [integral_sub hv hw, integral_const_mul, integral_const_mul,
    integral_sub hT hb, integral_sub hT ha]

/-- An integral linear in the value and first derivative at two spectator
arguments. Only the noncoincident input identities are required. -/
theorem transfer {p q T : ℝ} (hp : 0 < p) (hpq : p < q)
    (hT : 0 < T) (ha : p^2 ≠ T) (hb : q^2 ≠ T)
    {F : (ℝ → ℝ) → X → ℝ} {g : ℝ → ℝ}
    (hg : ∀ t, 0 < t → ContinuousAt g t)
    (hs : ∀ᵐ x ∂μ, Pair fun R => F R x)
    (h : ∀ t, 0 < t → p^2 ≠ t → q^2 ≠ t →
      Integrable (F (vpPhotonT 1 p q t)) μ ∧
      g t = ∫ x, F (vpPhotonT 1 p q t) x ∂μ) :
    Integrable (F (line3 1 p q T)) μ ∧
      extra (p^2) (q^2) T g = ∫ x, F (line3 1 p q T) x ∂μ := by
  let f := fun t => F (vpPhotonT 1 p q t)
  have hq := hp.trans hpq
  have e (t : ℝ) (ht : 0 < t) : Integrable (f t) μ ∧ g t = ∫ x, f t x ∂μ :=
    extend (sq_nonneg p) (pow_le_pow_left₀ hp.le hpq.le 2) ht (hg t ht)
      (hs.mono fun _ hx => hx.shape hp hq) h
  have eT := e T hT
  have ea := e (p^2) (sq_pos_of_pos hp)
  have eb := e (q^2) (sq_pos_of_pos hq)
  have he : (fun x => extra (p^2) (q^2) T (fun c => f c x)) =ᵐ[μ] F (line3 1 p q T) :=
    hs.mono fun _ hx => (hx.insert hp hpq.le hT ha hb).symm
  obtain ⟨hi,eq⟩ := extra_integral eT.1 ea.1 eb.1
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he,← eq]
  simp only [extra,eT.2,ea.2,eb.2]

/-- The lower-order transverse amplitude, including its original source normalization. -/
def single (P : Params) (i : Fin 12) (p q T : ℝ) :=
  kerNorm P (uBDT P i p q T)

theorem vertex (P : Params) (i : Fin 12) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : (p/P.m)^2 ≠ T) (hb : (q/P.m)^2 ≠ T)
    {F : (ℝ → ℝ) → X → ℝ}
    (hs : ∀ᵐ x ∂μ, Pair fun R => F R x)
    (h : ∀ t, 0 < t → (p/P.m)^2 ≠ t → (q/P.m)^2 ≠ t →
      Integrable (F (vpPhotonT 1 (p/P.m) (q/P.m) t)) μ ∧
      single P i p q t = ∫ x, F (vpPhotonT 1 (p/P.m) (q/P.m) t) x ∂μ) :
    Integrable (F (line3 1 (p/P.m) (q/P.m) T)) μ ∧
      extra ((p/P.m)^2) ((q/P.m)^2) T (single P i p q) =
        ∫ x, F (line3 1 (p/P.m) (q/P.m) T) x ∂μ := by
  refine transfer (div_pos hp hm) (div_lt_div_of_pos_right hpq hm) ht ha hb ?_ hs h
  intro t ht'
  have hu := continuousAt_uBDT P i hm hp (hp.trans hpq) ht'
  exact continuousAt_const.mul
    (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hu))

end Sample

end
end QED.ChainPilot.Cubic
end
