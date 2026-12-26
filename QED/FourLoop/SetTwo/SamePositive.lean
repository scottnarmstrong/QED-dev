/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SamePV

/-!
# Uniform Pauli–Villars bounds before taking absolute values
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

namespace PV
variable (R : PV)

theorem ratio_eq {q : ℝ} (hq : 0 ≤ q) (ht : 0 < t) :
    q / (q + t) + (R.c * (q / (q + R.a*t)) + R.d * (q / (q + R.b*t))) =
    q / (q+t) * ((R.a-1)*t/(q + R.a*t)) * ((R.b-1)*t/(q + R.b*t)) := by
  have ha := zero_lt_one.trans_le R.ha
  have hb := zero_lt_one.trans_le R.hb
  field_simp
  linear_combination
    q * (q+t) * ((q + (R.a+R.b)*t) * R.charge - t * R.mass)

theorem ratio_bounds (hx : x ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    let f := line 1 x v + (R.c * line R.a x v + R.d * line R.b x v)
    0 ≤ f ∧ f ≤ line 1 x v := by
  have ht := setCKSpecMass_pos hv
  have hq := qnn hx
  let f (a) := (a-1) * setCKSpecMass v / (setCKQ x + a * setCKSpecMass v)
  have hf (a : ℝ) (ha : 1 ≤ a) : 0 ≤ f a ∧ f a ≤ 1 := by
    have hh := zero_lt_one.trans_le ha
    exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr ha) ht.le) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have he : line 1 x v + (R.c * line R.a x v + R.d * line R.b x v) =
      line 1 x v * (f R.a * f R.b) := by
    simp only [line,weight,one_mul,f]
    have h := congrArg (setCKSpecRho v * ·) (R.ratio_eq hq ht)
    linear_combination h
  change 0 ≤ _ ∧ _ ≤ _
  rw [he]
  have hb : 0 ≤ line 1 x v := line_nn one_pos hx hv
  exact ⟨mul_nonneg hb (mul_nonneg (hf _ R.ha).1 (hf _ R.hb).1),
    mul_le_of_le_one_right hb ((mul_le_of_le_one_left (hf _ R.hb).1 (hf _ R.ha).2).trans (hf _ R.hb).2)⟩

theorem pol_bounds (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ R.pol x ∧ R.pol x ≤ setCDeltaAlpha x := by
  have hq := qnn hx
  have h (s : ℝ) (hs : 1 ≤ s) : Integrable (line s x) μ :=
    integrableOn_specScale hq (zero_lt_one.trans_le hs)
  have hv (s : ℝ) (hs : 1 ≤ s) : bubble s x = ∫ v, line s x v ∂μ :=
    piHat_div_eq hq (zero_lt_one.trans_le hs)
  have hz : setCDeltaAlpha x = bubble 1 x := by simp [bubble,setCDeltaAlpha,setCKQ]
  have hg : Integrable (fun v => R.c * line R.a x v + R.d * line R.b x v) μ :=
    ((h _ R.ha).const_mul R.c).add ((h _ R.hb).const_mul R.d)
  rw [R.pol_eq,hz,hv 1 le_rfl,hv _ R.ha,hv _ R.hb,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((h _ R.ha).const_mul _) ((h _ R.hb).const_mul _),
    ← integral_add (h _ le_rfl) hg]
  refine ⟨integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hv => (R.ratio_bounds hx hv).1),?_⟩
  exact integral_mono_ae ((h _ le_rfl).add hg)
    (h _ le_rfl) ((ae_restrict_mem measurableSet_Ioo).mono fun _ hv => (R.ratio_bounds hx hv).2)

end PV

end
end QED.ChainPilot.Same
end
