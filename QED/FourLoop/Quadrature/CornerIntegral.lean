/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerControl
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrals for the two-variable certificate
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

variable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β]

def Has (ν : Measure α) (f : α → ℝ) (x : ℝ) :=
  Integrable f ν ∧ ∫ t, f t ∂ν = x

namespace Has
variable {ν : Measure α} {ξ : Measure β} {f g : α → ℝ} {x y : ℝ}

theorem add (hf : Has ν f x) (hg : Has ν g y) :
    Has ν (fun z => f z + g z) (x+y) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem sub (hf : Has ν f x) (hg : Has ν g y) :
    Has ν (fun z => f z - g z) (x-y) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

theorem mul (c : ℝ) (hf : Has ν f x) : Has ν (fun z => c * f z) (c*x) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2]⟩

theorem div (c : ℝ) (hf : Has ν f x) : Has ν (fun z => f z / c) (x/c) :=
  ⟨hf.1.div_const _,by rw [integral_div,hf.2]⟩

theorem eq (hf : Has ν f x) (h : ∀ z, g z = f z) (he : x = y) : Has ν g y :=
  (funext h).symm ▸ he ▸ hf

theorem of_ae (hf : Has ν f x) (h : g =ᵐ[ν] f) (he : x = y) : Has ν g y :=
  ⟨hf.1.congr h.symm, (integral_congr_ae h).trans (hf.2.trans he)⟩

theorem sum (s : Finset ι) {F : ι → α → ℝ} {r : ι → ℝ}
    (h : ∀ i ∈ s, Has ν (F i) (r i)) :
    Has ν (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, r i) := by
  have hi (i) (h' : i ∈ s) := (h i h').1
  exact ⟨integrable_finsetSum _ hi,by
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl (fun i h' => (h i h').2)⟩

theorem prod [SFinite ν] [SFinite ξ] {h : β → ℝ} (hf : Has ν f x) (hg : Has ξ h y) :
    Has (ν.prod ξ) (fun z => f z.1 * h z.2) (x*y) :=
  ⟨hf.1.mul_prod hg.1,by rw [integral_prod_mul,hf.2,hg.2]⟩

end Has

instance : IsFiniteMeasure μ := by unfold μ J;infer_instance

theorem inside : ∀ᵐ z ∂μ, z ∈ J := ae_restrict_mem measurableSet_Ioo

abbrev square := μ.prod μ
theorem both : ∀ᵐ z ∂square, z.1 ∈ J ∧ z.2 ∈ J :=
  (Measure.quasiMeasurePreserving_fst.ae inside).and
    (Measure.quasiMeasurePreserving_snd.ae inside)

end
end QFT.Corner
end
