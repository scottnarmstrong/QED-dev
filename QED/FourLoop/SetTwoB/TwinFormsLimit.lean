/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFormsDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A massive two-photon kernel with a proved independent cutoff error
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
variable {D E F G : Form}

theorem cauchy (ha : 0 < a) (hb : 0 < b) : CauchySeq (net a b) := by
  apply Metric.cauchy_iff.mpr
  refine ⟨by infer_instance,fun ε hε => ?_⟩
  have h := Real.tendsto_sqrt_atTop.const_div_atTop (2*width)
  obtain ⟨K,hK,he⟩ := ((eventually_ge_atTop (4:ℝ)).and
    (h.eventually (gt_mem_nhds hε))).exists
  refine ⟨net a b '' Ici (K,K),?_,?_⟩
  · exact Filter.mem_map.mpr (mem_of_superset (Ici_mem_atTop _)
      (subset_preimage_image _ _))
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [Real.dist_eq]
  exact (box_gap hK ha hb hz.1 hz.2 hw.1 hw.2).trans_lt he

theorem box_limit (ha : 0 < a) (hb : 0 < b) :
    Tendsto (net a b) atTop (𝓝 (limit a b)) :=
  (cauchy ha hb).tendsto_limUnder

theorem independent {ι : Type*} {l : Filter ι} {X Y : ι → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : Tendsto X l atTop) (hy : Tendsto Y l atTop) :
    Tendsto (fun i => box a b (X i) (Y i)) l (𝓝 (limit a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨⟨s,t⟩,hg⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (box_limit ha hb)) ε hε)
  filter_upwards [hx.eventually (eventually_ge_atTop s),hy.eventually (eventually_ge_atTop t)]
    with i hi hj
  simpa only [net] using hg (X i,Y i) ⟨hi,hj⟩

theorem box_error (ha : 0 < a) (hb : 0 < b) (h : 4 ≤ K) (hx : K ≤ x) (hy : K ≤ y) :
    |box a b x y - limit a b| ≤ 2*width / √K := by
  refine le_of_tendsto (((box_limit ha hb).const_sub (box a b x y)).abs) ?_
  filter_upwards [eventually_ge_atTop ((K,K) : ℝ × ℝ)] with z hz
  exact box_gap h ha hb hx hy hz.1 hz.2

theorem limit_swap (ha : 0 < a) (hb : 0 < b) : limit a b = limit b a := by
  have he : (fun x => box a b x x) =ᶠ[atTop] (fun x => box b a x x) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact box_swap ha hb hx hx
  exact tendsto_nhds_unique ((independent ha hb tendsto_id tendsto_id).congr' he)
    (independent hb ha tendsto_id tendsto_id)
end
end QED.ChainPilot.Twin.Line
end
