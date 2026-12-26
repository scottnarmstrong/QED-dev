/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixSuccessive
public import QED.ChainProof.SetANestLFNested
public import QED.ChainProof.SetANestMatch
public import QED.ChainProof.SetANestVNest
public import QED.ChainProof.SetANestVL1

/-!
# Bounds after the inner energies have been integrated
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.SetANestV QED.ChainProof.SetASpec QED.GradedProof.RPi4
open QED.ChainProof.SetANestedAt QED.TwoLoop.NestedVPFubiniBound

theorem scale_cons (s : ℝ) (w : Spatial) {a : ℝ} (ha : 0 ≤ a) :
    (1+‖ray w s‖)^a ≤ (1+‖s‖)^a * (1+‖w‖)^a := by
  rw [← Real.mul_rpow (by positivity) (by positivity),Real.norm_eq_abs]
  exact Real.rpow_le_rpow (by positivity) (one_add_norm_cons_le s w) ha

theorem one_fiber (U : Vec → Vec → ℂ) (c : ℂ) (w : Spatial) (s : ℝ) (v : Fin 1 → Spatial) :
    fiber (d:=1) (fun k q => c * U k (q 0)) w s v =
      c * ∫ t : ℝ, U (ray w s) (Fin.cons t (v 0)) := by
  unfold fiber
  rw [integral_const_mul]
  exact congrArg (c*·) ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun t => U (ray w s) (Fin.cons t (v 0))))

theorem one_profile {U : Vec → Vec → ℂ} {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 17/2) (hb : 3 < b)
    (hi : ∀ k, Integrable (fun v : Spatial => ∫ t : ℝ, U k (Fin.cons t v)))
    (hu : ∃ C : ℝ, ∀ k v, ‖∫ t : ℝ, U k (Fin.cons t v)‖ ≤
      C * (1+‖k‖)^a * (1+‖v‖)^(-b)) (c : ℂ) :
    SliceL1 (d:=1) (fun k q => c * U k (q 0)) := by
  obtain ⟨C,hC⟩ := hu
  let H := fun v : Spatial => (1 + ‖v‖)^(-b)
  have hH : Integrable H :=
    integrable_one_add_norm (E:=Spatial) (by simp [Spatial];linarith)
  have hn : 0 ≤ ∫ x, H x := integral_nonneg fun _ => by unfold H; positivity
  have hm := volume_preserving_funUnique (Fin 1) Spatial
  constructor
  intro w
  refine Profile.weaken (a:=a) ?_ ha'
  refine ⟨‖c‖ * |C| * (1+‖w‖)^a * ∫ x, H x, by positivity, fun s => ?_⟩
  let k := ray w s
  let f (v : Spatial) := c * ∫ t : ℝ, U k (Fin.cons t v)
  have hf : Integrable f := (hi k).const_mul c
  have he : fiber (d:=1) (fun k q => c * U k (q 0)) w s =
      f ∘ MeasurableEquiv.funUnique (Fin 1) Spatial := funext (one_fiber U c w s)
  rw [he]
  refine ⟨(hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf,?_⟩
  rw [show (∫ y, ‖(f ∘ MeasurableEquiv.funUnique (Fin 1) Spatial) y‖) = ∫ y, ‖f y‖ from
      hm.integral_comp' (fun y => ‖f y‖)]
  have h := integral_mono hf.norm (hH.const_mul (‖c‖ * (|C| * (1+‖k‖)^a))) (by
    intro v
    dsimp only [f,H]
    rw [norm_mul]
    calc _ ≤ ‖c‖ * (C * (1+‖k‖)^a * (1+‖v‖)^(-b)) := by gcongr; exact hC k v
         _ ≤ ‖c‖ * (|C| * (1+‖k‖)^a * (1+‖v‖)^(-b)) := by gcongr; exact le_abs_self _
         _ = _ := by ring)
  rw [integral_const_mul] at h
  refine h.trans ?_
  calc
    _ ≤ ‖c‖ * (|C| * ((1+‖s‖)^a * (1+‖w‖)^a)) * ∫ v, H v := by
      gcongr; exact scale_cons s w ha
    _ = _ := by ring

theorem of_one_bound {U : Vec → Vec → Id → Id → ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 17/2) (hb : 3 < b) (h : OneLoopInnerBound a b U)
    (r : Duo) (c : ℂ) : SliceL1 (d:=1) (fun k q => c * U k (q 0) r.1 r.2) :=
  one_profile (U:=fun k q => U k q r.1 r.2) ha ha' hb (fun k => h.spatial k _ _) (h.bound _ _) c

theorem of_double_bound {U : Legs 2} (h : InnerBoundL1 U) : SliceL1 U := by
  obtain ⟨C,hC⟩ := h.bound
  constructor
  intro w
  refine Profile.weaken (a:=8) ?_ (by norm_num)
  refine ⟨|C| * (1+∑ i, w i^2)^4,by positivity,fun s => ⟨(hC _).1,?_⟩⟩
  refine (hC (ray w s)).2.trans ?_
  rw [Real.norm_eq_abs,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ |C| * (1+kSq (ray w s))^4 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * ((1+|s|)^8 * (1+∑ i, w i^2)^4) := by gcongr;exact one_add_kSq_cons_le s w
    _ = _ := by ac_rfl

end QED.ChainPilot.Mixed
end
