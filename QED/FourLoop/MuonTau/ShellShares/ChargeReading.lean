module

public import QED.FourLoop.MuonTau.ShellShares.Selected

/-! The zero-transfer charge reading of a selected lepton-family sum. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Complex Matrix
open scoped Classical ComplexConjugate Matrix.Norms.Operator

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction)
open Graded LeptonFamilies
open PowerCounting PowerCounting.Frame PowerCounting.Source PowerCounting.RealForm
open PowerCounting.Joint PowerCounting.Plane
open TwoLoop.LimitCovariance TwoLoop.ReflCovariance
open GradedProof GradedProof.GEx2 GradedProof.SE2Real
open Dirac OneLoop ChainProof.RepsIntBB
open Minkowski (dot dot_eq)
open Shares (Selection Irreducible ChargeReading)

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F]
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {rep : F → F}
variable {V : Selection 1 1} {p' p : Vec}

/-- The selected vertex of order seven after removal of the prescription. -/
def selectedVertex (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (V : Selection 1 1) (p' p : Vec) (μ : Fin 4) : Mat :=
  Matrix.of fun i j => (1 / I) * selectedLimit P Φ D V 7
    (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)

variable (hA : Admissible P Φ rep) (hD : BlockedBelow D rep 3) (hv : Irreducible V)
include hA hD hv

theorem selectedVertex_tendsto (h : VertexCone P Φ p' p) (μ i j : Fin 4) :
    Tendsto (fun ε => familyVertex {P with ε} Φ D V 7 p' p μ i j)
      (𝓝[>] 0) (𝓝 (selectedVertex P Φ D V p' p μ i j)) := by
  refine Tendsto.const_mul _ (selectedLimit_tendsto V fun C g hg hc => ?_)
  exact limitValue_tendsto _ _ _ hA.toBlocks (hD.blocked (by omega))
    (.of_one (hv C g hc) (by decide)) (hA.vertex_clear (hv C g hc) h)

theorem selectedVertex_move {M : RealMat} {A B : Mat} (h : IsSpinLift M A B)
    (hr : VertexCone P Φ p' p) (μ : Fin 4) :
    A * selectedVertex P Φ D V (M *ᵥ p') (M *ᵥ p) μ * B =
      vecAct M (selectedVertex P Φ D V p' p) μ := by
  have he : selectedVertex P Φ D V (M *ᵥ p') (M *ᵥ p) μ =
      B * vecAct M (selectedVertex P Φ D V p' p) μ * A := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hx := covariant_scale (1 / I) (selectedLimit_covariant V (P := P) (Φ := Φ) (D := D)
      (K := 7) (po := fun _ => p') (pi := fun _ => p) (q := fun _ => p' - p)
      (po' := fun _ => M *ᵥ p') (pi' := fun _ => M *ᵥ p) (q' := fun _ => M *ᵥ p' - M *ᵥ p)
      (M := M) (S := A) (T := B) fun C g hg hc => by
        have hi := hv C g hc
        have ht := hA.vertex_ray hi (hr.move (spin_orth h))
        have hh := limitValue_covariant hA (hD.blocked (C := C) (g := g) (by omega))
          (.of_one hi (by decide)) h (hA.vertex_ray hi hr)
          (by simpa only [act_const, Matrix.mulVec_sub] using ht)
        intro e
        simpa only [act_const, Matrix.mulVec_sub] using hh e) (embed (i,j,μ))
    rw [← embed.sum_comp] at hx
    simp only [Fintype.sum_prod_type, embed_action] at hx
    change selectedVertex P Φ D V (M *ᵥ p') (M *ᵥ p) μ i j = ∑ α, ∑ β, ∑ ν,
      B i α * A β j * (M μ ν : ℂ) * selectedVertex P Φ D V p' p ν α β at hx
    rw [hx]
    simp only [vecAct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul,
    Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]

theorem selectedVertex_sharp (hr : VertexCone P Φ p' p) (μ : Fin 4) :
    sharp (selectedVertex P Φ D V p' p μ) = selectedVertex P Φ D V p' p μ := by
  have hx := Skew.normalize (selectedLimit_skew V (P := P) (Φ := Φ) (D := D) (K := 7)
    (po := fun _ => p') (pi := fun _ => p) (q := fun _ => p' - p) fun C g hg hc =>
      limitValue_conj hA (hD.blocked (C := C) (g := g) (by omega))
        (.of_one (hv C g hc) (by decide)) (hA.vertex_ray (hv C g hc) hr))
  refine Matrix.ext fun i j => ?_
  have he := hx (embed (i,j,μ))
  unfold transform RealForm.mirror at he
  rw [← embed.sum_comp] at he
  simp only [Fintype.sum_prod_type, embed_action] at he
  exact (vertex_sum (selectedVertex P Φ D V p' p) μ i j).symm.trans he

theorem selectedVertex_differentiable {x : Data 2} (h : VertexCone P Φ (x 0) (x 1)) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun y : Data 2 => selectedVertex P Φ D V (y 0) (y 1) μ i j) x := by
  apply Joint.translate
  refine DifferentiableAt.const_mul (selectedLimit_differentiable V fun C g hg hc => ?_) _
  exact limitValue_differentiable _ _ _ hA.toBlocks (hD.blocked (by omega))
    (.of_one (hv C g hc) (by decide)) (by simpa using hA.vertex_clear (hv C g hc) h)
    (((Chart.const (x 0)).add (Chart.port 0)).vertex_path ((Chart.const (x 1)).add (Chart.port 1)))

/-- The real charge read from the temporal component at rest. -/
def selectedCharge (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (V : Selection 1 1) : ℝ :=
  (temporal (Φ.mass Φ.openLine) (fun p => selectedVertex P Φ D V p p)).re

/-- The selected vertex has the charge determined by its rest matrix element. -/
theorem selectedCharge_reading :
    ChargeReading P Φ D V Φ.openLine (selectedCharge P Φ D V) := by
  have hM := hA.mass_pos Φ.openLine
  have hcone {p : Vec} (hp : dot p p = -Φ.mass Φ.openLine ^ 2) : VertexCone P Φ p p :=
    hA.vertex_shell hp hp (by simp [dot_eq])
  obtain ⟨z, hz⟩ := V5Zero.Dirac.exists_sandwich_eq_of_cov hM
    (fun p μ => selectedVertex P Φ D V p p μ)
    fun L A B h p hp _ _ μ => selectedVertex_move hA hD hv h (hcone hp) μ
  have hon : OnShell (Φ.mass Φ.openLine) (fun p μ => selectedVertex P Φ D V p p μ) z := by
    intro p hp ht μ
    rw [sameSpin_iff hM hp hp]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hz p hp ht μ
  have hr : conj z = z := by
    rw [← temporal_eq hM hon]
    have hs := selectedVertex_sharp hA hD hv (hcone (rest_dot (Φ.mass Φ.openLine))) 0
    simp only [Source.temporal, map_div₀, ← trace_sharp, sharp_mul, hs, massProj, sharp_sub,
      sharp_smul, sharp_slash, sharp_one, map_mul, map_pow, Complex.conj_ofReal,
      show conj (8 : ℂ) = 8 by exact map_ofNat _ _]
  obtain ⟨c, hc⟩ := Complex.conj_eq_iff_real.mp hr
  have he : selectedCharge P Φ D V = c := by
    rw [selectedCharge, temporal_eq hM hon, hc, ofReal_re]
  intro p hp ht μ u w hu hw
  rw [he, ← hc, ← hz p hp ht μ u w hu hw]
  simp only [Matrix.mulVec, dotProduct]
  have he' : { Φ with openLine := Φ.openLine } = Φ := by cases Φ; rfl
  rw [he']
  exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
    (selectedVertex_tendsto hA hD hv (hcone hp) μ i j).mul_const (u j)).const_mul (w i)

end
end QED.FourLoop.MuonTau

end
