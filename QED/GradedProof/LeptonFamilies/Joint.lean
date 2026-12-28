/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.ChargeShell
public import QED.FourLoop.PowerCounting.JointVertex

/-!
# Differentiability of the limits in all components of the external momenta

For any family of leptons the limits `ε → 0⁺` of the self-energy, of the vertex and of the vacuum
polarization are differentiable functions of the external momenta, in the regions where the energies
can be shifted without meeting a mass shell.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Bridge
open QED.PowerCounting QED.PowerCounting.Joint
open QED.Minkowski (dot dot_eq)
open scoped Classical

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {r : ℕ} {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
variable {θ : Shift (n C)} {rep : F → F}

theorem LineClear.open_chart (h : LineClear P Φ (po 0) (pi 0) (q 0) C θ)
    (hu : ExternalChart po pi q) :
    ∀ᶠ t in 𝓝 (0 : Data r), LineClear P Φ (po t) (pi t) (q t) C θ := by
  choose m δ hg hM using h.allowance
  let r' (t : Data r) := extPart C (po t) (pi t) (q t)
  have hh : ∀ᶠ t in 𝓝 (0 : Data r), ∀ i, ‖cv (r' t i) - cv (r' 0 i)‖ ≤ room (δ i) (m i) (r' 0 i) :=
    eventually_all.mpr fun i => close_vec (k := fun t => cv (r' t i))
      (Lift.continuous (hu.line i)) rfl (hg i).positive
  filter_upwards [hh] with t ht
  exact ⟨h.cont, fun i => ⟨m i, δ i / 2, (hg i).stable (ht i), hM i⟩⟩

theorem line_joint_piece (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    {A : Labels (FermionLine C) F} (hc : External C) (ha : Permitted α β C)
    (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ) (h : paid (massCount α β) A)
    (hA : Settled Φ A) (c : ℂ) (hu : ExternalChart po pi q) :
    LocalLift (fun t x =>
      c * (reduced P Φ D g α β lor (along (po t) (pi t) (q t) C θ x) 0 *
        listed A (kernels Φ 0 (fun f => along (po t) (pi t) (q t) C θ x (.inl f))))) := by
  obtain ⟨_, h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose m δ hg hm using ht.allowance
  have hl (i : Line C) (M : ℝ) (hM : M ∈ full P (particle Φ A) i) : (m i) ^ 2 ≤ M ^ 2 :=
    hm i M (carried_of_settled hA hM)
  have hh := on_product (N := lifted (C := C) P Φ D g α β lor)
    (q := fun t => extPart C (po t) (pi t) (q t)) ht.cont hl hg
    (proper P α β ha (paid_map Φ h)) h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c (fun i => hu.line i)
  exact hh.congr fun t x => by rw [reduced_piece]; rfl

variable [Fintype F]

theorem sector_joint (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (E : Counterterms F) (h : Grading κ) {c : ClosedLoop C → F → ℝ}
    (hc : External C) (hv : ∀ z, PV Φ.mass (c z)) (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ)
    (hu : ExternalChart po pi q) :
    LocalLift (fun t x =>
      sectorTerm P Φ α β lor E h c (along (po t) (pi t) (q t) C θ x) 0) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed_family Φ c hv (massCount (C := C) α β) (parity α β)
    have hh := LocalLift.sum (L := n C) Finset.univ _ fun j _ =>
      line_joint_piece (D := E) (g := h) α β lor hc ha ht (W.pass j) (W.settled j) (W.weight j) hu
    apply hh.near
    filter_upwards [ht.open_chart hu] with t hx
    intro x
    rw [sectorTerm, ite_eq_left ha, W.value _ (hx.valid x le_rfl), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · exact LocalLift.zero.congr fun t x => by rw [sectorTerm, ite_eq_right ha]

variable [DecidableEq F] (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)

theorem density_joint (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalChart po pi q) :
    LocalLift (fun t x => LeptonFamilies.deformed P Φ D g (po t) (pi t) (q t) a b μ C θ 0 x) := by
  have hh := LocalLift.sum (L := n C) Finset.univ _ fun σ _ =>
    LocalLift.sum Finset.univ _ fun s _ => LocalLift.sum Finset.univ _ fun r _ =>
      LocalLift.sum Finset.univ _ fun l _ => LocalLift.mul
        (boundary_lift P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) s r l a b μ C hu)
        (sector_joint s r l (carry P Φ D g (coloring Φ σ)) (spot κ) hc
          (blockWeight_family hB σ) ht hu)
  unfold LeptonFamilies.deformed
  refine LocalLift.scale _ (hh.congr fun t x => ?_)
  exact amplitude_blocks P (pi t) (q t) a b μ hb _ 0

/-- **Differentiability of the limit value of a graph** in the external momenta. -/
theorem limitValue_differentiable (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : ∃ θ, LineClear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalChart po pi q) :
    DifferentiableAt ℝ (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ) 0 := by
  obtain ⟨θ, hθ⟩ := ht
  have hf := density_joint a b μ hB hb hc hθ hu
  refine (hf.differentiable.const_mul (zeta ^ (n C))).congr_of_eventuallyEq ?_
  filter_upwards [hθ.open_chart hu] with t hx
  exact limitValue_eq a b μ hB hb hc hx

omit [DecidableEq F] in
theorem limitPart_differentiable {K : ℕ} {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → IsOnePI C →
        DifferentiableAt ℝ (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ) 0) :
    DifferentiableAt ℝ (fun t => limitPart P Φ D nf na K (po t) (pi t) (q t) a b μ) 0 := by
  unfold limitPart
  refine DifferentiableAt.fun_sum fun n _ => DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun g hg =>
    DifferentiableAt.fun_sum fun C hc => DifferentiableAt.const_mul ?_ _
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

/-! ### The three amplitudes -/

variable {k K : ℕ}

/-- The self-energy of the open lepton is differentiable in the momentum. -/
theorem selfLimit_differentiable (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) {p : Vec}
    (h : -(LeptonFamilies.reach P Φ) ^ 2 < dot p p) (i j : Fin 4) :
    DifferentiableAt ℝ (fun p => selfLimit P Φ D k p i j) p := by
  have h1 : DifferentiableAt ℝ (fun t : Data 1 => selfLimit P Φ D k (t 0) i j) (fun _ => p) := by
    apply Joint.translate
    unfold selfLimit
    simp only [Matrix.of_apply]
    refine DifferentiableAt.const_mul (limitPart_differentiable fun C g hg hc => ?_) _
    exact limitValue_differentiable _ _ _ hA.toBlocks (hD.blocked (by omega))
      (.of_one hc (by decide)) (by simpa using hA.self_clear hc h)
      ((Chart.const p).add (Chart.port 0)).self_path
  exact h1.comp (f := fun q : Vec => (fun _ => q : Data 1)) p
    (differentiableAt_pi.2 fun _ => differentiableAt_id)

/-- The limit of the vacuum polarization of order `e^K`. -/
def vacuumLimit (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (p : Vec)
    (μ ν : Fin 4) : ℂ :=
  (1 / I) * limitPart P Φ D 0 2 K ![] ![] ![p, -p] ![] ![] ![μ, ν]

theorem vacuumLimit_tendsto (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hK : K ≤ 2 * k + 1) {p : Vec} (h : -(lightRadius P) ^ 2 < dot p p) (μ ν : Fin 4) :
    Tendsto (fun ε : ℝ => (1 / I) * onePIPart {P with ε := ε} Φ D 0 2 K ![] ![] ![p, -p] ![] ![]
      ![μ, ν]) (𝓝[>] 0) (𝓝 (vacuumLimit P Φ D K p μ ν)) := by
  refine Tendsto.const_mul _ (limitPart_tendsto fun C g hg hc => ?_)
  exact limitValue_tendsto _ _ _ hA.toBlocks (hD.blocked (by omega)) (.of_one hc (by decide))
    (hA.photon_clear hc h)

theorem vacuumLimit_differentiable (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hK : K ≤ 2 * k + 1) {p : Vec} (h : -(lightRadius P) ^ 2 < dot p p) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun p => vacuumLimit P Φ D K p μ ν) p := by
  have h1 : DifferentiableAt ℝ (fun t : Data 1 => vacuumLimit P Φ D K (t 0) μ ν)
      (fun _ => p) := by
    apply Joint.translate
    unfold vacuumLimit
    refine DifferentiableAt.const_mul (limitPart_differentiable fun C g hg hc => ?_) _
    exact limitValue_differentiable _ _ _ hA.toBlocks (hD.blocked (by omega))
      (.of_one hc (by decide)) (by simpa using hA.photon_clear hc h)
      ((Chart.const p).add (Chart.port 0)).photon_path
  exact h1.comp (f := fun q : Vec => (fun _ => q : Data 1)) p
    (differentiableAt_pi.2 fun _ => differentiableAt_id)

/-- The limit of the vertex of order `e^K` of the open lepton. -/
def coneVertex (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (p' p : Vec)
    (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (1 / I) * limitPart P Φ D 1 1 K
    (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)

/-- The vertex is a limit in the sense of the frozen definition. -/
theorem coneVertex_limit (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hK : K ≤ 2 * k + 1) {p' p : Vec} (h : VertexCone P Φ p' p) :
    IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C) K p' p (coneVertex P Φ D K p' p) := by
  intro μ i j
  refine Tendsto.const_mul _ (limitPart_tendsto fun C g hg hc => ?_)
  exact limitValue_tendsto _ _ _ hA.toBlocks (hD.blocked (by omega)) (.of_one hc (by decide))
    (hA.vertex_clear hc h)

/-- The vertex of the open lepton is differentiable in the pair of momenta. -/
theorem coneVertex_differentiable (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hK : K ≤ 2 * k + 1) {x : Data 2} (h : VertexCone P Φ (x 0) (x 1)) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun y : Data 2 => coneVertex P Φ D K (y 0) (y 1) μ i j) x := by
  apply Joint.translate
  unfold coneVertex
  simp only [Matrix.of_apply]
  refine DifferentiableAt.const_mul (limitPart_differentiable fun C g hg hc => ?_) _
  exact limitValue_differentiable _ _ _ hA.toBlocks (hD.blocked (by omega))
    (.of_one hc (by decide)) (by simpa using hA.vertex_clear hc h)
    (((Chart.const (x 0)).add (Chart.port 0)).vertex_path ((Chart.const (x 1)).add (Chart.port 1)))

omit [Fintype F] [DecidableEq F] in
theorem cone_open {x : Data 2} (h : VertexCone P Φ (x 0) (x 1)) :
    ∀ᶠ y : Data 2 in 𝓝 x, VertexCone P Φ (y 0) (y 1) := by
  have line (i : Fin 2) : Continuous (fun y : Data 2 => dot (y i) (y i)) := by
    simp only [dot_eq]
    fun_prop
  have sub : Continuous (fun y : Data 2 => dot (y 0 - y 1) (y 0 - y 1)) := by
    simp only [dot_eq]
    fun_prop
  exact ((line 0).continuousAt.eventually (lt_mem_nhds h.1)).and
    (((line 1).continuousAt.eventually (lt_mem_nhds h.2.1)).and
      (sub.continuousAt.eventually (lt_mem_nhds h.2.2)))

end

end QED.LeptonFamilies

end
