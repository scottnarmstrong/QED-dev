/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.DiskAmplitude
public import QED.FourLoop.PowerCounting.PlaneGraph
public import QED.FourLoop.PowerCounting.PlaneStraight
public import QED.FourLoop.PowerCounting.SharpReflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The masses that a line of a graph can carry

The engine asks the momentum of every fermion line to avoid the mass shells of all leptons
(`QED.PowerCounting.Clear`). For a muon or a tau on its own mass shell this is impossible on the
open line, because of the electron. It is also not needed: the open line carries only its own lepton
`Φ.openLine`, and only the closed loops carry the other leptons. This file has the condition line by
line (`Carried`, `LineClear`, `LineGood`, `LineSafe`), and the statements of the engine about one
term of the partial-fraction expansion under this weaker condition.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Bridge
open QED.PowerCounting QED.PowerCounting.Plane QED.PowerCounting.Frame Metric
open scoped Classical Matrix Matrix.Norms.Operator

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type}

/-! ### The conditions -/

/-- The masses on the line `i`. An open fermion line carries only its own lepton. -/
def Carried (P : Params) (Φ : Lepton.Flavors F) (i : Line C) (M : ℝ) : Prop :=
  Sum.elim (fun f => ∃ x, (cycleOf f = none → x = Φ.openLine) ∧ Φ.mass x = M)
    (fun _ => M = P.mγ ∨ M = P.Λ) i

/-- With the energy shift `θ` no line meets the mass shell of a particle that it can carry. -/
structure LineClear (P : Params) (Φ : Lepton.Flavors F) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (C : Contraction nf na κ) (θ : Shift (n C)) : Prop where
  cont : Continuous θ
  allowance : ∀ i, ∃ m δ, Gap (coefficients C i) (extPart C po pi q i) θ m δ ∧
    ∀ M, Carried P Φ i M → m ^ 2 ≤ M ^ 2

/-- The same on the plane `U`, with external momenta `q` on the lines. -/
def LineGood (P : Params) (Φ : Lepton.Flavors F) (q : Line C → Vec) (U : Mat) : Prop :=
  ∀ i, ∃ K > 0, ∀ m, Carried P Φ i m → Lower U (coefficients C i) (q i) m K

/-- The same at one point. -/
def LineSafe (P : Params) (Φ : Lepton.Flavors F) (w : Line C → CVec) : Prop :=
  ∀ i m, Carried P Φ i m → denC m 0 (w i) ≠ 0

variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}

theorem Carried.occurs {i : Line C} {M : ℝ} (h : Carried P Φ i M) : occurs P Φ i M := by
  rcases i with f | u
  · obtain ⟨x, -, hx⟩ := h
    exact ⟨x, hx⟩
  · exact h

theorem carried_coloring (x : Color C F) (f : FermionLine C) :
    Carried P Φ (.inl f : Line C) (Φ.mass (coloring Φ x f.1)) := by
  refine ⟨_, fun h => ?_, rfl⟩
  have hc : coloring Φ x f.1 = (cycleOf f).elim Φ.openLine x := rfl
  rw [hc, h]
  rfl

/-- The condition of the engine is sufficient. -/
theorem line_clear {po pi : Fin nf → Vec} {q : Fin na → Vec} {θ : Shift (n C)}
    (h : Clear P Φ po pi q C θ) : LineClear P Φ po pi q C θ :=
  ⟨h.cont, fun i => by
    obtain ⟨m, δ, hg, hm⟩ := h.allowance i
    exact ⟨m, δ, hg, fun M hM => hm M hM.occurs⟩⟩

theorem line_good {q : Line C → Vec} {U : Mat} (h : Good P Φ q U) : LineGood P Φ q U := by
  intro i
  obtain ⟨K, hK, hm⟩ := h i
  exact ⟨K, hK, fun M hM => hm M hM.occurs⟩

/-! ### Partial fractions on the closed loops -/

/-- The resolvent identity on the closed loops. -/
def LoopResolvent (μ : F → ℝ) (r : Kernels (FermionLine C) F) : Prop :=
  ∀ f, cycleOf f ≠ none → ∀ x y, r f x = r f y - ((μ x : ℂ) ^ 2 - (μ y : ℂ) ^ 2) * (r f x * r f y)

theorem loop_resolvent {μ : F → ℝ} {r : Kernels (FermionLine C) F} (h : Resolvent μ r) :
    LoopResolvent μ r := fun f _ => h f

/-- The labels of the open fermion lines are those of the open lepton. -/
def Settled (Φ : Lepton.Flavors F) (A : Labels (FermionLine C) F) : Prop :=
  ∀ f, cycleOf f = none → A f = [Φ.openLine]

/-- An expansion in products of propagators, valid whenever the closed loops avoid the poles. -/
structure LoopExpansion (Φ : Lepton.Flavors F) (e : FermionLine C → ℕ)
    (v : Kernels (FermionLine C) F → ℂ) where
  ι' : Type
  [finite : Fintype ι']
  den : ι' → Labels (FermionLine C) F
  weight : ι' → ℂ
  pass : ∀ j, paid e (den j)
  settled : ∀ j, Settled Φ (den j)
  value : ∀ r, LoopResolvent Φ.mass r → v r = ∑ j, weight j * listed (den j) r

attribute [instance] LoopExpansion.finite

theorem carried_of_settled {A : Labels (FermionLine C) F} (hA : Settled Φ A) {i : Line C} {M : ℝ}
    (h : M ∈ full P (particle Φ A) i) : Carried P Φ i M := by
  rcases i with f | u
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨x, fun hf => by simpa [hA f hf] using hx, rfl⟩
  · change M ∈ [P.mγ, P.Λ] at h
    change M = P.mγ ∨ M = P.Λ
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h

theorem loop_kernels {ε : ℝ} {k : FermionLine C → CVec}
    (h : ∀ f x, cycleOf f ≠ none → denC (Φ.mass x) ε (k f) ≠ 0) :
    LoopResolvent Φ.mass (kernels Φ ε k) := by
  intro f hf x y
  apply inverse_pair (h f x hf) (h f y hf)
  unfold denC
  ring

/-! ### Consequences of the conditions -/

section Clear

variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {θ : Shift (n C)}

theorem LineClear.final (h : LineClear P Φ po pi q C θ) (x : Loops (n C)) {ε : ℝ} (hε : 0 ≤ ε)
    {i : Line C} {M : ℝ} (hM : Carried P Φ i M) : denC M ε (along po pi q C θ x i) ≠ 0 := by
  obtain ⟨m, δ, hg, hm⟩ := h.allowance i
  exact hg.final_ne (hm _ hM) hε x

theorem LineClear.valid (h : LineClear P Φ po pi q C θ) (x : Loops (n C)) {ε : ℝ} (hε : 0 ≤ ε) :
    LoopResolvent Φ.mass
      (kernels Φ ε (fun f : FermionLine C => along po pi q C θ x (.inl f))) :=
  loop_kernels fun _ y hf => h.final x hε ⟨y, fun hn => absurd hn hf, rfl⟩

theorem LineClear.safe (h : LineClear P Φ po pi q C θ) (x : Loops (n C)) :
    LineSafe P Φ (along po pi q C θ x) := fun _ _ hm => h.final x le_rfl hm

theorem LineClear.open_path {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}
    (h : LineClear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalCurve po pi q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), LineClear P Φ (po t) (pi t) (q t) C θ := by
  choose m δ hg hM using h.allowance
  let r (t : ℝ) := extPart C (po t) (pi t) (q t)
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ‖cv (r t i) - cv (r 0 i)‖ ≤ room (δ i) (m i) (r 0 i) :=
    eventually_all.mpr fun i => close_vec (k := fun t => cv (r t i))
      (EntireLift.continuous (hu.line i)) rfl (hg i).positive
  filter_upwards [hh] with t ht
  exact ⟨h.cont, fun i => ⟨m i, δ i / 2, (hg i).stable (ht i), hM i⟩⟩

theorem line_good_base (h : LineClear P Φ po pi q C 0) :
    LineGood P Φ (extPart C po pi q) Plane.diag := by
  intro i
  obtain ⟨m, δ, hg, hl⟩ := h.allowance i
  refine ⟨18 / δ, div_pos (by norm_num) hg.positive, fun M hm x => ?_⟩
  rw [base_eq]
  exact hg.coercive (hl M hm) x

end Clear

section Good

variable {q : Line C → Vec} {U : Mat}

theorem LineGood.near (h : LineGood P Φ q U) : ∀ᶠ V in 𝓝 U, LineGood P Φ q V := by
  choose b hb hl using h
  refine eventually_all.mpr fun i => ?_
  filter_upwards [nearby U (q i) (hb i)] with V hv
  exact ⟨2 * b i, mul_pos (by norm_num) (hb i), fun m hm => (hl i _ hm).near (hb i) hv⟩

theorem LineGood.safe (h : LineGood P Φ q U) (x : Loops (n C)) : LineSafe P Φ (lines q U x) := by
  intro i m hm
  obtain ⟨_, _, hl⟩ := h i
  exact (hl m hm).ne x

theorem LineGood.valid (h : LineGood P Φ q U) (x : Loops (n C)) :
    LoopResolvent Φ.mass (kernels Φ 0 (fun f => lines q U x (.inl f))) :=
  loop_kernels fun _ y hf => h.safe x _ _ ⟨y, fun hn => absurd hn hf, rfl⟩

theorem LineGood.joint (h : LineGood P Φ q U) :
    ∀ᶠ z : (Line C → Vec) × Mat in 𝓝 (q, U), LineGood P Φ z.1 z.2 := by
  choose b hb hl using h
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun z : (Line C → Vec) × Mat => ‖z.2 - U‖ + ‖z.1 i - q i‖) :=
    (continuous_snd.sub continuous_const).norm.add
      (((continuous_apply i).comp continuous_fst).sub continuous_const).norm
  have ht : ∀ᶠ z : (Line C → Vec) × Mat in 𝓝 (q, U),
      ‖z.2 - U‖ + ‖z.1 i - q i‖ < margin (b i) (growthAt U (q i)) :=
    hc.continuousAt.eventually_lt continuousAt_const (by
      simpa using margin_pos (hb i) (growth_pos U (q i)))
  exact ht.mono fun z hz => ⟨2 * b i, mul_pos (by norm_num) (hb i), fun m hm =>
    (hl i m hm).joint (hb i) hz.le⟩

theorem line_good_compact {X : Type} [TopologicalSpace X] [CompactSpace X]
    {A : X → Mat} (hA : Continuous A) {Q : ℝ → Line C → Vec}
    (hQ : ContinuousAt Q 0) (h : ∀ x, LineGood P Φ (Q 0) (A x)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, LineGood P Φ (Q t) (A x) := by
  suffices hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Set.univ, LineGood P Φ (Q t) (A x) by simpa using hh
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  have ht : Tendsto (fun z : ℝ × X => (Q z.1, A z.2)) (𝓝 (0, x)) (𝓝 (Q 0, A x)) :=
    (hQ.tendsto.comp (continuous_fst.tendsto _)).prodMk_nhds
      ((hA.comp continuous_snd).tendsto _)
  exact ht.eventually (h x).joint

theorem line_good_reflected (h : LineGood P Φ q (RealForm.plane 0)) :
    LineGood P Φ q RealForm.reflectedPlane := by
  intro i
  obtain ⟨b, hb, hx⟩ := h i
  refine ⟨b, hb, fun m hm x => ?_⟩
  rw [RealForm.reflected_point, RealForm.den_bar, norm_conj]
  exact hx m hm x

end Good

section Safe

variable {w : Line C → CVec}

theorem LineSafe.bar (h : LineSafe P Φ w) : LineSafe P Φ (RealForm.bar w) := by
  intro i m hm
  rw [show RealForm.bar w i = fun j => (starRingEnd ℂ) (w i j) from rfl, RealForm.den_bar]
  exact (map_ne_zero _).mpr (h i m hm)

theorem LineSafe.mul {M : Matrix (Fin 4) (Fin 4) ℝ} (hw : LineSafe P Φ w) (h : Orth M) :
    LineSafe P Φ (fun i => cm M *ᵥ w i) := by
  intro i m hm
  rw [den_mul h]
  exact hw i m hm

theorem line_skeleton (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    {d : ℝ} (hd : d ≠ 0) (hw : LineSafe P Φ w) :
    Continues (fun t => skeleton {P with ε := d * prescriptionAt t} Φ D g α β lor (sliced w t))
      (reduced P Φ D g α β lor w 0) := by
  unfold skeleton reduced
  apply Continues.mul
  · exact Continues.prod _ fun f _ => axis_number P Φ D g α β lor w (.inl f)
  · refine Continues.prod _ (fun u _ => ?_)
    apply (axis_number P Φ D g α β lor w (.inr u)).mul
    refine axis_list hd (w (.inr u)) (l := [P.mγ, P.Λ]) ?_
    intro m hm
    apply hw
    simpa only [Carried, Sum.elim_inr, List.mem_cons, List.not_mem_nil, or_false] using hm

end Safe

/-! ### One term of the expansion -/

section Term

variable (P Φ D g)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable {A : Labels (FermionLine C) F} {θ : Shift (n C)}

theorem line_piece (po pi : Fin nf → Vec) (q : Fin na → Vec) (hc : External C)
    (ha : Permitted α β C) (ht : LineClear P Φ po pi q C θ) (h : paid (massCount α β) A)
    (hA : Settled Φ A) (c : ℂ) :
    Passage (L := n C)
      (fun ε x => c * (skeleton {P with ε} Φ D g α β lor (lineMomentum₂ C po pi q x) *
        denoms ε (particle Φ A) (fun f => lineMomentum₂ C po pi q x (.inl f))))
      (fun ε x => c * (reduced P Φ D g α β lor (along po pi q C θ x) ε *
        listed A (kernels Φ ε (fun f => along po pi q C θ x (.inl f))))) := by
  obtain ⟨h₁, h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose m δ hg hm using ht.allowance
  have hl (i : Line C) (M : ℝ) (hM : M ∈ full P (particle Φ A) i) : (m i) ^ 2 ≤ M ^ 2 :=
    hm i M (carried_of_settled hA hM)
  have hh := controlled (N := lifted (C := C) P Φ D g α β lor) ht.cont hl hg
    (proper P α β ha (paid_map Φ h)) h₁ h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c
  refine hh.congr ?_ ?_
  · intro ε _ x
    rw [pieces, PowerCounting.lineG_cv (N := numerators P Φ D g α β lor C)
      (fun i => lifted_real P Φ D g α β lor i)]
    simp only [momentum_eq]
    rfl
  · intro ε _ x
    rw [reduced_piece]
    rfl

theorem line_plane_piece {q : Line C → Vec} {B : ℂ → Mat} (hc : External C)
    (ha : Permitted α β C) (hB : Entire B) (ht : LineGood P Φ q (B 0))
    (h : paid (massCount α β) A) (hA : Settled Φ A) (c : ℂ) :
    Controlled (fun z x =>
      c * (reduced P Φ D g α β lor (lines q (B z) x) 0 *
        listed A (kernels Φ 0 (fun f => lines q (B z) x (.inl f))))) := by
  obtain ⟨_, h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose b hb hg using ht
  have hl (i : Line C) (m : ℝ) (hm : m ∈ full P (particle Φ A) i) :
      Lower (B 0) (coefficients C i) (q i) m (b i) := hg i m (carried_of_settled hA hm)
  have hh := product (N := lifted (C := C) P Φ D g α β lor) hB hb hl
    (proper P α β ha (paid_map Φ h)) h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c
  exact congr_control hh (Eventually.of_forall fun z => funext fun x => by
    dsimp only
    rw [reduced_piece]; rfl)

theorem line_disk_piece {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec} (hc : External C)
    (ha : Permitted α β C) (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ)
    (h : paid (massCount α β) A) (hA : Settled Φ A) (c : ℂ) (hu : ExternalCurve po pi q) :
    UniformDisk (fun t x =>
      c * (reduced P Φ D g α β lor (along (po t) (pi t) (q t) C θ x) 0 *
        listed A (kernels Φ 0 (fun f => along (po t) (pi t) (q t) C θ x (.inl f))))) := by
  obtain ⟨_, h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose m δ hg hm using ht.allowance
  have hl (i : Line C) (M : ℝ) (hM : M ∈ full P (particle Φ A) i) : (m i) ^ 2 ≤ M ^ 2 :=
    hm i M (carried_of_settled hA hM)
  have hh := disk_product (N := lifted (C := C) P Φ D g α β lor)
    (q := fun t => extPart C (po t) (pi t) (q t)) ht.cont hl hg
    (proper P α β ha (paid_map Φ h)) h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c (fun i => hu.line i)
  exact hh.congr fun t x => by rw [reduced_piece]; rfl

end Term

end

end QED.LeptonFamilies

end
