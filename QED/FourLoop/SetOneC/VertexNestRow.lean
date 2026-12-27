/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestTilt
public import QED.FourLoop.PowerCounting.FlowPhysical

/-!
# The nested form at tilted energies, for one graph and for a finite sum

A vertex graph obtained by attaching a polarization graph to the open line is the outer loop at
tilted energies around the continued value of the polarization graph. The statement holds for every
polarization graph with connected vertices, at every number of loops, and it is linear. So it holds
for every finite linear combination, with one common tilt.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

open Complex QED.PowerCounting QED.TwoLoop QED.WickModel QED.Graded QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel QED.ChainProof.RepsIntBB
open QED.TwoLoop.JointIntegralInvariance

/-! ### A linear form of the statement -/

/-- `Y` is the outer loop at tilted energies around a continuation of `T`, and the outer integrals
converge absolutely. -/
def Tilts (P : Params) (ε : ℝ) (p' p : Vec) (T : Vec → Fin 4 → Fin 4 → ℂ)
    (Y : Fin 4 → Fin 4 → Fin 4 → ℂ) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ H, Continues s T H ∧ ∀ μ i j,
    Integrable (tiltedKernel P ε p' p μ i j s H) ∧ Y μ i j = tiltedLoop P ε p' p μ i j s H

namespace Tilts

variable {P : Params} {ε : ℝ} {p' p : Vec} {T T' : Vec → Fin 4 → Fin 4 → ℂ}
  {Y Y' : Fin 4 → Fin 4 → Fin 4 → ℂ}

theorem loop_eq (μ i j : Fin 4) (s : ℝ) (H : ℂ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℂ) :
    tiltedLoop P ε p' p μ i j s H =
      (1 + (s : ℂ) * I) * ∫ k, tiltedKernel P ε p' p μ i j s H k := rfl

theorem zero : Tilts P ε p' p (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  refine .of_forall fun s => ⟨fun _ _ _ _ => 0, ⟨fun _ _ _ => differentiableOn_const _,
    fun _ _ _ _ _ => rfl⟩, fun μ i j => ?_⟩
  have e : tiltedKernel P ε p' p μ i j s (fun _ _ _ _ => 0) = fun _ => 0 := by
    funext k; simp [tiltedKernel]
  rw [loop_eq, e]
  exact ⟨integrable_zero _ _ _, by simp⟩

theorem add (h : Tilts P ε p' p T Y) (h' : Tilts P ε p' p T' Y') :
    Tilts P ε p' p (fun k a b => T k a b + T' k a b) (fun μ i j => Y μ i j + Y' μ i j) := by
  filter_upwards [h, h'] with s ⟨H, hc, hH⟩ ⟨H', hc', hH'⟩
  refine ⟨fun x y a b => H x y a b + H' x y a b, ⟨fun y a b => (hc.holomorphic y a b).add
    (hc'.holomorphic y a b), fun x y a b hx => by rw [hc.real x y a b hx, hc'.real x y a b hx]⟩,
    fun μ i j => ?_⟩
  obtain ⟨h1, h2⟩ := hH μ i j
  obtain ⟨h1', h2'⟩ := hH' μ i j
  have e : tiltedKernel P ε p' p μ i j s (fun x y a b => H x y a b + H' x y a b) =
      fun k => tiltedKernel P ε p' p μ i j s H k + tiltedKernel P ε p' p μ i j s H' k := by
    funext k
    simp only [tiltedKernel, mul_add, Finset.sum_add_distrib]
  rw [h2, h2', loop_eq, loop_eq, loop_eq, e, integral_add h1 h1']
  exact ⟨h1.add h1', by ring⟩

theorem scale (c : ℂ) (h : Tilts P ε p' p T Y) :
    Tilts P ε p' p (fun k a b => c * T k a b) (fun μ i j => c * Y μ i j) := by
  filter_upwards [h] with s ⟨H, hc, hH⟩
  refine ⟨fun x y a b => c * H x y a b, ⟨fun y a b => (hc.holomorphic y a b).const_mul c,
    fun x y a b hx => by rw [hc.real x y a b hx]⟩, fun μ i j => ?_⟩
  obtain ⟨h1, h2⟩ := hH μ i j
  have e : tiltedKernel P ε p' p μ i j s (fun x y a b => c * H x y a b) =
      fun k => c * tiltedKernel P ε p' p μ i j s H k := by
    funext k
    simp only [tiltedKernel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h2, loop_eq, loop_eq, e, integral_const_mul]
  exact ⟨h1.const_mul c, by ring⟩

/-- A list of graphs, each with its value. -/
theorem list {A : Type*} (l : List A) (T : A → Vec → Fin 4 → Fin 4 → ℂ)
    (Y : A → Fin 4 → Fin 4 → Fin 4 → ℂ) (h : ∀ e ∈ l, Tilts P ε p' p (T e) (Y e)) :
    Tilts P ε p' p (fun k a b => (l.map fun e => T e k a b).sum)
      (fun μ i j => (l.map fun e => Y e μ i j).sum) := by
  induction l with
  | nil => simpa using zero
  | cons e l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simpa using h.1.add (ih h.2)

theorem sum {A : Type*} (S : Finset A) (T : A → Vec → Fin 4 → Fin 4 → ℂ)
    (Y : A → Fin 4 → Fin 4 → Fin 4 → ℂ) (h : ∀ e ∈ S, Tilts P ε p' p (T e) (Y e)) :
    Tilts P ε p' p (fun k a b => ∑ e ∈ S, T e k a b) (fun μ i j => ∑ e ∈ S, Y e μ i j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert e S he ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert he] using h.1.add (ih h.2)

/-- The form with the prefactor of a vertex function. -/
theorem form (h : Tilts P ε p' p T Y) :
    TiltedForm P ε p' p T fun μ i j => (1 / I) * Y μ i j := by
  filter_upwards [h] with s ⟨H, hc, hH⟩
  exact ⟨H, hc, fun μ i j => congrArg _ (hH μ i j).2⟩

end Tilts

/-! ### One graph -/

attribute [-instance] QED.FourLoop.decidablePartner

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {B : Contraction 0 2 κ} {F : Type} [Fintype F]
  [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}

theorem external_attached (hc : External B) : External (attach B) := by
  obtain ⟨a₀, a₁, h⟩ := exists_legs hc.attached
  exact ⟨connected_attach h hc.connected, attached_attach B, by decide⟩

omit [Fintype F] [DecidableEq F] in
/-- The counterterms at the inner vertices are the same for all flavours, if this holds in the
attached graph. -/
theorem shared_inner (h : PowerCounting.Shared Φ D (attachGrade g) (attach B)) :
    PowerCounting.Shared Φ D g B := by
  intro φ hp f hf
  exact h (onFermions (fun _ => Φ.openLine) φ) ((preserves_attach Φ φ).2 hp)
    (electrons B (.inr f)) hf

theorem value_general {nf na M L : ℕ} {κ' : Fin M → Wick.VertexKind} {C : Contraction nf na κ'}
    (hL : loopCount C = L) (g' : Grading κ') (pOut pIn : Fin nf → Vec) (kIn : Fin na → Vec)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.contractionValue P Φ D C g' pOut pIn kIn αOut βIn μ =
      (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ * jointEnergyFirstIntegral L fun ℓ =>
        Graded.regulatedAmplitude P Φ D C g' pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ)
          αOut βIn μ := by
  subst hL
  exact QED.TwoLoop.ClassLimit.jointEnergyFirstIntegral_const_mul _ _

/-- **One attached graph at tilted energies.** -/
theorem tilts_attach (hc : External B)
    (hd : PowerCounting.Shared Φ D (attachGrade g) (attach B)) (hv : PV Φ.mass Φ.coeff)
    (hε : 0 < P.ε) (hm : Φ.mass Φ.openLine = P.m) (p' p : Vec) :
    Tilts P P.ε p' p
      (fun k u v => Graded.contractionValue P Φ D B g ![] ![] ![k, -k] ![] ![] ![u, v])
      (fun μ i j => I * Graded.contractionValue P Φ D (attach B) (attachGrade g) (fun _ => p')
        (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)) := by
  obtain ⟨a₀, a₁, h⟩ := exists_legs hc.attached
  obtain ⟨M, hM, a, ha⟩ := exists_route h p' p hc.connected
  have hloop := loopCount_attach h hc.connected
  have hrot := fun μ i j : Fin 4 => rotation_changed (P := P) (Φ := Φ) (D := D)
    (g := attachGrade g) hloop (external_attached hc) hd hv hε hM a (fun _ => p') (fun _ => p)
    (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)
  have hw := width_pos hε ![p', p]
  filter_upwards [extends_inner hc (shared_inner hd) hv hε, Ioo_mem_nhdsGT hw,
    eventually_all.2 fun μ => eventually_all.2 fun i => eventually_all.2 fun j => hrot μ i j]
    with s hin hs hr
  choose G hG using fun u v => (hin u v).1
  have hs1 := QED.ChainProof.SetALinkV.sq_le_shift ![p', p] hε hs.2.le 0
  have hs2 := QED.ChainProof.SetALinkV.sq_le_shift ![p', p] hε hs.2.le 1
  set A : ℂ := (((2 * Real.pi) ^ (4 * loopCount B) : ℝ) : ℂ)⁻¹
  set c : ℂ := (((2 * Real.pi) ^ 4 : ℝ) : ℂ)
  have hc0 : c ≠ 0 := by simp only [c]; norm_cast; positivity
  -- the integrand of the attached graph in the nested loop momenta
  have hamp (μ i j : Fin 4) (ℓ : Loops (loopCount B + 1)) :
      Graded.regulatedAmplitude P Φ D (attach B) (attachGrade g) (fun _ => p) (fun _ => p' - p)
        (lineMomentum₂ (attach B) (fun _ => p') (fun _ => p) (fun _ => p' - p) (matAct M ℓ + a))
        (fun _ => i) (fun _ => j) (fun _ => μ) = c * (1 / I) * ∑ u, ∑ v,
      outer P P.m μ i j (p' + ℓ 0) (p + ℓ 0) (ℓ 0) u v *
        innerAt P Φ D g B u v (ℓ 0) (Fin.tail ℓ) := by
    rw [← ha ℓ, nested, regulated_attach, hm]
    rfl
  have hR (μ i j : Fin 4) : Rotates (L := loopCount B + 1) s fun ℓ => ∑ u, ∑ v,
      outer P P.m μ i j (p' + ℓ 0) (p + ℓ 0) (ℓ 0) u v *
        innerAt P Φ D g B u v (ℓ 0) (Fin.tail ℓ) := by
    refine ((hr μ i j).scale (c * (1 / I))⁻¹).congr fun ℓ => ?_
    rw [hamp, inv_mul_cancel_left₀ (mul_ne_zero hc0 (by simp))]
  refine ⟨fun x y u v => A * ((1 + (s : ℂ) * I) ^ loopCount B * ∫ q, G u v (mk x y) (tilted s q)),
    ⟨fun y u v => (((hG u v).holomorphic hs.1 y).const_mul _).const_mul _, fun x y u v hx => ?_⟩,
    fun μ i j => ?_⟩
  · rw [← (hG u v).value hs.1 x hx y ((hin u v).2 _ (by simpa using hx)), value_general rfl]
    rfl
  · obtain ⟨h1, h2⟩ := nested_value P hε p' p hs.1 hs1 hs2 μ i j hG (hR μ i j)
    have e : tiltedKernel P P.ε p' p μ i j s (fun x y u v =>
        A * ((1 + (s : ℂ) * I) ^ loopCount B * ∫ q, G u v (mk x y) (tilted s q))) = fun k =>
        A * tiltedKernel P P.ε p' p μ i j s (fun x y u v =>
          (1 + (s : ℂ) * I) ^ loopCount B * ∫ q, G u v (mk x y) (tilted s q)) k := by
      funext k
      simp only [tiltedKernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [Tilts.loop_eq, e, integral_const_mul]
    refine ⟨h1.const_mul A, ?_⟩
    rw [value_general hloop, ← jointEnergyFirstIntegral_comp_matrix_add (loopCount B + 1) _ M hM a]
    have e2 : (fun ℓ : Loops (loopCount B + 1) =>
        Graded.regulatedAmplitude P Φ D (attach B) (attachGrade g)
        (fun _ => p) (fun _ => p' - p) (lineMomentum₂ (attach B) (fun _ => p') (fun _ => p)
          (fun _ => p' - p) ((fun s => ∑ r, M s r • ℓ r) + a)) (fun _ => i) (fun _ => j)
        (fun _ => μ)) = _ := funext fun ℓ => hamp μ i j ℓ
    rw [e2, QED.TwoLoop.ClassLimit.jointEnergyFirstIntegral_const_mul, h2]
    have e3 : (((2 * Real.pi) ^ (4 * (loopCount B + 1)) : ℝ) : ℂ)⁻¹ = A * c⁻¹ := by
      simp only [A, c]
      rw [← mul_inv, ← ofReal_mul, ← pow_add]
      rfl
    rw [e3]
    field_simp

end

end QED.FourLoop.DressedLoop.Nest

end
