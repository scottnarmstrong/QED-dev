/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkTilt
public import QED.FourLoop.SetFour.LinkGain
public import QED.TwoLoop.PauliZero

/-!
# The rotation for an electron at rest

The incoming electron is at rest and the outgoing electron has the momentum `boostMomentum m Q`. The
path of the full rotation then needs a shift `δ` of the first loop energy only (`restRoute`). A line
is on the safe side of the path if its energy at the origin of the loop momenta, with the shift, is
smaller than its mass (`safe_rest`). `Corner` is the set of the prescriptions `0 ≤ ε ≤ 1` and of
the small squared momentum transfers `0 ≤ Q ≤ Q₀`, and `shellRoute` is the path over it with the
values of `δ` and `Q₀` fixed in terms of the masses.
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.TwoLoop.PauliZero (restMomentum boostMomentum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)

/-- The path with the shift `δ` of the first loop energy. -/
def restRoute {Ω : Type*} [TopologicalSpace Ω] (ε : Ω → ℝ) (h0 : ∀ ω, 0 ≤ ε ω)
    (h1 : ∀ ω, ε ω ≤ 1) (hc : Continuous ε) (δ : ℝ) : Route Ω where
  ε := ε
  c := fun _ => ![δ, 0, 0]
  β := fun _ => 0
  ε_nonneg := h0
  ε_le := h1
  ε_cont := hc
  c_cont := continuous_const
  β_cont := continuous_const

section Safe

variable {Ω : Type*} [TopologicalSpace Ω] {R : Route Ω} {r : Fin 3 → ℤ} {q : Ω → Fin 4 → ℝ}
  {M N b δ : ℝ}

theorem low_rest {w : ℝ} (hb : b < M) (hw : |w| ≤ b) :
    Low 0 w M (min 1 (M ^ 2 - b ^ 2)) := by
  have h0 : 0 ≤ b := (abs_nonneg w).trans hw
  have h1 : 0 < M ^ 2 - b ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hb h0 two_ne_zero)
  refine ⟨lt_min one_pos h1, min_le_left _ _, fun κ => ?_⟩
  have h2 : w ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs w]
    exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have h3 := mul_le_mul_of_nonneg_right (min_le_left 1 (M ^ 2 - b ^ 2)) (sq3_nonneg κ)
  have h4 := min_le_right 1 (M ^ 2 - b ^ 2)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  linarith

/-- **An electron at rest.** A line is safe if its energy at vanishing loop momenta, with the shift
`δ` of the first loop energy, stays below its mass. -/
theorem safe_rest {ε : Ω → ℝ} {h0 : ∀ ω, 0 ≤ ε ω} {h1 : ∀ ω, ε ω ≤ 1} {hc : Continuous ε}
    (hb : b < M) (h : ∀ ω, |q ω 0 + r 0 * δ| ≤ b) : Safe (restRoute ε h0 h1 hc δ) r q M := by
  refine ⟨_, fun ω => low_rest hb (le_of_eq_of_le ?_ (h ω))⟩
  simp [height, restRoute, Fin.sum_univ_three]

theorem Low.mass {β : Fin 3 → ℝ} {w η : ℝ} (h : Low β w M η) (hM : 0 ≤ M) (hN : M ≤ N) :
    Low β w N η :=
  ⟨h.pos, h.le_one, fun κ => (h.le κ).trans (by gcongr)⟩

theorem Safe.mass (h : Safe R r q M) (hM : 0 ≤ M) (hN : M ≤ N) : Safe R r q N :=
  h.imp fun _ hη ω => (hη ω).mass hM hN

end Safe

/-! ### The canonical pair of momenta -/

/-- Prescriptions `0 ≤ ε ≤ 1` and squared momentum transfers `0 ≤ Q ≤ Q₀`. -/
abbrev Corner (Q₀ : ℝ) := {x : ℝ × ℝ // x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Q₀}

/-- The largest squared momentum transfer. -/
noncomputable def topQ (X : Params) : ℝ := X.m * X.mγ / 4

theorem topQ_pos {X : Params} (h : Physical X) : 0 < topQ X := by
  have := h.hm; have := h.hγ; unfold topQ; positivity

/-- The path over `Corner (topQ X)`. The shift is a quarter of the photon mass. -/
noncomputable def shellRoute (X : Params) : Route (Corner (topQ X)) :=
  restRoute (fun ω => ω.1.1) (fun ω => ω.2.1.1) (fun ω => ω.2.1.2)
    (continuous_fst.comp continuous_subtype_val) (X.mγ / 4)

@[simp] theorem shellRoute_ε (X : Params) (ω : Corner (topQ X)) : (shellRoute X).ε ω = ω.1.1 := rfl

/-- The momentum transfer. -/
noncomputable def shellQ (m : ℝ) (Q : ℝ) : Fin 4 → ℝ := boostMomentum m Q - restMomentum m

theorem shellQ_zero (m Q : ℝ) : shellQ m Q 0 = Q / (2 * m) := by
  simp [shellQ, boostMomentum, restMomentum]

theorem continuous_shellQ (m : ℝ) : Continuous (shellQ m) := by
  unfold shellQ boostMomentum
  refine Continuous.sub ?_ continuous_const
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem shellQ_bound (m Q₀ : ℝ) : ∃ B, ∀ Q ∈ Icc (0 : ℝ) Q₀, ‖shellQ m Q‖ ≤ B :=
  isCompact_Icc.exists_bound_of_continuousOn (continuous_shellQ m).continuousOn

theorem shellQ_small {X : Params} (h : Physical X) (ω : Corner (topQ X)) :
    0 ≤ shellQ X.m ω.1.2 0 ∧ shellQ X.m ω.1.2 0 ≤ X.mγ / 8 := by
  have hm := h.hm
  rw [shellQ_zero]
  refine ⟨div_nonneg ω.2.2.1 (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have := ω.2.2.2
  unfold topQ at this
  linarith

/-- A line whose offset is a multiple of the momentum transfer plus a multiple of the momentum of
the electron at rest. -/
noncomputable def shellLine (X : Params) (x y : ℝ) (ω : Corner (topQ X)) : Fin 4 → ℝ :=
  x • restMomentum X.m + y • shellQ X.m ω.1.2

section Lines

variable {X : Params} {m' : ℕ} {a : Fin m' → Fin 3 → ℤ} {j : Fin m'} {r : Fin 3 → ℤ} {x y M : ℝ}

theorem ray_shell (hr : r = a j ∨ r = -a j) (x y : ℝ) :
    Ray (shellRoute X) a j r (shellLine X x y) := by
  refine ⟨hr, ?_, ?_⟩
  · exact continuous_const.add (((continuous_shellQ X.m).comp
      (continuous_snd.comp continuous_subtype_val)).const_smul y)
  · obtain ⟨B, hB⟩ := shellQ_bound X.m (topQ X)
    refine ⟨‖x • restMomentum X.m‖ + ‖y‖ * B, fun ω => (norm_add_le _ _).trans ?_⟩
    rw [norm_smul y]
    have := hB _ ω.2.2
    gcongr

theorem shellLine_zero (x y : ℝ) (ω : Corner (topQ X)) :
    shellLine X x y ω 0 = x * X.m + y * shellQ X.m ω.1.2 0 := by
  simp [shellLine, restMomentum]

/-- Photon lines: the first photon and the third. The mass is half of the photon mass, or more. -/
theorem safe_photon (h : Physical X) (hr : r 0 = 0 ∧ y = 0 ∨ r 0 = 1 ∧ (y = 0 ∨ y = -1) ∨
    r 0 = -1 ∧ (y = 0 ∨ y = 1)) (hM : X.mγ / 2 ≤ M) :
    Safe (shellRoute X) r (shellLine X 0 y) M := by
  have hγ := h.hγ
  refine safe_rest (b := X.mγ / 4) (by linarith) fun ω => ?_
  obtain ⟨h1, h2⟩ := shellQ_small h ω
  rw [shellLine_zero, abs_le]
  rcases hr with ⟨hr, rfl⟩ | ⟨hr, rfl | rfl⟩ | ⟨hr, rfl | rfl⟩ <;> rw [hr] <;> push_cast <;>
    constructor <;> linarith

/-- The electron lines between the absorption of the first and of the last photon. -/
theorem safe_open (h : Physical X) (hr : r 0 = -1) (hM : X.m ≤ M) :
    Safe (shellRoute X) r (shellLine X 1 1) M := by
  have hγ := h.hγ
  have hm := h.hm
  have ht := h.ht
  refine safe_rest (b := X.m - X.mγ / 8) (by linarith) fun ω => ?_
  obtain ⟨h1, h2⟩ := shellQ_small h ω
  rw [shellLine_zero, abs_le, hr]
  push_cast
  constructor <;> linarith

/-- The lines of the closed loop. -/
theorem safe_loop (h : Physical X) (hr : |r 0| ≤ 1) (hy : |y| ≤ 1) (hM : X.m ≤ M) :
    Safe (shellRoute X) r (shellLine X 0 y) M := by
  have hγ := h.hγ
  have hm := h.hm
  have ht := h.ht
  refine safe_rest (b := 3 * X.mγ / 8) (by linarith) fun ω => ?_
  obtain ⟨h1, h2⟩ := shellQ_small h ω
  have h3 : |((r 0 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hr
  rw [shellLine_zero, zero_mul, zero_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (by positivity : 0 ≤ X.mγ / 4)]
  have := mul_le_mul_of_nonneg_right hy h1
  have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ X.mγ / 4)
  linarith

end Lines

end QED.FourLoop.Link

end
