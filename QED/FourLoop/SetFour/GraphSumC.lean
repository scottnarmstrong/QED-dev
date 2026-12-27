/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphPiece
public import QED.FourLoop.SetFour.GraphLimit
public import QED.FourLoop.SetFour.GraphVertex
public import QED.FourLoop.SetFour.GraphPowerC
public import QED.FourLoop.SetFour.GraphReroute
public import QED.FourLoop.SetFour.GraphInside

/-!
# Group IV(c) as a finite sum of rational integrands

The integral of one graph and one flavour does not converge absolutely. So the terms of the sum are
the pieces of `GraphPiece`: one flavour, one line of the loop, one part of the difference of the
propagators.

* `host_integral`: the sum over the flavours of the kernels of one graph, integrated, as the sum of
  the integrals of its pieces;
* `termC`, `mainC`, `restC`: the terms of the group, their coefficients at `ε = 0` and the parts of
  the coefficients with a factor `ε`. The graphs without counterterm have the coefficient of the
  flavour. Of the counterterms there remain `e² d₂` times the graph without inner photon, the
  relative mass shift times the graphs with a mass insertion, and `ε` times the graphs with one
  scalar denominator more on the open electron;
* `valueC`: the energy-first integral of a term;
* `amplitudeIVc_eq`: the amplitude of the group at small transfers and small `ε > 0`;
* `linkProj_IVc`: **the projection of the limit `ε → 0⁺`** as a sum of absolutely convergent
  integrals over the contours with the energies `i k₀ + β b`, for every small `β > 0`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Linear realize)
open QED.ChainPilot.Marked (Rule)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.RepsIntBB (cv dotC denC epC phC)
open QED.ChainProof.SetECtNumLink (axis linkProj)
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.PowerCounting (Packed)
open QED.FourLoop.QuenchedLoop.Rows (unitMass massShift)
open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Ring

/-! ### Mass insertions on the open electron -/

theorem lineProd_sites : ∀ (n : ℕ) (N : Fin (n + 1) → Mat) (z : Fin (n + 1) → ℂ)
    (S : Fin n → Mat), lineProd n (fun j => z j • N j) S = (∏ j, z j) • lineProd n N S
  | 0, _, _, _ => by simp [lineProd]
  | n + 1, N, z, S => by
    simp only [lineProd, lineProd_sites n, Fin.prod_univ_castSucc (n := n + 1), smul_mul_assoc,
      mul_smul_comm, smul_smul]

theorem lineProd_one {n : ℕ} {N N' : Fin (n + 1) → Mat} (S : Fin n → Mat) (v : Fin (n + 1)) {z : ℂ}
    (hv : N v = z • N' v) (h : ∀ j, j ≠ v → N j = N' j) :
    lineProd n N S = z • lineProd n N' S := by
  have e : N = fun j => (if j = v then z else 1) • N' j := by
    funext j
    by_cases hj : j = v
    · subst hj
      simpa using hv
    · simpa [hj] using h j hj
  rw [e, lineProd_sites, Finset.prod_ite_eq' Finset.univ v fun _ => z]
  simp

/-- **The integrand of a graph with a mass insertion** on the open electron, as a sum over the
flavours of the loop. -/
theorem raw_massC_eq_hostKer (i : Fin 6) (v : Fin 2) (P : Params) (ε : ℝ) (p' p : Fin 4 → ℝ)
    (α β μ : Id) (ℓ : Fin 3 → Fin 4 → ℝ) :
    raw { P with ε } unitMass (massC i v) p' p (α, β, μ) ℓ =
      (-I * ((P.e ^ 2 * P.m : ℝ) : ℂ)) * -∑ f, ((flavors P).coeff f : ℂ) *
        hostKer (massC i v) P ((flavors P).mass f) ε (fun s => cv (ℓ s)) p' p μ α β := by
  have h0 {b : ℕ} (f : Fields) (d : Fin b → Id) (κ : Fin 4 → ℝ) {r : Rule b}
      (h : ∃ x, r = .gauge x) : siteMat { P with ε } unitMass f μ d κ r = siteK P.e μ d r := by
    obtain ⟨x, rfl⟩ := h
    rfl
  have h1 (f : Fields) (d : Fin 6 → Id) (κ : Fin 4 → ℝ) (s : Fin 4) :
      siteMat { P with ε } unitMass f μ d κ (loopFour id i s) =
        siteK P.e μ d (loopFour id i s) := by
    refine h0 _ _ _ ?_
    fin_cases s <;> exact ⟨_, rfl⟩
  have h5 (d : Fin 6 → Id) (κ : Fin 4 → Fin 4 → ℝ) (S : Fin 3 → Mat) :
      lineProd 3 (fun j => siteMat { P with ε } unitMass (.inl 0) μ d (κ j)
        (withMass (lineThree id) v.castSucc j)) S = (-I * ((P.e ^ 2 * P.m : ℝ) : ℂ)) •
          lineProd 3 (fun j => siteK P.e μ d (withMass (lineThree id) v.castSucc j)) S := by
    refine lineProd_one S v.castSucc.succ ?_ fun j hj => ?_
    · simp only [withMass, Fin.insertNth_apply_same]
      exact siteMat_unitMass { P with ε } (.inl 0) μ d _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [withMass, Fin.insertNth_apply_succAbove]
      exact h0 _ _ _ (gauge_lineThree id j)
  have h2 (A : ℝ) (κ : Linear 3) : propMat A ε (realize p' p ℓ κ) =
      (1 / I) • epC A ε (momC p' p (fun s => cv (ℓ s)) κ) := by
    rw [momC_cv, ChainProof.RepsIntBB.epC_cv, propMat]
  have h3 (j : Fin 3) (a b : Id) : Mixed.light { P with ε } (realize p' p ℓ (threeMomenta j)) a b =
      (1 / I) * phC P.mγ P.Λ ε (momC p' p (fun s => cv (ℓ s)) (threeMomenta j)) a b := by
    rw [momC_cv, ChainProof.RepsIntBB.phC_cv]
    rfl
  have h4 : flavors { P with ε } = flavors P := rfl
  rw [raw_wordHost]
  simp only [h4, h1, h5, h2, h3, hostKer, tipIndex, Sum.elim_inl,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-! ### One graph -/

theorem coeff_zero {P : Params} (hp : Regulated P) : ∑ f, ((flavors P).coeff f : ℂ) = 0 := by
  have h : ∑ f, (flavors P).coeff f = 0 := by
    have := hp.ha
    simp [flavors, Lepton.leptonFlavors, Fin.sum_univ_three, QED.WickModel.Params.loopCoeff]
    linarith
  exact_mod_cast h

section Host

variable (H : Host) (X : Params) (h : ∀ s, Packed (lineRow H) (decaysAt H 1 s))

/-- The sum over the flavours of the kernels of a graph, with the sign of the loop, at real loop
momenta and at the transfer `t` along the axis `a`. -/
noncomputable def flavourKer (ε : ℝ) (a : Fin 3) (t : ℝ) (μ i j : Fin 4)
    (ℓ : Fin H.l → Fin 4 → ℝ) : ℂ :=
  -∑ f, ((flavors X).coeff f : ℂ) * hostKer H X ((flavors X).mass f) ε (fun s => cv (ℓ s))
    (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a) μ i j

/-- The label of a piece: the flavour, the line of the loop, the part of the difference. -/
abbrev PieceKey := Fields × Fin (H.c + 1) × Bool

/-- The integrand of a piece. -/
noncomputable def pieceOf (x : PieceKey H) : Integrand :=
  pieceIntegrand H X ((flavors X).mass x.1) x.2.1 x.2.2 (h x.2.1)

variable {H X}

theorem flavourKer_eq (hX : Regulated X) {ε : ℝ} (hε : ε ≠ 0) (a : Fin 3) (t : ℝ) (μ i j : Fin 4)
    (ℓ : Fin H.l → Fin 4 → ℝ) : flavourKer H X ε a t μ i j ℓ =
      ∑ x : PieceKey H, -((flavors X).coeff x.1 : ℂ) *
        (pieceOf H X h x).entry a μ i j ε t fun s => cv (ℓ s) := by
  have hD (A : ℝ) (r : Fin (H.c + 1)) : denC A ε (momC (restMomentum X.m + (t / 2) • axis a)
      (restMomentum X.m - (t / 2) • axis a) (fun s => cv (ℓ s)) (H.ring r)) ≠ 0 := by
    rw [momC_ring A]
    exact den_real_ne (hostLines H X.m A X.mγ X.Λ) a hε t ℓ (.inr (.inl r))
  rw [flavourKer, sum_hostKer (coeff_zero hX) (fun f r => hD _ r) (fun r => hD X.m r)]
  simp only [Fintype.sum_prod_type, ← Finset.sum_neg_distrib, neg_mul]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun two _ => ?_
  rw [loopKer_piece _ s (h s) two fun x => den_real_ne _ a hε t ℓ x]
  rfl

/-- **One graph**: the sum over the flavours is integrable, and its integral is the sum of the
integrals of the pieces. -/
theorem host_integral (hX : Regulated X) {ε : ℝ} (hε : ε ≠ 0) (a : Fin 3) (t : ℝ) (μ i j : Fin 4)
    (hi : ∀ x, jointEnergyFirstIntegrable H.l fun ℓ =>
      (pieceOf H X h x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ)) :
    jointEnergyFirstIntegrable H.l (flavourKer H X ε a t μ i j) ∧
      jointEnergyFirstIntegral H.l (flavourKer H X ε a t μ i j) =
        ∑ x : PieceKey H, -((flavors X).coeff x.1 : ℂ) * jointEnergyFirstIntegral H.l fun ℓ =>
          (pieceOf H X h x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) := by
  have e : flavourKer H X ε a t μ i j = fun ℓ => ∑ x : PieceKey H, -((flavors X).coeff x.1 : ℂ) *
      (pieceOf H X h x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) :=
    funext fun ℓ => flavourKer_eq h hX hε a t μ i j ℓ
  rw [e]
  exact ⟨GradedProof.X0.jointEnergyFirstIntegrable_sum' _ fun x _ =>
      TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _ (hi x),
    GradedProof.SE2.jointEnergyFirstIntegral_sum _ _ _ fun x _ => hi x⟩

end Host

/-! ### One scalar denominator more on the open electron -/

/-- The denominator of the line `v` of the open electron in a piece. -/
def openIx (H : Host) (v : Fin H.m) : (two : Bool) → PieceIx H two
  | false => .inl v
  | true => .inl (.inl v)

theorem den_open (H : Host) (X : Params) (M : ℝ) (s : Fin (H.c + 1)) (v : Fin H.m) (a : Fin 3)
    (ε t : ℝ) (ℓ : Fin H.l → Fin 4 → ℝ) : ∀ two,
    (pieceLines H s X.m M X.mγ X.Λ two).den a ε t (fun s => cv (ℓ s)) (openIx H v two) =
      feyn X.m ε (realize (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) ℓ (H.electron v)) := by
  have key : (hostLines H X.m M X.mγ X.Λ).den a ε t (fun s => cv (ℓ s)) (.inl v) =
      feyn X.m ε (realize (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) ℓ (H.electron v)) := by
    rw [ProjLines.den, ← momC_open M v, momC_cv, ProjLines.dotV_self]
    simp only [feyn, cv, Minkowski.dot, Fin.sum_univ_four, Fin.sum_univ_three, Minkowski.metric,
      hostLines, Sum.elim_inl]
    simp
    ring
  rintro (_ | _) <;> exact key

theorem mass_openIx (H : Host) (m M μ Λ : ℝ) (s : Fin (H.c + 1)) (v : Fin H.m) :
    ∀ two, (pieceLines H s m M μ Λ two).M (openIx H v two) = m := by
  rintro (_ | _) <;> rfl

section Scalar

variable (H : Host) (X : Params) (h : ∀ s, Packed (lineRow H) (decaysAt H 1 s)) (v : Fin H.m)

/-- A piece with one scalar denominator more, that of the line `v` of the open electron. -/
noncomputable def scalarOf (x : PieceKey H) : Integrand :=
  (pieceOf H X h x).addLine (openIx H v x.2.2) ((pieceOf H X h x).lines.M (openIx H v x.2.2))

variable {H X}

/-- `host_integral` with one scalar denominator more on the open electron. -/
theorem scalar_integral (hX : Regulated X) {ε : ℝ} (hε : ε ≠ 0) (a : Fin 3) (t : ℝ)
    (μ i j : Fin 4) (hi : ∀ x, jointEnergyFirstIntegrable H.l fun ℓ =>
      (scalarOf H X h v x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ)) :
    let G := fun ℓ => (feyn X.m ε (realize (restMomentum X.m + (t / 2) • axis a)
      (restMomentum X.m - (t / 2) • axis a) ℓ (H.electron v)))⁻¹ * flavourKer H X ε a t μ i j ℓ
    jointEnergyFirstIntegrable H.l G ∧ jointEnergyFirstIntegral H.l G =
      ∑ x : PieceKey H, -((flavors X).coeff x.1 : ℂ) * jointEnergyFirstIntegral H.l fun ℓ =>
        (scalarOf H X h v x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) := by
  intro G
  have e : G = fun ℓ => ∑ x : PieceKey H, -((flavors X).coeff x.1 : ℂ) *
      (scalarOf H X h v x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) := by
    funext ℓ
    simp only [G]
    rw [flavourKer_eq h hX hε, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 := (pieceOf H X h x).entry_addLine (openIx H v x.2.2) a μ i j ε t fun s => cv (ℓ s)
    have e2 := den_open H X ((flavors X).mass x.1) x.2.1 v a ε t ℓ x.2.2
    refine Eq.trans ?_ (congrArg (-((flavors X).coeff x.1 : ℂ) * ·) e1.symm)
    rw [← e2, mul_left_comm]
    rfl
  rw [e]
  exact ⟨GradedProof.X0.jointEnergyFirstIntegrable_sum' _ fun x _ =>
      TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _ (hi x),
    GradedProof.SE2.jointEnergyFirstIntegral_sum _ _ _ fun x _ => hi x⟩

end Scalar

/-! ### The group -/

/-- The graph of a term: a graph without counterterm, the graph `plain i`, a graph with a mass
insertion, or `plain i` with one scalar denominator more on the line `v`. -/
abbrev GraphC := (Fin 6 × Fin 8) ⊕ Fin 6 ⊕ (Fin 6 × Fin 2) ⊕ (Fin 6 × Fin 2)

/-- The label of a term: the graph, the flavour, the line of the loop, the part of the
difference. -/
abbrev KeyC := GraphC × Fields × Fin 4 × Bool

/-- **The terms of IV(c).** In the graphs with an inner photon or a mass insertion the momentum of
the first photon moves with half the transfer. Then the two inner segments of the open electron do
not depend on the transfer. -/
noncomputable def termC (X : Params) : KeyC → Integrand
  | (.inl (i, a), x) =>
    (pieceOf (chordC i a) X (packed_chordC i a) x).reroute (![1 / 2, 0, 0, 0] : Fin 4 → ℝ)
  | (.inr (.inl i), x) => pieceOf (plain i) X (packed_plainC i) x
  | (.inr (.inr (.inl (i, v))), x) =>
    (pieceOf (massC i v) X (packed_massC i v) x).reroute (![1 / 2, 0, 0] : Fin 3 → ℝ)
  | (.inr (.inr (.inr (i, v))), x) => scalarOf (plain i) X (packed_plainC i) v x

/-- The direction of the shifts of the energies. -/
noncomputable def shiftC (X : Params) : (k : KeyC) → Fin (termC X k).L → ℝ
  | (.inl _, _) => (fun s => ((![1, 0, 0, -1] : Fin 4 → ℤ) s : ℝ) : Fin 4 → ℝ)
  | (.inr (.inl _), _) => (fun s => ((![1, 0, 0] : Fin 3 → ℤ) s : ℝ) : Fin 3 → ℝ)
  | (.inr (.inr (.inl _)), _) => (fun s => ((![1, 0, 0] : Fin 3 → ℤ) s : ℝ) : Fin 3 → ℝ)
  | (.inr (.inr (.inr _)), _) => (fun s => ((![1, 0, 0] : Fin 3 → ℤ) s : ℝ) : Fin 3 → ℝ)

/-- `e² d₂` of the electron at the level `0`. -/
noncomputable def waveC (P : Params) (D : Ct) : ℂ := ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ)

/-- The coefficients of the graphs at `ε = 0`. -/
noncomputable def graphCoeff (P : Params) (D : Ct) : GraphC → ℂ
  | .inl _ => 1
  | .inr (.inl _) => waveC P D
  | .inr (.inr (.inl _)) => massShift D * (-I * ((P.e ^ 2 * P.m : ℝ) : ℂ))
  | .inr (.inr (.inr _)) => 0

/-- The parts of the coefficients with a factor `ε`. -/
noncomputable def graphRest (P : Params) (D : Ct) : GraphC → ℂ
  | .inr (.inr (.inr _)) => -(I * waveC P D)
  | _ => 0

/-- The coefficients of the terms at `ε = 0`. -/
noncomputable def mainC (P : Params) (D : Ct) (k : KeyC) : ℂ :=
  (1 / I) * graphCoeff P D k.1 * -((flavors P).coeff k.2.1 : ℂ)

/-- The parts of the coefficients of the terms with a factor `ε`. -/
noncomputable def restC (P : Params) (D : Ct) (k : KeyC) : ℂ :=
  (1 / I) * graphRest P D k.1 * -((flavors P).coeff k.2.1 : ℂ)

section Group

variable {P : Params} {D : Ct}

/-- The small shifts are admissible for all pieces of all graphs. -/
theorem gap_pieceOf (hp : Regulated P) : ∃ β₀, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
    ∀ {H : Host} {b : Fin H.l → ℤ}, Lowers H b → ∀ (h : ∀ s, Packed (lineRow H) (decaysAt H 1 s))
      (x : PieceKey H), (pieceOf H P h x).lines.Gap fun s => β * b s := by
  set z := min P.m (min P.mγ P.Λ)
  have hz : 0 < z := lt_min hp.hm (lt_min hp.hγ hp.hΛ)
  have z1 : z ≤ P.m := min_le_left _ _
  have z2 : z ≤ P.mγ := (min_le_right _ _).trans (min_le_left _ _)
  have z3 : z ≤ P.Λ := (min_le_right _ _).trans (min_le_right _ _)
  have hM (f : Fields) : P.m ≤ (flavors P).mass f := by
    have h₁ := hp.h₁.le
    have h₂ := hp.h₂.le
    rcases f with f | ⟨f, -⟩
    · fin_cases f
      · exact le_rfl
      · exact h₁
      · exact h₂
    · exact f.elim0
  refine ⟨z / 4, by positivity, fun β h0 h1 H b hb h x => ?_⟩
  have := hM x.1
  exact gap_piece (hb.gap h0 (by linarith) (by linarith) (by linarith) (by linarith))
    (hb.gap h0 (by linarith) (by linarith) (by linarith) (by linarith)) _

/-- **The small shifts are admissible for all terms.** -/
theorem gap_termC (hp : Regulated P) : ∃ β₀, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∀ k,
    (termC P k).lines.Gap fun s => β * shiftC P k s := by
  obtain ⟨β₀, h0, hg⟩ := gap_pieceOf hp
  refine ⟨β₀, h0, fun β h1 h2 => ?_⟩
  rintro ⟨⟨i, a⟩ | i | ⟨i, v⟩ | ⟨i, v⟩, x⟩
  · exact hg β h1 h2 (gap_chordC i a) (packed_chordC i a) x
  · exact hg β h1 h2 (gap_plain i) (packed_plainC i) x
  · exact hg β h1 h2 (gap_massC i v) (packed_massC i v) x
  · exact Integrand.gap_addLine (hg β h1 h2 (gap_plain i) (packed_plainC i) x)

/-- The pieces of a graph are integrable for small transfers and `0 < ε ≤ 1`. -/
theorem eventually_pieces (hp : Regulated P) {H : Host} {b : Fin H.l → ℤ} (hb : Lowers H b)
    (h : ∀ s, Packed (lineRow H) (decaysAt H 1 s)) (a : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x μ i j, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → jointEnergyFirstIntegrable H.l fun ℓ =>
      (pieceOf H P h x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) := by
  obtain ⟨β, hβ, hg⟩ := gap_pieceOf hp
  exact eventually_all.2 fun x =>
    (pieceOf H P h x).eventually_integrable (hg β hβ le_rfl hb h x) a

theorem eventually_scalars (hp : Regulated P) {H : Host} {b : Fin H.l → ℤ} (hb : Lowers H b)
    (h : ∀ s, Packed (lineRow H) (decaysAt H 1 s)) (v : Fin H.m) (a : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x μ i j, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → jointEnergyFirstIntegrable H.l fun ℓ =>
      (scalarOf H P h v x).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) := by
  obtain ⟨β, hβ, hg⟩ := gap_pieceOf hp
  exact eventually_all.2 fun x => (scalarOf H P h v x).eventually_integrable
    (Integrand.gap_addLine (hg β hβ le_rfl hb h x)) a

/-- The graphs of the counterterms at a transfer along an axis, one summand for each. -/
noncomputable def counterC (P : Params) (ε : ℝ) (a : Fin 3) (t : ℝ) (μ i j : Fin 4) :
    Fin 6 ⊕ (Fin 6 × Fin 2) ⊕ (Fin 6 × Fin 2) → (Fin 3 → Fin 4 → ℝ) → ℂ
  | .inl n => flavourKer (plain n) P ε a t μ i j
  | .inr (.inl (n, v)) => flavourKer (massC n v) P ε a t μ i j
  | .inr (.inr (n, v)) => fun ℓ =>
    (feyn P.m ε (realize (restMomentum P.m + (t / 2) • axis a)
      (restMomentum P.m - (t / 2) • axis a) ℓ ((plain n).electron v)))⁻¹ *
        flavourKer (plain n) P ε a t μ i j ℓ

theorem raw_plain_eq (n : Fin 6) (ε : ℝ) (a : Fin 3) (t : ℝ) (μ i j : Fin 4)
    (ℓ : Fin 3 → Fin 4 → ℝ) : raw { P with ε } D (plain n) (restMomentum P.m + (t / 2) • axis a)
      (restMomentum P.m - (t / 2) • axis a) (i, j, μ) ℓ = flavourKer (plain n) P ε a t μ i j ℓ :=
  raw_eq_hostKer _ _ _ _ _ (gauge_lineThree id) (by intro s; fin_cases s <;> exact ⟨_, rfl⟩) ..

theorem raw_chordC_eq (n : Fin 6) (c : Fin 8) (ε : ℝ) (a : Fin 3) (t : ℝ) (μ i j : Fin 4)
    (ℓ : Fin 4 → Fin 4 → ℝ) : raw { P with ε } D (chordC n c)
      (restMomentum P.m + (t / 2) • axis a) (restMomentum P.m - (t / 2) • axis a) (i, j, μ) ℓ =
        flavourKer (chordC n c) P ε a t μ i j ℓ :=
  raw_eq_hostKer _ _ _ _ _ (by revert n c; decide) (by revert n c; decide) ..

/-- The integrand of the counterterm graphs of IV(c). -/
theorem insideC'_eq (hp : Regulated P) (hd : lower P D) {ε : ℝ} (hε : 0 < ε) (a : Fin 3) (t : ℝ)
    (μ i j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    insideC' { P with ε } D (restMomentum P.m + (t / 2) • axis a)
      (restMomentum P.m - (t / 2) • axis a) (i, j, μ) ℓ =
        ∑ g, (graphCoeff P D (.inr g) + ε * graphRest P D (.inr g)) *
          counterC P ε a t μ i j g ℓ := by
  rw [insideC', ← Finset.sum_add_distrib]
  simp only [countertermsC hp hd hε, raw_plain_eq, raw_massC_eq_hostKer, scalarC,
    Fintype.sum_sum_type, Fintype.sum_prod_type, graphCoeff, graphRest, counterC, flavourKer,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, waveC]
  simp only [mul_zero, add_zero, zero_add]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring

/-- The integral of a term of the group. -/
noncomputable def valueC (P : Params) (ε : ℝ) (a : Fin 3) (t : ℝ) (μ i j : Fin 4) (k : KeyC) : ℂ :=
  jointEnergyFirstIntegral (termC P k).L fun ℓ =>
    (termC P k).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ)

/-- The sum over all terms, graph by graph. -/
theorem sum_valueC (V : KeyC → ℂ) (ε : ℝ) : ∑ k, (mainC P D k + ε * restC P D k) * V k =
    (1 / I) * ∑ g : GraphC, (graphCoeff P D g + ε * graphRest P D g) *
      ∑ x : Fields × Fin 4 × Bool, -((flavors P).coeff x.1 : ℂ) * V (g, x) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mainC, restC]
  ring

/-- The graphs without counterterm. -/
theorem chordC_integral (hp : Regulated P) (n : Fin 6) (c : Fin 8) (a : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ μ i j,
      jointEnergyFirstIntegrable 4 (flavourKer (chordC n c) P ε a t μ i j) ∧
        jointEnergyFirstIntegral 4 (flavourKer (chordC n c) P ε a t μ i j) =
          ∑ x : Fields × Fin 4 × Bool, -((flavors P).coeff x.1 : ℂ) *
            valueC P ε a t μ i j (.inl (n, c), x) := by
  filter_upwards [eventually_pieces hp (gap_chordC n c) (packed_chordC n c) a]
    with t h ε h0 h1 μ i j
  have e := host_integral (packed_chordC n c) hp h0.ne' a t μ i j fun x => h x μ i j ε h0 h1
  refine ⟨e.1, e.2.trans (Finset.sum_congr rfl fun x _ => congrArg _ ?_)⟩
  exact ((pieceOf (chordC n c) P (packed_chordC n c) x).integral_reroute _ a μ i j ε t).symm

/-- The graphs with a counterterm. -/
theorem counterC_integral (hp : Regulated P) (g) (a : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ μ i j,
      jointEnergyFirstIntegrable 3 (counterC P ε a t μ i j g) ∧
        jointEnergyFirstIntegral 3 (counterC P ε a t μ i j g) =
          ∑ x : Fields × Fin 4 × Bool, -((flavors P).coeff x.1 : ℂ) *
            valueC P ε a t μ i j (.inr g, x) := by
  rcases g with n | ⟨n, v⟩ | ⟨n, v⟩
  · filter_upwards [eventually_pieces hp (gap_plain n) (packed_plainC n) a] with t h ε h0 h1 μ i j
    exact host_integral (packed_plainC n) hp h0.ne' a t μ i j fun x => h x μ i j ε h0 h1
  · filter_upwards [eventually_pieces hp (gap_massC n v) (packed_massC n v) a]
      with t h ε h0 h1 μ i j
    have e := host_integral (packed_massC n v) hp h0.ne' a t μ i j fun x => h x μ i j ε h0 h1
    refine ⟨e.1, e.2.trans (Finset.sum_congr rfl fun x _ => congrArg _ ?_)⟩
    exact ((pieceOf (massC n v) P (packed_massC n v) x).integral_reroute _ a μ i j ε t).symm
  · filter_upwards [eventually_scalars hp (gap_plain n) (packed_plainC n) v a]
      with t h ε h0 h1 μ i j
    exact scalar_integral (packed_plainC n) v hp h0.ne' a t μ i j fun x => h x μ i j ε h0 h1

/-- **The amplitude of IV(c)** at small transfers along an axis, for `0 < ε ≤ 1`. -/
theorem amplitudeIVc_eq (hp : Regulated P) (hd : lower P D) (a : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ μ i j,
      amplitudeIVc P D (restMomentum P.m + (t / 2) • axis a) (restMomentum P.m - (t / 2) • axis a) ε
        μ i j = ∑ k, (mainC P D k + ε * restC P D k) * valueC P ε a t μ i j k := by
  filter_upwards [eventually_all.2 fun n => eventually_all.2 fun c => chordC_integral hp n c a,
    eventually_all.2 fun g => counterC_integral hp g a] with t h1 h2 ε h0 hε μ i j
  have c1 (n c) := h1 n c ε h0 hε μ i j
  have c2 (g) := h2 g ε h0 hε μ i j
  have e1 : jointEnergyFirstIntegral 4 (insideC { P with ε } D (restMomentum P.m + (t / 2) • axis a)
      (restMomentum P.m - (t / 2) • axis a) (i, j, μ)) =
      ∑ n, ∑ c, jointEnergyFirstIntegral 4 (flavourKer (chordC n c) P ε a t μ i j) := by
    refine Eq.trans ?_ (sum_sum_integral _ fun n c => (c1 n c).1).2.symm
    refine congrArg _ (funext fun ℓ => ?_)
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => raw_chordC_eq ..
  have e2 : jointEnergyFirstIntegral 3 (insideC' { P with ε } D
      (restMomentum P.m + (t / 2) • axis a) (restMomentum P.m - (t / 2) • axis a) (i, j, μ)) =
      ∑ g, (graphCoeff P D (.inr g) + ε * graphRest P D (.inr g)) *
        jointEnergyFirstIntegral 3 (counterC P ε a t μ i j g) := by
    refine Eq.trans ?_ (GradedProof.SE2.jointEnergyFirstIntegral_sum Finset.univ
      (fun g => graphCoeff P D (.inr g) + ε * graphRest P D (.inr g))
      (counterC P ε a t μ i j) fun g _ => (c2 g).1)
    exact congrArg _ (funext fun ℓ => insideC'_eq hp hd h0 a t μ i j ℓ)
  rw [amplitudeIVc_inside hp hd h0, e1, e2, sum_valueC]
  refine Eq.trans ?_ (congrArg ((1 / I) * ·) (Fintype.sum_sum_type _).symm)
  refine congrArg _ (congrArg₂ (· + ·) ?_
    (Finset.sum_congr rfl fun g _ => congrArg _ (c2 g).2))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => ?_
  rw [(c1 n c).2]
  simp only [graphCoeff, graphRest, mul_zero, add_zero, one_mul]

/-- The limit of IV(c) near rest, and its differentiability. -/
theorem exists_vertex_IVc (hp : Regulated P) (hd : lower P D) :
    ∃ V : VertexFun, ChainProof.SetECtNumLink.LinkDiff P.m V ∧
      ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
        EntryLim (fun ε p' p => amplitudeIVc P D p' p ε) x.1 x.2 (V x.1 x.2) := by
  have h := exists_vertex hp hd (fun C g => IsSetIVc C g)
  rwa [shapeAmplitude_IVc] at h

/-- **The projection of the limit of IV(c)** as a finite sum of absolutely convergent integrals over
the contours with the shifts `β • shiftC` of the energies. -/
theorem linkProj_IVc (hp : Regulated P) (hd : lower P D) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
      EntryLim (fun ε p' p => amplitudeIVc P D p' p ε) x.1 x.2 (V x.1 x.2)) {β : ℝ}
    (hβ : ∀ k, (termC P k).lines.Gap fun s => β * shiftC P k s) :
    linkProj P.m V = ∑ k, mainC P D k * (I ^ (termC P k).L *
      ∫ ℓ, (termC P k).proj P.m (shiftPt I (fun s => β * shiftC P k s) ℓ)) := by
  refine linkProj_sum Finset.univ (mainC P D) (restC P D) (termC P) hβ (fun a => ?_) hV
  filter_upwards [amplitudeIVc_eq hp hd a] with t ht
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε μ i j
  exact ht ε hε.1 hε.2 μ i j

end Group

end QED.FourLoop.Ring

end
