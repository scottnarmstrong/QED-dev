/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjLines
public import QED.ChainProof.SetECtNumLinkProj
public import QED.ChainProof.SetEFixedCov

/-!
# The projection of an open-line graph as an integral over the shifted contour

For the data `O : OpenData C L` of a graph with one electron line, `OpenData.projLines` are its
electron lines (mass `m`) and, for each photon, one line of mass `m_γ` and one of mass `Λ`.
The entries of `linkIntegrand` at the momenta `P ± (t/2) e_a` are the rational integrands `ratF` of
these lines (`linkIntegrand_eq_ratF`), and `projF` is the soft Pauli projection of their value and
transfer derivative.

`linkProj_eq_integral`: `linkProj m A = I ^ L * ∫ ℓ, projF (shiftPt I b ℓ)` for the `ε → 0⁺` limit
`A` of the graph, for all shifts `b` with `Gap`. `projF_eq_linkProj`: at real loop momenta `projF`
is the projection of `linkIntegrand` at `ε = 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Matrix
open QED.WickModel
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.Algebra.DiracTrace (dotV slashV)
open QED.ThreeLoopE.SetETrace (seCovPauliValue seCovPauliValue_linear)
open QED.ThreeLoopD.SetDTrace (sdTraceMetricSign)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.Insertion (photonScalar)
open QED.ChainProof.SetECtLine (lineProd rowMom)
open QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetEFixed (EntryLim)

namespace QED.ChainProof.SetECtProj

/-! ### Numerators -/

namespace ProjLines

variable {L : ℕ} {ι : Type*} [Fintype ι] {S : ProjLines L ι} {a : Fin 3}

namespace Numer

variable {P R : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d e : ι → ℕ}

theorem mono (h : S.Numer a P d) (hd : d ≤ e) : S.Numer a P e := by
  obtain ⟨C, hC, hg⟩ := h.growth
  refine ⟨h.an, C, hC, fun t w ht => (hg t w ht).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => pow_le_pow_right₀ ?_ (hd i)) hC)⟩
  linarith [norm_nonneg (S.qx a t w i)]

theorem const (z : ℂ) : S.Numer a (fun _ _ => z) 0 :=
  ⟨fun _ => analyticAt_const, ‖z‖, norm_nonneg z, fun _ _ _ => by simp⟩

theorem mul (h : S.Numer a P d) (h' : S.Numer a R e) :
    S.Numer a (fun t w => P t w * R t w) (d + e) := by
  obtain ⟨C, hC, hg⟩ := h.growth
  obtain ⟨C', hC', hg'⟩ := h'.growth
  refine ⟨fun x => (h.an x).mul (h'.an x), C * C', by positivity, fun t w ht => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (hg t w ht) (hg' t w ht) (norm_nonneg _) (by positivity)).trans_eq ?_
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem const_mul (z : ℂ) (h : S.Numer a P d) : S.Numer a (fun t w => z * P t w) d := by
  simpa using (const z).mul h

theorem add (h : S.Numer a P d) (h' : S.Numer a R d) :
    S.Numer a (fun t w => P t w + R t w) d := by
  obtain ⟨C, hC, hg⟩ := h.growth
  obtain ⟨C', hC', hg'⟩ := h'.growth
  refine ⟨fun x => (h.an x).add (h'.an x), C + C', by positivity, fun t w ht => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hg t w ht) (hg' t w ht))

theorem sum {κ : Type*} (s : Finset κ) {F : κ → ℂ → (Fin L → Fin 4 → ℂ) → ℂ}
    (h : ∀ r, S.Numer a (F r) d) : S.Numer a (fun t w => ∑ r ∈ s, F r t w) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const 0).mono (S := S) (a := a) zero_le
  | insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    exact (h r).add ih

theorem coord [DecidableEq ι] (i : ι) (μ : Fin 4) :
    S.Numer a (fun t w => S.qx a t w i μ) (Pi.single i 1) := by
  refine ⟨analyticAt_qx i μ, 1, zero_le_one, fun t w _ => ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  have := norm_le_pi_norm (S.qx a t w i) μ
  simpa using this.trans (le_add_of_nonneg_left zero_le_one)

end Numer

variable (S a) in
/-- Matrices of numerators. -/
def NumerM (F : ℂ → (Fin L → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) (d : ι → ℕ) : Prop :=
  ∀ i j, S.Numer a (fun t w => F t w i j) d

namespace NumerM

variable {F G : ℂ → (Fin L → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ} {d e : ι → ℕ}

theorem mul (h : S.NumerM a F d) (h' : S.NumerM a G e) :
    S.NumerM a (fun t w => F t w * G t w) (d + e) := fun i j => by
  simp only [Matrix.mul_apply]
  exact Numer.sum _ fun l => (h i l).mul (h' l j)

theorem const (M : Matrix (Fin 4) (Fin 4) ℂ) : S.NumerM a (fun _ _ => M) 0 := fun i j =>
  Numer.const (M i j)

theorem slash [DecidableEq ι] (x y : ℂ) (i : ι) :
    S.NumerM a (fun t w => x • slashV (S.qx a t w i) + y • 1) (Pi.single i 1) := fun k l => by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, slashV, Matrix.sum_apply]
  refine ((Numer.sum _ fun μ => ?_).const_mul x).add ((Numer.const _).mono zero_le)
  simp only [mul_comm _ (Dirac.gamma μ k l)]
  exact (Numer.sum _ fun ν => (Numer.coord i ν).const_mul _).const_mul _

theorem lineProd : ∀ (n : ℕ) {G : ℂ → (Fin L → Fin 4 → ℂ) → Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ}
    {E : ℂ → (Fin L → Fin 4 → ℂ) → Fin n → Matrix (Fin 4) (Fin 4) ℂ} {dG : Fin (n + 1) → ι → ℕ}
    {dE : Fin n → ι → ℕ}, (∀ i, S.NumerM a (fun t w => G t w i) (dG i)) →
    (∀ i, S.NumerM a (fun t w => E t w i) (dE i)) →
    S.NumerM a (fun t w => SetECtLine.lineProd n (G t w) (E t w)) (∑ i, dG i + ∑ i, dE i)
  | 0, _, _, _, _, hG, _ => by simpa [SetECtLine.lineProd] using hG 0
  | n + 1, _, _, dG, dE, hG, hE => by
    have h := ((lineProd n (fun i => hG i.succ) fun i => hE i.succ).mul (hE 0)).mul (hG 0)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := dE)]
    have e : dG 0 + ∑ i : Fin (n + 1), dG i.succ + (dE 0 + ∑ i : Fin n, dE i.succ) =
        ∑ i : Fin (n + 1), dG i.succ + ∑ i : Fin n, dE i.succ + dE 0 + dG 0 := by abel
    rw [e]
    exact h

end NumerM

end ProjLines

theorem lineProd_smul : ∀ (n : ℕ) (G : Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ) (z : Fin n → ℂ)
    (E : Fin n → Matrix (Fin 4) (Fin 4) ℂ),
    lineProd n G (fun i => z i • E i) = (∏ i, z i) • lineProd n G E
  | 0, _, _, _ => by simp [lineProd]
  | n + 1, G, z, E => by
    simp only [lineProd, lineProd_smul n, Fin.prod_univ_succ, smul_mul_assoc, mul_smul_comm,
      smul_smul]

/-! ### The Pauli projection as a linear form -/

/-- The indices of a vertex function and of its transfer derivative. -/
abbrev ProjIx : Type := (Fin 4 × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 4 × Fin 4 × Fin 4)

/-- `seCovPauliValue` as a linear form in the entries. -/
noncomputable def seLin : (ProjIx → ℂ) →ₗ[ℂ] ℂ where
  toFun x := seCovPauliValue (fun μ => .of fun i j => x (.inl (μ, i, j)))
    fun a μ => .of fun i j => x (.inr (a, μ, i, j))
  map_add' x y := by
    have h := seCovPauliValue_linear 1 1 (fun μ => .of fun i j => x (.inl (μ, i, j)))
      (fun μ => .of fun i j => y (.inl (μ, i, j)))
      (fun a μ => .of fun i j => x (.inr (a, μ, i, j)))
      (fun a μ => .of fun i j => y (.inr (a, μ, i, j)))
    simp only [one_smul, one_mul] at h
    exact h
  map_smul' z x := seCovPauliValue_smul z (fun μ => .of fun i j => x (.inl (μ, i, j)))
      fun a μ => .of fun i j => x (.inr (a, μ, i, j))

theorem seLin_eq_sum (x : ProjIx → ℂ) : seLin x = ∑ k, x k * seLin (Pi.single k 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ seLin x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

theorem seLin_integral {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : X → ProjIx → ℂ}
    (h : ∀ k, Integrable (fun x => F x k) ν) :
    seLin (fun k => ∫ x, F x k ∂ν) = ∫ x, seLin (F x) ∂ν := by
  simp only [seLin_eq_sum (F _), seLin_eq_sum fun k => ∫ x, F x k ∂ν]
  rw [integral_finsetSum _ fun k _ => (h k).mul_const _]
  simp only [integral_mul_const]

/-! ### Open-line graphs -/

/-- The vertex factor at a complex momentum. -/
noncomputable def vtxC (Q : Params) (k : Wick.VertexKind) (ν : Fin 4) (v : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  match k with
  | .gauge => (I * Q.e) • Dirac.gamma ν
  | .gaugeCt => (I * ((Q.δ₁ * Q.e : ℝ) : ℂ)) • Dirac.gamma ν
  | .fermionCt => (-I * Q.δ₂) • slashV v + (-I * ((Q.δm * Q.m : ℝ) : ℂ)) • 1
  | .photonCt => 0

theorem vtxM_eq_vtxC (Q : Params) (k : Wick.VertexKind) (ν : Fin 4) (q : Fin 4 → ℝ) :
    vtxM Q k ν q = vtxC Q k ν (cx q) := by
  cases k
  · rfl
  · rfl
  · simp only [vtxM, vtxC, QED.TwoLoop.Insertion.fermionCtMatrix, slash_eq, smul_add, smul_smul]
  · rfl

theorem photonScalar_eq {mγ Λ ε : ℝ} {k : Fin 4 → ℝ}
    (h1 : dotV (cx k) (cx k) + (mγ : ℂ) ^ 2 - ε * I ≠ 0)
    (h2 : dotV (cx k) (cx k) + (Λ : ℂ) ^ 2 - ε * I ≠ 0) :
    photonScalar mγ Λ ε k = ((Λ : ℂ) ^ 2 - (mγ : ℂ) ^ 2) *
      ((dotV (cx k) (cx k) + (Λ : ℂ) ^ 2 - ε * I)⁻¹ *
        (dotV (cx k) (cx k) + (mγ : ℂ) ^ 2 - ε * I)⁻¹) := by
  unfold photonScalar
  push_cast
  rw [dot_eq]
  field_simp
  ring

variable {n L : ℕ} {κ : Fin (n + 1) → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- The routing of an open-line graph: the external momenta run along the electron line. -/
structure Route (O : OpenData C L) (ext : Line C → Fin 2 → ℤ) (side : Fin n → Bool) : Prop where
  hside : ∀ i, ext (.inl (O.line i)) = if side i then ![0, 1] else ![1, 0]
  hphot : ∀ c, ext (.inr (O.phot c)) = ![0, 0]

variable (O : OpenData C L) (Q : Params) (row : Line C → Fin L → ℤ) (side : Fin n → Bool)

/-- The electron lines and, for each photon, a line of mass `m_γ` and one of mass `Λ`. -/
noncomputable def projLines : ProjLines L (Fin n ⊕ Fin L × Bool) where
  row := Sum.elim (fun i => row (.inl (O.line i))) fun c => row (.inr (O.phot c.1))
  q := Sum.elim (fun _ => restMomentum Q.m) 0
  c := Sum.elim (fun i => OpenData.coef (side i)) 0
  M := Sum.elim (fun _ => Q.m) fun c => if c.2 then Q.Λ else Q.mγ

/-- The numerator of the entry `μ i j`. -/
noncomputable def projNum (a : Fin 3) (μ i j : Fin 4) (t : ℂ) (w : Fin L → Fin 4 → ℂ) : ℂ :=
  (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ * 
    (∏ _c : Fin L, (1 / I) * ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2)) *
    ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
      lineProd n (fun l => vtxC Q (κ (O.ord l)) (O.lab μ r (O.ord l))
          (OpenData.prev 0 (fun l => (projLines O Q row side).qx a t w (.inl l)) l))
        (fun l => (-(1 / I)) • slashV ((projLines O Q row side).qx a t w (.inl l)) +
          ((1 / I) * Q.m) • 1) i j

/-- The degree of the numerator in the momentum of each line. -/
def projDeg (κ : Fin (n + 1) → Wick.VertexKind) (O : OpenData C L) : Fin n ⊕ Fin L × Bool → ℕ :=
  Sum.elim (fun i => 1 + if κ (O.ord i.succ) = .fermionCt then 1 else 0) 0

theorem numer_projNum (a : Fin 3) (μ i j : Fin 4) :
    (projLines O Q row side).Numer a (projNum O Q row side a μ i j) (projDeg κ O) := by
  classical
  refine (ProjLines.Numer.sum _ fun r => ProjLines.Numer.const_mul _ ?_).const_mul _
  have hE : ∀ l : Fin n, (projLines O Q row side).NumerM a (fun t w =>
      (-(1 / I)) • slashV ((projLines O Q row side).qx a t w (.inl l)) + ((1 / I) * Q.m) • 1)
      (Pi.single (.inl l) 1) := fun l => ProjLines.NumerM.slash _ _ _
  have hG : ∀ l : Fin (n + 1), (projLines O Q row side).NumerM a (fun t w =>
      vtxC Q (κ (O.ord l)) (O.lab μ r (O.ord l))
        (OpenData.prev 0 (fun l => (projLines O Q row side).qx a t w (.inl l)) l))
      (Fin.cases 0 (fun l : Fin n =>
        Pi.single (.inl l) (if κ (O.ord l.succ) = .fermionCt then 1 else 0)) l) := by
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · have h := O.h0
      unfold vtxC
      split
      · exact ProjLines.NumerM.const _
      · exact ProjLines.NumerM.const _
      · exact absurd ‹_› h
      · exact ProjLines.NumerM.const _
    · have h0 : ∀ M, (projLines O Q row side).NumerM a (fun _ _ => M) (Pi.single (.inl l)
          (if κ (O.ord l.succ) = .fermionCt then 1 else 0)) := fun M i j =>
        (ProjLines.NumerM.const M i j).mono zero_le
      simp only [Fin.cases_succ]
      generalize κ (O.ord l.succ) = k at h0 ⊢
      cases k
      · exact h0 _
      · exact h0 _
      · simp only [ite_true]
        exact ProjLines.NumerM.slash _ _ _
      · exact h0 _
  refine (ProjLines.NumerM.lineProd n hG hE i j).mono (le_of_eq ?_)
  rw [Fin.sum_univ_succ]
  funext x
  rcases x with x | x
  · simp [projDeg, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, add_comm]
  · simp [projDeg, Finset.sum_apply]

variable {O row side} {ext : Line C → Fin 2 → ℤ}

/-- The incoming (`σ = -1`) and outgoing (`σ = 1`) momentum at the transfer `t e_a`. -/
theorem qx_projLines (R : Route O ext side) (a : Fin 3) (t : ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (l : Fin n) :
    (projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ)) (.inl l) =
      cx (rowMom row ext (restMomentum Q.m - (t / 2) • axis a) (restMomentum Q.m + (t / 2) • axis a)
        ℓ (.inl (O.line l))) := by
  funext μ
  simp only [ProjLines.qx, projLines, Sum.elim_inl, rowMom, R.hside, cx, Pi.add_apply,
    Finset.sum_apply, OpenData.coef, axis]
  by_cases h : μ = a.succ
  · subst h
    cases side l <;> simp <;> ring
  · cases side l <;> simp [h]

theorem qx_projLines_phot (R : Route O ext side) (a : Fin 3) (t : ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (c : Fin L × Bool) (p p' : Fin 4 → ℝ) :
    (projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ)) (.inr c) =
      cx (rowMom row ext p p' ℓ (.inr (O.phot c.1))) := by
  funext μ
  simp [ProjLines.qx, projLines, rowMom, R.hphot, cx, Finset.sum_apply]

/-- **The entries of the integrand are the rational integrands of `projLines`.** -/
theorem linkIntegrand_eq_ratF (R : Route O ext side) (a : Fin 3) (ε t : ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (μ i j : Fin 4)
    (hD : ∀ x, (projLines O Q row side).den a ε t (fun s μ => (ℓ s μ : ℂ)) x ≠ 0) :
    linkIntegrand { Q with ε := ε } C row ext ℓ (restMomentum Q.m + (t / 2) • axis a)
        (restMomentum Q.m - (t / 2) • axis a) μ i j =
      (projLines O Q row side).ratF a (projNum O Q row side a μ i j) ε t
        fun s μ => (ℓ s μ : ℂ) := by
  set p := restMomentum Q.m - (t / 2) • axis a
  set p' := restMomentum Q.m + (t / 2) • axis a
  have hph : ∀ c : Fin L, photonScalar Q.mγ Q.Λ ε (rowMom row ext p p' ℓ (.inr (O.phot c))) =
      ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) *
        ∏ b : Bool,
          ((projLines O Q row side).den a ε t (fun s μ => (ℓ s μ : ℂ)) (.inr (c, b)))⁻¹ := by
    intro c
    have h1 := hD (.inr (c, false))
    have h2 := hD (.inr (c, true))
    simp only [ProjLines.den, qx_projLines_phot Q R a t ℓ _ p p'] at h1 h2 ⊢
    rw [Fintype.prod_bool]
    exact photonScalar_eq (by simpa [projLines] using h1) (by simpa [projLines] using h2)
  have hel : ∀ l : Fin n, (1 / I) • QED.OneLoop.electronPropagator Q.m ε
      (rowMom row ext p p' ℓ (.inl (O.line l))) =
      ((projLines O Q row side).den a ε t (fun s μ => (ℓ s μ : ℂ)) (.inl l))⁻¹ •
        ((-(1 / I)) • slashV ((projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ)) (.inl l)) +
          ((1 / I) * Q.m) • 1) := by
    intro l
    simp only [ProjLines.den, qx_projLines Q R a t ℓ l]
    unfold QED.OneLoop.electronPropagator
    push_cast
    rw [dot_eq, slash_eq, smul_comm]
    congr 1
    module
  simp only [linkIntegrand, Matrix.of_apply, O.regulatedAmplitude_eq, hph, hel, lineProd_smul,
    Matrix.smul_apply, smul_eq_mul, ProjLines.ratF, projNum, Finset.prod_mul_distrib,
    Fintype.prod_sum_type, Fintype.prod_prod_type]
  have hv : ∀ (r : Fin L → Fin 4) (l : Fin (n + 1)),
      vtxM { Q with ε := ε } (κ (O.ord l)) (O.lab μ r (O.ord l))
        (OpenData.prev p (fun l => rowMom row ext p p' ℓ (.inl (O.line l))) l) =
      vtxC Q (κ (O.ord l)) (O.lab μ r (O.ord l))
        (OpenData.prev 0 (fun l => (projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ))
          (.inl l)) l) := by
    intro r l
    rw [vtxM_eq_vtxC]
    refine Fin.cases ?_ (fun l => ?_) l
    · have h := O.h0
      unfold vtxC
      split <;> simp_all
    · simp only [OpenData.prev, Fin.cases_succ, qx_projLines Q R a t ℓ l]
      rfl
  simp only [hv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-! ### The projection -/

variable (O row side) in
/-- The entries of the integrand at zero transfer and `m` times their transfer derivatives. -/
noncomputable def projVec (w : Fin L → Fin 4 → ℂ) : ProjIx → ℂ :=
  Sum.elim (fun k => (projLines O Q row side).ratF 0 (projNum O Q row side 0 k.1 k.2.1 k.2.2) 0 0 w)
    fun k => Q.m * (projLines O Q row side).dratF k.1
      (projNum O Q row side k.1 k.2.1 k.2.2.1 k.2.2.2) w

variable (O row side) in
/-- **The projected integrand** at `ε = 0` and complex loop momenta. -/
noncomputable def projF (w : Fin L → Fin 4 → ℂ) : ℂ := seLin (projVec O Q row side w)

theorem linkProj_eq_seLin {m : ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {x : ProjIx → ℂ} (h0 : ∀ μ i j, A (restMomentum m) (restMomentum m) μ i j = x (.inl (μ, i, j)))
    (h1 : ∀ a μ i j, (m : ℂ) * deriv (fun t : ℝ => A (restMomentum m + (t / 2) • axis a)
      (restMomentum m - (t / 2) • axis a) μ i j) 0 = x (.inr (a, μ, i, j))) :
    linkProj m A = seLin x := by
  change seCovPauliValue _ _ = seCovPauliValue _ _
  congr 1
  · funext μ; ext i j; exact h0 μ i j
  · funext a μ; ext i j; exact h1 a μ i j

/-- The transfer coefficients do not enter at zero transfer. -/
theorem den_zero (ε : ℝ) (a a' : Fin 3) (w : Fin L → Fin 4 → ℂ) (x : Fin n ⊕ Fin L × Bool) :
    (projLines O Q row side).den a ε 0 w x = (projLines O Q row side).den a' ε 0 w x := by
  have h : (projLines O Q row side).qx a 0 w x = (projLines O Q row side).qx a' 0 w x := by
    funext μ
    simp [ProjLines.qx]
  simp only [ProjLines.den, h]

/-- **At real loop momenta `projF` is the projection of the integrand.** -/
theorem projF_eq_linkProj (R : Route O ext side) (hε : Q.ε = 0) (ℓ : Fin L → Fin 4 → ℝ)
    (hD : ∀ x, (projLines O Q row side).den 0 0 0 (fun s μ => (ℓ s μ : ℂ)) x ≠ 0) :
    projF O Q row side (fun s μ => (ℓ s μ : ℂ)) = linkProj Q.m (linkIntegrand Q C row ext ℓ) := by
  have hQ : ({ Q with ε := 0 } : Params) = Q := by rw [← hε]
  have key : ∀ a : Fin 3, ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j,
      linkIntegrand Q C row ext ℓ (restMomentum Q.m + (t / 2) • axis a)
        (restMomentum Q.m - (t / 2) • axis a) μ i j =
      (projLines O Q row side).ratF a (projNum O Q row side a μ i j) 0 t
        fun s μ => (ℓ s μ : ℂ) := by
    intro a
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x,
        (projLines O Q row side).den a 0 t (fun s μ => (ℓ s μ : ℂ)) x ≠ 0 := by
      refine eventually_all.2 fun x => ContinuousAt.eventually_ne (g := fun t : ℝ =>
        (projLines O Q row side).den a 0 t (fun s μ => (ℓ s μ : ℂ)) x) ?_ ?_
      · exact ((ProjLines.analyticAt_den 0 x (((0 : ℝ) : ℂ), _)).continuousAt.comp
          (f := fun t : ℝ => ((t : ℂ), fun s μ => (ℓ s μ : ℂ))) (by fun_prop))
      · rw [ofReal_zero, den_zero Q 0 a 0]
        exact hD x
    filter_upwards [h1] with t ht μ i j
    have h := linkIntegrand_eq_ratF Q R a 0 t ℓ μ i j ht
    rwa [hQ] at h
  symm
  refine linkProj_eq_seLin (fun μ i j => ?_) fun a μ i j => ?_
  · have h := (key 0).self_of_nhds μ i j
    simpa [projVec] using h
  · have h := (ProjLines.hasDerivAt_ratF_point (numer_projNum O Q row side a μ i j)
      (w := fun s μ => (ℓ s μ : ℂ)) fun x => by rw [den_zero Q 0 a 0]; exact hD x)
    have h' := (h.comp_ofReal (z := 0)).congr_of_eventuallyEq
      ((key a).mono fun t ht => ht μ i j)
    rw [h'.deriv]
    rfl

/-- **The projection as an integral over the shifted contour.** -/
theorem linkProj_eq_integral (R : Route O ext side)
    (hd : (projLines O Q row side).PowerCount (projDeg κ O)) {b : Fin L → ℝ}
    (hb : (projLines O Q row side).Gap b) {X : ℝ → SetEFixed.VertexFun}
    (hX : ∀ ε, 0 < ε → ∀ p' p μ i j, X ε p' p μ i j = jointEnergyFirstIntegral L fun ℓ =>
      linkIntegrand { Q with ε := ε } C row ext ℓ p' p μ i j)
    {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ᶠ x in 𝓝 (restMomentum Q.m, restMomentum Q.m), EntryLim X x.1 x.2 (A x.1 x.2)) :
    Integrable (fun ℓ => projF O Q row side (shiftPt I b ℓ)) ∧
      linkProj Q.m A = I ^ L * ∫ ℓ, projF O Q row side (shiftPt I b ℓ) := by
  have key : ∀ a : Fin 3, ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j,
      A (restMomentum Q.m + (t / 2) • axis a) (restMomentum Q.m - (t / 2) • axis a) μ i j =
      I ^ L * ∫ ℓ, (projLines O Q row side).ratF a (projNum O Q row side a μ i j) 0 t
        (shiftPt I b ℓ) := by
    intro a
    have hc : Tendsto (fun t : ℝ => (restMomentum Q.m + (t / 2) • axis a,
        restMomentum Q.m - (t / 2) • axis a)) (𝓝 0) (𝓝 (restMomentum Q.m, restMomentum Q.m)) := by
      have : Continuous fun t : ℝ => (restMomentum Q.m + (t / 2) • axis a,
        restMomentum Q.m - (t / 2) • axis a) := by fun_prop
      simpa using this.tendsto 0
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j, _ := eventually_all.2 fun μ => eventually_all.2 fun i =>
      eventually_all.2 fun j => ProjLines.tendsto_ratF (numer_projNum O Q row side a μ i j) hd hb
    filter_upwards [hc.eventually hA, h1] with t h2 h3 μ i j
    refine tendsto_nhds_unique (h2 μ i j) ((h3 μ i j).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hX ε hε]
    congr 1
    funext ℓ
    refine (linkIntegrand_eq_ratF Q R a ε t ℓ μ i j fun x h => ?_).symm
    have h4 := congrArg Complex.im h
    have h5 : (projLines O Q row side).den a ε t (fun s μ => (ℓ s μ : ℂ)) x =
        ((Minkowski.dot (fun ν => ((projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ)) x ν).re)
          (fun ν => ((projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ)) x ν).re) +
            (projLines O Q row side).M x ^ 2 : ℝ) : ℂ) - ε * I := by
      push_cast
      rw [dot_eq, ProjLines.den]
      have : cx (fun ν => ((projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ)) x ν).re) =
          (projLines O Q row side).qx a t (fun s μ => (ℓ s μ : ℂ)) x := by
        rcases x with l | c
        · rw [qx_projLines Q R a t ℓ l]; rfl
        · rw [qx_projLines_phot Q R a t ℓ c 0 0]; rfl
      rw [this]
    rw [h5] at h4
    rw [sub_im, ofReal_im, im_ofReal_mul, I_im] at h4
    simp only [mul_one, zero_sub, zero_im, neg_eq_zero] at h4
    exact hε.ne' h4
  have hder := fun (a : Fin 3) (μ i j : Fin 4) =>
    ProjLines.hasDerivAt_ratF (numer_projNum O Q row side a μ i j) hd hb
  have hint : ∀ k, Integrable fun ℓ => projVec O Q row side (shiftPt I b ℓ) k := by
    rintro (⟨μ, i, j⟩ | ⟨a, μ, i, j⟩)
    · exact (hder 0 μ i j).1
    · exact (hder a μ i j).2.1.const_mul _
  constructor
  · simp only [projF, seLin_eq_sum (projVec _ _ _ _ _)]
    exact integrable_finsetSum _ fun k _ => (hint k).mul_const _
  · unfold projF
    rw [← seLin_integral hint, ← smul_eq_mul, ← map_smul]
    refine linkProj_eq_seLin (fun μ i j => ?_) fun a μ i j => ?_
    · have h := (key 0).self_of_nhds μ i j
      simpa [projVec] using h
    · have h := ((hder a μ i j).2.2.const_mul (I ^ L)).congr_of_eventuallyEq
        ((key a).mono fun t ht => ht μ i j)
      rw [h.deriv]
      simp only [projVec, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, integral_const_mul]
      ring

end QED.ChainProof.SetECtProj

end
