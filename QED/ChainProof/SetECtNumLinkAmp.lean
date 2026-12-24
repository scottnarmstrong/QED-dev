/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkJet
public import QED.TwoLoop.PauliZero

/-!
# The soft Pauli projection of the integrand of an open-line graph

`linkProj m A` is the soft Pauli functional `seCovPauliValue` of the vertex function `A` at zero
transfer and of `m` times its derivative in the transfer at fixed average momentum. This is the
functional in `SetEJet.tendsto_pauliAtCanonical_of_covariant_jet`, without the factor `1/e`.
`linkIntegrand Q C row ext ℓ` is the integrand of the value (T₁₀) of `C` in the integer routing
`row`, `ext` (`clsVal_eq_integral`).

`linkProj_integrand`: for a graph with one electron line, given by an order `ord` of its vertices,
its lines and its photon lines (`OpenData`), the projection of the integrand at `ε = 0` is
the functional of the ordered product of the dual numbers of its vertices and propagators.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetECtLine

namespace QED.ChainProof.SetECtNumLink

open QED.TwoLoop.Insertion (zeroFlavoring photonScalar)

/-! ### The projection and the integrand -/

/-- The soft Pauli projection of a vertex function at mass `m`. -/
noncomputable def linkProj (m : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  let P := QED.TwoLoop.PauliZero.restMomentum m
  seCovPauliValue (A P P) fun a μ => (m : ℂ) • Matrix.of fun i j =>
    deriv (fun t : ℝ => A (P + (t / 2) • axis a) (P - (t / 2) • axis a) μ i j) 0

/-- The integrand of the value (T₁₀) in the routing `row`, `ext`, as a function of `p'`, `p`. -/
noncomputable def linkIntegrand {N L : ℕ} {κ : Fin N → Wick.VertexKind} (Q : Params)
    (C : Contraction 1 1 κ) (row : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ)
    (ℓ : Fin L → Fin 4 → ℝ) (p' p : Fin 4 → ℝ) (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
    regulatedAmplitude₂ Q C (fun _ => p) (fun _ => p' - p) (rowMom row ext p p' ℓ)
      (fun _ => i) (fun _ => j) (fun _ => μ)

/-- **The graded value at level `n` is the integral of `linkIntegrand`** at the open-line
parameters with the level-`n` counterterms. -/
theorem clsVal_eq_integral (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) {N L : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (n : ℕ)
    (hL : loopCount C = L) {row : Line C → Fin L → ℤ} {ext : Line C → Fin 2 → ℤ}
    (hrow : ∀ v s, inflowZ C (fun f => row f s) v = 0)
    (hext : ∀ v r, inflowZ C (fun f => ext f r) v + extZ C v r = 0)
    (hdet : ∀ e : Fin L → Line C, Function.Injective e → (∀ r, IsChord (e r)) →
      IsUnit (Matrix.of fun r s => row (e r) s).det) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    SetCPauli.clsVal P Φ D C (fun _ => n) p' p μ i j =
      QED.TwoLoop.jointEnergyFirstIntegral L fun ℓ =>
        linkIntegrand (SetCLink.ctParamsLevel P Φ D n) C row ext ℓ p' p μ i j :=
  (SetCPauli.contractionValue_eq_ctLevel P Φ D C hcyc n _ _ _ _ _ _).trans
    (contractionValue₂_eq_of_rows _ hL hrow hext hdet p' p _ _ _)

/-! ### The amplitude along an ordered line -/

/-- The vertex factor of kind `k` with Lorentz index `ν`, at the momentum `q` of its `Ψ`. -/
noncomputable def vtxM (Q : Params) (k : Wick.VertexKind) (ν : Fin 4) (q : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  match k with
  | .gauge => (I * Q.e) • gamma ν
  | .gaugeCt => (I * ((Q.δ₁ * Q.e : ℝ) : ℂ)) • gamma ν
  | .fermionCt => (-I) • QED.TwoLoop.Insertion.fermionCtMatrix Q.δ₂ Q.δm Q.m q
  | .photonCt => 0

variable {n L : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

theorem vMat_eq_vtxM (Q : Params) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (t : Fin (n + 1)) (h : κ t ≠ .photonCt) (ν : Fin 4)
    (hν : ∀ a : Wick.PhotonSlot κ, a.1 = t → lor a = ν) :
    vMat Q κ lor kψ t = vtxM Q (κ t) ν (kψ ⟨t, h⟩) := by
  ext a b
  simp only [vMat, Matrix.of_apply]
  unfold Wick.vertexFactor vtxM
  split
  · rename_i h'
    simp only [h', Matrix.smul_apply, smul_eq_mul]
    rw [hν _ rfl]
  · rename_i h'
    simp only [h', Matrix.smul_apply, smul_eq_mul]
    rw [hν _ rfl]
  · rename_i h'
    simp only [h', Matrix.smul_apply, smul_eq_mul]
    rfl
  · rename_i h'
    exact absurd h' h

/-- The data of a graph with one electron line: the order of its vertices from the incoming to
the outgoing end, its fermion lines, its photon lines, the slot of the external photon and the
photon at each vertex. -/
structure OpenData (C : Contraction 1 1 κ) (L : ℕ) where
  /-- The vertex at each position. -/
  ord : Equiv.Perm (Fin (n + 1))
  /-- The fermion line from position `i` to position `i + 1`. -/
  line : Fin n → FermionLine C
  /-- The photon lines. -/
  phot : Fin L → PhotonLine C
  /-- The slot of the external photon. -/
  x0 : Wick.PhotonSlot κ
  /-- The photon line at each vertex (arbitrary at the other vertices). -/
  tag : Fin (n + 1) → Fin L
  hκ : ∀ t, κ t ≠ .photonCt
  h0 : κ (ord 0) ≠ .fermionCt
  hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)
  hline : Function.Bijective line
  hhead : ∀ i, (line i).1.1 = ord i.succ
  htail : ∀ i, (line i).tail.1 = ord i.castSucc
  hout : ∀ t : Wick.FermionVertex κ, C.1.1 (.inl 0) = .inr t ↔ t.1 = ord (Fin.last n)
  hin : ∀ t : Wick.FermionVertex κ, C.1.1 (.inr t) = .inl 0 ↔ t.1 = ord 0
  hphot : Function.Bijective phot
  hx0 : C.1.2 (.inl 0) = .inr x0
  hslot : ∀ a : Wick.PhotonSlot κ, a.1 = x0.1 → a = x0
  htail' : ∀ c, (phot c).1 ≠ x0 ∧ tag (phot c).1.1 = c
  hhead' : ∀ c, (phot c).head ≠ x0 ∧ tag (phot c).head.1 = c
  hcov : ∀ a : Wick.PhotonSlot κ, a = x0 ∨ ∃ c, a = (phot c).1 ∨ a = (phot c).head

namespace OpenData

variable {C : Contraction 1 1 κ} (O : OpenData C L)

/-- The Lorentz index at the vertex `t`. -/
def lab (μ : Fin 4) (r : Fin L → Fin 4) (t : Fin (n + 1)) : Fin 4 :=
  if t = O.x0.1 then μ else r (O.tag t)

include O in
/-- The amplitude as an ordered product along the line. -/
theorem amplitude_eq_lineProd (Q : Params) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    contractionAmplitude₂ Q C (zeroFlavoring κ) pIn kIn k αOut βIn μ =
      ∑ lor : Wick.PhotonSlot κ → Fin 4, (if lor O.x0 = μ 0 then (1 : ℂ) else 0) *
          (∏ g : PhotonLine C, (1 / I) *
            QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε (k (.inr g)) (lor g.1) (lor g.head)) *
          lineProd n (fun i => vMat Q κ lor (psiMomentum₂ C pIn k) (O.ord i))
            (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (O.line i))))
            (αOut 0) (βIn 0) := by
  classical
  let e : Wick.FermionVertex κ ≃ Fin (n + 1) := (Equiv.subtypeUnivEquiv O.hκ).trans O.ord.symm
  let E := Equiv.arrowCongr e (Equiv.refl (Fin 4))
  have he : ∀ (α : Wick.FermionVertex κ → Fin 4) (i : Fin (n + 1)),
      E α i = α ⟨O.ord i, O.hκ _⟩ := fun α i => rfl
  have ho : ∀ α : Wick.FermionVertex κ → Fin 4,
      (∀ (i : Fin 1) t, C.1.1 (.inl i) = .inr t → α t = αOut i) ↔ E α (Fin.last n) = αOut 0 := by
    intro α
    constructor
    · intro h
      exact h 0 ⟨O.ord (Fin.last n), O.hκ _⟩ ((O.hout _).2 rfl)
    · intro h i t ht
      obtain rfl := Subsingleton.elim i 0
      obtain rfl : t = ⟨O.ord (Fin.last n), O.hκ _⟩ := Subtype.ext ((O.hout t).1 ht)
      exact h
  have hi : ∀ β : Wick.FermionVertex κ → Fin 4,
      (∀ t (i : Fin 1), C.1.1 (.inr t) = .inl i → β t = βIn i) ↔ E β 0 = βIn 0 := by
    intro β
    constructor
    · intro h
      exact h ⟨O.ord 0, O.hκ _⟩ 0 ((O.hin _).2 rfl)
    · intro h t i ht
      obtain rfl := Subsingleton.elim i 0
      obtain rfl : t = ⟨O.ord 0, O.hκ _⟩ := Subtype.ext ((O.hin t).1 ht)
      exact h
  have hx : ∀ lor : Wick.PhotonSlot κ → Fin 4,
      (∀ (j : Fin 1) a, C.1.2 (.inl j) = .inr a → lor a = μ j) ↔ lor O.x0 = μ 0 := fun lor =>
    ⟨fun h => h 0 _ O.hx0, fun h j a ha => by
      obtain rfl := Subsingleton.elim j 0
      rw [O.hx0] at ha
      rw [← Sum.inr_injective ha]; exact h⟩
  unfold contractionAmplitude₂
  rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun lor _ => ?_
  rw [← sum_lineProd, Finset.mul_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hv : ∏ t, Wick.vertexFactor Q.e Q.δ₁ Q.δ₂ Q.δm Q.δ₃ Q.m α β lor (psiMomentum₂ C pIn k)
      (photonMomentum₂ C kIn k) t =
      ∏ i, vMat Q κ lor (psiMomentum₂ C pIn k) (O.ord i) (E α i) (E β i) := by
    rw [← Equiv.prod_comp O.ord]
    exact Finset.prod_congr rfl fun i _ => vertexFactor_eq_vMat Q α β lor _ _ _ (O.hκ _)
  have hl : ∏ f : FermionLine C, (1 / I) * QED.OneLoop.electronPropagator
      (Q.mass ((zeroFlavoring κ).1 f.1)) Q.ε (k (.inl f)) (β f.1) (α f.tail) =
      ∏ i, ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (O.line i))))
        (E β i.succ) (E α i.castSucc) := by
    rw [← (Equiv.ofBijective _ O.hline).prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (O.line i).1 = ⟨O.ord i.succ, O.hκ _⟩ := Subtype.ext (O.hhead i)
    have h2 : (O.line i).tail = ⟨O.ord i.castSucc, O.hκ _⟩ := Subtype.ext (O.htail i)
    simp only [Equiv.ofBijective_apply, Matrix.smul_apply, smul_eq_mul, he]
    rw [h2, ← h1]
    rfl
  rw [hv, hl]
  simp only [ho, hi, hx]
  by_cases h1 : E α (Fin.last n) = αOut 0 <;> by_cases h2 : E β 0 = βIn 0 <;>
    by_cases h3 : lor O.x0 = μ 0 <;> simp [h1, h2, h3]
  ring_nf

theorem metric_eq (x y : Fin 4) :
    ((Minkowski.metric x y : ℝ) : ℂ) = if x = y then sdTraceMetricSign x else 0 := by
  fin_cases x <;> fin_cases y <;> simp [Minkowski.metric, sdTraceMetricSign]

/-- The Lorentz sum: only the index functions constant along the photon lines contribute. -/
theorem sum_lorentz (z : Fin L → ℂ) (μ : Fin 4) (F : (Wick.PhotonSlot κ → Fin 4) → ℂ) :
    ∑ lor : Wick.PhotonSlot κ → Fin 4, (if lor O.x0 = μ then (1 : ℂ) else 0) *
        (∏ c, z c * ((Minkowski.metric (lor (O.phot c).1) (lor (O.phot c).head) : ℝ) : ℂ)) *
          F lor =
      ∑ r : Fin L → Fin 4, (∏ c, z c * sdTraceMetricSign (r c)) *
        F fun a => O.lab μ r a.1 := by
  classical
  let e : (Fin L → Fin 4) → (Wick.PhotonSlot κ → Fin 4) := fun r a => O.lab μ r a.1
  have hne : ∀ a : Wick.PhotonSlot κ, a ≠ O.x0 → a.1 ≠ O.x0.1 := fun a h h' => h (O.hslot a h')
  have e1 : ∀ r c, e r (O.phot c).1 = r c := fun r c => by
    simp only [e, lab, ite_eq_right (hne _ (O.htail' c).1), (O.htail' c).2]
  have e2 : ∀ r c, e r (O.phot c).head = r c := fun r c => by
    simp only [e, lab, ite_eq_right (hne _ (O.hhead' c).1), (O.hhead' c).2]
  have e0 : ∀ r, e r O.x0 = μ := fun r => by simp [e, lab]
  have hinj : Function.Injective e := fun r r' h => funext fun c => by
    rw [← e1 r c, h, e1]
  refine (Fintype.sum_of_injective e hinj _ _ (fun lor hlor => ?_) fun r => ?_).symm
  · by_contra hz
    have h1 := left_ne_zero_of_mul hz
    have h2 : lor O.x0 = μ := by
      by_contra h; simp [h] at h1
    have h3 : ∀ c, lor (O.phot c).1 = lor (O.phot c).head := fun c => by
      have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h1) c (Finset.mem_univ _)
      by_contra h
      simp [metric_eq, h] at this
    refine hlor ⟨fun c => lor (O.phot c).1, funext fun a => ?_⟩
    rcases O.hcov a with rfl | ⟨c, rfl | rfl⟩
    · rw [e0, h2]
    · rw [e1]
    · rw [e2, h3]
  · simp only [e0, e1, e2, metric_eq, ite_true, one_mul]
    rfl

/-- The momentum of the `Ψ` field at each position, given the momenta of the lines. -/
def prev {X : Type*} (z : X) (k : Fin n → X) (i : Fin (n + 1)) : X :=
  Fin.cases z k i

/-- **The amplitude of an open-line graph.** -/
theorem regulatedAmplitude_eq (Q : Params) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    regulatedAmplitude₂ Q C pIn kIn k αOut βIn μ =
      (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ Q.ε (k (.inr (O.phot c)))) *
      ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        lineProd n (fun i => vtxM Q (κ (O.ord i)) (O.lab (μ 0) r (O.ord i))
            (prev (pIn 0) (fun i => k (.inl (O.line i))) i))
          (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (O.line i))))
          (αOut 0) (βIn 0) := by
  classical
  rw [QED.TwoLoop.Insertion.regulatedAmplitude₂_eq_zeroFlavoring Q O.hcyc,
    O.amplitude_eq_lineProd]
  have h1 : ∀ lor : Wick.PhotonSlot κ → Fin 4, (∏ g : PhotonLine C, (1 / I) *
      QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε (k (.inr g)) (lor g.1) (lor g.head)) =
      ∏ c, ((1 / I) * photonScalar Q.mγ Q.Λ Q.ε (k (.inr (O.phot c)))) *
        ((Minkowski.metric (lor (O.phot c).1) (lor (O.phot c).head) : ℝ) : ℂ) := by
    intro lor
    rw [← (Equiv.ofBijective _ O.hphot).prod_comp]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [QED.TwoLoop.Insertion.photonPropagator_eq_metric_mul, Equiv.ofBijective_apply]
    ring
  simp only [h1]
  rw [O.sum_lorentz _ _ fun lor => lineProd n (fun i => vMat Q κ lor (psiMomentum₂ C pIn k)
    (O.ord i)) (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (O.line i))))
    (αOut 0) (βIn 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 3
  funext i
  rw [vMat_eq_vtxM Q _ _ _ (O.hκ _) (O.lab (μ 0) r (O.ord i)) fun a ha => by rw [ha]]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h := O.h0
    unfold vtxM
    split <;> simp_all
  · have h : (⟨O.ord i.succ, O.hκ _⟩ : Wick.FermionVertex κ) = (O.line i).1 :=
      Subtype.ext (O.hhead i).symm
    rw [h, psiMomentum₂_line]
    rfl

end OpenData

end QED.ChainProof.SetECtNumLink

end
