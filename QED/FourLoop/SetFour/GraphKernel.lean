/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphRest
public import QED.FourLoop.SetFour.GraphGap
public import QED.ChainProof.RepsIntBBComplex

/-!
# The integrand of a graph at complex loop momenta

For a graph `H` without inserted pieces and one flavour of mass `M` on the loop:

* `hostKer`: the integrand at complex loop momenta and real external momenta. The sites are
  `siteK`: a vertex is `i e γ` and a self-energy counterterm the unit matrix, a mass insertion. The
  sign of the loop, the coefficient of the flavour and the factors of the counterterms are not
  included;
* `hostIntegrand`: its entries are rational functions of the loop momenta in the form of
  `Integrand`, if `hostLines` has the power counting;
* `hostKer_eq_ratF`, `hostKer_eq_entry`: the two agree at the rest momentum plus and minus half a transfer;
* `raw_eq_hostKer`: at real loop momenta the integrand of a graph without counterterm is the sum of
  the kernels over the flavours.
-/

@[expose] public section

open QED.WickModel
open QED.OrderNine
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Linear realize)
open QED.ChainPilot.Marked (Rule Tip)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.RepsIntBB (cv dotC slashC numC denC epC phC)
open QED.ChainProof.SetECtNumLink (axis)
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (VertexFun)
open Complex

namespace QED.FourLoop.Ring

/-! ### The kernel -/

/-- The momentum of a line at complex loop momenta. -/
noncomputable def momC {l : ℕ} (p' p : Fin 4 → ℝ) (w : Fin l → Fin 4 → ℂ) (k : Linear l) :
    Fin 4 → ℂ := fun ν =>
  ∑ s, (k (.inl s) : ℂ) * w s ν + ((k (.inr false) : ℂ) * p ν + (k (.inr true) : ℂ) * p' ν)

theorem momC_cv {l : ℕ} (p' p : Fin 4 → ℝ) (ℓ : Fin l → Fin 4 → ℝ) (k : Linear l) :
    momC p' p (fun s => cv (ℓ s)) k = cv (realize p' p ℓ k) := by
  funext ν
  simp [momC, cv, realize, Finset.sum_apply]

/-- The matrix of a site: a vertex is `i e γ`, a self-energy counterterm the unit matrix. -/
noncomputable def siteK (e : ℝ) {b : ℕ} (μ : Id) (d : Fin b → Id) : Rule b → Mat
  | .gauge a => (I * e) • Dirac.gamma (a.elim μ d)
  | .current a => (I * e) • Dirac.gamma (a.elim μ d)
  | .kinetic => 1

section Kernel

/-- The Lorentz index of an end of a photon. Without inserted pieces there are no other ends. -/
def tipIndex {b r : ℕ} (d : Fin b → Id) : Tip b r → Id := Sum.elim d fun _ => 0

variable (H : Host)

/-- **The integrand of a graph** at the complex loop momenta `v`, with one flavour of mass `M` on
the loop. The prescription is `ε`; the prescription in `X` is not used. -/
noncomputable def hostKer (X : Params) (M ε : ℝ) (v : Fin H.l → Fin 4 → ℂ) : VertexFun :=
  fun p' p μ => Mixed.norm H.l • ∑ d : Fin H.b → Id,
    ((ringProd (fun j => siteK X.e μ d (H.ringRule j))
        fun j => (1 / I) • epC M ε (momC p' p v (H.ring j))).trace *
      ∏ j, (1 / I) * phC X.mγ X.Λ ε (momC p' p v (H.light j)) (tipIndex d (H.start j))
        (tipIndex d (H.stop j))) •
    lineProd H.m (fun j => siteK X.e μ d (H.rule j))
      fun j => (1 / I) • epC X.m ε (momC p' p v (H.electron j))

/-! ### Its entries as rational functions -/

/-- The numerator of an entry. -/
noncomputable def hostNum (X : Params) (M : ℝ) (a : Fin 3) (μ i j : Fin 4) (t : ℂ)
    (v : Fin H.l → Fin 4 → ℂ) : ℂ :=
  let S := hostLines H X.m M X.mγ X.Λ
  Mixed.norm H.l * ∑ d : Fin H.b → Id,
    ((ringProd (fun s => siteK X.e μ d (H.ringRule s))
        fun s => (-(1 / I)) • Algebra.DiracTrace.slashV (S.qx a t v (.inr (.inl s))) +
          ((1 / I) * M) • 1).trace *
      ∏ s : Fin H.w, (1 / I) *
        ((Minkowski.metric (tipIndex d (H.start s)) (tipIndex d (H.stop s)) : ℂ) *
          ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2))) *
    lineProd H.m (fun s => siteK X.e μ d (H.rule s))
      (fun s => (-(1 / I)) • Algebra.DiracTrace.slashV (S.qx a t v (.inl s)) +
          ((1 / I) * X.m) • 1) i j

end Kernel

section Numer

variable {L : ℕ} {ι : Type*} [Fintype ι] {S : ProjLines L ι} {a : Fin 3}

theorem numerM_line : ∀ (n : ℕ) {N : ℂ → (Fin L → Fin 4 → ℂ) → Fin (n + 1) → Mat}
    {E : ℂ → (Fin L → Fin 4 → ℂ) → Fin n → Mat} {e : Fin n → ι → ℕ},
    (∀ i, S.NumerM a (fun t v => N t v i) 0) → (∀ i, S.NumerM a (fun t v => E t v i) (e i)) →
    S.NumerM a (fun t v => lineProd n (N t v) (E t v)) (∑ i, e i)
  | 0, _, _, _, hN, _ => by simpa [lineProd] using hN 0
  | n + 1, _, _, _, hN, hE => by
    have h := ((hN (Fin.last _)).mul (hE (Fin.last _))).mul
      (numerM_line n (fun i => hN i.castSucc) fun i => hE i.castSucc)
    have e (e : Fin (n + 1) → ι → ℕ) : ∑ i, e i = 0 + e (Fin.last n) + ∑ i, e (Fin.castSucc i) := by
      rw [Fin.sum_univ_castSucc]
      abel
    rw [e]
    exact h

theorem numerM_ring : ∀ (n : ℕ) {N E : ℂ → (Fin L → Fin 4 → ℂ) → Fin n → Mat} {e : Fin n → ι → ℕ},
    (∀ i, S.NumerM a (fun t v => N t v i) 0) → (∀ i, S.NumerM a (fun t v => E t v i) (e i)) →
    S.NumerM a (fun t v => ringProd (N t v) (E t v)) (∑ i, e i)
  | 0, _, _, _, _, _ => by simpa [ringProd] using ProjLines.NumerM.const 1
  | n + 1, _, _, _, hN, hE => by
    have h := ((hN 0).mul (hE 0)).mul (numerM_ring n (fun i => hN i.succ) fun i => hE i.succ)
    rw [Fin.sum_univ_succ]
    simpa only [zero_add, ringProd, List.ofFn_succ, List.prod_cons] using h

theorem numer_trace {F : ℂ → (Fin L → Fin 4 → ℂ) → Mat} {e : ι → ℕ} (h : S.NumerM a F e) :
    S.Numer a (fun t v => (F t v).trace) e := ProjLines.Numer.sum _ fun i => h i i

theorem numer_word {m c : ℕ} [DecidableEq ι] {δ : Type*} [Fintype δ] (K x y : ℂ)
    (R : δ → Fin c → Mat) (z : δ → ℂ) (N : δ → Fin (m + 1) → Mat) (f : Fin c → ι) (g : Fin m → ι)
    (i j : Fin 4) : S.Numer a (fun t v => K * ∑ d, ((ringProd (R d) fun s =>
        (-(1 / I)) • Algebra.DiracTrace.slashV (S.qx a t v (f s)) + x • 1).trace * z d) *
      lineProd m (N d) (fun s =>
        (-(1 / I)) • Algebra.DiracTrace.slashV (S.qx a t v (g s)) + y • 1) i j)
      (∑ s, Pi.single (f s) 1 + ∑ s, Pi.single (g s) 1) := by
  refine (ProjLines.Numer.sum _ fun d => ?_).const_mul _
  have h1 := numer_trace (numerM_ring (S := S) (a := a) c
    (fun s => ProjLines.NumerM.const (R d s)) fun s => ProjLines.NumerM.slash (-(1 / I)) x (f s))
  have h2 := numerM_line (S := S) (a := a) m (fun s => ProjLines.NumerM.const (N d s))
    (fun s => ProjLines.NumerM.slash (-(1 / I)) y (g s)) i j
  exact ((h1.mul (ProjLines.Numer.const (z d))).mul h2).mono (le_of_eq (by rw [add_zero]))

end Numer

section Kernel

variable {H : Host}

theorem numer_hostNum (X : Params) (M : ℝ) (a : Fin 3) (μ i j : Fin 4) :
    (hostLines H X.m M X.mγ X.Λ).Numer a
      (hostNum H X M a μ i j) (hostDeg H) := by
  classical
  have h := numer_word (S := hostLines H X.m M X.mγ X.Λ) (a := a) (Mixed.norm H.l) ((1 / I) * M)
    ((1 / I) * X.m) (fun (d : Fin H.b → Id) s => siteK X.e μ d (H.ringRule s))
    (fun d => ∏ s : Fin H.w, (1 / I) *
      ((Minkowski.metric (tipIndex d (H.start s)) (tipIndex d (H.stop s)) : ℂ) *
        ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2)))
    (fun d s => siteK X.e μ d (H.rule s)) (fun s => .inr (.inl s)) (fun s => .inl s) i j
  refine ProjLines.Numer.mono h (le_of_eq ?_)
  funext x
  rcases x with x | x | x <;>
    simp [hostDeg, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]

/-- The entries of `hostKer` in the form of `Integrand`. -/
noncomputable def hostIntegrand (H : Host) (X : Params) (M : ℝ)
    (h : (hostLines H X.m M X.mγ X.Λ).PowerCount
      (hostDeg H)) : Integrand where
  L := H.l
  ι := Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool
  lines := hostLines H X.m M X.mγ X.Λ
  deg := hostDeg H
  num := hostNum H X M
  numer := numer_hostNum X M
  power := h

/-- The momenta of the lines at half the transfer up and down. -/
theorem qx_hostLines (H : Host) (m M μ Λ : ℝ) (a : Fin 3) (t : ℝ) (v : Fin H.l → Fin 4 → ℂ)
    (x : Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) :
    (hostLines H m M μ Λ).qx a t v x = momC (restMomentum m + (t / 2) • axis a)
      (restMomentum m - (t / 2) • axis a) v (lineMomentum H (denLine H x)) := by
  funext ν
  simp only [ProjLines.qx, hostLines, lineRow, momC, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    axis, smul_eq_mul]
  by_cases h : ν = a.succ
  · subst h
    simp
    ring
  · simp [h]
    ring

theorem lineProd_smul' : ∀ (n : ℕ) (N : Fin (n + 1) → Mat) (z : Fin n → ℂ) (E : Fin n → Mat),
    lineProd n N (fun i => z i • E i) = (∏ i, z i) • lineProd n N E
  | 0, _, _, _ => by simp [lineProd]
  | n + 1, N, z, E => by
    simp only [lineProd, lineProd_smul' n, Fin.prod_univ_castSucc, smul_mul_assoc, mul_smul_comm,
      smul_smul]

theorem ringProd_smul : ∀ (n : ℕ) (N : Fin n → Mat) (z : Fin n → ℂ) (E : Fin n → Mat),
    ringProd N (fun i => z i • E i) = (∏ i, z i) • ringProd N E
  | 0, _, _, _ => by simp [ringProd]
  | n + 1, N, z, E => by
    have h := ringProd_smul n (fun i => N i.succ) (fun i => z i.succ) fun i => E i.succ
    simp only [ringProd, mul_smul_comm] at h
    simp only [ringProd, List.ofFn_succ, List.prod_cons, h, Fin.prod_univ_succ, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_comm]

/-- **The entries of the kernel are rational functions**, where no denominator vanishes. -/
theorem hostKer_eq_ratF (X : Params) (M ε : ℝ) (a : Fin 3) (t : ℝ) (v : Fin H.l → Fin 4 → ℂ)
    (hD : ∀ x, (hostLines H X.m M X.mγ X.Λ).den a ε t v x ≠ 0)
    (μ i j : Fin 4) :
    hostKer H X M ε v (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) μ i j =
      (hostLines H X.m M X.mγ X.Λ).ratF a (hostNum H X M a μ i j) ε t v := by
  set S := hostLines H X.m M X.mγ X.Λ
  set p' := restMomentum X.m + (t / 2) • axis a
  set p := restMomentum X.m - (t / 2) • axis a
  have e1 (s : Fin H.m) : momC p' p v (H.electron s) = S.qx a t v (.inl s) := by
    rw [qx_hostLines]
    simp [p', p, denLine, lineMomentum, Fin.append_left]
  have e2 (s : Fin (H.c + 1)) : momC p' p v (H.ring s) = S.qx a t v (.inr (.inl s)) := by
    rw [qx_hostLines]
    simp [p', p, denLine, loopLine, lineMomentum, Fin.append_left, Fin.append_right]
  have e3 (s : Fin H.w) (b : Bool) : momC p' p v (H.light s) = S.qx a t v (.inr (.inr (s, b))) := by
    rw [qx_hostLines]
    simp [p', p, denLine, lineMomentum, Fin.append_right]
  have hel (A : ℝ) (x) (hx : S.M x = A) : (1 / I) • epC A ε (S.qx a t v x) =
      (S.den a ε t v x)⁻¹ • ((-(1 / I)) • Algebra.DiracTrace.slashV (S.qx a t v x) +
        ((1 / I) * A) • 1) := by
    subst hx
    rw [epC, numC, smul_comm]
    congr 1
    change (1 / I) • ((S.M x : ℂ) • 1 - Algebra.DiracTrace.slashV (S.qx a t v x)) = _
    module
  have hph (s : Fin H.w) (i j : Id) : phC X.mγ X.Λ ε (momC p' p v (H.light s)) i j =
      ((Minkowski.metric i j : ℂ) * ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2)) *
        ∏ b : Bool, (S.den a ε t v (.inr (.inr (s, b))))⁻¹ := by
    have h1 := hD (.inr (.inr (s, false)))
    have h2 := hD (.inr (.inr (s, true)))
    have h3 : S.den a ε t v (.inr (.inr (s, false))) = denC X.mγ ε (momC p' p v (H.light s)) := by
      rw [e3 s false]; rfl
    have h4 : S.den a ε t v (.inr (.inr (s, true))) = denC X.Λ ε (momC p' p v (H.light s)) := by
      rw [e3 s true]; rfl
    rw [h3] at h1
    rw [h4] at h2
    rw [Fintype.prod_bool, h3, h4, phC]
    field_simp
    simp only [denC]
    ring
  have hr (d) : ringProd (fun s => siteK X.e μ d (H.ringRule s))
      (fun s => (1 / I) • epC M ε (momC p' p v (H.ring s))) =
      (∏ s, (S.den a ε t v (.inr (.inl s)))⁻¹) • ringProd (fun s => siteK X.e μ d (H.ringRule s))
        fun s => (-(1 / I)) • Algebra.DiracTrace.slashV (S.qx a t v (.inr (.inl s))) +
          ((1 / I) * M) • 1 := by
    rw [← ringProd_smul]
    congr 1
    funext s
    rw [e2]
    exact hel M (.inr (.inl s)) rfl
  have hl (d) : lineProd H.m (fun s => siteK X.e μ d (H.rule s))
      (fun s => (1 / I) • epC X.m ε (momC p' p v (H.electron s))) =
      (∏ s, (S.den a ε t v (.inl s))⁻¹) • lineProd H.m (fun s => siteK X.e μ d (H.rule s))
        fun s => (-(1 / I)) • Algebra.DiracTrace.slashV (S.qx a t v (.inl s)) +
          ((1 / I) * X.m) • 1 := by
    rw [← lineProd_smul']
    congr 1
    funext s
    rw [e1]
    exact hel X.m (.inl s) rfl
  change _ = hostNum H X M a μ i j t v * ∏ x, (S.den a ε t v x)⁻¹
  unfold hostKer
  simp only [hr, hl, hph, Matrix.smul_apply, Matrix.sum_apply, Matrix.trace_smul, smul_eq_mul,
    hostNum, Fintype.prod_sum_type, Fintype.prod_prod_type, Finset.mul_sum, Finset.sum_mul,
    Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The same with the power counting, in the form of `Integrand`. -/
theorem hostKer_eq_entry (X : Params) (M ε : ℝ)
    (h : (hostLines H X.m M X.mγ X.Λ).PowerCount
      (hostDeg H)) (a : Fin 3) (t : ℝ) (v : Fin H.l → Fin 4 → ℂ)
    (hD : ∀ x, (hostLines H X.m M X.mγ X.Λ).den a ε t v x ≠ 0)
    (μ i j : Fin 4) :
    hostKer H X M ε v (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) μ i j =
      (hostIntegrand H X M h).entry a μ i j ε t v :=
  hostKer_eq_ratF X M ε a t v hD μ i j

end Kernel

/-! ### The integrand of the graph -/

/-- **The integrand of a graph without counterterm** is the sum of the kernels over the flavours,
with the sign of the loop. -/
theorem raw_eq_hostKer {m c w l : ℕ} (line : Fin (m + 1) → Rule (w + w))
    (loop : Fin (c + 1) → Rule (w + w)) (probe : Fin (m + 1) ⊕ Fin (c + 1))
    (k : Fin w → Linear l) (q : Fin l) (hline : ∀ s, ∃ x, line s = .gauge x)
    (hloop : ∀ s, ∃ x, loop s = .gauge x) (P : Params) (D : Ct) (ε : ℝ) (p' p : Momentum)
    (α β μ : Id) (ℓ : Fin l → Momentum) :
    raw { P with ε } D (wordHost line loop probe k q) p' p (α, β, μ) ℓ =
      -∑ f, ((flavors P).coeff f : ℂ) * hostKer (wordHost line loop probe k q) P
        ((flavors P).mass f) ε (fun s => cv (ℓ s)) p' p μ α β := by
  have h1 (f : Fields) (d : Fin (w + w) → Id) (κ : Momentum) {r : Rule (w + w)}
      (h : ∃ x, r = .gauge x) : siteMat { P with ε } D f μ d κ r = siteK P.e μ d r := by
    obtain ⟨x, rfl⟩ := h
    rfl
  have h2 (A : ℝ) (κ : Linear l) : propMat A ε (realize p' p ℓ κ) =
      (1 / I) • epC A ε (momC p' p (fun s => cv (ℓ s)) κ) := by
    rw [momC_cv, ChainProof.RepsIntBB.epC_cv, propMat]
  have h3 (j : Fin w) (a b : Id) : Mixed.light { P with ε } (realize p' p ℓ (k j)) a b =
      (1 / I) * phC P.mγ P.Λ ε (momC p' p (fun s => cv (ℓ s)) (k j)) a b := by
    rw [momC_cv, ChainProof.RepsIntBB.phC_cv]
    rfl
  have h4 : flavors { P with ε } = flavors P := rfl
  rw [raw_wordHost]
  simp only [h4, h1 _ _ _ (hline _), h1 _ _ _ (hloop _), h2, h3, hostKer, tipIndex, Sum.elim_inl,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => ?_
  ring

end QED.FourLoop.Ring

end
