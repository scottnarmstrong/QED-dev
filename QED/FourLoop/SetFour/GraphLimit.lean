/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphKernel
public import QED.FourLoop.SetFour.GraphContour
public import QED.FourLoop.SetFour.GraphSoft
public import QED.FourLoop.SetFour.GraphLaw

/-!
# The integrands of the graphs of IV(b) in the limit theorems

* `touches_host`: for a direction which lowers the lines of the open electron (`Lowers`), exactly
  these lines touch the mass shell when the shift goes to zero;
* `integrable_weights_chordB`, `integrable_weights_massB`: the bound of `Touches` is integrable for the graphs of
  IV(b);
* `proj_hostIntegrand`: the projected integrand is the projection `linkProj` of the kernel
  `hostKer` at `ε = 0`, where no denominator vanishes;
* `scalarIntegrand`: the graph `plain i` with one scalar denominator more on the loop;
* `raw_massB_eq_hostKer`, `scalarB_eq_entry`: the integrands of the two parts of the counterterms
  as sums over the flavours;
* `tendsto_host`: for one graph and one flavour, the limit of the contour without shift.
-/

@[expose] public section

open QED.WickModel QED.OrderNine
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Linear realize)
open QED.ChainPilot.Marked (Rule)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.RepsIntBB (cv dotC epC phC)
open QED.ChainProof.SetECtNumLink (axis linkProj)
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (VertexFun)
open QED.FourLoop.QuenchedLoop.Rows (unitMass)
open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Ring

/-! ### Real loop momenta at `ε ≠ 0` -/

/-- At real momenta and `ε ≠ 0` no denominator vanishes. -/
theorem den_real_ne {L : ℕ} {ι : Type*} (S : ProjLines L ι) (a : Fin 3) {ε : ℝ} (hε : ε ≠ 0)
    (t : ℝ) (ℓ : Fin L → Fin 4 → ℝ) (x : ι) : S.den a ε t (fun s => cv (ℓ s)) x ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 4 → ℝ, S.qx a t (fun s => cv (ℓ s)) x = cv k := by
    refine ⟨fun μ => ∑ s, (S.row x s : ℝ) * ℓ s μ + S.q x μ +
      t * S.c x * if μ = a.succ then 1 else 0, ?_⟩
    funext μ
    simp only [ProjLines.qx, cv]
    push_cast
    simp [apply_ite ((↑) : ℝ → ℂ)]
  intro h
  have h1 := congrArg Complex.im h
  rw [ProjLines.den, hk, ProjLines.dotV_self] at h1
  simp only [cv, ← ofReal_pow, ← ofReal_neg, ← ofReal_sum, ← ofReal_add] at h1
  rw [sub_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_im, I_re] at h1
  exact hε (by simpa using h1)

/-! ### The lines which touch the mass shell -/

/-- The lines of the open electron. -/
def openLines (H : Host) : Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool → Bool :=
  Sum.elim (fun _ => true) fun _ => false

theorem off_hostLines (H : Host) (b : Fin H.l → ℤ) (m M μ Λ β : ℝ) (j) :
    (hostLines H m M μ Λ).off (fun s => β * b s) j =
      β * rise H b (denLine H j) + restCoeff H (denLine H j) * m := by
  simp only [ProjLines.off, hostLines, rise, restCoeff, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => by ring) ?_
  simp [restMomentum]

/-- **Only the lines of the open electron touch the mass shell.** -/
theorem touches_host {H : Host} {b : Fin H.l → ℤ} (h : Lowers H b) {m M μ Λ : ℝ} (hm : 0 < m)
    (hM : 0 < M) (hμ : 0 < μ) (hΛ : 0 < Λ) :
    ∃ β₀, Touches (hostLines H m M μ Λ) (fun s => (b s : ℝ)) (openLines H) β₀ := by
  set z := min (min m M) (min μ Λ)
  have hz : 0 < z := lt_min (lt_min hm hM) (lt_min hμ hΛ)
  have z1 : z ≤ m := (min_le_left _ _).trans (min_le_left _ _)
  have z2 : z ≤ M := (min_le_left _ _).trans (min_le_right _ _)
  have z3 : z ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have z4 : z ≤ Λ := (min_le_right _ _).trans (min_le_right _ _)
  have far {β A : ℝ} {x : ℤ} (h0 : 0 ≤ β) (h1 : β ≤ z / 4) (hx : |x| ≤ 3) (hA : z ≤ A) :
      (β * x + (0 : ℤ) * m) ^ 2 + z ^ 2 / 4 ≤ A ^ 2 := by
    have h2 : |(x : ℝ)| ≤ 3 := by exact_mod_cast hx
    have h3 : (β * x) ^ 2 ≤ (z / 4 * 3) ^ 2 := by
      rw [← sq_abs (β * x), abs_mul, abs_of_nonneg h0]
      gcongr
    have h4 : z ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hz.le hA 2
    simp only [Int.cast_zero, zero_mul, add_zero]
    nlinarith [sq_nonneg z]
  have hfar : ∀ β, 0 ≤ β → β ≤ z / 4 → ∀ i, openLines H i = false →
      (hostLines H m M μ Λ).off (fun k => β * b k) i ^ 2 + z ^ 2 / 4 ≤
        (hostLines H m M μ Λ).M i ^ 2 := by
    rintro β h0 h1 (j | j | j) hj
    · simp [openLines] at hj
    · rw [off_hostLines]
      have h2 := h.2.1 j
      simp only [denLine, Sum.elim_inr, Sum.elim_inl]
      rw [h2.1]
      exact far h0 h1 h2.2 z2
    · rw [off_hostLines]
      have h2 := h.2.2 j.1
      simp only [denLine, Sum.elim_inr]
      rw [h2.1]
      refine far h0 h1 h2.2 ?_
      simp only [hostLines, Sum.elim_inr]
      split_ifs
      exacts [z4, z3]
  refine ⟨z / 4, by positivity, fun i j => ?_, ?_, ⟨z ^ 2 / 4, by positivity, hfar⟩, ?_, ?_⟩
  · simp only [hostLines, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> simp [restMomentum]
  · rintro β h0 h1 (j | j)
    · rw [off_hostLines]
      have h2 := h.1 j
      simp only [denLine, Sum.elim_inl] at h2 ⊢
      rw [h2.1]
      have h3 : -3 ≤ ((rise H b ((j.castAdd (H.c + 1)).castAdd H.w) : ℤ) : ℝ) := by
        exact_mod_cast h2.2.2
      have h4 : ((rise H b ((j.castAdd (H.c + 1)).castAdd H.w) : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast h2.2.1.le
      change _ ≤ m ^ 2
      refine pow_le_pow_left₀ ?_ ?_ 2 <;> push_cast <;> nlinarith
    · have := hfar β h0 h1 (.inr j) rfl
      have := sq_nonneg z
      linarith
  · intro β h0 h1
    exact h.gap h0 (by linarith) (by linarith) (by linarith) (by linarith)
  · rintro (j | j) hj
    · intro h0
      have h2 := (h.1 j).2.1
      have h3 : rise H b ((j.castAdd (H.c + 1)).castAdd H.w) = 0 := by
        have h4 : lineRow H ((j.castAdd (H.c + 1)).castAdd H.w) = 0 := h0
        simp [rise, h4]
      omega
    · simp [openLines] at hj

theorem rows_chordB : ∀ i a, ∀ j : Fin 2, lineRow (chordB i a) (denLine (chordB i a) (.inl j)) =
    ![![-1, -1, 0, 0], ![-1, 0, 0, 0]] j := by decide +kernel

theorem rows_massB : ∀ i v, ∀ j : Fin 2, lineRow (massB i v) (denLine (massB i v) (.inl j)) =
    ![![-1, -1, 0], ![-1, 0, 0]] j := by decide +kernel

/-- If two lines with the momenta `ℓ 0 + ℓ 1` and `ℓ 0` touch the mass shell, the bound of
`Touches` is integrable. -/
theorem integrable_weights {n : ℕ} {κ : Type*} [Fintype κ] {S : ProjLines (n + 2) (Fin 2 ⊕ κ)}
    {d : Fin 2 ⊕ κ → ℕ} (h : S.PowerCount d)
    (h0 : ∀ ℓ : Fin (n + 2) → Fin 4 → ℝ, rowv (S.row (.inl 0)) ℓ = -(ℓ 0 + ℓ 1))
    (h1 : ∀ ℓ : Fin (n + 2) → Fin 4 → ℝ, rowv (S.row (.inl 1)) ℓ = -ℓ 0) :
    Integrable fun ℓ => S.maj d ℓ *
      ∏ x, lineWeight S (Sum.elim (fun _ => true) fun _ => false) x ℓ ^ 3 := by
  refine (integrable_two_soft _ _ h.2).congr (.of_forall fun ℓ => ?_)
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two, lineWeight, Sum.elim_inl, Sum.elim_inr,
    ite_true, h0, h1, norm_neg, soft, Bool.false_eq_true, ite_false, one_pow,
    Finset.prod_const_one, mul_one]
  ring

theorem integrable_weights_chordB (i a) (m M μ Λ : ℝ) :
    Integrable fun ℓ => (hostLines (chordB i a) m M μ Λ).maj (hostDeg (chordB i a)) ℓ *
      ∏ x, lineWeight (hostLines (chordB i a) m M μ Λ) (openLines (chordB i a)) x ℓ ^ 3 := by
  refine integrable_weights (n := 2) (powerCount_chordB i a m M μ Λ) (fun ℓ => ?_) fun ℓ => ?_
  · rw [show (hostLines (chordB i a) m M μ Λ).row (.inl 0) = _ from rows_chordB i a 0]
    simp [rowv, Fin.sum_univ_four]
    abel
  · rw [show (hostLines (chordB i a) m M μ Λ).row (.inl 1) = _ from rows_chordB i a 1]
    simp [rowv, Fin.sum_univ_four]

theorem integrable_weights_massB (i v) (m M μ Λ : ℝ) :
    Integrable fun ℓ => (hostLines (massB i v) m M μ Λ).maj (hostDeg (massB i v)) ℓ *
      ∏ x, lineWeight (hostLines (massB i v) m M μ Λ) (openLines (massB i v)) x ℓ ^ 3 := by
  refine integrable_weights (n := 1) (powerCount_massB i v m M μ Λ) (fun ℓ => ?_) fun ℓ => ?_
  · rw [show (hostLines (massB i v) m M μ Λ).row (.inl 0) = _ from rows_massB i v 0]
    simp [rowv, Fin.sum_univ_three]
    abel
  · rw [show (hostLines (massB i v) m M μ Λ).row (.inl 1) = _ from rows_massB i v 1]
    simp [rowv, Fin.sum_univ_three]

/-! ### The projected integrand -/

/-- At transfer zero the axis does not matter. -/
theorem den_axis {L : ℕ} {ι : Type*} (S : ProjLines L ι) (a : Fin 3) (ε : ℝ)
    (w : Fin L → Fin 4 → ℂ) (x : ι) : S.den a ε 0 w x = S.den 0 ε 0 w x := by
  have e : S.qx a 0 w x = S.qx 0 0 w x := by
    funext μ
    simp [ProjLines.qx]
  rw [ProjLines.den, ProjLines.den, e]

/-- **The projected integrand is the projection of the kernel**, where no denominator vanishes. -/
theorem proj_hostIntegrand (H : Host) (X : Params) (M : ℝ)
    (h : (hostLines H X.m M X.mγ X.Λ).PowerCount (hostDeg H)) (w : Fin H.l → Fin 4 → ℂ)
    (hD : ∀ x, (hostLines H X.m M X.mγ X.Λ).den 0 0 0 w x ≠ 0) :
    (hostIntegrand H X M h).proj X.m w = linkProj X.m (hostKer H X M 0 w) := by
  have key (a : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j,
      hostKer H X M 0 w (restMomentum X.m + (t / 2) • axis a)
          (restMomentum X.m - (t / 2) • axis a) μ i j =
        (hostIntegrand H X M h).entry a μ i j 0 t w := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, (hostLines H X.m M X.mγ X.Λ).den a 0 t w x ≠ 0 := by
      refine eventually_all.2 fun x => ContinuousAt.eventually_ne (g := fun t : ℝ =>
        (hostLines H X.m M X.mγ X.Λ).den a 0 t w x) ?_ ?_
      · exact ((ProjLines.analyticAt_den 0 x (((0 : ℝ) : ℂ), _)).continuousAt.comp
          (f := fun t : ℝ => ((t : ℂ), w)) (by fun_prop))
      · rw [ofReal_zero, den_axis]
        exact hD x
    filter_upwards [h1] with t ht μ i j
    exact hostKer_eq_entry X M 0 h a t w ht μ i j
  symm
  refine linkProj_eq_seLin (fun μ i j => ?_) fun a μ i j => ?_
  · have h := (key 0).self_of_nhds μ i j
    simpa [Integrand.vec] using h
  · have h := (ProjLines.hasDerivAt_ratF_point (numer_hostNum (H := H) X M a μ i j)
      (w := w) fun x => by
        rw [den_axis]
        exact hD x)
    have h' := (h.comp_ofReal (z := 0)).congr_of_eventuallyEq
      ((key a).mono fun t ht => ht μ i j)
    rw [h'.deriv]
    rfl

/-! ### The mass insertions -/

theorem ringProd_one {n : ℕ} {N N' : Fin n → Mat} (S : Fin n → Mat) (v : Fin n) {z : ℂ}
    (hv : N v = z • N' v) (h : ∀ j, j ≠ v → N j = N' j) :
    ringProd N S = z • ringProd N' S := by
  have e : ringProd N S = ringProd N' fun j => (if j = v then z else 1) • S j := by
    unfold ringProd
    congr 2
    funext j
    by_cases hj : j = v
    · subst hj
      simp only [ite_true]
      rw [hv, smul_mul_assoc, mul_smul_comm]
    · simp only [hj, ite_false, one_smul]
      rw [h j hj]
  rw [e, ringProd_smul, Finset.prod_ite_eq' Finset.univ v fun _ => z]
  simp

theorem siteMat_unitMass (P : Params) (f : Fields) {b : ℕ} (μ : Id) (d : Fin b → Id)
    (k : Fin 4 → ℝ) : siteMat P unitMass f μ d k .kinetic =
      (-I * ((P.e ^ 2 * (flavors P).mass f : ℝ) : ℂ)) • (1 : Mat) := by
  have h : siteMat P unitMass f μ d k .kinetic =
      (-I) • (((P.e ^ 2 * 0 : ℝ) : ℂ) • Dirac.slash k +
        ((P.e ^ 2 * 1 * (flavors P).mass f : ℝ) : ℂ) • (1 : Mat)) := by
    ext i j
    rfl
  rw [h]
  simp [smul_smul]

/-- **The integrand of a graph with a mass insertion** on the loop, as a sum over the flavours. -/
theorem raw_massB_eq_hostKer (i : Fin 6) (v : Fin 4) (P : Params) (ε : ℝ) (p' p : Fin 4 → ℝ)
    (α β μ : Id) (ℓ : Fin 3 → Fin 4 → ℝ) :
    raw { P with ε } unitMass (massB i v) p' p (α, β, μ) ℓ =
      -∑ f, ((flavors P).coeff f : ℂ) * ((-I * ((P.e ^ 2 * (flavors P).mass f : ℝ) : ℂ)) *
        hostKer (massB i v) P ((flavors P).mass f) ε (fun s => cv (ℓ s)) p' p μ α β) := by
  have h0 {b : ℕ} (f : Fields) (d : Fin b → Id) (κ : Fin 4 → ℝ) {r : Rule b}
      (h : ∃ x, r = .gauge x) : siteMat { P with ε } unitMass f μ d κ r = siteK P.e μ d r := by
    obtain ⟨x, rfl⟩ := h
    rfl
  have h1 (d : Fin 6 → Id) (κ : Fin 4 → ℝ) (s : Fin 3) :
      siteMat { P with ε } unitMass (.inl 0) μ d κ (lineThree id s) =
        siteK P.e μ d (lineThree id s) := h0 _ _ _ (gauge_lineThree id s)
  have h5 (f : Fields) (d : Fin 6 → Id) (κ : Fin 5 → Fin 4 → ℝ) (S : Fin 5 → Mat) :
      ringProd (fun j => siteMat { P with ε } unitMass f μ d (κ j)
        (withMass (loopFour id i) v j)) S = (-I * ((P.e ^ 2 * (flavors P).mass f : ℝ) : ℂ)) •
          ringProd (fun j => siteK P.e μ d (withMass (loopFour id i) v j)) S := by
    refine ringProd_one S v.succ ?_ fun j hj => ?_
    · simp only [withMass, Fin.insertNth_apply_same]
      exact siteMat_unitMass { P with ε } f μ d _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [withMass, Fin.insertNth_apply_succAbove]
      refine h0 _ _ _ ?_
      fin_cases j <;> exact ⟨_, rfl⟩
  have h2 (A : ℝ) (κ : Linear 3) : propMat A ε (realize p' p ℓ κ) =
      (1 / I) • epC A ε (momC p' p (fun s => cv (ℓ s)) κ) := by
    rw [momC_cv, ChainProof.RepsIntBB.epC_cv, propMat]
  have h3 (j : Fin 3) (a b : Id) : Mixed.light { P with ε } (realize p' p ℓ (threeMomenta j)) a b =
      (1 / I) * phC P.mγ P.Λ ε (momC p' p (fun s => cv (ℓ s)) (threeMomenta j)) a b := by
    rw [momC_cv, ChainProof.RepsIntBB.phC_cv]
    rfl
  have h4 : flavors { P with ε } = flavors P := rfl
  rw [raw_wordHost]
  simp only [h4, h1, h5, h2, h3, hostKer, tipIndex, Sum.elim_inl, Matrix.trace_smul,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-! ### One scalar denominator more -/

/-- **The graph `plain i` with one scalar denominator more**, as a sum over the flavours. -/
theorem scalarB_eq_hostKer (i : Fin 6) (v : Fin 4) (P : Params) (D : Ct) (ε : ℝ)
    (p' p : Fin 4 → ℝ) (α β μ : Id) (ℓ : Fin 3 → Fin 4 → ℝ) :
    scalarB { P with ε } D i v p' p (α, β, μ) ℓ =
      -∑ f, ((flavors P).coeff f : ℂ) *
        ((feyn ((flavors P).mass f) ε (realize p' p ℓ ((plain i).ring v)))⁻¹ *
          hostKer (plain i) P ((flavors P).mass f) ε (fun s => cv (ℓ s)) p' p μ α β) := by
  have h0 {b : ℕ} (f : Fields) (d : Fin b → Id) (κ : Fin 4 → ℝ) {r : Rule b}
      (h : ∃ x, r = .gauge x) : siteMat { P with ε } D f μ d κ r = siteK P.e μ d r := by
    obtain ⟨x, rfl⟩ := h
    rfl
  have h1 (d : Fin 6 → Id) (κ : Fin 4 → ℝ) (s : Fin 3) :
      siteMat { P with ε } D (.inl 0) μ d κ (lineThree id s) = siteK P.e μ d (lineThree id s) :=
    h0 _ _ _ (gauge_lineThree id s)
  have h5 (f : Fields) (d : Fin 6 → Id) (κ : Fin 4 → ℝ) (s : Fin 4) :
      siteMat { P with ε } D f μ d κ (loopFour id i s) = siteK P.e μ d (loopFour id i s) := by
    refine h0 _ _ _ ?_
    fin_cases s <;> exact ⟨_, rfl⟩
  have h2 (A : ℝ) (κ : Linear 3) : propMat A ε (realize p' p ℓ κ) =
      (1 / I) • epC A ε (momC p' p (fun s => cv (ℓ s)) κ) := by
    rw [momC_cv, ChainProof.RepsIntBB.epC_cv, propMat]
  have h3 (j : Fin 3) (a b : Id) : Mixed.light { P with ε } (realize p' p ℓ (threeMomenta j)) a b =
      (1 / I) * phC P.mγ P.Λ ε (momC p' p (fun s => cv (ℓ s)) (threeMomenta j)) a b := by
    rw [momC_cv, ChainProof.RepsIntBB.phC_cv]
    rfl
  have h4 : flavors { P with ε } = flavors P := rfl
  unfold scalarB threePhotons openSites openProps ringSites ringProps
  simp only [h4, h1, h5, h2, h3, hostKer, tipIndex, Sum.elim_inl,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem prod_pow_unit {ι : Type*} [Fintype ι] (f : ι ⊕ Unit → ℝ) (d : ι → ℕ) :
    ∏ x, f x ^ (Sum.elim d (fun _ => 0) x) = ∏ x, f (.inl x) ^ d x := by simp

theorem prod_unit {ι : Type*} [Fintype ι] (f : ι ⊕ Unit → ℂ) :
    ∏ x, f x = (∏ x, f (.inl x)) * f (.inr ()) := by simp

theorem numer_scalar (H : Host) (s : Fin (H.c + 1)) (X : Params) (M : ℝ) (a : Fin 3)
    (μ i j : Fin 4) : (hostLinesAt H s X.m M X.mγ X.Λ).Numer a (hostNum H X M a μ i j)
      (Sum.elim (hostDeg H) fun _ => 0) := by
  obtain ⟨h, C, hC, hg⟩ := numer_hostNum (H := H) X M a μ i j
  exact ⟨h, C, hC, fun t w ht => (hg t w ht).trans
    (le_of_eq (congrArg (C * ·) (prod_pow_unit
      (fun x => 1 + ‖(hostLinesAt H s X.m M X.mγ X.Λ).qx a t w x‖) (hostDeg H)).symm))⟩

/-- The entries of the graph `plain i` with the denominator of the loop line `v` once more. -/
noncomputable def scalarIntegrand (i : Fin 6) (v : Fin 4) (X : Params) (M : ℝ) : Integrand where
  L := 3
  ι := (Fin (plain i).m ⊕ Fin ((plain i).c + 1) ⊕ Fin (plain i).w × Bool) ⊕ Unit
  lines := hostLinesAt (plain i) v X.m M X.mγ X.Λ
  deg := Sum.elim (hostDeg (plain i)) fun _ => 0
  num := hostNum (plain i) X M
  numer := numer_scalar (plain i) v X M
  power := powerCount_scalarB i v X.m M X.mγ X.Λ

/-- A graph times one scalar denominator more, at real loop momenta and `ε ≠ 0`. -/
theorem hostKer_mul_scalar (H : Host) (s : Fin (H.c + 1)) (X : Params) (M : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (a : Fin 3) (t : ℝ) (ℓ : Fin H.l → Fin 4 → ℝ) (μ α β : Fin 4) :
    (feyn M ε (realize (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a) ℓ
      (H.ring s)))⁻¹ * hostKer H X M ε (fun s => cv (ℓ s))
        (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a) μ α β =
      (hostLinesAt H s X.m M X.mγ X.Λ).ratF a (hostNum H X M a μ α β) ε t
        fun s => cv (ℓ s) := by
  rw [hostKer_eq_ratF X M ε a t _ (fun x => den_real_ne _ a hε t ℓ x) μ α β]
  have h1 : feyn M ε (realize (restMomentum X.m + (t / 2) • axis a)
      (restMomentum X.m - (t / 2) • axis a) ℓ (H.ring s)) =
      (hostLines H X.m M X.mγ X.Λ).den a ε t (fun s => cv (ℓ s)) (.inr (.inl s)) := by
    have e := qx_hostLines H X.m M X.mγ X.Λ a t (fun s => cv (ℓ s)) (.inr (.inl s))
    have e' : lineMomentum H (denLine H (.inr (.inl s))) = H.ring s := by
      simp [denLine, loopLine, lineMomentum, Fin.append_left, Fin.append_right]
    rw [e', momC_cv] at e
    rw [ProjLines.den, e, ProjLines.dotV_self]
    simp only [feyn, cv, Minkowski.dot, Fin.sum_univ_four, Fin.sum_univ_three, Minkowski.metric,
      hostLines, Sum.elim_inr, Sum.elim_inl]
    simp
    ring
  rw [h1]
  exact Eq.trans ((fun a b c => by ring : ∀ a b c : ℂ, a * (b * c) = b * (c * a)) _ _ _)
    (congrArg (hostNum H X M a μ α β t (fun s => cv (ℓ s)) * ·) (prod_unit fun x =>
      ((hostLinesAt H s X.m M X.mγ X.Λ).den a ε t (fun s => cv (ℓ s)) x)⁻¹).symm)

theorem scalar_entry (i : Fin 6) (v : Fin 4) (X : Params) (M : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (a : Fin 3) (t : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (μ α β : Fin 4) :
    (feyn M ε (realize (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a) ℓ
      ((plain i).ring v)))⁻¹ * hostKer (plain i) X M ε (fun s => cv (ℓ s))
        (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a) μ α β =
      (scalarIntegrand i v X M).entry a μ α β ε t fun s => cv (ℓ s) :=
  hostKer_mul_scalar (plain i) v X M hε a t ℓ μ α β

/-! ### The limit for one graph -/

/-- **The contour without shift for one graph**: the projected integral over the contour with the
shifts `β b` tends to the integral of the projected kernel at `ε = 0` over Euclidean momenta. -/
theorem tendsto_host {H : Host} {b : Fin H.l → ℤ} (hL : Lowers H b) {X : Params} {M : ℝ}
    (hm : 0 < X.m) (hM : 0 < M) (hμ : 0 < X.mγ) (hΛ : 0 < X.Λ)
    (h : (hostLines H X.m M X.mγ X.Λ).PowerCount (hostDeg H))
    (hw : Integrable fun ℓ => (hostLines H X.m M X.mγ X.Λ).maj (hostDeg H) ℓ *
      ∏ x, lineWeight (hostLines H X.m M X.mγ X.Λ) (openLines H) x ℓ ^ 3) :
    (∀ᶠ β : ℝ in 𝓝[>] 0, (hostLines H X.m M X.mγ X.Λ).Gap fun s => β * b s) ∧
      Integrable (fun ℓ => linkProj X.m (hostKer H X M 0 (shiftPt I 0 ℓ))) ∧
      Tendsto (fun β : ℝ => ∫ ℓ, (hostIntegrand H X M h).proj X.m
        (shiftPt I (fun s => β * b s) ℓ)) (𝓝[>] 0)
          (𝓝 (∫ ℓ, linkProj X.m (hostKer H X M 0 (shiftPt I 0 ℓ)))) := by
  obtain ⟨β₀, hT⟩ := touches_host hL hm hM hμ hΛ
  obtain ⟨h1, h2⟩ := tendsto_touch (hostIntegrand H X M h) hT hw X.m
  have e : (fun ℓ => (hostIntegrand H X M h).proj X.m (shiftPt I 0 ℓ)) =ᵐ[volume]
      fun ℓ => linkProj X.m (hostKer H X M 0 (shiftPt I 0 ℓ)) := by
    obtain ⟨K, -, hK⟩ := hT.bound (numer_hostNum (H := H) X M 0 0 0 0)
    filter_upwards [hT.ae_ne] with ℓ hℓ
    refine proj_hostIntegrand H X M h _ ?_
    have h3 := (hK 0 le_rfl hT.pos.le ℓ hℓ).1
    simp only [zero_mul] at h3
    exact h3
  refine ⟨?_, h1.congr e, ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hT.pos] with β hβ using hT.gap β hβ.1 hβ.2
  · exact h2.trans (le_of_eq (congrArg 𝓝 (integral_congr_ae e)))

end QED.FourLoop.Ring

end
