/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardDrawn
public import QED.FourLoop.SetThree.WardList
public import QED.FourLoop.SetThree.RotateLowRead
public import QED.FourLoop.SetThree.RotatePhoton
public import QED.FourLoop.SetFour.LinkSplit
public import QED.ChainProof.SetESplitMain
public import QED.GradedProof.LevelOneElectron

/-!
# The mass conditions on the rotated contour

`selfList n` contains the irreducible self-energy graphs with counterterms and `n` photons, for
`n ≤ 2`. The counterterms are renormalized through order `e⁴`; those of level `1` are the part
without the graphs with a closed electron loop (`noLoopRemainder`).

* `loop_onShell`: at order `e²` and at order `e⁴` the sum of the graphs, with the factor `1 / i`,
  fulfils the on-shell conditions.
* `contour_shell`: for every momentum `p` near rest with `p² = -m²`, the sum of the integrals over
  the rotated contour is a multiple of `slash p + m`. So it vanishes on spinors on the mass shell.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop QED.Graded QED.GradedProof
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id Duo light)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.ChainProof.SetESplit
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.GradedProof.X1D (pairY)
open QED.GradedProof.RPi4 (leptonFlavors_sum_coeff leptonFlavors_sum_coeff_mass)
open QED.ThreeLoop (noLoopRemainder IsVPShareOnShell)
open QED.FourLoop.Rows QED.FourLoop.Link

namespace QED.FourLoop.SetThree.Ward

theorem fit_loop : selfLoop.Fit := by decide +kernel

/-- The function of the regulated photon, with the factor `1 / i`. -/
noncomputable def plainPhi (P : Params) : ℝ → ℂ → ℂ := fun ε s => (1 / I) * photC P ε s

variable {P : Params} {D : Ct}

theorem light_tensor (P : Params) (ε : ℝ) (k : Fin 4 → ℝ) (a b : Id) :
    light { P with ε := ε } k a b = (PhotonFun.scalar (plainPhi P)).tensor ε (cv k) a b := by
  rw [light_eq, PhotonFun.tensor, dotC_cv]
  simp only [PhotonFun.scalar, plainPhi, photC]
  ring

theorem plain_decays (h : Physical P) :
    (PhotonFun.scalar (plainPhi P)).Decays ((P.mγ / 2) ^ 2) :=
  ⟨(fast_photC h).const_mul _, Fast.zero⟩

/-- The graph with the regulated photon, with the factor `1 / i`. -/
noncomputable def loopVal (P : Params) (D : Ct) (x : LineGraph) (ε : ℝ) (p : Fin 4 → ℝ) : Mat :=
  (1 / I) • x.amp P D (fun _ => .scalar (plainPhi P)) ε p p 0

theorem loopVal_apply (x : LineGraph) (ε : ℝ) (p : Fin 4 → ℝ) (s t : Fin 4) :
    loopVal P D x ε p s t =
      (1 / I) * x.value { P with ε := ε } D (fun _ => light { P with ε := ε }) p p (s, t, 0) := by
  rw [← x.amp_eq P D (fun _ => .scalar (plainPhi P)) ε fun _ k a b => light_tensor P ε k a b]
  rfl

/-! ### The tree graph -/

theorem integral_none {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)] (z : ℂ) :
    ∫ _ : Fin 0 → E, z = z := by
  rw [Measure.volume_pi_eq_dirac (fun k => k.elim0), integral_dirac]

theorem ker_tree (n : ℕ) (A : Fin (selfTree n).c → PhotonFun) (ε : ℝ)
    (w : Fin (selfTree n).c → Fin 4 → ℂ) (p : Fin 4 → ℝ) (μ : Id) :
    (selfTree n).ker P D A ε w p p μ = (-I) • (((P.e ^ (2 * (n + 1)) * D.d₂ electron n : ℝ) : ℂ) •
      slash p + ((P.e ^ (2 * (n + 1)) * D.dm electron n * P.m : ℝ) : ℂ) • (1 : Mat)) := by
  have : IsEmpty (Fin (selfTree n).c) := inferInstanceAs (IsEmpty (Fin 0))
  have h0 : Mixed.norm (selfTree n).c = 1 := by simp [Mixed.norm, selfTree]
  have h1 : ∑ d : Fin (selfTree n).c → Duo, (∏ k, (A k).tensor ε (w k) (d k).1 (d k).2) •
      (selfTree n).wordC P D ε p p w μ d = (selfTree n).wordC P D ε p p w μ fun k => k.elim0 := by
    rw [Fintype.sum_eq_single (fun k => k.elim0) fun b hb => absurd (funext fun k => k.elim0) hb]
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  rw [LineGraph.ker, h1, ← slashC_cv, h0, one_smul, LineGraph.wordC]
  rfl

theorem loop_tree (n : ℕ) (ε : ℝ) (p : Fin 4 → ℝ) : loopVal P D (selfTree n) ε p =
    -(((P.e ^ (2 * (n + 1)) * D.d₂ electron n : ℝ) : ℂ) • slash p +
      ((P.e ^ (2 * (n + 1)) * D.dm electron n * P.m : ℝ) : ℂ) • (1 : Mat)) := by
  have h1 : (selfTree n).amp P D (fun _ => .scalar (plainPhi P)) ε p p 0 =
      (-I) • (((P.e ^ (2 * (n + 1)) * D.d₂ electron n : ℝ) : ℂ) • slash p +
        ((P.e ^ (2 * (n + 1)) * D.dm electron n * P.m : ℝ) : ℂ) • (1 : Mat)) := by
    refine Matrix.ext fun s t => ?_
    simp only [LineGraph.amp, Matrix.of_apply, ker_tree]
    exact (integral_none _).trans (integral_none _)
  have h2 : 1 / I * -I = -1 := by simp
  rw [loopVal, h1, smul_smul, h2, neg_one_smul]

theorem contour_tree (n : ℕ) (d ε : ℝ) (p : Fin 4 → ℝ) :
    (1 / I) • contour (selfTree n) P D (plainPhi P) d p p 0 = loopVal P D (selfTree n) ε p := by
  rw [loop_tree]
  have h1 : contour (selfTree n) P D (plainPhi P) d p p 0 =
      (-I) • (((P.e ^ (2 * (n + 1)) * D.d₂ electron n : ℝ) : ℂ) • slash p +
        ((P.e ^ (2 * (n + 1)) * D.dm electron n * P.m : ℝ) : ℂ) • (1 : Mat)) := by
    refine Matrix.ext fun s t => ?_
    simp only [contour, Matrix.of_apply, ker_tree]
    exact (one_mul _).trans (integral_none _)
  have h2 : 1 / I * -I = -1 := by simp
  rw [h1, smul_smul, h2, neg_one_smul]

/-! ### The graphs with their counterterms -/

/-- The sum of the graphs with `n` photons, with the factor `1 / i`. -/
noncomputable def loopSum (P : Params) (D : Ct) (n : ℕ) (ε : ℝ) (p : Fin 4 → ℝ) : Mat :=
  ((selfList n).map fun x => loopVal P D x ε p).sum

theorem word_loop (P : Params) (D : Ct) (p ℓ : Fin 4 → ℝ) (d : Duo) :
    selfLoop.word P D p p (fun _ => ℓ) 0 (fun _ => d) = ((I * P.e) ^ 2 * (1 / I)) •
      (gamma d.2 * electronPropagator P.m P.ε (p + ℓ) * gamma d.1) := by
  have h1 (j : Fin selfLoop.m) : selfLoop.momentum p p (fun _ => ℓ) j = p + ℓ := by
    have h2 : ∀ j k, selfLoop.under j k = true := by decide +kernel
    simp only [LineGraph.momentum, h2, ite_true, ite_self]
    exact congrArg (p + ·) (Fin.sum_univ_one _)
  rw [LineGraph.word]
  simp only [h1]
  change ((I * P.e) • gamma d.2) * ((1 / I) • electronPropagator P.m P.ε (p + ℓ)) *
    ((I * P.e) • gamma d.1) = _
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

theorem integrand_loop (P : Params) (D : Ct) (p ℓ : Fin 4 → ℝ) :
    selfLoop.integrand P D (fun _ => light P) p p 0 (fun _ => ℓ) =
      selfEnergyIntegrand P P.ε p ℓ := by
  have h1 : ∑ d : Fin selfLoop.c → Duo, (∏ k, light P ℓ (d k).1 (d k).2) •
      selfLoop.word P D p p (fun _ => ℓ) 0 d =
      ∑ d : Duo, light P ℓ d.1 d.2 • selfLoop.word P D p p (fun _ => ℓ) 0 fun _ => d :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Duo) _ _ fun d => by
      have : d = fun _ => d 0 := funext fun k => congrArg d (Fin.fin_one_eq_zero k)
      rw [this]
      exact congrArg (· • _) (Fin.prod_univ_one _)
  rw [LineGraph.integrand, h1, Fintype.sum_prod_type, selfEnergyIntegrand]
  simp only [word_loop, light, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [Mixed.norm, selfLoop]
  ring

theorem loop_one (ε : ℝ) (p : Fin 4 → ℝ) (s t : Fin 4) :
    loopSum P D 1 ε p s t = selfEnergyPart { P with ε := ε } (flavors P) D electron 1 p s t := by
  have hv : selfLoop.value { P with ε := ε } D (fun _ => light { P with ε := ε }) p p (s, t, 0) =
      energyFirstIntegral fun ℓ => selfEnergyIntegrand { P with ε := ε } ε p ℓ s t := by
    rw [LineGraph.value, ← QED.TwoLoop.jointEnergyFirstIntegral_one]
    refine congrArg (jointEnergyFirstIntegral 1) (funext fun ℓ => ?_)
    have h1 : ℓ = fun _ => ℓ (0 : Fin 1) := funext fun k => congrArg ℓ (Fin.fin_one_eq_zero k)
    have h2 := integrand_loop { P with ε := ε } D p (ℓ (0 : Fin 1))
    rw [← h1] at h2
    exact congrFun (congrFun h2 s) t
  have h3 : (1 / I : ℂ) * -I = -1 := by simp
  have h4 : energyFirstIntegral (fun ℓ => selfEnergyIntegrand { { P with
      m := (flavors P).mass electron, δ₂ := P.e ^ 2 * D.d₂ electron 0,
      δm := P.e ^ 2 * D.dm electron 0 } with ε := ε } ε p ℓ s t) =
      energyFirstIntegral fun ℓ => selfEnergyIntegrand { P with ε := ε } ε p ℓ s t := rfl
  have h5 : (flavors P).mass electron = P.m := rfl
  rw [selfEnergyPart_one_apply, onePIFunction_selfEnergy, h4]
  simp only [loopSum, selfList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.add_apply, loop_tree, loopVal_apply, hv, h5]
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  linear_combination -(((P.e : ℂ) ^ 2 * D.d₂ electron 0) * slash p s t +
    (P.e : ℂ) ^ 2 * D.dm electron 0 * P.m * (1 : Mat) s t) * h3

theorem sum_five (f : LineGraph → Mat) : ((List.ofFn graphSelf).map f).sum = f (graphSelf 0) +
    (f (graphSelf 1) + (f (graphSelf 2) + (f (graphSelf 3) + f (graphSelf 4)))) := by
  rw [List.map_ofFn, List.sum_ofFn, Fin.sum_univ_five]
  simp only [Function.comp_apply, add_assoc]

theorem loop_two (ε : ℝ) (p : Fin 4 → ℝ) (s t : Fin 4) :
    loopSum P D 2 ε p s t =
      selfEnergySelPart { P with ε := ε } (flavors P) D selSENoLoop electron 2 p s t := by
  have hv {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ} {x : LineGraph}
      (h : SelfDrawn C 0 x) (hs : fermionSign C = 1) :
      seVal { P with ε := ε } (flavors P) D C p s t =
        x.value { P with ε := ε } D (fun _ => light { P with ε := ε }) p p (s, t, 0) := by
    rw [← h.value { P with ε := ε } D p (s, t, 0), hs, Int.cast_one, one_mul, seVal]
    congr 1 <;> exact funext fun i => by fin_cases i; rfl
  obtain ⟨h1, h2, -, h4, -, -, h7, h8⟩ := SE2.fermionSign_reps
  have h5 : GEx2.seTree { P with ε := ε } (flavors P) D electron p s t =
      (((P.e ^ (2 * (1 + 1)) * D.d₂ electron 1 : ℝ) : ℂ) • slash p +
        ((P.e ^ (2 * (1 + 1)) * D.dm electron 1 * P.m : ℝ) : ℂ) • (1 : Mat)) s t := rfl
  have key : selfEnergySelPart { P with ε := ε } (flavors P) D selSENoLoop electron 2 p s t =
      ∑ i, innerSE { P with ε := ε } (flavors P) D i p s t -
        GEx2.seTree { P with ε := ε } (flavors P) D electron p s t :=
    selfEnergySelPart_noLoop { P with ε := ε } (flavors P) D p s t
  rw [key, h5, Fin.sum_univ_two, innerSE, innerSE, hv drawn_X h2, hv drawn_R h1, hv drawn_F h4,
    hv drawn_C1 h7, hv drawn_C2 h8, loopSum, selfList, List.map_cons, List.sum_cons,
    Matrix.add_apply, loop_tree, sum_five]
  simp only [Matrix.add_apply, Matrix.neg_apply, loopVal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-! ### The limit on the contour -/

/-- The sum of the integrals over the rotated contour, with the factor `1 / i`. -/
noncomputable def contourSum (P : Params) (D : Ct) (n : ℕ) (d : ℝ) (p : Fin 4 → ℝ) : Mat :=
  ((selfList n).map fun x => (1 / I) • contour x P D (plainPhi P) d p p 0).sum

/-- **The integrals over the contour are the limits.** -/
theorem contour_limit (h : Physical P) (D : Ct) {β : ℝ} (hβ : 0 < β) (h1 : β < P.mγ / 2 / P.m)
    (h2 : 2 * β < 2) (n : ℕ) : ∀ᶠ p in 𝓝 (restMomentum P.m), ∀ s t,
      Tendsto (fun ε => loopSum P D n ε p s t) (𝓝[>] 0)
        (𝓝 (contourSum P D n (-(P.m * β)) p s t)) := by
  have hx (x : LineGraph) (hf : x.Fit) : ∀ᶠ p in 𝓝 (restMomentum P.m), ∀ s t,
      Tendsto (fun ε => loopVal P D x ε p s t) (𝓝[>] 0)
        (𝓝 (((1 / I) • contour x P D (plainPhi P) (-(P.m * β)) p p 0) s t)) := by
    have hs : LowShift (P.mγ / 2 / P.m) fun _ : Fin x.c => β := by
      refine ⟨fun _ => ⟨hβ, h1⟩, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases hf.photons with e | e <;> rw [e] <;> push_cast <;> linarith
    have hc : Continuous fun p : Fin 4 → ℝ => (pairY p p : Fin 2 → Fin 4 → ℝ) := by
      refine continuous_pi fun s => ?_
      fin_cases s <;> exact continuous_id
    have key := x.tendsto_low hf h.hm (fun _ => plain_decays h) hs D
    filter_upwards [(hc.tendsto (restMomentum P.m)).eventually key] with p hp s t
    exact ((hp 0 s t).2).const_mul (1 / I)
  have hl (L : List LineGraph) (hL : ∀ x ∈ L, x.Fit ∨ ∃ k, x = selfTree k) :
      ∀ᶠ p in 𝓝 (restMomentum P.m), ∀ s t,
        Tendsto (fun ε => (L.map fun x => loopVal P D x ε p).sum s t) (𝓝[>] 0)
          (𝓝 ((L.map fun x => (1 / I) • contour x P D (plainPhi P) (-(P.m * β)) p p 0).sum
            s t)) := by
    induction L with
    | nil => exact .of_forall fun p s t => tendsto_const_nhds
    | cons x L ih =>
      have h3 : ∀ᶠ p in 𝓝 (restMomentum P.m), ∀ s t,
          Tendsto (fun ε => loopVal P D x ε p s t) (𝓝[>] 0)
            (𝓝 (((1 / I) • contour x P D (plainPhi P) (-(P.m * β)) p p 0) s t)) := by
        rcases hL x (.head _) with hf | ⟨k, rfl⟩
        · exact hx x hf
        · refine .of_forall fun p s t => tendsto_const_nhds.congr fun ε => ?_
          rw [contour_tree k _ ε]
      filter_upwards [h3, ih fun y hy => hL y (.tail _ hy)] with p a b s t
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply]
      exact (a s t).add (b s t)
  refine hl _ fun x hm => ?_
  match n, hm with
  | 0, hm => cases hm
  | 1, hm =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inr ⟨0, rfl⟩
    · obtain rfl := List.mem_singleton.mp hm
      exact .inl fit_loop
  | 2, hm =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inr ⟨1, rfl⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact .inl (fit_self i)
  | n + 3, hm => cases hm

/-- **The on-shell conditions**, with the counterterms of level `1` without the graphs with a
closed loop. -/
theorem loop_onShell (h : Physical P) (hd : lower P D) {s : ℝ × ℝ × ℝ}
    (hs : IsVPShareOnShell P (flavors P) D s) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    IsShellZero P.m fun ε p a b => loopSum P (noLoopRemainder D s) n ε p a b := by
  have hb := h.toRegulated
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · have k : IsShellZero P.m fun ε p a b =>
        selfEnergyPart { P with ε := ε } (flavors P) D electron 1 p a b :=
      ((hd.2 1 le_rfl (by norm_num)).1 electron rfl).1
    refine k.congr fun p a b => .of_forall fun ε => ?_
    rw [loop_one, selfEnergyPart_one_apply, selfEnergyPart_one_apply]
    simp [noLoopRemainder, Counterterms.withLevel]
  · obtain ⟨k1, k2⟩ := (hd.2 2 (by norm_num) le_rfl).1 electron rfl
    have k : IsShellZero P.m fun ε p a b => selfEnergySelPart { P with ε := ε } (flavors P)
        (noLoopRemainder D s) selSENoLoop electron 2 p a b :=
      (noLoop_onShell P (flavors P) D hb.hm
        (leptonFlavors_sum_coeff P noHeavy hb.ha fun j => j.elim0)
        (leptonFlavors_sum_coeff_mass P noHeavy hb.hb fun j => j.elim0) k1 k2 hs).1
    exact k.congr fun p a b => .of_forall fun ε => (loop_two ε p a b).symm

/-- **The mass conditions on the contour**: on the mass shell the sum of the integrals is a multiple
of `slash p + m`. -/
theorem contour_shell (h : Physical P) (hd : lower P D) {s : ℝ × ℝ × ℝ}
    (hs : IsVPShareOnShell P (flavors P) D s) {β : ℝ} (hβ : 0 < β) (h1 : β < P.mγ / 2 / P.m)
    (h2 : 2 * β < 2) {n : ℕ} (hn : n ≤ 2) : ∀ᶠ p in 𝓝 (restMomentum P.m),
      Minkowski.dot p p = -P.m ^ 2 → ∃ a : ℂ,
        contourSum P (noLoopRemainder D s) n (-(P.m * β)) p = a • inv P.m (cv p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · exact .of_forall fun p _ => ⟨0, by simp [contourSum, selfList]⟩
  obtain ⟨r, hr, A, B, hAB, h0, -⟩ := loop_onShell h hd hs hn' hn
  have hm := h.toRegulated.hm
  filter_upwards [contour_limit h (noLoopRemainder D s) hβ h1 h2 n] with p hp hshell
  have e1 : A (-P.m ^ 2) = B (-P.m ^ 2) := by
    have hm' : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    refine mul_right_cancel₀ hm' ?_
    push_cast at h0
    linear_combination -h0
  refine ⟨A (-P.m ^ 2), Matrix.ext fun a b => ?_⟩
  have e2 := tendsto_nhds_unique (hp a b) (hAB p (by rw [hshell]; nlinarith) a b)
  rw [e2, hshell, inv, slashC_cv, e1, smul_add, smul_smul]

end QED.FourLoop.SetThree.Ward

end
