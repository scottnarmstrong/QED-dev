/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphKernel
public import QED.FourLoop.SetFour.InnerSum
public import QED.FourLoop.SetFour.LoopInnerB
public import QED.FourLoop.SetOneD.RowsTrace

/-!
# The graphs of group IV(b) in Euclidean components

The graphs `chordB` and `massB` have the same open line and the same three photons between the open
line and the loop. In Euclidean components, at arbitrary complex momenta and at every prescription:

* `openE`: the open line, which contains `p'` but not `p`;
* `lightE`: the three photon propagators, which contain only `p' - p`;
* `ringE`: the closed loop, which contains only `p' - p`;
* `sum_chordB`, `sum_massB`: the sum over the Lorentz indices of all photon ends of a graph is
  `i e⁹` or `i e⁷` times these factors and the propagator of the inner photon.

The vertex of the counterterm is the unit matrix here; its factor stays outside. `rawE_chordB` and
`rawE_massB` are the integrands of the graphs at real momenta.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE numE slashE castE)
open QED.TotalProof.Lbl.Word (phase gamma_eq metric_phase)
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id basis realize Linear)
open QED.ChainPilot.Marked (Rule)
open QED.FourLoop.InnerLight (toE realE realHom propAt photonAt sqC propMat_eq light_eq)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### Linear forms in complex vectors -/

section Forms

variable {l : ℕ}

/-- The value of a linear form in the loop momenta `z` and the external momenta `q'`, `q`. -/
noncomputable def formE (q' q : Fin 4 → ℂ) (z : Fin l → Fin 4 → ℂ) :
    Linear l →+ (Fin 4 → ℂ) where
  toFun c := (∑ j, c (.inl j) • z j) + (c (.inr false) • q + c (.inr true) • q')
  map_zero' := by simp
  map_add' := by intro x y; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

variable (q' q : Fin 4 → ℂ) (z : Fin l → Fin 4 → ℂ)

theorem formE_apply (c : Linear l) : formE q' q z c =
    (∑ j, c (.inl j) • z j) + (c (.inr false) • q + c (.inr true) • q') := rfl

theorem formE_loop (j : Fin l) : formE q' q z (basis (.inl j)) = z j := by
  simp [formE_apply, basis]

theorem formE_in : formE q' q z (basis (.inr false)) = q := by simp [formE_apply, basis]

theorem formE_out : formE q' q z (basis (.inr true)) = q' := by simp [formE_apply, basis]

/-- A linear form that contains the external momenta only as `p' - p`. -/
theorem formE_transfer {c : Linear l} (h : c (.inr false) = -c (.inr true)) :
    formE q' q z c = formE (q' - q) 0 z c := by
  simp only [formE_apply, h, smul_zero, zero_add, smul_sub, neg_smul]
  abel

/-- `castE` as a homomorphism. -/
noncomputable def castHom : (Fin 4 → ℝ) →+ (Fin 4 → ℂ) where
  toFun := castE
  map_zero' := by funext μ; simp [castE]
  map_add' v w := by funext μ; simp [castE]

/-- Euclidean components of a complex momentum as a homomorphism. -/
noncomputable def turnHom : (Fin 4 → ℂ) →+ (Fin 4 → ℂ) where
  toFun := toE
  map_zero' := by funext μ; refine Fin.cases ?_ (fun j => ?_) μ <;> simp [toE]
  map_add' v w := by
    funext μ; refine Fin.cases ?_ (fun j => ?_) μ <;> simp [toE]; ring

theorem map_realize {V : Type*} [AddCommGroup V] (f : (Fin 4 → ℝ) →+ V) (p' p : Momentum)
    (ℓ : Fin l → Momentum) (c : Linear l) : f (realize p' p ℓ c) =
      (∑ j, c (.inl j) • f (ℓ j)) + (c (.inr false) • f p + c (.inr true) • f p') := by
  change f ((∑ j, c (.inl j) • ℓ j) + (c (.inr false) • p + c (.inr true) • p')) = _
  simp only [map_add, map_sum, map_zsmul]

theorem realE_realize (p' p : Momentum) (ℓ : Fin l → Momentum) (c : Linear l) :
    realE (realize p' p ℓ c) = formE (realE p') (realE p) (fun j => realE (ℓ j)) c :=
  map_realize realHom p' p ℓ c

theorem castE_realize (p' p : Momentum) (ℓ : Fin l → Momentum) (c : Linear l) :
    castE (realize p' p ℓ c) = formE (castE p') (castE p) (fun j => castE (ℓ j)) c :=
  map_realize castHom p' p ℓ c

theorem toE_formE (c : Linear l) :
    toE (formE q' q z c) = formE (toE q') (toE q) (fun j => toE (z j)) c := by
  change turnHom ((∑ j, c (.inl j) • z j) + (c (.inr false) • q + c (.inr true) • q')) = _
  simp only [map_add, map_sum, map_zsmul]
  rfl

end Forms

/-! ### The three factors -/

/-- The open line of three vertices, with the electron momentum `q'` at the output. -/
noncomputable def openE (m : ℝ) (s : ℂ) (q' k₁ k₃ : Fin 4 → ℂ) (a : Fin 3 → Fin 4) : Mat :=
  gammaE (a 0) * propAt m s (q' - k₁) * gammaE (a 1) * propAt m s (q' - k₃) * gammaE (a 2)

/-- The three photons between the loop and the open line, at the momentum transfer `Δ`. -/
noncomputable def lightE (μ Λ ε : ℝ) (Δ k₁ k₃ : Fin 4 → ℂ) : ℂ :=
  photonAt μ Λ ε (sqC k₁) * photonAt μ Λ ε (sqC (k₃ - k₁)) * photonAt μ Λ ε (sqC (Δ - k₃))

/-- The closed loop of a graph with propagators of mass `M`, at the momentum transfer `Δ`. A
counterterm is the unit matrix. -/
noncomputable def ringE (H : Host) (M : ℝ) (s : ℂ) (Δ : Fin 4 → ℂ) (z : Fin H.l → Fin 4 → ℂ)
    (d : Fin H.b → Fin 4) (u : Fin 4) : ℂ :=
  (ringProd (fun j => siteE u d (H.ringRule j)) fun j => propAt M s (formE Δ 0 z (H.ring j))).trace

/-- The indices of the eight photon ends of `chordB`. -/
abbrev endsFour (a : Fin 3 → Fin 4) (ν : Fin 4) : Fin (4 + 4) → Fin 4 :=
  Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]

/-! ### Vertices and constants -/

/-- The constant of a vertex in Euclidean components. -/
noncomputable def vertexC (e : ℝ) {b : ℕ} (μ : Fin 4) (d : Fin b → Fin 4) : Rule b → ℂ
  | .gauge a => I * e * phase (a.elim μ d)
  | .current a => I * e * phase (a.elim μ d)
  | .kinetic => 1

theorem siteK_eq (e : ℝ) {b : ℕ} (μ : Fin 4) (d : Fin b → Fin 4) (r : Rule b) :
    siteK e μ d r = vertexC e μ d r • siteE μ d r := by
  cases r <;> simp only [siteK, vertexC, siteE, gamma_eq, smul_smul, one_smul]

theorem lineProd_smul_smul {m : ℕ} (c : Fin (m + 1) → ℂ) (x : ℂ) (N : Fin (m + 1) → Mat)
    (S : Fin m → Mat) : lineProd m (fun j => c j • N j) (fun j => x • S j) =
      ((∏ j, c j) * x ^ m) • lineProd m N S := by
  induction m with
  | zero => simp [lineProd]
  | succ m ih =>
    rw [lineProd, lineProd, ih, Fin.prod_univ_castSucc c]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring

theorem ringProd_smul_smul {n : ℕ} (c : Fin n → ℂ) (x : ℂ) (N S : Fin n → Mat) :
    ringProd (fun j => c j • N j) (fun j => x • S j) =
      ((∏ j, c j) * x ^ n) • ringProd N S := by
  induction n with
  | zero => simp [ringProd]
  | succ n ih =>
    have h := ih (fun j => c j.succ) (fun j => N j.succ) fun j => S j.succ
    simp only [ringProd] at h ⊢
    rw [List.ofFn_succ, List.prod_cons, h, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring

/-- The metric makes the indices at the two ends of each photon equal. -/
theorem sum_photonEnds {w : ℕ} (F : (Fin (w + w) → Id) → ℂ) (g : Fin w → ℂ) :
    ∑ d : Fin (w + w) → Id, F d * ∏ j, (1 / I) *
        ((Minkowski.metric (d (j.castAdd w)) (d (j.natAdd w)) : ℂ) * g j) =
      ∑ ν : Fin w → Id, F (Fin.append ν ν) * ∏ j, (1 / I) *
        ((Minkowski.metric (ν j) (ν j) : ℂ) * g j) := by
  rw [← (Fin.appendEquiv w w).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ => ?_
  refine (Fintype.sum_eq_single ν fun u hu => ?_).trans ?_
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    have e : Minkowski.metric (ν j) (u j) = 0 := ite_eq_right hj.symm
    change (1 / I) * ((Minkowski.metric (Fin.append ν u (j.castAdd w))
      (Fin.append ν u (j.natAdd w)) : ℂ) * g j) = 0
    rw [Fin.append_left, Fin.append_right, e, ofReal_zero, zero_mul, mul_zero]
  · change F (Fin.append ν ν) * ∏ j, (1 / I) * ((Minkowski.metric (Fin.append ν ν (j.castAdd w))
      (Fin.append ν ν (j.natAdd w)) : ℂ) * g j) = _
    simp only [Fin.append_left, Fin.append_right]

/-- The constants of the vertices, when the external photon and every photon end occur once. The
number `n` counts the counterterms. -/
theorem prod_vertexC {w m c n : ℕ} {line : Fin m → Rule (w + w)} {loop : Fin c → Rule (w + w)}
    (h : Finset.univ.val.map line + Finset.univ.val.map loop =
      Finset.univ.val.map Rule.gauge + Multiset.replicate n .kinetic)
    (e : ℝ) (μ : Fin 4) (ν : Fin w → Fin 4) :
    (∏ j, vertexC e μ (Fin.append ν ν) (line j)) * ∏ j, vertexC e μ (Fin.append ν ν) (loop j) =
      (I * e) ^ (w + w + 1) * phase μ * ∏ j, phase (ν j) * phase (ν j) := by
  have h1 := congrArg (fun s => (s.map (vertexC e μ (Fin.append ν ν))).prod) h
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_replicate,
    Multiset.prod_replicate, vertexC, one_pow, mul_one] at h1
  refine h1.trans ?_
  change ∏ a : Option (Fin (w + w)), I * e * phase (a.elim μ (Fin.append ν ν)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, Fintype.prod_option, Fin.prod_univ_add, Finset.prod_mul_distrib]
  simp only [Option.elim, Fin.append_left, Fin.append_right]
  ring

/-- **The sum over the Lorentz indices of the photon ends** of a graph with a given open line and a
given loop, with the propagators `(1/i) S`, `(1/i) T` and the photons `(1/i) g`. -/
theorem sum_vertices {m c w n : ℕ} {line : Fin (m + 1) → Rule (w + w)}
    {loop : Fin (c + 1) → Rule (w + w)}
    (h : Finset.univ.val.map line + Finset.univ.val.map loop =
      Finset.univ.val.map Rule.gauge + Multiset.replicate n .kinetic)
    (e : ℝ) (μ α β : Fin 4) (S : Fin m → Mat) (T : Fin (c + 1) → Mat) (g : Fin w → ℂ) :
    ∑ d : Fin (w + w) → Id, lineProd m (fun j => siteK e μ d (line j)) (fun j => (1 / I) • S j)
        α β * (ringProd (fun j => siteK e μ d (loop j)) fun j => (1 / I) • T j).trace *
        ∏ j, (1 / I) * ((Minkowski.metric (d (j.castAdd w)) (d (j.natAdd w)) : ℂ) * g j) =
      (I * e) ^ (w + w + 1) * (1 / I) ^ (m + (c + 1) + w) * phase μ * ((∏ j, g j) *
        ∑ ν : Fin w → Id, lineProd m (fun j => siteE μ (Fin.append ν ν) (line j)) S α β *
          (ringProd (fun j => siteE μ (Fin.append ν ν) (loop j)) T).trace) := by
  rw [sum_photonEnds (fun d => lineProd m (fun j => siteK e μ d (line j))
    (fun j => (1 / I) • S j) α β * (ringProd (fun j => siteK e μ d (loop j))
      fun j => (1 / I) • T j).trace) g]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [siteK_eq]
  rw [lineProd_smul_smul, ringProd_smul_smul, Matrix.smul_apply, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  have h1 := prod_vertexC h e μ ν
  have h2 : ∏ j, (Minkowski.metric (ν j) (ν j) : ℂ) * (phase (ν j) * phase (ν j)) = 1 :=
    Finset.prod_eq_one fun j _ => by rw [← mul_assoc, metric_phase]
  rw [Finset.prod_mul_distrib] at h2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_add, pow_add]
  generalize ∏ j, vertexC e μ (Fin.append ν ν) (line j) = x at *
  generalize ∏ j, vertexC e μ (Fin.append ν ν) (loop j) = y at *
  generalize ∏ j, (Minkowski.metric (ν j) (ν j) : ℂ) = v at *
  generalize ∏ j, phase (ν j) * phase (ν j) = f at *
  generalize ∏ j, g j = G
  generalize lineProd m _ S α β = A
  generalize (ringProd _ T).trace = B
  linear_combination ((1 / I : ℂ) ^ m * (1 / I) ^ (c + 1) * (1 / I) ^ w * A * B * G * v) * h1 +
    ((1 / I : ℂ) ^ m * (1 / I) ^ (c + 1) * (1 / I) ^ w * A * B * G * (I * e) ^ (w + w + 1) *
      phase μ) * h2

/-! ### The graphs without counterterm -/

theorem chordB_ends : ∀ i c, Finset.univ.val.map (chordB i c).rule +
    Finset.univ.val.map (chordB i c).ringRule =
      Finset.univ.val.map Rule.gauge + Multiset.replicate 0 .kinetic := by decide +kernel

/-- The loop of `chordB` contains the external momenta only as `p' - p`. -/
theorem chordB_transfer : ∀ i c j,
    (chordB i c).ring j (.inr false) = -(chordB i c).ring j (.inr true) := by decide +kernel

theorem chordB_electron : ∀ i c, (chordB i c).electron =
    ![basis (.inr true) - (basis (.inl 0) + basis (.inl 1)),
      basis (.inr true) - basis (.inl 0)] := by decide +kernel

/-- The open line with the vertices of three photons and the momenta `q' - k₃`, `q' - k₁`. -/
theorem lineProd_openE {n : ℕ} (f : Fin 3 → Fin n) (m : ℝ) (s : ℂ) (q' k₁ k₃ : Fin 4 → ℂ)
    (μ : Fin 4) (a : Fin 3 → Fin 4) {ν : Fin n → Fin 4} (h : ∀ j, ν (f j) = a j) :
    lineProd 2 (fun j => siteE μ (Fin.append ν ν) (lineThree f j))
      ![propAt m s (q' - k₃), propAt m s (q' - k₁)] = openE m s q' k₁ k₃ a := by
  have h1 (j : Fin 3) : siteE μ (Fin.append ν ν) (.gauge (into (f j))) = gammaE (a j) := by
    rw [← h j]
    exact congrArg gammaE (Fin.append_right ν ν (f j))
  change siteE μ (Fin.append ν ν) (.gauge (into (f 0))) * propAt m s (q' - k₁) *
    (siteE μ (Fin.append ν ν) (.gauge (into (f 1))) * propAt m s (q' - k₃) *
      siteE μ (Fin.append ν ν) (.gauge (into (f 2)))) = _
  rw [h1, h1, h1, openE]
  simp only [Matrix.mul_assoc]

/-- **A graph without counterterm**, summed over the Lorentz indices of the photon ends. -/
theorem sum_chordB (e m M μ₀ Λ ε : ℝ) (s s' : ℂ) (q' q : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ)
    (μ α β : Fin 4) (i : Fin 6) (c : Fin 10) :
    ∑ d : Fin (4 + 4) → Id,
      lineProd 2 (fun j => siteK e μ d ((chordB i c).rule j))
        (fun j => (1 / I) • propAt m s (formE q' q z ((chordB i c).electron j))) α β *
      (ringProd (fun j => siteK e μ d ((chordB i c).ringRule j))
        fun j => (1 / I) • propAt M s' (formE q' q z ((chordB i c).ring j))).trace *
      ∏ j, (1 / I) * ((Minkowski.metric (d (j.castAdd 4)) (d (j.natAdd 4)) : ℂ) *
        photonAt μ₀ Λ ε (sqC (formE q' q z (threeAndOne j)))) =
      I * e ^ 9 * phase μ * (photonAt μ₀ Λ ε (sqC (z 3)) *
        lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) * ∑ a : Fin 3 → Fin 4,
          openE m s q' (z 0) (z 0 + z 1) a α β *
            ∑ ν, ringE (chordB i c) M s' (q' - q) z (endsFour a ν) μ) := by
  have h1 (j : Fin 2) : propAt m s (formE q' q z ((chordB i c).electron j)) =
      (![propAt m s (q' - (z 0 + z 1)), propAt m s (q' - z 0)] : Fin 2 → Mat) j := by
    rw [chordB_electron]
    fin_cases j <;> simp [map_sub, map_add, formE_loop, formE_out]
  have h2 (j : Fin 6) : formE q' q z ((chordB i c).ring j) =
      formE (q' - q) 0 z ((chordB i c).ring j) := formE_transfer q' q z (chordB_transfer i c j)
  have h3 : ∏ j, photonAt μ₀ Λ ε (sqC (formE q' q z (threeAndOne j))) =
      photonAt μ₀ Λ ε (sqC (z 3)) * lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) := by
    rw [Fin.prod_univ_four, lightE]
    simp only [threeAndOne, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      formE_loop, formE_in, formE_out]
    rw [add_sub_cancel_left, sub_add_eq_sub_sub]
    ring
  refine (sum_vertices (chordB_ends i c) e μ α β _ _ _).trans ?_
  rw [h3]
  simp only [h1, h2]
  have h4 : (I * e : ℂ) ^ (4 + 4 + 1) * (1 / I) ^ (2 + (5 + 1) + 4) = I * e ^ 9 := by
    rw [one_div, inv_pow, mul_pow]
    have h : I ^ (4 + 4 + 1) = I := by rw [show 4 + 4 + 1 = 4 * 2 + 1 from rfl, pow_succ, pow_mul,
      I_pow_four, one_pow, one_mul]
    have h' : I ^ (2 + (5 + 1) + 4) = 1 := by rw [show 2 + (5 + 1) + 4 = 4 * 3 from rfl, pow_mul,
      I_pow_four, one_pow]
    rw [h, h', inv_one, mul_one]
  rw [h4]
  refine congrArg _ (congrArg _ ?_)
  rw [← (Fin.snocEquiv fun _ : Fin 4 => Id).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h5 : (Fin.snoc a ν : Fin 4 → Fin 4) = ![a 0, a 1, a 2, ν] := by
    funext j; fin_cases j <;> rfl
  change lineProd 2 (fun j => siteE μ (Fin.append (Fin.snoc a ν : Fin 4 → Fin 4)
    (Fin.snoc a ν : Fin 4 → Fin 4)) (lineThree Fin.castSucc j)) _ α β * _ = _
  rw [lineProd_openE Fin.castSucc m s q' (z 0) (z 0 + z 1) μ a fun j => Fin.snoc_castSucc ..]
  refine congrArg _ ?_
  change (ringProd (fun j => siteE μ (Fin.append (Fin.snoc a ν : Fin 4 → Fin 4)
    (Fin.snoc a ν : Fin 4 → Fin 4)) ((chordB i c).ringRule j)) _).trace = _
  rw [h5]
  rfl

/-! ### The graphs with a counterterm on a line of the loop -/

theorem massB_ends : ∀ i v, Finset.univ.val.map (massB i v).rule +
    Finset.univ.val.map (massB i v).ringRule =
      Finset.univ.val.map Rule.gauge + Multiset.replicate 1 .kinetic := by decide +kernel

/-- The loop of `massB` contains the external momenta only as `p' - p`. -/
theorem massB_transfer : ∀ i v j,
    (massB i v).ring j (.inr false) = -(massB i v).ring j (.inr true) := by decide +kernel

theorem massB_electron : ∀ i v, (massB i v).electron =
    ![basis (.inr true) - (basis (.inl 0) + basis (.inl 1)),
      basis (.inr true) - basis (.inl 0)] := by decide +kernel

/-- **A graph with a counterterm on a line of the loop**, summed over the Lorentz indices of the
photon ends. The vertex of the counterterm is the unit matrix. -/
theorem sum_massB (e m M μ₀ Λ ε : ℝ) (s s' : ℂ) (q' q : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ)
    (μ α β : Fin 4) (i : Fin 6) (v : Fin 4) :
    ∑ d : Fin (3 + 3) → Id,
      lineProd 2 (fun j => siteK e μ d ((massB i v).rule j))
        (fun j => (1 / I) • propAt m s (formE q' q z ((massB i v).electron j))) α β *
      (ringProd (fun j => siteK e μ d ((massB i v).ringRule j))
        fun j => (1 / I) • propAt M s' (formE q' q z ((massB i v).ring j))).trace *
      ∏ j, (1 / I) * ((Minkowski.metric (d (j.castAdd 3)) (d (j.natAdd 3)) : ℂ) *
        photonAt μ₀ Λ ε (sqC (formE q' q z (threeMomenta j)))) =
      I * e ^ 7 * phase μ * (lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) *
        ∑ a : Fin 3 → Fin 4, openE m s q' (z 0) (z 0 + z 1) a α β *
          ringE (massB i v) M s' (q' - q) z (Fin.append a a) μ) := by
  have h1 (j : Fin 2) : propAt m s (formE q' q z ((massB i v).electron j)) =
      (![propAt m s (q' - (z 0 + z 1)), propAt m s (q' - z 0)] : Fin 2 → Mat) j := by
    rw [massB_electron]
    fin_cases j <;> simp [map_sub, map_add, formE_loop, formE_out]
  have h2 (j : Fin 5) : formE q' q z ((massB i v).ring j) =
      formE (q' - q) 0 z ((massB i v).ring j) := formE_transfer q' q z (massB_transfer i v j)
  have h3 : ∏ j, photonAt μ₀ Λ ε (sqC (formE q' q z (threeMomenta j))) =
      lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) := by
    rw [Fin.prod_univ_three, lightE]
    simp only [threeMomenta, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      formE_loop, formE_in, formE_out]
    rw [add_sub_cancel_left, sub_add_eq_sub_sub]
  refine (sum_vertices (massB_ends i v) e μ α β _ _ _).trans ?_
  rw [h3]
  simp only [h1, h2]
  have h4 : (I * e : ℂ) ^ (3 + 3 + 1) * (1 / I) ^ (2 + (4 + 1) + 3) = I * e ^ 7 := by
    rw [one_div, inv_pow, mul_pow]
    have h : I ^ (3 + 3 + 1) = -I := by rw [show 3 + 3 + 1 = 4 + 3 from rfl, pow_add,
      I_pow_four, one_mul, I_pow_three]
    have h' : I ^ (2 + (4 + 1) + 3) = -1 := by rw [show 2 + (4 + 1) + 3 = 4 * 2 + 2 from rfl,
      pow_add, pow_mul, I_pow_four, one_pow, one_mul, I_sq]
    rw [h, h']
    ring
  rw [h4]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
  rw [lineProd_openE id m s q' (z 0) (z 0 + z 1) μ a fun j => rfl]
  rfl

/-! ### The integrands at real momenta -/

theorem siteMat_siteK (P : Params) (D : Ct) (f : Fields) {b : ℕ} (μ : Id) (d : Fin b → Id)
    (k : Momentum) (a : Option (Fin b)) :
    siteMat P D f μ d k (.gauge a) = siteK P.e μ d (.gauge a) := rfl

theorem siteMat_lineThree_siteK (P : Params) (D : Ct) (f : Fields) {n : ℕ} (e : Fin 3 → Fin n)
    (μ : Id) (d : Fin (n + n) → Id) (k : Momentum) (j : Fin 3) :
    siteMat P D f μ d k (lineThree e j) = siteK P.e μ d (lineThree e j) := by
  fin_cases j <;> rfl

theorem chordB_gauge : ∀ i c j, ∃ a, (chordB i c).ringRule j = .gauge a := by decide +kernel

/-- The constant of the prescription in a denominator. -/
abbrev massAt (M ε : ℝ) : ℂ := (M ^ 2 : ℝ) - ε * I

/-- **The integrand of a graph without counterterm** in Euclidean components. -/
theorem rawE_chordB (P : Params) (D : Ct) (p' p : Momentum) (μ α β : Fin 4)
    (ℓ : Fin 4 → Momentum) (i : Fin 6) (c : Fin 10) :
    let z := fun j => realE (ℓ j)
    raw P D (chordB i c) p' p (α, β, μ) ℓ =
      -(I * (P.e : ℂ) ^ 9 / (2 * Real.pi) ^ 16) * phase μ * (photonAt P.mγ P.Λ P.ε (sqC (z 3)) *
        lightE P.mγ P.Λ P.ε (realE p' - realE p) (z 0) (z 0 + z 1) * ∑ a : Fin 3 → Fin 4,
          openE P.m (massAt P.m P.ε) (realE p') (z 0) (z 0 + z 1) a α β *
            ∑ f, ((flavors P).coeff f : ℂ) * ∑ ν, ringE (chordB i c) ((flavors P).mass f)
              (massAt ((flavors P).mass f) P.ε) (realE p' - realE p) z (endsFour a ν) μ) := by
  intro z
  refine (raw_wordHost ..).trans ?_
  have hr (d : Fin (4 + 4) → Id) (f : Fields) (j : Fin 6) (k : Momentum) :
      siteMat P D f μ d k (withEnds (loopFour (Fin.castSucc (n := 3)) i) (endsB c)
        (.gauge (away 3)) (.gauge (into 3)) j) = siteK P.e μ d ((chordB i c).ringRule j) := by
    obtain ⟨a, ha⟩ := chordB_gauge i c j
    change siteMat P D f μ d k ((chordB i c).ringRule j) = _
    rw [ha, siteMat_siteK]
  simp only [light_eq, propMat_eq, realE_realize, siteMat_lineThree_siteK, hr]
  have h (f : Fields) := sum_chordB P.e P.m ((flavors P).mass f) P.mγ P.Λ P.ε (massAt P.m P.ε)
    (massAt ((flavors P).mass f) P.ε) (realE p') (realE p) z μ α β i c
  have hs (A : (Fin (4 + 4) → Id) → ℂ) (B : (Fin (4 + 4) → Id) → Fields → ℂ)
      (G : (Fin (4 + 4) → Id) → ℂ) : ∑ d, A d * (-∑ f, ((flavors P).coeff f : ℂ) * B d f) * G d =
        -∑ f, ((flavors P).coeff f : ℂ) * ∑ d, A d * B d f * G d := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => by ring)
  refine (congrArg _ ((hs _ _ _).trans (congrArg _ (Finset.sum_congr rfl fun f _ =>
    congrArg _ (h f))))).trans ?_
  have ht (C G : ℂ) (O : (Fin 3 → Fin 4) → ℂ) (R : Fields → (Fin 3 → Fin 4) → ℂ) :
      ∑ f, ((flavors P).coeff f : ℂ) * (C * (G * ∑ a, O a * R f a)) =
        C * (G * ∑ a, O a * ∑ f, ((flavors P).coeff f : ℂ) * R f a) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => by ring
  rw [ht, Mixed.norm]
  push_cast
  ring

theorem massB_kinetic : ∀ i v j,
    (massB i v).ringRule j = .kinetic ∧ j = v.succ ∨
      (∃ a, (massB i v).ringRule j = .gauge a) ∧ j ≠ v.succ := by decide +kernel

/-- **The integrand of a graph with the unit mass counterterm** on a line of the loop, in Euclidean
components. The insertion is proportional to the mass of the flavour. -/
theorem rawE_massB (P : Params) (p' p : Momentum) (μ α β : Fin 4)
    (ℓ : Fin 3 → Momentum) (i : Fin 6) (v : Fin 4) :
    let z := fun j => realE (ℓ j)
    raw P QuenchedLoop.Rows.unitMass (massB i v) p' p (α, β, μ) ℓ =
      -((P.e : ℂ) ^ 9 / (2 * Real.pi) ^ 12) * phase μ *
        (lightE P.mγ P.Λ P.ε (realE p' - realE p) (z 0) (z 0 + z 1) * ∑ a : Fin 3 → Fin 4,
          openE P.m (massAt P.m P.ε) (realE p') (z 0) (z 0 + z 1) a α β *
            ∑ f, ((flavors P).coeff f : ℂ) * ((flavors P).mass f *
              ringE (massB i v) ((flavors P).mass f) (massAt ((flavors P).mass f) P.ε)
                (realE p' - realE p) z (Fin.append a a) μ)) := by
  intro z
  refine (raw_wordHost ..).trans ?_
  let t (f : Fields) : ℂ := -I * ((P.e ^ 2 * (flavors P).mass f : ℝ) : ℂ)
  have hr (d : Fin (3 + 3) → Id) (f : Fields) (S : Fin 5 → Mat) (k : Fin 5 → Momentum) :
      (ringProd (fun j => siteMat P QuenchedLoop.Rows.unitMass f μ d (k j)
        (withMass (loopFour id i) v j)) S).trace =
          t f * (ringProd (fun j => siteK P.e μ d ((massB i v).ringRule j)) S).trace := by
    have h1 (j : Fin 5) : siteMat P QuenchedLoop.Rows.unitMass f μ d (k j)
        (withMass (loopFour id i) v j) =
          (if j = v.succ then t f else 1) • siteK P.e μ d ((massB i v).ringRule j) := by
      change siteMat P QuenchedLoop.Rows.unitMass f μ d (k j) ((massB i v).ringRule j) = _
      rcases massB_kinetic i v j with ⟨h, h'⟩ | ⟨⟨a, h⟩, h'⟩
      · rw [h, ite_eq_left h', siteK]
        ext x y
        simp [siteMat, Marked.openNode, TwoLoop.Insertion.fermionCtMatrix,
          QuenchedLoop.Rows.unitMass, t, mul_assoc]
      · rw [h, ite_eq_right h', one_smul, siteMat_siteK]
    have h2 := ringProd_smul_smul (fun j : Fin 5 => if j = v.succ then t f else 1) 1
      (fun j => siteK P.e μ d ((massB i v).ringRule j)) S
    simp only [one_smul, one_pow, mul_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h2
    simp only [h1]
    rw [h2, Matrix.trace_smul, smul_eq_mul]
  simp only [light_eq, propMat_eq, realE_realize, siteMat_lineThree_siteK, hr]
  have h (f : Fields) := sum_massB P.e P.m ((flavors P).mass f) P.mγ P.Λ P.ε (massAt P.m P.ε)
    (massAt ((flavors P).mass f) P.ε) (realE p') (realE p) z μ α β i v
  have hs (A : (Fin (3 + 3) → Id) → ℂ) (B : (Fin (3 + 3) → Id) → Fields → ℂ)
      (G : (Fin (3 + 3) → Id) → ℂ) :
      ∑ d, A d * (-∑ f, ((flavors P).coeff f : ℂ) * (t f * B d f)) * G d =
        -∑ f, ((flavors P).coeff f : ℂ) * t f * ∑ d, A d * B d f * G d := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => by ring)
  refine (congrArg _ ((hs _ _ _).trans (congrArg _ (Finset.sum_congr rfl fun f _ =>
    congrArg _ (h f))))).trans ?_
  have ht (C G : ℂ) (O : (Fin 3 → Fin 4) → ℂ) (R : Fields → (Fin 3 → Fin 4) → ℂ) :
      ∑ f, ((flavors P).coeff f : ℂ) * t f * (C * (G * ∑ a, O a * R f a)) =
        -(I * P.e ^ 2 * C) * (G * ∑ a, O a * ∑ f, ((flavors P).coeff f : ℂ) *
          ((flavors P).mass f * R f a)) := by
    simp only [Finset.mul_sum, t]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => ?_
    push_cast
    ring
  rw [ht, Mixed.norm]
  push_cast
  generalize lightE P.mγ P.Λ P.ε _ _ _ * _ = R
  linear_combination ((P.e : ℂ) ^ 9 * phase μ * R * ((2 * (Real.pi : ℂ)) ^ 12)⁻¹) * I_sq

end QED.FourLoop.LoopB

end
