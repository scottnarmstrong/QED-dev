/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphLimit

/-!
# The projection of group IV(b) as an integral over Euclidean momenta

`linkProj_IVb`: at admissible regulators and for counterterms renormalized on shell through order
`e⁴`, let `V` be the limit `ε → 0⁺` of the amplitude of group IV(b) near rest. Its projection at
rest is a finite sum of absolutely convergent integrals over Euclidean loop momenta, over the
flavours on the loop, the 60 graphs without counterterm and the 24 graphs with a mass insertion.
The integrands are the projections of the kernels `hostKer` at `ε = 0`.

The vertex counterterms and the wave function part of the self-energy counterterms cancel at each
place of the loop up to a term of order `ε`, which does not contribute to the limit.
-/

@[expose] public section

open QED.WickModel QED.OrderNine
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.RepsIntBB (cv)
open QED.ChainProof.SetECtNumLink (axis linkProj)
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.FourLoop.QuenchedLoop.Rows (unitMass massShift)
open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Ring

/-- The terms of the group: a flavour, an order of the loop, and an inner photon, a mass insertion
or a scalar denominator. -/
abbrev TermB := (Fields × Fin 6 × Fin 10) ⊕ (Fields × Fin 6 × Fin 4) ⊕ (Fields × Fin 6 × Fin 4)

variable (X : Params) (D : Ct)

/-- The integrand of a term. -/
noncomputable def termB : TermB → Integrand
  | .inl x => hostIntegrand (chordB x.2.1 x.2.2) X ((flavors X).mass x.1) (powerCount_chordB ..)
  | .inr (.inl x) => hostIntegrand (massB x.2.1 x.2.2) X ((flavors X).mass x.1)
      (powerCount_massB ..)
  | .inr (.inr x) => scalarIntegrand x.2.1 x.2.2 X ((flavors X).mass x.1)

/-- The factor of a mass insertion on the loop of the flavour `f`. -/
noncomputable def massCoeff (f : Fields) : ℂ :=
  massShift D * (-I * ((X.e ^ 2 * (flavors X).mass f : ℝ) : ℂ))

/-- The coefficients of the terms at `ε = 0`. -/
noncomputable def coeffB : TermB → ℂ
  | .inl x => (1 / I) * -((flavors X).coeff x.1 : ℂ)
  | .inr (.inl x) => (1 / I) * (-((flavors X).coeff x.1 : ℂ) * massCoeff X D x.1)
  | .inr (.inr _) => 0

/-- The coefficients of the terms with a factor `ε`. -/
noncomputable def epsB : TermB → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr x) => (1 / I) * (I * ((X.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) *
      ((flavors X).coeff x.1 : ℂ))

/-- The direction of the shifts of the energies. -/
noncomputable def shiftB : ∀ k : TermB, Fin (termB X k).L → ℝ
  | .inl _ => fun s => ((![1, 0, 0, 0] : Fin 4 → ℤ) s : ℝ)
  | .inr (.inl _) => fun s => ((![1, 0, 0] : Fin 3 → ℤ) s : ℝ)
  | .inr (.inr _) => fun s => ((![1, 0, 0] : Fin 3 → ℤ) s : ℝ)

variable {X D}

theorem gauge_withEnds {n b : ℕ} {rule : Fin (n + 1) → ChainPilot.Marked.Rule b}
    (h : ∀ s, ∃ x, rule s = .gauge x) (e : Fin (n + 3) × Fin (n + 3)) (x y : Option (Fin b))
    (s : Fin (n + 3)) : ∃ z, withEnds rule e (.gauge x) (.gauge y) s = .gauge z := by
  unfold withEnds
  by_cases h1 : s = e.1
  · exact ⟨_, ite_eq_left h1⟩
  by_cases h2 : s = e.2
  · exact ⟨_, by rw [ite_eq_right h1, ite_eq_left h2]⟩
  rw [ite_eq_right h1, ite_eq_right h2]
  exact h _

theorem sum_terms {Φ A B : Type*} [Fintype Φ] [Fintype A] [Fintype B] (h : Φ → A → B → ℂ) :
    ∑ i, ∑ a, ∑ f, h f i a = ∑ x : Φ × A × B, h x.1 x.2.1 x.2.2 := by
  simp only [Fintype.sum_prod_type]
  calc ∑ i, ∑ a, ∑ f, h f i a = ∑ i, ∑ f, ∑ a, h f i a :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- All small shifts are admissible for all terms. -/
theorem eventually_gap (hp : Regulated X) :
    ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ k, (termB X k).lines.Gap fun s => β * shiftB X k s := by
  have hγ := hp.hγ
  have hΛ := hp.hΛ
  refine eventually_all.2 fun k => ?_
  rcases k with ⟨f, i, a⟩ | ⟨f, i, v⟩ | ⟨f, i, v⟩
  · exact (tendsto_host (gap_chordB i a) hp.hm (mass_pos hp f) hγ hΛ (powerCount_chordB i a ..)
      (integrable_weights_chordB i a ..)).1
  · exact (tendsto_host (gap_massB i v) hp.hm (mass_pos hp f) hγ hΛ (powerCount_massB i v ..)
      (integrable_weights_massB i v ..)).1
  · obtain ⟨β₀, hT⟩ := touches_host (gap_plain i) hp.hm (mass_pos hp f) hγ hΛ
    filter_upwards [Ioc_mem_nhdsGT hT.pos] with β hβ
    rintro (x | x)
    · exact hT.gap β hβ.1 hβ.2 x
    · exact hT.gap β hβ.1 hβ.2 (.inr (.inl v))

/-- One graph without counterterm, one flavour at a time. -/
theorem raw_chordB_terms (i : Fin 6) (c : Fin 10) {ε : ℝ} (hε : ε ≠ 0) (a : Fin 3) (t : ℝ)
    (ℓ : Fin 4 → Fin 4 → ℝ) (μ α β : Fin 4) :
    raw { X with ε } D (chordB i c) (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) (α, β, μ) ℓ =
      ∑ f, -((flavors X).coeff f : ℂ) *
        (termB X (.inl (f, i, c))).entry a μ α β ε t fun s ν => (ℓ s ν : ℂ) := by
  refine (raw_eq_hostKer _ _ _ _ _ (gauge_lineThree _)
    (gauge_withEnds (gauge_loopFour _ i) _ _ _) X D ε _ _ α β μ ℓ).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [neg_mul]
  exact congrArg (fun x => -(((flavors X).coeff f : ℂ) * x))
    (hostKer_eq_entry X _ ε (powerCount_chordB i c ..) a t _
      (fun x => den_real_ne _ a hε t ℓ x) μ α β)

/-- The two counterterms at one place, one flavour at a time. -/
theorem raw_counter_terms (hp : Regulated X) (hd : lower X D) (i : Fin 6) (v : Fin 4) {ε : ℝ}
    (hε : 0 < ε) (a : Fin 3) (t : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (μ α β : Fin 4) :
    raw { X with ε } D (currentB i v) (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) (α, β, μ) ℓ +
      raw { X with ε } D (massB i v) (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) (α, β, μ) ℓ =
      ∑ f, (-((flavors X).coeff f : ℂ) * massCoeff X D f *
          ((termB X (.inr (.inl (f, i, v)))).entry a μ α β ε t fun s ν => (ℓ s ν : ℂ)) +
        ε * (I * ((X.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * ((flavors X).coeff f : ℂ)) *
          (termB X (.inr (.inr (f, i, v)))).entry a μ α β ε t fun s ν => (ℓ s ν : ℂ)) := by
  rw [countertermsB hp hd hε, raw_massB_eq_hostKer, scalarB_eq_hostKer, mul_neg, mul_neg,
    sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  have e1 := hostKer_eq_entry X ((flavors X).mass f) ε (powerCount_massB i v ..) a t _
    (fun x => den_real_ne _ a hε.ne' t ℓ x) μ α β
  have e2 := scalar_entry i v X ((flavors X).mass f) hε.ne' a t ℓ μ α β
  refine (congrArg₂ (fun x y => -(massShift D * (((flavors X).coeff f : ℂ) *
    (-I * ((X.e ^ 2 * (flavors X).mass f : ℝ) : ℂ) * x))) +
      I * ε * ((X.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * (((flavors X).coeff f : ℂ) * y))
        e1 e2).trans ?_
  unfold massCoeff
  exact (fun a b c d x y w : ℂ => by ring : ∀ a b c d x y w : ℂ, -(a * (b * (c * x))) +
    I * d * w * (b * y) = -b * (a * c) * x + d * (I * w * b) * y) _ _ _ _ _ _ _

/-- The entry of a term at real loop momenta. -/
noncomputable def realEntry (k : TermB) (a : Fin 3) (μ α β : Fin 4) (ε t : ℝ)
    (ℓ : Fin (termB X k).L → Fin 4 → ℝ) : ℂ :=
  (termB X k).entry a μ α β ε t fun s ν => (ℓ s ν : ℂ)

theorem sum_pair {A B : Type*} [Fintype A] [Fintype B] {F G E : A → B → ℂ}
    (h : ∀ i v, F i v + G i v = E i v) :
    ∑ i, ∑ v, F i v + ∑ i, ∑ v, G i v = ∑ i, ∑ v, E i v := by
  simp only [← h, Finset.sum_add_distrib]

theorem insideB_terms {a : Fin 3} {t ε : ℝ} {μ α β : Fin 4} (hε : ε ≠ 0)
    (ℓ : Fin 4 → Fin 4 → ℝ) :
    insideB { X with ε } D (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) (α, β, μ) ℓ =
      ∑ i, ∑ c, ∑ f, -((flavors X).coeff f : ℂ) *
        realEntry (X := X) (.inl (f, i, c)) a μ α β ε t ℓ := by
  unfold insideB realEntry
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
    raw_chordB_terms i c hε a t ℓ μ α β

theorem insideB'_terms (hp : Regulated X) (hd : lower X D) {a : Fin 3} {t ε : ℝ}
    {μ α β : Fin 4} (hε : 0 < ε) (ℓ : Fin 3 → Fin 4 → ℝ) :
    insideB' { X with ε } D (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) (α, β, μ) ℓ =
      ∑ i, ∑ v, ∑ f, (-((flavors X).coeff f : ℂ) * massCoeff X D f *
          realEntry (X := X) (.inr (.inl (f, i, v))) a μ α β ε t ℓ +
        ε * (I * ((X.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * ((flavors X).coeff f : ℂ)) *
          realEntry (X := X) (.inr (.inr (f, i, v))) a μ α β ε t ℓ) := by
  have h := fun i v => raw_counter_terms (X := X) (D := D) hp hd i v hε a t ℓ μ α β
  unfold insideB' realEntry
  generalize restMomentum X.m + (t / 2) • axis a = p' at h ⊢
  generalize restMomentum X.m - (t / 2) • axis a = p at h ⊢
  obtain ⟨F, hF⟩ : ∃ F : Fin 6 → Fin 4 → ℂ, ∀ i v,
    raw { X with ε } D (currentB i v) p' p (α, β, μ) ℓ = F i v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ F : Fin 6 → Fin 4 → ℂ, ∀ i v,
    raw { X with ε } D (massB i v) p' p (α, β, μ) ℓ = F i v := ⟨_, fun _ _ => rfl⟩
  simp only [hF, hG] at h ⊢
  exact sum_pair h

theorem integral_insideB {a : Fin 3} {t ε : ℝ} {μ α β : Fin 4} (hε : ε ≠ 0)
    (hi : ∀ k : TermB, jointEnergyFirstIntegrable (termB X k).L (realEntry k a μ α β ε t)) :
    jointEnergyFirstIntegral 4 (insideB { X with ε } D (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) (α, β, μ)) =
      ∑ x : Fields × Fin 6 × Fin 10, -((flavors X).coeff x.1 : ℂ) *
        jointEnergyFirstIntegral 4 (realEntry (X := X) (.inl x) a μ α β ε t) := by
  refine Eq.trans ?_ (GradedProof.SE2.jointEnergyFirstIntegral_sum Finset.univ
    (fun x : Fields × Fin 6 × Fin 10 => -((flavors X).coeff x.1 : ℂ)) _
    fun x _ => hi (.inl x))
  refine congrArg _ (funext fun ℓ => ?_)
  exact (insideB_terms hε ℓ).trans (sum_terms fun f i c => -((flavors X).coeff f : ℂ) *
    realEntry (X := X) (.inl (f, i, c)) a μ α β ε t ℓ)

theorem integral_insideB' (hp : Regulated X) (hd : lower X D) {a : Fin 3} {t ε : ℝ}
    {μ α β : Fin 4} (hε : 0 < ε)
    (hi : ∀ k : TermB, jointEnergyFirstIntegrable (termB X k).L (realEntry k a μ α β ε t)) :
    jointEnergyFirstIntegral 3 (insideB' { X with ε } D (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) (α, β, μ)) =
      ∑ x : Fields × Fin 6 × Fin 4, -((flavors X).coeff x.1 : ℂ) * massCoeff X D x.1 *
          jointEnergyFirstIntegral 3 (realEntry (X := X) (.inr (.inl x)) a μ α β ε t) +
        ∑ x : Fields × Fin 6 × Fin 4, ε * (I * ((X.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) *
            ((flavors X).coeff x.1 : ℂ)) *
          jointEnergyFirstIntegral 3 (realEntry (X := X) (.inr (.inr x)) a μ α β ε t) := by
  have j1 := fun x (_ : x ∈ Finset.univ) => hi (.inr (.inl x))
  have j2 := fun x (_ : x ∈ Finset.univ) => hi (.inr (.inr x))
  refine Eq.trans ?_ ((add_integral
    (GradedProof.SE2.jointEnergyFirstIntegrable_sum Finset.univ (fun x : Fields × Fin 6 × Fin 4 =>
      -((flavors X).coeff x.1 : ℂ) * massCoeff X D x.1) _ j1)
    (GradedProof.SE2.jointEnergyFirstIntegrable_sum Finset.univ (fun x : Fields × Fin 6 × Fin 4 =>
      ε * (I * ((X.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * ((flavors X).coeff x.1 : ℂ))) _
        j2)).2.symm.trans (congrArg₂ (· + ·)
      (GradedProof.SE2.jointEnergyFirstIntegral_sum Finset.univ _ _ j1)
      (GradedProof.SE2.jointEnergyFirstIntegral_sum Finset.univ _ _ j2)))
  refine congrArg _ (funext fun ℓ => ?_)
  refine (insideB'_terms hp hd hε ℓ).trans ?_
  simp only [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_terms fun f i v => -((flavors X).coeff f : ℂ) * massCoeff X D f *
      realEntry (X := X) (.inr (.inl (f, i, v))) a μ α β ε t ℓ)
    (sum_terms fun f i v => ε * (I * ((X.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) *
      ((flavors X).coeff f : ℂ)) * realEntry (X := X) (.inr (.inr (f, i, v))) a μ α β ε t ℓ)

/-- **The amplitude as a finite sum of energy-first integrals**, one flavour at a time. -/
theorem amplitudeIVb_terms (hp : Regulated X) (hd : lower X D) (a : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ μ α β,
      amplitudeIVb X D (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a) ε
          μ α β = ∑ k, (coeffB X D k + ε * epsB X D k) *
        jointEnergyFirstIntegral (termB X k).L (realEntry k a μ α β ε t) := by
  obtain ⟨β, hβ⟩ := (eventually_gap hp).exists
  have hint := eventually_all.2 fun k => (termB X k).eventually_integrable (hβ k) a
  filter_upwards [hint] with t ht
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε μ α β
  have hi := fun k => ht k μ α β ε hε.1 hε.2
  rw [amplitudeIVb_inside hp hd hε.1, integral_insideB hε.1.ne' hi, integral_insideB' hp hd hε.1 hi]
  simp only [Fintype.sum_sum_type, mul_add, Finset.mul_sum, coeffB, epsB, mul_zero, add_zero,
    zero_add]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  all_goals
    refine Finset.sum_congr rfl fun x _ => ?_
    first
    | exact (mul_assoc _ _ _).symm
    | rw [← mul_assoc]; congr 1; ring

/-! ### The projection -/

/-- The sum over the terms, with the flavours outside. -/
theorem sum_group {Φ A B C : Type*} [Fintype Φ] [Fintype A] [Fintype B] [Fintype C] (w : ℂ)
    (c : Φ → ℂ) {z z' : Φ → ℂ} (h : ∀ f, z f = z' f) (u : Φ → A → B → ℂ) (v : Φ → A → C → ℂ) :
    ∑ x : Φ × A × B, w * -c x.1 * u x.1 x.2.1 x.2.2 +
        (∑ x : Φ × A × C, w * (-c x.1 * z x.1) * v x.1 x.2.1 x.2.2 +
          ∑ _x : Φ × A × C, (0 : ℂ) * 0) =
      w * ∑ f, -c f * (∑ i, ∑ a, u f i a + z' f * ∑ i, ∑ a, v f i a) := by
  simp only [h, Fintype.sum_prod_type, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [← Finset.mul_sum]
  ring

/-- The integral over Euclidean momenta which belongs to a term. -/
noncomputable def limitB (X : Params) : TermB → ℂ
  | .inl x => I ^ 4 * ∫ ℓ : Fin 4 → Fin 4 → ℝ,
      linkProj X.m (hostKer (chordB x.2.1 x.2.2) X ((flavors X).mass x.1) 0 (shiftPt I 0 ℓ))
  | .inr (.inl x) => I ^ 3 * ∫ ℓ : Fin 3 → Fin 4 → ℝ,
      linkProj X.m (hostKer (massB x.2.1 x.2.2) X ((flavors X).mass x.1) 0 (shiftPt I 0 ℓ))
  | .inr (.inr _) => 0

theorem tendsto_limitB (hp : Regulated X) (k : TermB) :
    Tendsto (fun β : ℝ => coeffB X D k * (I ^ (termB X k).L *
      ∫ ℓ, (termB X k).proj X.m (shiftPt I (fun s => β * shiftB X k s) ℓ))) (𝓝[>] 0)
        (𝓝 (coeffB X D k * limitB X k)) := by
  have hγ := hp.hγ
  have hΛ := hp.hΛ
  rcases k with x | x | x
  · exact ((tendsto_host (gap_chordB x.2.1 x.2.2) hp.hm (mass_pos hp x.1) hγ hΛ
      (powerCount_chordB x.2.1 x.2.2 ..)
        (integrable_weights_chordB x.2.1 x.2.2 ..)).2.2.const_mul _).const_mul _
  · exact ((tendsto_host (gap_massB x.2.1 x.2.2) hp.hm (mass_pos hp x.1) hγ hΛ
      (powerCount_massB x.2.1 x.2.2 ..)
        (integrable_weights_massB x.2.1 x.2.2 ..)).2.2.const_mul _).const_mul _
  · simp only [coeffB, zero_mul]
    exact tendsto_const_nhds

theorem linkProj_terms (hp : Regulated X) (hd : lower X D) (V : VertexFun)
    (hV : ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVb X D p' p ε) x.1 x.2 (V x.1 x.2)) {β : ℝ}
    (hβ : ∀ k, (termB X k).lines.Gap fun s => β * shiftB X k s) :
    linkProj X.m V = ∑ k, coeffB X D k * (I ^ (termB X k).L *
      ∫ ℓ, (termB X k).proj X.m (shiftPt I (fun s => β * shiftB X k s) ℓ)) := by
  refine linkProj_sum (X := fun ε p' p => amplitudeIVb X D p' p ε) Finset.univ (coeffB X D)
    (epsB X D) (termB X) (b := fun k s => β * shiftB X k s) hβ (fun a => ?_) hV
  have h := amplitudeIVb_terms hp hd a
  unfold realEntry at h
  exact h

/-- **The projection at rest of group IV(b)** as a finite sum of absolutely convergent integrals
over Euclidean loop momenta. -/
theorem linkProj_IVb (hp : Regulated X) (hd : lower X D) (V : VertexFun)
    (hV : ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVb X D p' p ε) x.1 x.2 (V x.1 x.2)) :
    (∀ f i a, Integrable fun ℓ : Fin 4 → Fin 4 → ℝ =>
      linkProj X.m (hostKer (chordB i a) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ))) ∧
    (∀ f i v, Integrable fun ℓ : Fin 3 → Fin 4 → ℝ =>
      linkProj X.m (hostKer (massB i v) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ))) ∧
    linkProj X.m V = (1 / I) * ∑ f, -((flavors X).coeff f : ℂ) *
      ((∑ i, ∑ a, I ^ 4 * ∫ ℓ : Fin 4 → Fin 4 → ℝ,
          linkProj X.m (hostKer (chordB i a) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ))) +
       (-I * (X.e ^ 2 * (flavors X).mass f) * massShift D) *
        ∑ i, ∑ v, I ^ 3 * ∫ ℓ : Fin 3 → Fin 4 → ℝ,
          linkProj X.m (hostKer (massB i v) X ((flavors X).mass f) 0 (shiftPt I 0 ℓ))) := by
  refine ⟨fun f i a => (tendsto_host (gap_chordB i a) hp.hm (mass_pos hp f) hp.hγ hp.hΛ
      (powerCount_chordB i a ..) (integrable_weights_chordB i a ..)).2.1,
    fun f i v => (tendsto_host (gap_massB i v) hp.hm (mass_pos hp f) hp.hγ hp.hΛ
      (powerCount_massB i v ..) (integrable_weights_massB i v ..)).2.1, ?_⟩
  have h1 : ∀ᶠ β : ℝ in 𝓝[>] 0, linkProj X.m V = ∑ k, coeffB X D k * (I ^ (termB X k).L *
      ∫ ℓ, (termB X k).proj X.m (shiftPt I (fun s => β * shiftB X k s) ℓ)) := by
    filter_upwards [eventually_gap hp] with β hβ
    exact linkProj_terms hp hd V hV hβ
  have h2 : linkProj X.m V = ∑ k, coeffB X D k * limitB X k :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' h1)
      (tendsto_finsetSum _ fun k _ => tendsto_limitB hp k)
  rw [h2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hz (f : Fields) : massCoeff X D f =
      -I * (X.e ^ 2 * (flavors X).mass f) * massShift D := by
    unfold massCoeff
    push_cast
    ring
  exact sum_group (1 / I) (fun f => ((flavors X).coeff f : ℂ)) hz
    (fun f i a => limitB X (.inl (f, i, a))) fun f i v => limitB X (.inr (.inl (f, i, v)))

end QED.FourLoop.Ring

end
