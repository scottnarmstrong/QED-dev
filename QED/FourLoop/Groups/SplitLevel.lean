/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.PowerCounting.FlowRotation
public import QED.FourLoop.PowerCounting.FlowPhysical

/-!
# Splitting the electron counterterms of some levels between two sums of graphs

Let `K` be a set of levels that does not contain `0`, and let the electron counterterms of these
levels be sums `A = B + E`, all other levels being those of `A` (`SplitLevels`). A graph of order
nine whose only counterterm vertex of a level other than `0` is one electron counterterm with a
level in `K` has an integrand that is additive. For `ε > 0` and Pauli–Villars conditions on the
regulators the integral is additive too, because every integrand is integrable
(`QED.PowerCounting.regularity`).

So a sum of graphs at `A` is the same sum at `B`, plus the graphs with a counterterm of a level in
`K` at `E` (`shapeAmplitude_transfer`). This is the general form of the transfers between two
groups.
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.VertexReduction (part source level)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}
  {P : Params} {K : ℕ → Prop} {A B E : Ct}

/-- **The electron counterterms with a level in `K` are split**: those of `A` are the sums of those
of `B` and `E`. The photon counterterms of `A`, `B`, `E` are the same. Outside `K` the electron
counterterms of `B` are those of `A`, and at level `0` those of `E` are too. -/
structure SplitLevels (K : ℕ → Prop) (A B E : Ct) : Prop where
  photonB : B.d₃ = A.d₃
  photonE : E.d₃ = A.d₃
  zero : ∀ f, E.d₁ f 0 = A.d₁ f 0 ∧ E.d₂ f 0 = A.d₂ f 0 ∧ E.dm f 0 = A.dm f 0
  keep : ∀ f n, ¬ K n → B.d₁ f n = A.d₁ f n ∧ B.d₂ f n = A.d₂ f n ∧ B.dm f n = A.dm f n
  add : ∀ f n, K n → A.d₁ f n = B.d₁ f n + E.d₁ f n ∧ A.d₂ f n = B.d₂ f n + E.d₂ f n ∧
    A.dm f n = B.dm f n + E.dm f n

/-- One electron counterterm has a level in `K`, and all other counterterms have level `0`. -/
def SingleRaised (K : ℕ → Prop) (g : Graded.Grading κ) : Prop :=
  ∃ t₀ : Graded.CtVertex κ, κ t₀.1 ≠ .photonCt ∧ K (g t₀) ∧ ∀ t, t ≠ t₀ → g t = 0

/-- No electron counterterm has a level in `K`. -/
def Unraised (K : ℕ → Prop) (g : Graded.Grading κ) : Prop :=
  ∀ t : Graded.CtVertex κ, κ t.1 ≠ .photonCt → ¬ K (g t)

theorem SingleRaised.not_unraised (h : SingleRaised K g) : ¬ Unraised K g := by
  obtain ⟨t, hk, ht, -⟩ := h
  exact fun hu => hu t hk ht

/-! ### One graph -/

/-- The factor of a vertex of the graph, with the counterterms of `X`. -/
theorem part_congr {X Y : Ct} (h₃ : X.d₃ = Y.d₃) (φ : Graded.Flavoring Fields κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) (t : Fin N)
    (h : ∀ ht : κ t ≠ .gauge, κ t ≠ .photonCt → ∀ f, X.d₁ f (g ⟨t, ht⟩) = Y.d₁ f (g ⟨t, ht⟩) ∧
      X.d₂ f (g ⟨t, ht⟩) = Y.d₂ f (g ⟨t, ht⟩) ∧ X.dm f (g ⟨t, ht⟩) = Y.dm f (g ⟨t, ht⟩)) :
    part P (flavors P) X φ g α β lor kψ kA t = part P (flavors P) Y φ g α β lor kψ kA t := by
  unfold part
  rw [h₃]
  by_cases ht : κ t = .gauge
  · exact (GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht)
  · by_cases hp : κ t = .photonCt
    · dsimp only
      unfold Wick.vertexFactor
      split <;> first | rfl | (rename_i hh; rw [hh] at hp; contradiction)
    · obtain ⟨a, b, c⟩ := h ht hp (source (flavors P) φ t)
      dsimp only
      simp only [level, dite_eq_right ht, a, b, c]

/-- The integrand of a graph with one raised counterterm is additive. -/
theorem regulatedAmplitude_splitLevels (hs : SplitLevels K A B E) (hK : ¬ K 0)
    (h : SingleRaised K g) (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.regulatedAmplitude P (flavors P) A C g pIn kIn k αOut βIn μ =
      Graded.regulatedAmplitude P (flavors P) B C g pIn kIn k αOut βIn μ +
        Graded.regulatedAmplitude P (flavors P) E C g pIn kIn k αOut βIn μ := by
  classical
  obtain ⟨t₀, hk, ht, hu⟩ := h
  unfold Graded.regulatedAmplitude
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_add]
  refine congrArg (_ * ·) ?_
  unfold Graded.contractionAmplitude
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  rw [← mul_add, ← add_mul, ← add_mul]
  congr 3
  change ∏ t, part P (flavors P) A φ g α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t =
    ∏ t, part P (flavors P) B φ g α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t +
      ∏ t, part P (flavors P) E φ g α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t
  have zero (t : Fin N) (hn : t ≠ t₀.1) (hc : κ t ≠ .gauge) : g ⟨t, hc⟩ = 0 :=
    hu _ fun e => hn (congrArg Subtype.val e)
  have restB : ∀ t ∈ Finset.univ.erase t₀.1,
      part P (flavors P) B φ g α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t =
        part P (flavors P) A φ g α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t :=
    fun t hm => part_congr hs.photonB φ α β lor _ _ t fun hc _ f => by
      rw [zero t (Finset.ne_of_mem_erase hm) hc]
      exact hs.keep f 0 hK
  have restE : ∀ t ∈ Finset.univ.erase t₀.1,
      part P (flavors P) E φ g α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t =
        part P (flavors P) A φ g α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t :=
    fun t hm => part_congr hs.photonE φ α β lor _ _ t fun hc _ f => by
      rw [zero t (Finset.ne_of_mem_erase hm) hc]
      exact hs.zero f
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1), Finset.prod_congr rfl restB,
    Finset.prod_congr rfl restE, ← add_mul]
  refine congrArg (· * _) ?_
  obtain ⟨a, b, c⟩ := hs.add (source (flavors P) φ t₀.1) _ ht
  unfold part
  dsimp only
  simp only [level, dite_eq_right t₀.2, Subtype.coe_eta, a, b, c]
  unfold Wick.vertexFactor
  split
  · exact absurd (by assumption) t₀.2
  · push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · exact absurd (by assumption) hk

/-- **Every graph of order nine is integrable at `ε > 0`**, for counterterms whose levels `0` and
`1` agree for the electron and its Pauli–Villars partners. -/
theorem jointEnergyFirstIntegrable_nine (hp : Regulated P) (hε : 0 < P.ε)
    (hu : PowerCounting.Uniform (flavors P) A 2) (hg : Graded.gradedOrder κ g = 9)
    (hi : IsOnePI C) (p' p : Momentum) (i j μ : Fin 1 → Fin 4) :
    TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      Graded.regulatedAmplitude P (flavors P) A C g (fun _ => p) (fun _ => p' - p)
        (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p' - p) ℓ) i j μ :=
  PowerCounting.regularity P (flavors P) A g (fun _ => p) (fun _ => p' - p) i j μ (fun _ => p')
    (.of_one hi (by decide))
    (PowerCounting.sufficient (flavors P) A hu hi (.inl ⟨by decide, by omega⟩))
    (PowerCounting.moments hp.ha hp.hb) hε

/-- The value of a graph with one raised counterterm is additive, for `ε > 0`. -/
theorem contractionValue_splitLevels (hp : Regulated P) (hε : 0 < P.ε) (hs : SplitLevels K A B E)
    (hK : ¬ K 0) (hB : PowerCounting.Uniform (flavors P) B 2)
    (hE : PowerCounting.Uniform (flavors P) E 2) (h : SingleRaised K g)
    (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) (p' p : Momentum)
    (i j μ : Fin 1 → Fin 4) :
    Graded.contractionValue P (flavors P) A C g (fun _ => p') (fun _ => p) (fun _ => p' - p) i j μ =
      Graded.contractionValue P (flavors P) B C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
          i j μ +
        Graded.contractionValue P (flavors P) E C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
          i j μ := by
  simp only [Graded.contractionValue, mul_add, regulatedAmplitude_splitLevels hs hK h]
  exact TwoLoop.ClassLimit.jointEnergyFirstIntegral_add
    (TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _
      (jointEnergyFirstIntegrable_nine hp hε hB hg hi p' p i j μ))
    (TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _
      (jointEnergyFirstIntegrable_nine hp hε hE hg hi p' p i j μ))

/-- A graph without electron counterterm of a level in `K` has the same value at `A` and `B`. -/
theorem contractionValue_keep (hs : SplitLevels K A B E) (h : Unraised K g) (p' p : Momentum)
    (i j μ : Fin 1 → Fin 4) :
    Graded.contractionValue P (flavors P) A C g (fun _ => p') (fun _ => p) (fun _ => p' - p) i j μ =
      Graded.contractionValue P (flavors P) B C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
          i j μ := by
  have hr (φ : Graded.Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude P (flavors P) A C φ g (fun _ => p) (fun _ => p' - p) k i j μ =
        Graded.contractionAmplitude P (flavors P) B C φ g (fun _ => p) (fun _ => p' - p) k
          i j μ := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    refine Finset.prod_congr rfl fun t _ => part_congr hs.photonB.symm φ α β lor
      (psiMomentum₂ C (fun _ => p) k) (photonMomentum₂ C (fun _ => p' - p) k) t fun hc hk f => ?_
    obtain ⟨a, b, c⟩ := hs.keep f _ (h ⟨t, hc⟩ hk)
    exact ⟨a.symm, b.symm, c.symm⟩
  simp only [Graded.contractionValue, Graded.regulatedAmplitude, hr]

/-! ### Sums of graphs -/

/-- **A sum of graphs that all have one raised counterterm is additive**, for `ε > 0`. -/
theorem shapeAmplitude_splitLevels {T : Selection} (hp : Regulated P)
    (hs : SplitLevels K A B E) (hK : ¬ K 0) (hB : PowerCounting.Uniform (flavors P) B 2)
    (hE : PowerCounting.Uniform (flavors P) E 2)
    (hT : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → T C g → SingleRaised K g)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude T P A p' p ε = shapeAmplitude T P B p' p ε + shapeAmplitude T P E p' p ε := by
  classical
  have hp' : Regulated { P with ε } := ⟨hp.he, hp.hm, hp.hγ, hp.hΛ, hp.h₁, hp.h₂, hp.ha, hp.hb⟩
  funext μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Pi.add_apply, Matrix.add_apply, Matrix.of_apply,
    Graded.selectedPart]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun κ _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨hi, h⟩ := (Finset.mem_filter.mp hC).2
  have hg := (Finset.mem_filter.mp hg).2
  rw [← mul_add]
  exact congrArg _ (contractionValue_splitLevels (P := { P with ε }) hp' hε hs hK hB hE
    (hT C g hg hi h) hg hi p' p _ _ _)

/-- **A sum of graphs without a raised counterterm does not see the split.** -/
theorem shapeAmplitude_keep {S : Selection} (hs : SplitLevels K A B E)
    (hS : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → S C g → Unraised K g) (P : Params) :
    shapeAmplitude S P A = shapeAmplitude S P B := by
  classical
  funext p' p ε μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => congrArg _ ?_))
  obtain ⟨hi, h⟩ := (Finset.mem_filter.mp hC).2
  exact contractionValue_keep (P := { P with ε }) hs
    (hS C g (Finset.mem_filter.mp hg).2 hi h) p' p _ _ _

/-- **The transfer.** Let `T` be the graphs of `S` that have an electron counterterm of a level in
`K`, and suppose that each has only this one counterterm of a level other than `0`. Then, for
`ε > 0`, the sum over `S` at `A` is the sum over `S` at `B` plus the sum over `T` at `E`. -/
theorem shapeAmplitude_transfer {S T : Selection} (hp : Regulated P)
    (hs : SplitLevels K A B E) (hK : ¬ K 0) (hB : PowerCounting.Uniform (flavors P) B 2)
    (hE : PowerCounting.Uniform (flavors P) E 2)
    (hST : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C →
        (T C g → S C g ∧ SingleRaised K g) ∧ (S C g → ¬ T C g → Unraised K g))
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude S P A p' p ε = shapeAmplitude S P B p' p ε + shapeAmplitude T P E p' p ε := by
  have split (X : Ct) : shapeAmplitude S P X p' p ε = shapeAmplitude T P X p' p ε +
      shapeAmplitude (fun C g => S C g ∧ ¬ T C g) P X p' p ε := by
    rw [shapeAmplitude_split S T]
    refine congrArg (· + _) ?_
    exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g hg hi => ⟨fun h => h.2, fun h => ⟨((hST C g hg hi).1 h).1, h⟩⟩) P) X) p') p) ε
  rw [split A, split B, shapeAmplitude_splitLevels (T := T) hp hs hK hB hE
      (fun C g hg hi h => ((hST C g hg hi).1 h).2) p' p hε,
    shapeAmplitude_keep (S := fun C g => S C g ∧ ¬ T C g) hs
      (fun C g hg hi h => (hST C g hg hi).2 h.1 h.2) P]
  abel

end QED.FourLoop

end
