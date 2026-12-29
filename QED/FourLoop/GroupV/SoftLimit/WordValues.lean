/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Strip

/-!
# The integral of a formal sum of words

* `evalSum T t u R K s b` is linear on formal sums of words. On one word it is the integral over
  its photons, except those of `R`, of the matrix product with a line after every point.
* `evalSum_append`: words with disjoint sets of integrated photons give a product.
* `evalSum_string`: a string of proper blocks gives the dressed line.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

/-- A real vector with `D` components. -/
abbrev RealVector (D : ℕ) := Fin D → ℝ

/-- A photon is in the set of a word if one of its ends is a point of the word. -/
@[simp] theorem mem_wordPhotons {w : List (Point 4)} {i : Photon} : i ∈ wordPhotons w ↔
    Word.Point.photon i ∈ w := by
  simp [wordPhotons]

/-- The empty word has no photons. -/
@[simp] theorem wordPhotons_nil : wordPhotons [] = ∅ := by ext i; simp

/-- The photons of a product of words. -/
@[simp] theorem wordPhotons_append (a b : List (Point 4)) : wordPhotons (a ++ b) =
    wordPhotons a ∪ wordPhotons b := by
  ext i
  simp

/-- The open photons after one point: a photon end opens or closes its photon. -/
def toggle (s : Finset Photon) : Point 4 → Finset Photon
  | .photon i => if i ∈ s then s.erase i else insert i s
  | _ => s

/-- The open photons after a word. -/
def advanceWord (s : Finset Photon) : List (Point 4) → Finset Photon
  | [] => s
  | p :: w => advanceWord (toggle s p) w

/-- The empty word leaves the open photons as they are. -/
@[simp] theorem advanceWord_nil (s : Finset Photon) : advanceWord s [] = s := rfl

/-- The first point of a word acts first. -/
@[simp] theorem advanceWord_cons (s : Finset Photon) (p : Point 4) (w : List (Point 4)) :
    advanceWord s (p :: w) = advanceWord (toggle s p) w := rfl

private theorem advance_append (s : Finset Photon) (a b : List (Point 4)) :
    advanceWord s (a ++ b) = advanceWord (advanceWord s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons p a ih => exact ih (toggle s p)

private theorem mem_step (s : Finset Photon) (i : Photon) (p : Point 4) :
    i ∈ toggle s p ↔ (if p = .photon i then i ∉ s else i ∈ s) := by
  cases p with
  | photon j =>
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ s <;> simp [toggle, hi]
    · by_cases hj : j ∈ s <;> simp [toggle, h, Ne.symm h, hj]
  | external | unit | transfer => simp [toggle]

/-- A photon is open after a word if its first state and its ends add up to an odd number. -/
private theorem mem_advance (s : Finset Photon) (w : List (Point 4)) (i : Photon) :
    i ∈ advanceWord s w ↔
      (if w.count (.photon i) % 2 = 0 then i ∈ s else i ∉ s) := by
  induction w generalizing s with
  | nil => simp
  | cons p w ih =>
    rw [advanceWord_cons, ih, mem_step, List.count_cons]
    by_cases h : p = .photon i
    · subst p
      simp only [beq_self_eq_true, ite_true]
      by_cases h' : w.count (.photon i) % 2 = 0
      · have h'' : (w.count (.photon i) + 1) % 2 ≠ 0 := by omega
        simp [h', h'']
      · have h'' : (w.count (.photon i) + 1) % 2 = 0 := by omega
        simp [h', h'']
    · have hn : (p == Word.Point.photon i) = false := by simpa using h
      simp [h, hn]

/-- The open photons of a trimmed word are its covering photons. -/
theorem advance_eq_cover (w : List (Point 4)) (h : ∀ i, w.count (.photon i) ≤ 2) (e : ℕ) :
    advanceWord ∅ (w.take (e + 1)) = photonsOver w e := by
  ext i
  have hh : (w.take (e + 1)).count (.photon i) ≤ 2 :=
    ((List.take_sublist _ _).count_le _).trans (h i)
  simp only [mem_advance, Finset.notMem_empty, not_false_eq_true, photonsOver,
    Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> simp_all <;> omega

/-- A word opens only its own photons. -/
theorem advanceWord_subset (s : Finset Photon) (w : List (Point 4)) :
    advanceWord s w ⊆ s ∪ wordPhotons w := by
  intro i hi
  by_contra h
  have hs : i ∉ s := fun hh => h (Finset.mem_union_left _ hh)
  have hw : Word.Point.photon i ∉ w := fun hh => h (Finset.mem_union_right _ (mem_wordPhotons.mpr
      hh))
  rw [mem_advance, List.count_eq_zero.mpr hw] at hi
  simp [hs] at hi

/-- The matrix product of a word, with a line after every point. -/
def travel {A : Type} [Monoid A] (L : Finset Photon → A) (G : Point 4 → A) (s : Finset Photon) :
    (List (Point 4)) → A
  | [] => 1
  | p :: w => travel L G (toggle s p) w * (L (toggle s p) * G p)

/-- The product of the empty word is one. -/
@[simp] theorem travel_nil {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : Point 4 → A) (s : Finset Photon) : travel L G s [] = 1 := rfl

/-- The first point of a word stands on the right, with the line after it. -/
@[simp] theorem travel_cons {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : Point 4 → A) (s : Finset Photon) (p : Point 4) (w :
        List (Point 4)) :
    travel L G s (p :: w) = travel L G (toggle s p) w * (L (toggle s p) * G p) := rfl

/-- Concatenation preserves the outgoing-first convention of the matrices. -/
private theorem travel_append {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : Point 4 → A) (s : Finset Photon) (a b : List (Point 4)) :
    travel L G s (a ++ b) = travel L G (advanceWord s a) b * travel L G s a := by
  induction a generalizing s with
  | nil => simp
  | cons p a ih => simp [ih, mul_assoc]

/-- The count is unchanged by putting an arbitrary number of units after a point. -/
theorem count_blocks {n : ℕ} (p : Fin n → Point 4) (a : Fin n → ℕ) (i : Photon) :
    (List.ofFn (fun e => p e :: List.replicate (a e) Word.Point.unit)).flatten.count (.photon i) =
      (List.ofFn p).count (.photon i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.flatten_cons, List.cons_append, List.count_cons, List.count_append,
      List.count_replicate]
    have he : (Word.Point.unit == Word.Point.photon i) = false := by simp
    simp only [he, Bool.false_eq_true, ite_false, zero_add]
    rw [ih (fun e => p e.succ) (fun e => a e.succ), Nat.add_comm]

/-- Each unit leaves the state and vertex matrix unchanged. -/
private theorem travel_units {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : Point 4 → A) (hg : G Word.Point.unit = 1) (s : Finset Photon) (n :
        ℕ) :
    travel L G s (List.replicate n Word.Point.unit) = L s ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, toggle, hg, ih, pow_succ]

private theorem advance_units (s : Finset Photon) (n : ℕ) :
    advanceWord s (List.replicate n Word.Point.unit) = s := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ, toggle] using ih

/-- Collapse the unit vertices in each gap to a power of the outgoing line. -/
theorem travel_blocks {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : Point 4 → A) (hg : G Word.Point.unit = 1) (s : Finset Photon)
    {n : ℕ} (p : Fin n → Point 4) (a : Fin n → ℕ) :
    travel L G s (List.ofFn (fun e => p e :: List.replicate (a e) Word.Point.unit)).flatten =
      (List.ofFn fun e : Fin n =>
        L (advanceWord s ((List.ofFn p).take (e.val + 1))) ^ (a e + 1) * G (p e)).reverse.prod := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.flatten_cons, List.cons_append, travel_cons, List.reverse_cons,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, Fin.val_zero, zero_add,
      List.ofFn_succ (f := p), List.take_succ_cons, List.take_zero, advanceWord_cons,
          advanceWord_nil]
    rw [travel_append, advance_units, travel_units L G hg, ih]
    simp only [Fin.val_succ, pow_succ, mul_assoc]

/-- The word product with each point followed by its line. -/
private theorem travel_ofFn {A : Type} [Monoid A] (L : Finset Photon → A) (G : Point 4 → A)
    (hg : G Word.Point.unit = 1) (s : Finset Photon) (w : List (Point 4)) :
    travel L G s w =
      (List.ofFn fun e : Fin w.length =>
        L (advanceWord s (w.take (e.val + 1))) * G w[e.val]).reverse.prod := by
  have hs {n : ℕ} (p : Fin n → Point 4) :
      (List.ofFn fun e => [p e]).flatten = List.ofFn p := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.ofFn_succ, List.flatten_cons, List.singleton_append, ih]
  simpa only [List.replicate_zero, hs, List.ofFn_getElem, zero_add, pow_one] using
    (travel_blocks L G hg s (fun e : Fin w.length => w[e.val]) (fun _ => 0))

section Contraction

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- A momentum and a vertex matrix for every photon. -/
abbrev SampleData (D : ℕ) (A : Type) := Photon → RealVector D × A

/-- The momenta `x` together with the matrices `V`. -/
def sampleData (x : MomentumSample D) (V : Photon → A) : SampleData D A := fun i => (x i, V i)

/-- The data `b`, with the photons of `S` replaced by the momenta `y` and the gamma matrices of
index `r`. -/
def patchData (T : LineAlgebra D A) (S : Finset Photon) (b : SampleData D A)
    (y : S → RealVector D) (r : S → Fin D) : SampleData D A :=
  Function.updateFinset b S (fun i => (y i, T.gamma (r i)))

/-- The product of the densities of the photons of `S`. -/
def photonWeight (t u : Times) (S : Finset Photon) (y : S → RealVector D) : ℂ :=
  ∏ i : S, photonDensity ⟨u i, t i⟩ (y i)

/-- The sum over the indices and the integral over the momenta of the photons of `S`. -/
def contractLabels (T : LineAlgebra D A) (t u : Times) (S : Finset Photon) (b : SampleData D A)
    (F : SampleData D A → A) : A :=
  ∑ r : S → Fin D, ∫ y : S → RealVector D, photonWeight t u S y • F (patchData T S b y r)

/-- The integrand of `contractLabels` is integrable for every choice of the indices. -/
def ContractOK (T : LineAlgebra D A) (t u : Times) (S : Finset Photon) (b : SampleData D A)
    (F : SampleData D A → A) : Prop :=
  ∀ r : S → Fin D, Integrable (fun y : S → RealVector D => photonWeight t u S y • F (patchData T S
      b y r))

/-- A domain indexed by the empty set is a point with unit volume. -/
theorem contract_empty [CompleteSpace A] (T : LineAlgebra D A) (t u : Times) (b : SampleData D A)
    (F : SampleData D A → A) : contractLabels T t u ∅ b F = F b := by
  have : IsEmpty (↥(∅ : Finset Photon)) := ⟨fun i => Finset.notMem_empty i.1 i.2⟩
  have hp (y : (∅ : Finset Photon) → RealVector D) (r : (∅ : Finset Photon) → Fin D) :
      patchData T ∅ b y r = b := by
    funext i
    simp [patchData, Function.updateFinset]
  simp [contractLabels, photonWeight, hp, Measure.volume_pi_eq_dirac (fun _ => (0 : RealVector D))]

/-- The contraction depends only on the values at the replaced data. -/
theorem contractLabels_congr (T : LineAlgebra D A) (t u : Times) (S : Finset Photon) (b :
    SampleData D A)
    {F G : SampleData D A → A} (h : ∀ y r, F (patchData T S b y r) = G (patchData T S b y r)) :
    contractLabels T t u S b F = contractLabels T t u S b G := by
  simp only [contractLabels, h]

/-- Integrability depends only on the values at the replaced data. -/
theorem contractOK_congr (T : LineAlgebra D A) (t u : Times) (S : Finset Photon) (b :
    SampleData D A)
    {F G : SampleData D A → A} (h : ∀ y r, F (patchData T S b y r) = G (patchData T S b y r))
    (hf : ContractOK T t u S b F) : ContractOK T t u S b G := by
  intro r
  simpa only [h] using hf r

/-- Functions on two disjoint sets, as functions on the union. -/
private def unionMeas (S U : Finset Photon) (h : Disjoint S U) (E : Type) [MeasurableSpace E] :
    ((S → E) × (U → E)) ≃ᵐ ((S ∪ U : Finset Photon) → E) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : S ⊕ U => E)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : (S ∪ U : Finset Photon) => E) (Equiv.Finset.union S U h))

omit [NeZero D] in
private theorem unionMeas_preserving (S U : Finset Photon) (h : Disjoint S U) :
    MeasurePreserving (unionMeas S U h (RealVector D)) :=
  (volume_measurePreserving_piCongrLeft (fun _ : (S ∪ U : Finset Photon) => RealVector D)
    (Equiv.Finset.union S U h)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : S ⊕ U => RealVector D))

private theorem weight_union (t u : Times) (S U : Finset Photon) (h : Disjoint S U)
    (y : S → RealVector D) (z : U → RealVector D) :
    photonWeight t u (S ∪ U) (Equiv.piFinsetUnion (fun _ => RealVector D) h (y, z)) =
      photonWeight t u S y * photonWeight t u U z := by
  let f : (S ∪ U : Finset Photon) → ℂ := fun i =>
    photonDensity ⟨u i, t i⟩ (Equiv.piFinsetUnion (fun _ => RealVector D) h (y, z) i)
  calc
    _ = ∏ i : S ⊕ U, f (Equiv.Finset.union S U h i) :=
      ((Equiv.Finset.union S U h).prod_comp f).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      unfold photonWeight
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro i _
        exact congrArg (photonDensity ⟨u i, t i⟩) (Equiv.piFinsetUnion_left _ h i.2 _)
      · apply Finset.prod_congr rfl
        intro i _
        exact congrArg (photonDensity ⟨u i, t i⟩) (Equiv.piFinsetUnion_right _ h i.2 _)

omit [NeZero D] [NormedRing A] [NormedAlgebra ℂ A] in
private theorem patch_union (T : LineAlgebra D A) (S U : Finset Photon) (h : Disjoint S U) (b :
    SampleData D A)
    (y : S → RealVector D) (r : S → Fin D) (z : U → RealVector D) (q : U → Fin D) :
    patchData T (S ∪ U) b (Equiv.piFinsetUnion (fun _ => RealVector D) h (y, z))
        (Equiv.piFinsetUnion (fun _ => Fin D) h (r, q)) =
      patchData T U (patchData T S b y r) z q := by
  unfold patchData
  rw [Function.updateFinset_updateFinset h]
  congr 1
  funext i
  rcases Finset.mem_union.mp i.2 with hs | hu
  · simp only [Equiv.piFinsetUnion_left _ h hs i.2]
  · simp only [Equiv.piFinsetUnion_right _ h hu i.2]

/-- The split integrand, with both the density and the sample patched in product coordinates. -/
private theorem weighted_union (T : LineAlgebra D A) (t u : Times) (S U : Finset Photon)
    (h : Disjoint S U) (b : SampleData D A) (F : SampleData D A → A)
    (z : (S → RealVector D) × (U → RealVector D)) (r : S → Fin D) (q : U → Fin D) :
    photonWeight t u (S ∪ U) (Equiv.piFinsetUnion (fun _ => RealVector D) h z) •
        F (patchData T (S ∪ U) b (Equiv.piFinsetUnion (fun _ => RealVector D) h z)
          (Equiv.piFinsetUnion (fun _ => Fin D) h (r, q))) =
      photonWeight t u S z.1 • photonWeight t u U z.2 • F (patchData T U (patchData T S b z.1 r)
          z.2 q) := by
  rcases z with ⟨y, z⟩
  rw [weight_union, patch_union, mul_smul]

/-- Transfer integrability to the product of the two sets of variables. -/
private theorem contract_union_integrable (T : LineAlgebra D A) (t u : Times) (S U : Finset Photon)
    (h : Disjoint S U) (b : SampleData D A) (F : SampleData D A → A)
    (hf : ContractOK T t u (S ∪ U) b F) (r : S → Fin D) (q : U → Fin D) :
    Integrable (fun z : (S → RealVector D) × (U → RealVector D) =>
      photonWeight t u S z.1 • photonWeight t u U z.2 • F (patchData T U (patchData T S b z.1 r)
          z.2 q))
      (volume.prod volume) := by
  let e := unionMeas S U h (RealVector D)
  have he : MeasurePreserving e := unionMeas_preserving S U h
  have he' : e.toEquiv = Equiv.piFinsetUnion (fun _ => RealVector D) h := rfl
  have hg := (he.integrable_comp_emb e.measurableEmbedding).2
    (hf (Equiv.piFinsetUnion (fun _ => Fin D) h (r, q)))
  rw [Measure.volume_eq_prod] at hg
  simpa only [Function.comp_def, ← MeasurableEquiv.coe_toEquiv, he', weighted_union] using hg

/-- The inner contraction with its density is integrable over the outer photons. -/
theorem contract_outerOK (T : LineAlgebra D A) (t u : Times) (S U : Finset Photon)
    (h : Disjoint S U) (b : SampleData D A) (F : SampleData D A → A)
    (hf : ContractOK T t u (S ∪ U) b F) :
    ContractOK T t u S b (fun c => contractLabels T t u U c F) := by
  intro r
  simp only [contractLabels, Finset.smul_sum]
  exact integrable_finsetSum _ (fun q _ => by
    simpa only [integral_smul] using (contract_union_integrable T t u S U h b F hf r
        q).integral_prod_left)

/-- The contraction over a disjoint union is the iterated contraction. -/
theorem contract_union (T : LineAlgebra D A) (t u : Times) (S U : Finset Photon)
    (h : Disjoint S U) (b : SampleData D A) (F : SampleData D A → A)
    (hf : ContractOK T t u (S ∪ U) b F) :
    contractLabels T t u (S ∪ U) b F = contractLabels T t u S b (fun c => contractLabels T t u U c
        F) := by
  unfold contractLabels
  rw [← (Equiv.piFinsetUnion (fun _ => Fin D) h).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ (fun q _ => by
    simpa only [integral_smul] using (contract_union_integrable T t u S U h b F hf r
        q).integral_prod_left)]
  refine Finset.sum_congr rfl fun q _ => ?_
  let e := unionMeas S U h (RealVector D)
  have he : MeasurePreserving e := unionMeas_preserving S U h
  have he' : e.toEquiv = Equiv.piFinsetUnion (fun _ => RealVector D) h := rfl
  rw [← he.integral_comp', Measure.volume_eq_prod]
  simp only [← MeasurableEquiv.coe_toEquiv, he', weighted_union]
  rw [integral_prod _ (contract_union_integrable T t u S U h b F hf r q)]
  simp only [integral_smul]

end Contraction

section Bounds

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The momentum `K` plus the momenta of the open photons `s`. -/
def momentumAt (K : Momentum D) (u : Times) (x : MomentumSample D) (s : Finset Photon) :
    Momentum D :=
  K + ∑ i ∈ s, scaledMomentum (u i) (x i)

/-- The matrix of a point: the given one at a photon end, and one otherwise. -/
def vertexValue (b : SampleData D A) : Point 4 → A
  | .photon i => (b i).2
  | _ => 1

/-- The matrix product of a word as a function of the data, with a line after every point. -/
def travelKernel (T : LineAlgebra D A) (u : Times) (K : Momentum D) (s : Finset Photon)
    (w : List (Point 4)) (b : SampleData D A) : A :=
  travel (fun o => T.line (momentumAt K u (fun i => (b i).1) o)) (vertexValue b) s w

/-- A strip lies in any higher strip. -/
theorem isInStrip_mono {h k : ℝ} {K : Momentum D} (hle : h ≤ k) (hK : IsInStrip h K) :
    IsInStrip k K := ⟨hK.1, hK.2.1.trans hle, hK.2.2⟩

private theorem strip0_ht {h : ℝ} {K : Momentum D} (hK : IsInStripOrZero h K) : 0 ≤ height K := by
  rcases hK with rfl | hK
  · simp [height]
  · exact hK.1.le

private theorem asp_ge {K : Momentum D} (h : 0 ≤ height K) : 1 ≤ aspect K := by
  exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) h)

/-- The aspect ratio of the momentum of one photon at scale one. -/
def sampleAspect (x : RealVector D) : ℝ := aspect (scaledMomentum 1 x)

private theorem profile_ge (x : RealVector D) : 1 ≤ sampleAspect x :=
  asp_ge (height_add_scaledMomentum D 1 x one_pos).2.1.1.le

/-- Heights add in a sum of momenta, and the aspect ratio is at most the product of the aspect
ratios. -/
theorem momentum_data (u : Times) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (x : MomentumSample D) {h : ℝ} (hh : 0 ≤ h) {K : Momentum D} (hK : IsInStripOrZero h K) (s :
        Finset Photon) :
    IsInStripOrZero (h + (s.card : ℝ) / 16) (momentumAt K u x s) ∧
      height (momentumAt K u x s) = height K + ∑ i ∈ s, u i / 16 ∧
      aspect (momentumAt K u x s) ≤ aspect K * ∏ i ∈ s, sampleAspect (x i) := by
  induction s using Finset.induction_on with
  | empty => simpa [momentumAt] using hK
  | @insert i s hi ih =>
    have hm : momentumAt K u x (insert i s) = momentumAt K u x s + scaledMomentum (u i) (x i) := by
      simp only [momentumAt, Finset.sum_insert hi]
      abel_nf
    have hs : 0 ≤ h + (s.card : ℝ) / 16 := by positivity
    obtain ⟨_, _, hstrip, hht, hasp⟩ :=
      (height_add_scaledMomentum D (u i) (x i) (hu i).1).2.2.2 _ _ hs ih.1
    rw [hm]
    refine ⟨Or.inr (isInStrip_mono ?_ hstrip), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith [(hu i).2]
    · rw [hht, ih.2.1, Finset.sum_insert hi]
      ring
    · calc
        _ ≤ aspect (momentumAt K u x s) * sampleAspect (x i) := hasp
        _ ≤ (aspect K * ∏ j ∈ s, sampleAspect (x j)) * sampleAspect (x i) :=
          mul_le_mul_of_nonneg_right ih.2.2 (le_trans zero_le_one (profile_ge _))
        _ = _ := by rw [Finset.prod_insert hi]; ring

omit [NeZero D] [NormedRing A] [NormedAlgebra ℂ A] in
private theorem patch_sample_continuous (T : LineAlgebra D A) (S : Finset Photon) (b :
    SampleData D A)
    (r : S → Fin D) (i : Photon) :
    Continuous (fun y : S → RealVector D => (patchData T S b y r i).1) := by
  by_cases h : i ∈ S
  · simpa [patchData, Function.updateFinset, h] using
      (continuous_apply (⟨i, h⟩ : S) : Continuous fun y : S → RealVector D => y ⟨i, h⟩)
  · simpa only [patchData, Function.updateFinset, dite_eq_right h] using
      (continuous_const : Continuous fun _ : S → RealVector D => (b i).1)

private theorem continuous_mom (u : ℝ) : Continuous (scaledMomentum (D := D) u) := by
  apply continuous_pi
  intro i
  unfold scaledMomentum
  exact continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_apply i)).add
      continuous_const)

omit [NormedRing A] [NormedAlgebra ℂ A] in
private theorem momentum_continuous (T : LineAlgebra D A) (u : Times) (K : Momentum D) (s S :
    Finset Photon)
    (b : SampleData D A) (r : S → Fin D) :
    Continuous (fun y : S → RealVector D => momentumAt K u (fun i => (patchData T S b y r i).1) s)
        := by
  unfold momentumAt
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    (continuous_mom (u i)).comp (patch_sample_continuous T S b r i))

/-- The function is continuous and bounded by a constant times a power of `ρ`. -/
private def IsPolynomiallyBounded {E : Type} [TopologicalSpace E] (ρ : E → ℝ) (f : E → A) : Prop :=
  Continuous f ∧ ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C * ρ y ^ n

omit [NormedAlgebra ℂ A] in
private theorem IsPolynomiallyBounded.const {E : Type} [TopologicalSpace E] (ρ : E → ℝ) (a : A) :
    IsPolynomiallyBounded ρ (fun _ => a) :=
  ⟨continuous_const, ‖a‖, 0, norm_nonneg _, fun y => by simp⟩

omit [NormedAlgebra ℂ A] in
/-- Polynomial control is stable under ordered matrix products. -/
private theorem IsPolynomiallyBounded.mul {E : Type} [TopologicalSpace E] {ρ : E → ℝ}
    (hρ : ∀ y, 0 ≤ ρ y) {f g : E → A} (hf : IsPolynomiallyBounded ρ f) (hg :
        IsPolynomiallyBounded ρ g) :
    IsPolynomiallyBounded ρ (fun y => f y * g y) := by
  obtain ⟨hf, C, n, hC, hfn⟩ := hf
  obtain ⟨hg, E', m, hE, hgm⟩ := hg
  refine ⟨hf.mul hg, C * E', n + m, mul_nonneg hC hE, fun y => ?_⟩
  calc
    ‖f y * g y‖ ≤ ‖f y‖ * ‖g y‖ := norm_mul_le _ _
    _ ≤ (C * ρ y ^ n) * (E' * ρ y ^ m) :=
      mul_le_mul (hfn y) (hgm y) (norm_nonneg _) (mul_nonneg hC (pow_nonneg (hρ y) _))
    _ = _ := by rw [pow_add]; ring

/-- The product of the aspect ratios of the photons of `S`. -/
private def sampleAspectProd (S : Finset Photon) (y : S → RealVector D) : ℝ :=
  ∏ i : S, sampleAspect (y i)

private theorem profileProd_nonneg (S : Finset Photon) (y : S → RealVector D) :
    0 ≤ sampleAspectProd S y :=
  Finset.prod_nonneg fun i _ => le_trans zero_le_one (profile_ge (y i))

omit [NormedRing A] [NormedAlgebra ℂ A] in
private theorem profile_patch (T : LineAlgebra D A) (S : Finset Photon) (b : SampleData D A)
    (y : S → RealVector D) (r : S → Fin D) :
    (∏ i : Photon, sampleAspect (patchData T S b y r i).1) =
      (∏ i ∈ Finset.univ \ S, sampleAspect (b i).1) * sampleAspectProd S y := by
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [patchData, Function.updateFinset, (Finset.mem_sdiff.mp hi).2]
  · rw [sampleAspectProd, ← Finset.prod_attach S]
    apply Finset.prod_congr rfl
    intro i _
    simp [patchData, Function.updateFinset, i.2]

/-- A line with the momenta of the open photons is polynomially bounded. -/
private theorem line_controlled (T : LineAlgebra D A) (h2 : T.IsRegular) (u : Times)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) {K : Momentum D} (hK : IsInStripOrZero (3/4) K)
    (s S : Finset Photon) (b : SampleData D A) (r : S → Fin D) :
    IsPolynomiallyBounded (sampleAspectProd S)
      (fun y => T.line (momentumAt K u (fun i => (patchData T S b y r i).1) s)) := by
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    let q (y : S → RealVector D) := momentumAt K u (fun i => (patchData T S b y r i).1) s
    have hdata (y : S → RealVector D) := momentum_data u hu (fun j => (patchData T S b y r j).1)
      (by norm_num : 0 ≤ (3/4 : ℝ)) hK s
    have hlow (y : S → RealVector D) : u i / 16 ≤ height (q y) := by
      rw [(hdata y).2.1]
      have hsum : u i / 16 ≤ ∑ j ∈ s, u j / 16 :=
        Finset.single_le_sum (fun j _ => div_nonneg (hu j).1.le (by norm_num)) hi
      linarith [strip0_ht hK]
    have hδ : 0 < u i / 16 := by linarith [(hu i).1]
    have hstrip (y : S → RealVector D) : IsInStrip 1 (q y) := by
      rcases (hdata y).1 with hz | hq
      · have h := hlow y
        change momentumAt _ _ _ _ = 0 at hz
        rw [show q y = 0 from hz] at h
        simp [height] at h
        exact (hδ.not_ge h).elim
      · apply isInStrip_mono _ hq
        have hc : s.card ≤ 4 := by simpa using Finset.card_le_univ s
        have hc' : (s.card : ℝ) ≤ 4 := by exact_mod_cast hc
        linarith
    obtain ⟨C, hC, hline⟩ := (line_bounds _ h2).2.2
    let E := ∏ j ∈ Finset.univ \ S, sampleAspect (b j).1
    have hE : 0 ≤ E := Finset.prod_nonneg fun j _ => le_trans zero_le_one (profile_ge _)
    have hA : 0 ≤ aspect K := le_trans zero_le_one (asp_ge (strip0_ht hK))
    refine ⟨(line_bounds _ h2).1.comp_continuous (momentum_continuous T u K s S b r) hstrip,
      C * aspect K * E / (u i / 16), 1, by positivity, fun y => ?_⟩
    have hasp : aspect (q y) ≤ aspect K * (E * sampleAspectProd S y) := by
      rw [← profile_patch T S b y r]
      apply (hdata y).2.2.trans
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ s)
          (fun j _ => le_trans zero_le_one (profile_ge _))
          (fun j _ _ => profile_ge _)) hA
    calc
      ‖T.line (q y)‖ ≤ C * aspect (q y) / (u i / 16) := by
        refine (le_div_iff₀ hδ).2 ?_
        exact (mul_le_mul_of_nonneg_left (hlow y) (norm_nonneg _)).trans
          (hline _ (hstrip y) 0).1
      _ ≤ C * (aspect K * (E * sampleAspectProd S y)) / (u i / 16) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hasp hC.le) hδ.le
      _ = _ := by rw [pow_one]; ring
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simpa only [momentumAt, Finset.sum_empty, add_zero] using
      (IsPolynomiallyBounded.const (sampleAspectProd S) (T.line K))

/-- The matrix product of a word is polynomially bounded. -/
private theorem raw_controlled (T : LineAlgebra D A) (h2 : T.IsRegular) (u : Times)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) {K : Momentum D} (hK : IsInStripOrZero (3/4) K)
    (s : Finset Photon) (w : List (Point 4)) (S : Finset Photon) (b : SampleData D A) (r : S →
        Fin D) :
    IsPolynomiallyBounded (sampleAspectProd S) (fun y => travelKernel T u K s w (patchData T S b y
        r)) := by
  induction w generalizing s with
  | nil => exact IsPolynomiallyBounded.const _ _
  | cons p w ih =>
    have hv : IsPolynomiallyBounded (sampleAspectProd S) (fun y : S →
        RealVector D => vertexValue (patchData T S b y r) p) := by
      cases p with
      | photon i =>
        by_cases hi : i ∈ S
        · simpa [vertexValue, patchData, Function.updateFinset, hi] using
            (IsPolynomiallyBounded.const (sampleAspectProd S) (T.gamma (r ⟨i, hi⟩)))
        · simpa [vertexValue, patchData, Function.updateFinset, hi] using
            (IsPolynomiallyBounded.const (sampleAspectProd S) (b i).2)
      | external | unit | transfer => exact IsPolynomiallyBounded.const _ _
    exact (ih (toggle s p)).mul (profileProd_nonneg S)
      ((line_controlled T h2 u hu hK (toggle s p) S b r).mul (profileProd_nonneg S) hv)

/-- The matrix product of a word with the photon densities is integrable. -/
private theorem raw_integrable (T : LineAlgebra D A) (h2 : T.IsRegular) (t u : Times)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (ht' : ∀ i, 0 < t i)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (s : Finset Photon) (w : List (Point 4)) (S :
        Finset Photon) (b : SampleData D A) :
    ContractOK T t u S b (travelKernel T u K s w) := by
  intro r
  obtain ⟨hc, C, n, hC, hb⟩ := raw_controlled T h2 u hu hK s w S b r
  have hm (i : S) : Integrable fun x : RealVector D => ‖photonDensity ⟨u i,
      t i⟩ x‖ * sampleAspect x ^ n := by
    have hph : (⟨u i, t i⟩ : ScaledPhoton).IsAdmissible := ⟨(hu i).1, (hu i).2, ht' i⟩
    obtain ⟨_, hscale, hmoment⟩ := integrable_photonDensity_mul_aspect_pow D ⟨u i, t i⟩ hph
    simpa only [hscale, mul_assoc, sampleAspect] using (hmoment n).const_mul (u i ^ 2)
  refine ((Integrable.fintype_prod hm).const_mul C).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    refine (continuous_finsetProd _ fun i _ => ?_).smul hc
    exact (integrable_photonDensity_mul_aspect_pow D _ ⟨(hu i).1, (hu i).2,
        ht' i⟩).1.comp (continuous_apply i)
  · filter_upwards [] with y
    rw [norm_smul, photonWeight, norm_prod]
    calc
      _ ≤ (∏ i : S, ‖photonDensity ⟨u i, t i⟩ (y i)‖) * (C * (sampleAspectProd S y) ^ n) :=
        mul_le_mul_of_nonneg_left (hb y) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := by rw [sampleAspectProd, ← Finset.prod_pow, Finset.prod_mul_distrib]; ring

end Bounds

section Formal

/-- The linear extension of a function of words to formal sums of words. -/
def liftWord {A : Type} [AddCommMonoid A] [Module ℂ A] (F : List (Point 4) → A) :
    FormalWords →ₗ[ℂ] A :=
  ((Finsupp.lsum ℂ) (fun w => LinearMap.toSpanSingleton ℂ A (F (FreeMonoid.toList w)))).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The linear extension at a single word. -/
@[simp] theorem liftWord_single {A : Type} [AddCommMonoid A] [Module ℂ A]
    (F : List (Point 4) → A) (w : List (Point 4)) : liftWord F (FormalWords.single w) = F w := by
  unfold liftWord
  rw [LinearMap.comp_apply]
  change ((Finsupp.lsum ℂ) (fun z : FreeMonoid (Point 4) =>
    LinearMap.toSpanSingleton ℂ A (F (FreeMonoid.toList z))))
    (Finsupp.single (FreeMonoid.ofList w) (1 : ℂ)) = _
  simp [Finsupp.lsum_single]

/-- The formal sum of the empty word is one. -/
@[simp] theorem single_nil : FormalWords.single [] = (1 : FormalWords) := rfl

private theorem word_append (a b : List (Point 4)) : FormalWords.single (a ++ b) =
    FormalWords.single a * FormalWords.single b := by
  simp [FormalWords.single, FreeMonoid.ofList_append, MonoidAlgebra.single_mul_single]

/-- The formal sums generated by the words that satisfy `P`. -/
inductive Generated (P : List (Point 4) → Prop) : FormalWords → Prop
  | atom (w : List (Point 4)) (h : P w) : Generated P (FormalWords.single w)
  | zero : Generated P 0
  | add {a b : FormalWords} : Generated P a → Generated P b → Generated P (a + b)
  | smul (c : ℂ) {a : FormalWords} : Generated P a → Generated P (c • a)

private theorem Generated.sum {α : Type} {P : List (Point 4) → Prop} (s : Finset α)
    (f : α → FormalWords) (h : ∀ i ∈ s, Generated P (f i)) : Generated P (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A weaker condition on the words. -/
theorem Generated.mono {P Q : List (Point 4) → Prop} {F : FormalWords}
    (h : Generated P F) (hPQ : ∀ w, P w → Q w) : Generated Q F := by
  induction h with
  | atom w hw => exact .atom w (hPQ w hw)
  | zero => exact .zero
  | add _ _ ha hb => exact .add ha hb
  | smul c _ ha => exact .smul c ha

/-- The product of two generated sums is generated by the products of the words. -/
theorem Generated.mul {P Q R : List (Point 4) → Prop} {F H : FormalWords}
    (hF : Generated P F) (hH : Generated Q H) (h : ∀ a b, P a → Q b → R (a ++ b)) :
    Generated R (F * H) := by
  induction hF with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ij => rw [add_mul]; exact .add ih ij
  | smul c _ ih => rw [smul_mul_assoc]; exact .smul c ih
  | atom a ha =>
    induction hH with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih ij => rw [mul_add]; exact .add ih ij
    | smul c _ ih => rw [mul_smul_comm]; exact .smul c ih
    | atom b hb => rw [← word_append]; exact .atom _ (h a b ha hb)

/-- Two linear maps that agree on the generating words agree on the sum. -/
theorem Generated.agree {A : Type} [AddCommMonoid A] [Module ℂ A]
    {P : List (Point 4) → Prop} {F : FormalWords} (hF : Generated P F)
    {f g : FormalWords →ₗ[ℂ] A} (h : ∀ w, P w → f (FormalWords.single w) =
        g (FormalWords.single w)) : f F = g F := by
  induction hF with
  | atom w hw => exact h w hw
  | zero => simp
  | add _ _ ih ij => simp only [map_add, ih, ij]
  | smul _ _ ih => simp only [map_smul, ih]

/-- A reversed-order multiplicative formula on pairs of words extends bilinearly. -/
theorem Generated.eval_mul {A : Type} [Ring A] [Algebra ℂ A]
    {P Q : List (Point 4) → Prop} {F H : FormalWords}
    (hF : Generated P F) (hH : Generated Q H) (f g k : FormalWords →ₗ[ℂ] A)
    (h : ∀ a b, P a → Q b → f (FormalWords.single (a ++ b)) =
        k (FormalWords.single b) * g (FormalWords.single a)) :
    f (F * H) = k H * g F := by
  induction hF with
  | zero => simp
  | add _ _ ih ij => simp only [add_mul, map_add, mul_add, ih, ij]
  | smul _ _ ih => simp only [smul_mul_assoc, map_smul, mul_smul_comm, ih]
  | atom a ha =>
    induction hH with
    | zero => simp
    | add _ _ ih ij => simp only [mul_add, map_add, add_mul, ih, ij]
    | smul _ _ ih => simp only [mul_smul_comm, map_smul, smul_mul_assoc, ih]
    | atom b hb => rw [← word_append]; exact h a b ha hb

/-- The word contains only photons of `B`, each of them an even number of times. -/
def ClosedOn (B : Finset Photon) (w : List (Point 4)) : Prop :=
  wordPhotons w ⊆ B ∧ ∀ i, w.count (.photon i) % 2 = 0

private theorem ClosedOn.append {B C : Finset Photon} {a b : List (Point 4)}
    (ha : ClosedOn B a) (hb : ClosedOn C b) : ClosedOn (B ∪ C) (a ++ b) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [wordPhotons_append]
    exact Finset.union_subset_union ha.1 hb.1
  · rw [List.count_append, Nat.add_mod, ha.2, hb.2]

/-- A closed word leaves the open photons as they are. -/
theorem ClosedOn.advanceWord_eq {B : Finset Photon} {w : List (Point 4)} (h : ClosedOn B w) (s :
    Finset Photon) :
    advanceWord s w = s := by
  ext i
  simp [mem_advance, h.2]

private theorem advance_union {s q : Finset Photon} {w : List (Point 4)} (h :
    Disjoint s (wordPhotons w)) :
    advanceWord (s ∪ q) w = s ∪ advanceWord q w := by
  ext i
  by_cases hi : i ∈ s
  · have hw := List.count_eq_zero.mpr
      (fun hm => Finset.disjoint_left.mp h hi (mem_wordPhotons.mpr hm))
    simp [mem_advance, hi, hw]
  · simp [mem_advance, hi]

end Formal

section Evaluations

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- A regular line algebra with scales in `(0, 1]` and positive times. -/
structure IsAdmissible (T : LineAlgebra D A) (t u : Times) : Prop where
  /-- The external momentum is on the shell, and a line has one pole. -/
  regular : T.IsRegular
  /-- The scales. -/
  scale : ∀ i, 0 < u i ∧ u i ≤ 1
  /-- The times. -/
  time : ∀ i, 0 < t i

/-- The matrix product of a word is integrable over the momenta of any set of photons. -/
theorem IsAdmissible.integrable {T : LineAlgebra D A} {t u : Times} (h : IsAdmissible T t u)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (s : Finset Photon) (w : List (Point 4)) (S :
        Finset Photon) (b : SampleData D A) :
    ContractOK T t u S b (travelKernel T u K s w) :=
  raw_integrable T h.regular t u h.scale h.time hK s w S b

/-- The integral of a formal sum over its photons outside `R`, the photons of `R` being fixed. -/
def evalSum (T : LineAlgebra D A) (t u : Times) (R : Finset Photon) (K : Momentum D) (s :
    Finset Photon)
    (b : SampleData D A) : FormalWords →ₗ[ℂ] A :=
  liftWord fun w => contractLabels T t u (wordPhotons w \ R) b (travelKernel T u K s w)

/-- The integral of a single word. -/
@[simp] theorem evalSum_single (T : LineAlgebra D A) (t u : Times) (R : Finset Photon) (K :
    Momentum D) (s : Finset Photon)
    (b : SampleData D A) (w : List (Point 4)) :
    evalSum T t u R K s b (FormalWords.single w) = contractLabels T t u (wordPhotons w \ R) b
        (travelKernel T u K s w) :=
  liftWord_single _ _

/-- The integral of the empty word is one. -/
@[simp] theorem evalSum_one [CompleteSpace A] (T : LineAlgebra D A) (t u : Times) (R :
    Finset Photon) (K : Momentum D) (s : Finset Photon)
    (b : SampleData D A) : evalSum T t u R K s b 1 = 1 := by
  rw [← single_nil, evalSum_single, wordPhotons_nil, Finset.empty_sdiff, contract_empty]
  rfl

/-- The momentum depends only on the momenta of the open photons. -/
theorem momentum_congr (K : Momentum D) (u : Times) (s : Finset Photon) {x y : MomentumSample D}
    (h : ∀ i ∈ s, x i = y i) : momentumAt K u x s = momentumAt K u y s := by
  unfold momentumAt
  congr 1
  exact Finset.sum_congr rfl fun i hi => congrArg (scaledMomentum (u i)) (h i hi)

omit [NormedAlgebra ℂ A] in
/-- Data outside the entering state and the word have no effect on its evaluation. -/
private theorem raw_congr (T : LineAlgebra D A) (u : Times) (K : Momentum D) (s :
    Finset Photon) (w : List (Point 4))
    {b c : SampleData D A} (h : ∀ i ∈ s ∪ wordPhotons w, b i = c i) :
    travelKernel T u K s w b = travelKernel T u K s w c := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    have hstep : toggle s p ⊆ s ∪ wordPhotons (p :: w) := by
      refine (advanceWord_subset s [p]).trans ?_
      exact Finset.union_subset_union_right (fun i hi => mem_wordPhotons.mpr
        (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp (mem_wordPhotons.mp hi)))))
    have hw : wordPhotons w ⊆ wordPhotons (p :: w) :=
        fun i hi => mem_wordPhotons.mpr (List.mem_cons_of_mem p (mem_wordPhotons.mp hi))
    have htail : toggle s p ∪ wordPhotons w ⊆ s ∪ wordPhotons (p :: w) :=
      Finset.union_subset hstep (hw.trans (Finset.subset_union_right))
    have hv : vertexValue b p = vertexValue c p := by
      cases p with
      | photon i => exact congrArg Prod.snd (h i (Finset.mem_union_right _ (by simp)))
      | external | unit | transfer => rfl
    unfold travelKernel at *
    simp only [travel_cons]
    rw [ih (toggle s p) (fun i hi => h i (htail hi)), hv,
      momentum_congr K u (toggle s p) (fun i hi => congrArg Prod.fst (h i (hstep hi)))]

omit [NormedAlgebra ℂ A] in
private theorem raw_append (T : LineAlgebra D A) (u : Times) (K : Momentum D) (s : Finset Photon)
    (a b : List (Point 4)) (c : SampleData D A) :
    travelKernel T u K s (a ++ b) c = travelKernel T u K (advanceWord s a) b c * travelKernel T u K
        s a c :=
  travel_append _ _ _ _ _

omit [NormedAlgebra ℂ A] in
/-- Other open photons add a constant momentum to every line of an insertion. -/
theorem raw_shift (T : LineAlgebra D A) (u : Times) (K : Momentum D) (s q : Finset Photon)
    (w : List (Point 4)) (b : SampleData D A) (h : Disjoint s (q ∪ wordPhotons w)) :
    travelKernel T u K (s ∪ q) w b =
      travelKernel T u (momentumAt K u (fun i => (b i).1) s) q w b := by
  induction w generalizing q with
  | nil => rfl
  | cons p w ih =>
    have hn : wordPhotons [p] ⊆ wordPhotons (p :: w) := fun i hi =>
      mem_wordPhotons.mpr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp (mem_wordPhotons.mp
          hi))))
    have hw : wordPhotons w ⊆ wordPhotons (p :: w) :=
        fun i hi => mem_wordPhotons.mpr (List.mem_cons_of_mem p (mem_wordPhotons.mp hi))
    have hq : toggle q p ⊆ q ∪ wordPhotons [p] := advanceWord_subset q [p]
    have hd : Disjoint s (toggle q p ∪ wordPhotons w) :=
      h.mono_right (Finset.union_subset (hq.trans (Finset.union_subset_union_right hn))
        (hw.trans Finset.subset_union_right))
    have he : toggle (s ∪ q) p = s ∪ toggle q p :=
      advance_union (w := [p]) (h.mono_right (hn.trans Finset.subset_union_right))
    unfold travelKernel at *
    simp only [travel_cons]
    rw [he, ih (toggle q p) hd]
    congr 2
    simp only [momentumAt, Finset.sum_union (hd.mono_right Finset.subset_union_left)]
    abel_nf

omit [NeZero D] [NormedRing A] [NormedAlgebra ℂ A] in
/-- The data of a photon outside `S` are not replaced. -/
theorem patchData_of_notMem (T : LineAlgebra D A) (S : Finset Photon) (b : SampleData D A)
    (y : S → RealVector D) (r : S → Fin D) {i : Photon} (hi : i ∉ S) :
    patchData T S b y r i = b i := by simp [patchData, Function.updateFinset, hi]

/-- A constant factor comes out of the contraction. -/
private theorem contract_left (T : LineAlgebra D A) (t u : Times) (S : Finset Photon) (b :
    SampleData D A)
    {F : SampleData D A → A} (h : ContractOK T t u S b F) (L : A) :
    contractLabels T t u S b (fun c => L * F c) = L * contractLabels T t u S b F := by
  simp only [contractLabels, Finset.mul_sum, ← mul_smul_comm]
  exact Finset.sum_congr rfl fun r _ => integral_const_mul_of_integrable (h r)

private theorem contract_right (T : LineAlgebra D A) (t u : Times) (S : Finset Photon) (b :
    SampleData D A)
    {F : SampleData D A → A} (h : ContractOK T t u S b F) (R' : A) :
    contractLabels T t u S b (fun c => F c * R') = contractLabels T t u S b F * R' := by
  simp only [contractLabels, Finset.sum_mul, ← smul_mul_assoc]
  exact Finset.sum_congr rfl fun r _ => integral_mul_const_of_integrable (h r)

/-- Concatenating pieces on disjoint integrated labels factors the contracted matrices. -/
theorem evalSum_append (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    (R : Finset Photon) {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (s : Finset Photon) (b :
        SampleData D A)
    (a w : List (Point 4)) (hs : s ⊆ R) (hs' : advanceWord s a ⊆ R)
    (hd : Disjoint (wordPhotons a \ R) (wordPhotons w \ R)) :
    evalSum T t u R K s b (FormalWords.single (a ++ w)) =
      evalSum T t u R K (advanceWord s a) b (FormalWords.single w) * evalSum T t u R K s b
          (FormalWords.single a) := by
  let J := wordPhotons a \ R
  let U := wordPhotons w \ R
  have hn : wordPhotons (a ++ w) \ R = J ∪ U := by
    ext i
    simp only [wordPhotons_append, Finset.mem_sdiff, Finset.mem_union, J, U]
    tauto
  have ha {i : Photon} (hi : i ∈ s ∪ wordPhotons a) : i ∉ U := by
    intro hu
    rcases Finset.mem_union.mp hi with hsi | hai
    · exact (Finset.mem_sdiff.mp hu).2 (hs hsi)
    · exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hai, (Finset.mem_sdiff.mp hu).2⟩) hu
  have hw {i : Photon} (hi : i ∈ advanceWord s a ∪ wordPhotons w) : i ∉ J := by
    intro hj
    rcases Finset.mem_union.mp hi with hsi | hwi
    · exact (Finset.mem_sdiff.mp hj).2 (hs' hsi)
    · exact Finset.disjoint_left.mp hd hj (Finset.mem_sdiff.mpr ⟨hwi, (Finset.mem_sdiff.mp hj).2⟩)
  simp only [evalSum_single, hn]
  rw [contract_union T t u J U hd b _ (h.integrable hK _ _ _ _)]
  rw [← contract_left T t u J b (h.integrable hK s a J b)]
  apply contractLabels_congr
  intro y r
  let c := patchData T J b y r
  change contractLabels T t u U c (travelKernel T u K s (a ++ w)) =
    contractLabels T t u U b (travelKernel T u K (advanceWord s a) w) * travelKernel T u K s a c
  rw [← contract_right T t u U b (h.integrable hK (advanceWord s a) w U b)]
  unfold contractLabels
  refine Finset.sum_congr rfl fun q _ => integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [raw_append]
  have h₁ := raw_congr T u K s a
    (fun i hi => patchData_of_notMem T U c z q (ha hi))
  have h₂ : travelKernel T u K (advanceWord s a) w (patchData T U c z q) =
      travelKernel T u K (advanceWord s a) w (patchData T U b z q) := by
    apply raw_congr
    intro i hi
    by_cases hu : i ∈ U
    · simp [patchData, Function.updateFinset, hu]
    · rw [patchData_of_notMem T U c z q hu, patchData_of_notMem T U b z q hu]
      exact patchData_of_notMem T J b y r (hw hi)
  rw [h₁, h₂]

end Evaluations

section Reading

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

omit [NormedAlgebra ℂ A] in
/-- The last point of a word stands on the left of the lines and points before it. -/
theorem mats_concat (a : List (Point 4)) (p : Point 4) (L : ℕ → A) (G : Point 4 → A) :
    Word.wordMatrix (a ++ [p]) L G =
      G p * (List.ofFn fun e : Fin a.length => L e * G a[e.val]).reverse.prod := by
  let f : Fin (a ++ [p]).length → A :=
    fun e => (if e.val < lineCount (a ++ [p]) then L e.val else 1) * G (a ++ [p])[e]
  change (List.ofFn f).reverse.prod = _
  have hlen : (a ++ [p]).length = a.length + 1 := by simp
  rw [List.ofFn_congr hlen f, List.ofFn_succ']
  have hgap : lineCount (a ++ [p]) = a.length := by simp [lineCount]
  have hlast : f (Fin.cast hlen.symm (Fin.last a.length)) = G p := by
    simp only [f, Fin.val_cast, Fin.val_last, hgap, lt_irrefl, ite_false, one_mul]
    change G (getElem (a ++ [p]) a.length (by simp)) = G p
    rw [List.getElem_append_right (le_refl a.length)]
    simp
  have hhead (e : Fin a.length) :
      f (Fin.cast hlen.symm e.castSucc) = L e * G a[e.val] := by
    simp only [f, Fin.val_cast, Fin.val_castSucc, hgap, e.isLt, ite_true]
    change L e * G (getElem (a ++ [p]) e.val (by simp)) = L e * G a[e.val]
    rw [List.getElem_append_left e.isLt]
  simp only [hhead, hlast, List.concat_eq_append, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.prod_cons]

omit [NormedAlgebra ℂ A] in
/-- The line after the last point converts a matrix word to a travel product. -/
private theorem travel_mats (L : Finset Photon → A) (G : Point 4 → A) (hG : G Word.Point.unit = 1)
    (s : Finset Photon) (a : List (Point 4)) (p : Point 4) :
    travel L G s (a ++ [p]) = L (advanceWord s (a ++ [p])) *
      Word.wordMatrix (a ++ [p]) (fun e => L (advanceWord s ((a ++ [p]).take (e + 1)))) G := by
  rw [mats_concat, travel_append, advance_append, travel_cons, travel_nil, one_mul]
  simp only [advanceWord_cons, advanceWord_nil, mul_assoc]
  congr 2
  rw [travel_ofFn L G hG]
  congr 2
  apply congrArg List.ofFn
  funext e
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt e.isLt)]

private theorem cover_subset_names (w : List (Point 4)) (e : ℕ) :
    photonsOver w e ⊆ wordPhotons w := by
  intro i hi
  apply mem_wordPhotons.mpr
  have h : (w.take (e + 1)).count (.photon i) = 1 := (Finset.mem_filter.mp hi).2
  have hp : 0 < (w.take (e + 1)).count (.photon i) := by rw [h]; decide
  exact List.mem_of_mem_take (List.count_pos_iff.mp hp)

private theorem count_spread (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) (i :
    Photon) :
    (insertUnits (markedWord w none) a).count (.photon i) = w.count i := by
  unfold insertUnits
  rw [count_blocks]
  simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]
  change (List.map Point.ofMark (w.map some)).count (.photon i) = _
  rw [List.map_map]
  exact List.count_map_of_injective w Word.Point.photon (fun _ _ => Word.Point.photon.inj) i

private theorem probe_not_spread (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) :
    Word.Point.external ∉ insertUnits (markedWord w none) a := by
  intro hp
  rcases List.mem_flatten.mp hp with ⟨b, hb, hp⟩
  rcases List.mem_ofFn.mp hb with ⟨e, rfl⟩
  rcases List.mem_cons.mp hp with hp | hp
  · have he : e.val < (w.map some).length := by simpa only [markedWord] using e.isLt
    change Word.Point.external = Point.ofMark (getElem (w.map some) e.val he) at hp
    rw [List.getElem_map] at hp
    simp [Point.ofMark] at hp
  · have he : Word.Point.external = (Word.Point.unit : Point 4) := List.eq_of_mem_replicate hp
    cases he

private theorem names_spread (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) :
    wordPhotons (insertUnits (markedWord w none) a) = w.toFinset := by
  ext i
  rw [mem_wordPhotons, ← List.count_pos_iff, count_spread, List.count_pos_iff, List.mem_toFinset]

private theorem spread_nonempty (w : List Photon) (hw : w ≠ [])
    (a : Fin (markedWord w none).length → Fin 5) : insertUnits (markedWord w none) a ≠ [] := by
  intro h
  cases w with
  | nil => exact hw rfl
  | cons i w =>
    have hm : i ∈ wordPhotons (insertUnits (markedWord (i :: w) none) a) :=
        by rw [names_spread]; simp
    simp [h] at hm

/-- The photons of a word that consists of photon ends. -/
theorem wordPhotons_map (w : List Photon) : wordPhotons (w.map Word.Point.photon) = w.toFinset := by
  ext i
  simp [List.mem_map]

/-- A photon ends at most twice in a half. -/
theorem count_halfWord_le (Z U : Finset Photon) {f : Fin (Z.card + 2 * U.card) → Photon}
    (hf : f ∈ halfWords Z U) (i : Photon) :
    (List.ofFn f).count i ≤ 2 := by
  have hd' := (Finset.mem_filter.mp hf).2
  by_cases hi : i ∈ U
  · rw [hd'.2.2.1 i hi]
  · by_cases hz : i ∈ Z
    · rw [hd'.2.1 i hz]; omega
    · have hn : i ∉ List.ofFn f := by
        rw [← List.mem_toFinset, hd'.1, Finset.mem_union]
        exact not_or.mpr ⟨hz, hi⟩
      rw [List.count_eq_zero.mpr hn]
      omega

end Reading

section Blocks

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The matrix product of a word with lines only between its points. -/
private def readMats (T : LineAlgebra D A) (u : Times) (K : Momentum D) (w : List (Point 4)) (b :
    SampleData D A) : A :=
  Word.wordMatrix w (fun e => T.line (momentumAt K u (fun i => (b i).1) (photonsOver w e)))
      (vertexValue b)

omit [NormedAlgebra ℂ A] in
private theorem readMats_concat (T : LineAlgebra D A) (u : Times) (K : Momentum D) (a :
    List (Point 4))
    (p : Point 4) (b : SampleData D A) (hc : ∀ i, (a ++ [p]).count (.photon i) ≤ 2) :
    readMats T u K (a ++ [p]) b = vertexValue b p * travelKernel T u K ∅ a b := by
  rw [readMats, mats_concat, travelKernel, travel_ofFn _ _ rfl]
  apply congrArg (vertexValue b p * ·)
  apply congrArg (fun l : List A => l.reverse.prod)
  apply congrArg List.ofFn
  funext e
  rw [← advance_eq_cover (a ++ [p]) hc, List.take_append_of_le_length (Nat.succ_le_of_lt e.isLt)]

/-- The block integrand is controlled by a prefix product and its fixed last vertex. -/
private theorem readMats_integrable (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (w : List (Point 4)) (hw : w ≠ [])
    (hc : ∀ i, w.count (.photon i) ≤ 2) (S : Finset Photon) (b : SampleData D A) :
    ContractOK T t u S b (readMats T u K w) := by
  obtain ⟨a, p, rfl⟩ := (List.eq_nil_or_concat' w).resolve_left hw
  intro r
  have hv (y : S → RealVector D) : vertexValue (patchData T S b y r) p =
      vertexValue (patchData T S b 0 r) p := by
    cases p with
    | photon i => by_cases hi : i ∈ S <;> simp [vertexValue, patchData, Function.updateFinset, hi]
    | unit | transfer | external => rfl
  simpa only [readMats_concat T u K a p _ hc, hv, mul_smul_comm] using
    (h.integrable hK ∅ a S b r).const_mul (vertexValue (patchData T S b 0 r) p)

omit [NormedAlgebra ℂ A] in
private theorem raw_readMats (T : LineAlgebra D A) (u : Times) (K : Momentum D) (w :
    List (Point 4)) (b : SampleData D A)
    (hw : w ≠ []) (hc : ∀ i, w.count (.photon i) ≤ 2) (hclosed : ClosedOn (wordPhotons w) w) :
    travelKernel T u K ∅ w b = T.line K * readMats T u K w b := by
  obtain ⟨a, p, rfl⟩ := (List.eq_nil_or_concat' w).resolve_left hw
  unfold travelKernel readMats
  rw [travel_mats _ _ rfl, hclosed.advanceWord_eq]
  simp only [momentumAt, Finset.sum_empty, add_zero, advance_eq_cover _ hc]

/-- The sum over the indices may be taken inside the integral. -/
theorem contractLabels_eq_integral (T : LineAlgebra D A) (t u : Times) (S : Finset Photon) (b :
    SampleData D A)
    (F : SampleData D A → A) (h : ContractOK T t u S b F) :
    contractLabels T t u S b F =
      ∫ y : S → RealVector D, photonWeight t u S y • ∑ r : S → Fin D, F (patchData T S b y r) := by
  simp only [contractLabels, Finset.smul_sum, integral_finsetSum _ (fun r _ => h r)]

/-- The contraction of a proper block is its integral `closedWordIntegral`. -/
private theorem contract_readMats (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (w : List (Point 4)) (S : Finset Photon) (b :
        SampleData D A)
    (hn : wordPhotons w = S) (hw : w ≠ []) (hp : Word.Point.external ∉ w) (hc : ∀ i,
        w.count (.photon i) ≤ 2) :
    contractLabels T t u S b (readMats T u K w) = closedWordIntegral T t u S K w 0 := by
  rw [contractLabels_eq_integral T t u S b _ (readMats_integrable T t u h hK w hw hc S b)]
  unfold closedWordIntegral
  apply integral_congr_ae
  filter_upwards [] with y
  apply congrArg (photonWeight t u S y • ·)
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold readMats Word.wordMatrix
  apply congrArg (fun l : List A => l.reverse.prod)
  apply congrArg List.ofFn
  funext e
  apply congrArg₂ (· * ·)
  · split_ifs with he
    · apply congrArg T.line
      unfold momentumAt
      apply congrArg (K + ·)
      refine Finset.sum_congr rfl fun i hi => ?_
      have hS : i ∈ S := hn ▸ cover_subset_names w e hi
      simp [patchData, Function.updateFinset, hS]
    · rfl
  · have hm : w.get e ∈ w := List.get_mem _ _
    generalize he : w.get e = p at hm ⊢
    cases p with
    | photon i =>
      have hS : i ∈ S := hn ▸ mem_wordPhotons.mpr hm
      simp [vertexValue, patchData, Function.updateFinset, hS]
    | external => exact (hp hm).elim
    | unit | transfer => rfl

private theorem proper_word_count {S : Finset Photon} {f : Fin (2 * S.card) → Photon}
    (hf : f ∈ irreducibleWords S) (i : Photon) :
    (List.ofFn f).count i = if i ∈ S then 2 else 0 := by
  have hw := (Finset.mem_filter.mp hf).2
  by_cases hi : i ∈ S
  · simpa [hi] using hw.2.2.1 i hi
  · simp only [hi, ite_false, List.count_eq_zero]
    simpa only [← List.mem_toFinset, hw.2.1] using hi

private theorem proper_generated (m : Series) (B : Finset Photon) :
    Generated (ClosedOn B) (FormalWords.proper m B) := by
  unfold FormalWords.proper
  refine Generated.sum _ _ (fun S hS => Generated.sum _ _ (fun f hf =>
    Generated.sum _ _ (fun j _ => .smul _ (Generated.sum _ _ (fun a _ => .atom _ ?_)))))
  refine ⟨?_, fun i => ?_⟩
  · rw [names_spread, (Finset.mem_filter.mp hf).2.2.1]
    exact Finset.mem_powerset.mp hS
  · rw [count_spread, proper_word_count hf]
    split <;> decide

/-- A proper block together with its mass subtraction. -/
private def insertion (m : Series) (B : Finset Photon) : FormalWords := FormalWords.proper m B +
    m B • FormalWords.single [.unit]

private theorem insertion_generated (m : Series) (B : Finset Photon) :
    Generated (ClosedOn B) (insertion m B) :=
  .add (proper_generated m B) (.smul _ (.atom _ ⟨by simp [wordPhotons], by intro i; simp⟩))

/-- A string is generated by closed words. -/
theorem string_generated (m : Series) (n : ℕ) (B : Finset Photon) :
    Generated (ClosedOn B) (FormalWords.string m n B) := by
  induction n generalizing B with
  | zero =>
    rw [FormalWords.string]
    split
    · rw [← single_nil]
      exact .atom [] ⟨by simp, by simp⟩
    · exact .zero
  | succ n ih =>
    rw [FormalWords.string]
    split
    · rw [← single_nil]
      exact .atom [] ⟨by simp, by simp⟩
    · refine Generated.sum _ _ fun U hU => ?_
      have hu : U ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      exact (ih (B \ U)).mul (insertion_generated m U) fun a b ha hb =>
        ⟨(ha.append hb).1.trans (Finset.union_subset Finset.sdiff_subset hu), (ha.append hb).2⟩

/-- The contraction of one proper word is its integral times the outgoing line. -/
private theorem eval_proper_word (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (b : SampleData D A) (S : Finset Photon)
    (f : Fin (2 * S.card) → Photon) (hf : f ∈ irreducibleWords S) (a :
        Fin (markedWord (List.ofFn f) none).length → Fin 5) :
    evalSum T t u ∅ K ∅ b (FormalWords.single (insertUnits (markedWord (List.ofFn f) none) a)) =
      T.line K * closedWordIntegral T t u S K (insertUnits (markedWord (List.ofFn f) none) a) 0 :=
          by
  let w := insertUnits (markedWord (List.ofFn f) none) a
  have hn : wordPhotons w = S := (names_spread _ _).trans (Finset.mem_filter.mp hf).2.2.1
  have hw : w ≠ [] := spread_nonempty _ (by
    intro hnil
    have ha : S.Nonempty := (Finset.mem_filter.mp hf).2.1
    rw [← (Finset.mem_filter.mp hf).2.2.1, hnil] at ha
    simp at ha) a
  have hc (i : Photon) : w.count (.photon i) ≤ 2 := by
    change (insertUnits (markedWord (List.ofFn f) none) a).count (.photon i) ≤ _
    rw [count_spread, proper_word_count hf]
    split <;> omega
  have hcl : ClosedOn (wordPhotons w) w := by
    refine ⟨Finset.Subset.rfl, fun i => ?_⟩
    change (insertUnits (markedWord (List.ofFn f) none) a).count (.photon i) % 2 = _
    rw [count_spread, proper_word_count hf]
    split <;> decide
  change evalSum T t u ∅ K ∅ b (FormalWords.single w) = T.line K * closedWordIntegral T t u S K w 0
  rw [evalSum_single, Finset.sdiff_empty, hn,
    ← contract_readMats T t u h hK w S b hn hw (probe_not_spread _ _) hc,
    ← contract_left T t u S b (readMats_integrable T t u h hK w hw hc S b)]
  exact contractLabels_congr T t u S b (fun _ _ => raw_readMats T u K w _ hw hc hcl)

private theorem evalSum_proper (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (b : SampleData D A) (B : Finset Photon) :
    evalSum T t u ∅ K ∅ b (FormalWords.proper (sideMass D t u) B) =
        T.line K * properSelfEnergy T t u B K := by
  simp only [FormalWords.proper, properSelfEnergy, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun f hf =>
    Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact eval_proper_word T t u h hK b S f hf a

variable [CompleteSpace A]

private theorem eval_insertion (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (b : SampleData D A) (B : Finset Photon) :
    evalSum T t u ∅ K ∅ b (insertion (sideMass D t u) B) =
      T.line K * subtractedSelfEnergy T t u B K := by
  rw [insertion, map_add, map_smul, evalSum_proper T t u h hK, evalSum_single]
  have hn : wordPhotons [.unit] \ (∅ : Finset Photon) = ∅ := by simp [wordPhotons]
  rw [hn, contract_empty]
  simp [travelKernel, toggle, vertexValue, momentumAt, subtractedSelfEnergy, mul_add]

/-- The integral of a string, times the line at `K`, is the dressed line. -/
theorem evalSum_string (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    {K : Momentum D} (hK : IsInStripOrZero (3/4) K) (b : SampleData D A) (n : ℕ) (B :
        Finset Photon) :
    evalSum T t u ∅ K ∅ b (FormalWords.string (sideMass D t u) n B) * T.line K =
      dressedLineAux T t u K n B := by
  induction n generalizing B with
  | zero =>
    rw [FormalWords.string, dressedLineAux]
    split <;> simp
  | succ n ih =>
    rw [FormalWords.string, dressedLineAux]
    split
    · simp
    · rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U _ => ?_
      let ev := evalSum T t u ∅ K ∅ b
      let m := sideMass D t u
      have he := Generated.eval_mul (string_generated m n (B \ U)) (insertion_generated m U)
        ev ev ev (fun a w ha hw => by
          have hd : Disjoint (wordPhotons a \ (∅ : Finset Photon)) (wordPhotons w \ (∅ :
              Finset Photon)) := by
            simpa using Finset.sdiff_disjoint.mono ha.1 hw.1
          exact (evalSum_append T t u h ∅ hK ∅ b a w (by simp) (by simp [ha.advanceWord_eq])
              hd).trans
            (by rw [ha.advanceWord_eq]))
      change ev (FormalWords.string m n (B \ U) * insertion m U) * T.line K = _
      rw [he]
      change (evalSum T t u ∅ K ∅ b (insertion m U) *
        evalSum T t u ∅ K ∅ b (FormalWords.string m n (B \ U))) * T.line K = _
      rw [mul_assoc, ih, eval_insertion T t u h hK]

end Blocks

end

end

end QED.FourLoop.GroupV.SoftLimit
