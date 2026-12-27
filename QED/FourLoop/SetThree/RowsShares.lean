/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsGammaA
public import QED.FourLoop.SetThree.RowsGammaB
public import QED.FourLoop.SetThree.RowsSigmaA
public import QED.FourLoop.SetThree.RowsSigmaB
public import QED.FourLoop.SetThree.RowsLayout
import Mathlib.Tactic.LinearCombination

/-!
# The amplitudes that fix the level-two share are first-order changes too

The level-`2` share `σ` of group III is fixed by the self-energy graphs `Shares.selfThree` of order
`e⁶` and the vertex graphs `Shares.vertexThree` of order `e⁷`. Without the graph that has one vertex
they are the first-order change of the 5 self-energy graphs `graphSelf` of order `e⁴`
(`selfThree_eq_varied`) and of the 11 vertex graphs `graphTwo` of order `e⁵`
(`vertexThree_eq_varied`), all with the counterterms `withLineShares D s σ`. The graph with one
vertex is the counterterm `σ` itself.

These identities hold for all `s` and `σ`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.ChainProof QED.GradedProof.VP2
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot
open QED.ChainPilot.Mixed (Ends)
open QED.ChainPilot.KS (Physical)
open QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop QED.PowerCounting
open QED.FourLoop.Shares
open Complex

namespace QED.FourLoop.Rows

/-! ### The shape does not depend on the numbering -/

section Relabel

variable {m N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

theorem sameCycle_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 m κ) (x y : Fin 1 ⊕ Wick.FermionVertex κ) :
    (relabelK π hκ C).1.1.SameCycle (extFK π hκ x) (extFK π hκ y) ↔ C.1.1.SameCycle x y := by
  have key : ∀ i : ℤ, ((relabelK π hκ C).1.1 ^ i) (extFK π hκ x) =
      extFK π hκ ((C.1.1 ^ i) x) := by
    intro i
    have e : (relabelK π hκ C).1.1 = (extFK π hκ).permCongrHom C.1.1 := rfl
    rw [e, ← map_zpow]
    simp [Equiv.permCongrHom]
  simp only [Equiv.Perm.SameCycle, key, (extFK π hκ).injective.eq_iff]

theorem next_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 m κ) (x : Fin 1 ⊕ Wick.FermionVertex κ) :
    (relabelK π hκ C).1.1 (extFK π hκ x) = extFK π hκ (C.1.1 x) := by
  have e : (relabelK π hκ C).1.1 = (extFK π hκ).permCongrHom C.1.1 := rfl
  rw [e]
  simp [Equiv.permCongrHom]

/-- The shape `HasSetC` does not depend on the numbering of the vertices. -/
theorem hasSetC_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    {C : Contraction 1 m κ} {g : Grading κ} (hC : HasSetC C g) :
    HasSetC (relabelK π hκ C) (gradMap π hκ g) := by
  have hsc := sameCycle_relabel π hκ C
  obtain ⟨hph, hD | hB | hS⟩ := hC
  · refine ⟨fun t ht => hph _ (by change κ (π.symm t.1) = _; rw [kind_symm_apply π hκ]; exact ht),
      ?_⟩
    obtain ⟨t₀, k0, hexh⟩ := hD
    refine Or.inl ⟨π t₀, by rw [hκ, k0], fun t => ?_⟩
    obtain ⟨t, rfl⟩ := π.surjective t
    rcases hexh t with rfl | ⟨v, rfl, hv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨fvMap π hκ v, rfl, (hsc (.inl 0) (.inr v)).2 hv⟩
  · refine ⟨fun t ht => hph _ (by change κ (π.symm t.1) = _; rw [kind_symm_apply π hκ]; exact ht),
      ?_⟩
    obtain ⟨u, w, ku, kw, huw, su, sw, hexh⟩ := hB
    refine Or.inr (Or.inl ⟨fvMap π hκ u, fvMap π hκ w, by rw [fvMap_val, hκ, ku],
      by rw [fvMap_val, hκ, kw], (fvMap π hκ).injective.ne huw,
      (next_relabel π hκ C (.inr u)).trans (by rw [su, extFK_inr]),
      (next_relabel π hκ C (.inr w)).trans (by rw [sw, extFK_inr]),
      fun t => ?_⟩)
    obtain ⟨t, rfl⟩ := π.surjective t
    simp only [fvMap_val, π.injective.eq_iff]
    rcases hexh t with h | h | ⟨v, rfl, hv⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨fvMap π hκ v, rfl, (hsc (.inl 0) (.inr v)).2 hv⟩)
  · refine ⟨fun t ht => hph _ (by change κ (π.symm t.1) = _; rw [kind_symm_apply π hκ]; exact ht),
      ?_⟩
    obtain ⟨hall, t₀, hg1, hu⟩ := hS
    refine Or.inr (Or.inr ⟨fun t => ?_, ctMap π hκ t₀, ?_, fun t => ?_⟩)
    · obtain ⟨t, rfl⟩ := π.surjective t
      obtain ⟨v, rfl, hv⟩ := hall t
      exact ⟨fvMap π hκ v, rfl, (hsc (.inl 0) (.inr v)).2 hv⟩
    · simp only [gradMap, Equiv.symm_apply_apply, hg1]
    · rw [← (ctMap π hκ).apply_symm_apply t, hu ((ctMap π hκ).symm t)]

end Relabel

/-- The rows of a table with the shape `HasSetC`. -/
def setCList {m K : ℕ} [Rooted 1 m] (T : Source.Table 1 m K) : Orbit.ListAt 1 m K :=
  sieve T fun e => decide (HasSetC e.rep e.grad)

theorem setC_selected {m K N : ℕ} [Rooted 1 m] {T : Source.Table 1 m K} (hT : T.Complete)
    {κ : Fin N → Wick.VertexKind} (C : Contraction 1 m κ) (g : Grading κ)
    (hg : gradedOrder κ g = K) :
    (IsOnePI C ∧ HasSetC C g) ↔ (setCList T).selected C g := by
  constructor
  · rintro ⟨hi, hc⟩
    obtain ⟨e, he, hs⟩ := List.mem_map.mp (hT C g hi hg).2
    obtain ⟨π, hκ, hC, hG⟩ := (identifies e.irreducible hi).mp hs
    have hs (t) : e.kinds (π.symm t) = _ := (hκ (π.symm t)).symm.trans (by rw [π.apply_symm_apply])
    have hb := hasSetC_relabel π.symm hs hc
    subst hC hG
    rw [relabel_back] at hb
    refine ⟨e.sample, List.mem_map_of_mem (List.mem_filter.mpr ⟨he, decide_eq_true ?_⟩), π, hκ, rfl,
      rfl⟩
    convert hb using 1
    funext t
    simp [gradMap, ctMap]
  · rintro ⟨r, hr, π, hκ, rfl, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    have hp := of_decide_eq_true (List.mem_filter.mp he).2
    exact ⟨(isOnePI_relabelK_iff _ _ _).mpr e.irreducible, hasSetC_relabel π hκ hp⟩

/-! ### The vertex -/

/-- The spots of the 56 vertex graphs. -/
def twoSpots : List (Spot graphTwo) :=
  spotsGamma3 ++ (spotsGamma4 ++ (spotsGamma5 ++ (spotsGamma6 ++ spotsGamma7)))

/-- A number for each spot. -/
def spotCode {n : ℕ} {G : Fin n → LineGraph} : Spot G → ℕ
  | .inl x => 1000 * x.1.val + 100 + 10 * x.2.1.val + x.2.2.val
  | .inr y => 1000 * y.1.val + y.2.1.val

theorem two_nodup : twoSpots.Nodup := by
  refine List.Nodup.of_map spotCode ?_
  decide +kernel

theorem card_spots {n : ℕ} (G : Fin n → LineGraph) :
    Fintype.card (Spot G) = (∑ i, (G i).c) * 3 + ∑ i, (G i).ctSites.card := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, Finset.sum_mul]
  rfl

theorem two_length : twoSpots.length = Fintype.card (Spot graphTwo) := by
  rw [card_spots, graph_count.2.1.1, graph_count.2.1.2]
  decide +kernel

/-- Every spot of `graphTwo` is a row of the vertex table. -/
theorem two_fits (s : Spot graphTwo) : ∃ (N : ℕ) (e : Source.Entry 1 1 7 N), Fits e s := by
  have h := complete_list two_nodup two_length s
  simp only [twoSpots, List.mem_append] at h
  rcases h with h | h | h | h | h
  · exact ⟨_, forall₂_exists fitsGamma3 h⟩
  · exact ⟨_, forall₂_exists fitsGamma4 h⟩
  · exact ⟨_, forall₂_exists fitsGamma5 h⟩
  · exact ⟨_, forall₂_exists fitsGamma6 h⟩
  · exact ⟨_, forall₂_exists fitsGamma7 h⟩

/-- No graph with fewer than three vertices has the shape. -/
theorem gamma_few : ∀ n : Fin 3, (Source.Gamma.rows n.val).filter (fun e =>
    decide (HasSetC e.rep e.grad)) = [] := by
  intro n
  refine List.filter_eq_nil_iff.mpr ?_
  revert n
  decide +kernel

variable {P : Params} {D U : Ct}

theorem withLineShares_uniform (h : Uniform (flavors P) D 2) (s σ : ℝ × ℝ × ℝ) :
    Uniform (flavors P) (withLineShares D s σ) 2 := by
  intro x j hj
  have := uniform_withLevel h s x j hj
  have h₂ : j ≠ 2 := hj.ne
  simpa [withLineShares, Graded.Counterterms.withLevel, h₂] using this

theorem withLineShares_photon (D : Ct) (s σ : ℝ × ℝ × ℝ) :
    (withLineShares D s σ).d₃ 0 = D.d₃ 0 := by
  simp [withLineShares, Graded.Counterterms.withLevel]

/-- The vertex graphs `IsSetC` of order `e⁷` are the first-order change of the 11 vertex graphs of
order `e⁵`. -/
theorem setC_eq_varied (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    (hU : Uniform (flavors P) U 2) (h₃ : U.d₃ 0 = D.d₃ 0) (p' p : Momentum) (t : Ends) :
    selectedPart P (flavors P) U 1 1 (fun C g => IsOnePI C ∧ ThreeLoop.IsSetC C g) 7
        (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => t.1) (fun _ => t.2.1)
        (fun _ => t.2.2) = ∑ i, (graphTwo i).varied P U U D p' p t := by
  refine (listed_formula (setCList Source.Gamma.table) _
    (fun C g hg => setC_selected Source.Gamma.complete C g hg) _ _ _ _ _ _ ?_ _ _ _).trans ?_
  · simp
  rw [← sum_spots h hd he h1 h₃ (fun i => (two_layout i).1.2.2.2) p' p t fun x => by
      obtain ⟨N, e, he'⟩ := two_fits (.inl x)
      exact he'.regular (by decide) h.toRegulated hU he p' p t,
    ← sum_list two_nodup two_length]
  have key (n : ℕ) (es : List (Source.Entry 1 1 7 n)) (ss : List (Spot graphTwo))
      (h : List.Forall₂ Fits es ss) :
      ((es.map Source.Entry.sample).map fun r => ((fermionSign r.rep : ℤ) : ℂ) *
        contractionValue P (flavors P) U r.rep r.grad (fun _ => p') (fun _ => p)
          (fun _ => p' - p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum =
      (ss.map fun s => s.value P U p' p t).sum := by
    rw [List.map_map]
    exact congrArg _ (forall₂_map h _ _ fun e s h => h.value P U p' p t)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, setCList, sieve, Source.Gamma.table]
  have z0 : (Source.Gamma.rows 0).filter (fun e => decide (HasSetC e.rep e.grad)) = [] :=
    gamma_few 0
  have z1 : (Source.Gamma.rows 1).filter (fun e => decide (HasSetC e.rep e.grad)) = [] :=
    gamma_few 1
  have z2 : (Source.Gamma.rows 2).filter (fun e => decide (HasSetC e.rep e.grad)) = [] :=
    gamma_few 2
  rw [z0, z1, z2, key 3 _ _ fitsGamma3, key 4 _ _ fitsGamma4,
    key 5 _ _ fitsGamma5, key 6 _ _ fitsGamma6, key 7 _ _ fitsGamma7]
  simp only [List.map_nil, List.sum_nil, zero_add, twoSpots, List.map_append, List.sum_append,
    add_assoc]

/-! ### The self-energy -/

/-- The spots of the 24 self-energy graphs. -/
def selfSpots : List (Spot graphSelf) :=
  spotsSigma2 ++ (spotsSigma3 ++ (spotsSigma4 ++ (spotsSigma5 ++ spotsSigma6)))

theorem self_nodup : selfSpots.Nodup := by
  refine List.Nodup.of_map spotCode ?_
  decide +kernel

theorem self_length : selfSpots.length = Fintype.card (Spot graphSelf) := by
  rw [card_spots, graph_count.2.2.1, graph_count.2.2.2]
  decide +kernel

/-- Every spot of `graphSelf` is a row of the self-energy table. -/
theorem self_fits (s : Spot graphSelf) :
    ∃ (N : ℕ) (e : Source.Entry 1 0 6 N), SelfFits e s := by
  have h := complete_list self_nodup self_length s
  simp only [selfSpots, List.mem_append] at h
  rcases h with h | h | h | h | h
  · exact ⟨_, forall₂_exists fitsSigma2 h⟩
  · exact ⟨_, forall₂_exists fitsSigma3 h⟩
  · exact ⟨_, forall₂_exists fitsSigma4 h⟩
  · exact ⟨_, forall₂_exists fitsSigma5 h⟩
  · exact ⟨_, forall₂_exists fitsSigma6 h⟩

theorem sigma_few : ∀ n : Fin 2, (Source.Sigma.rows n.val).filter (fun e =>
    decide (HasSetC e.rep e.grad)) = [] := by
  intro n
  refine List.filter_eq_nil_iff.mpr ?_
  revert n
  decide +kernel

/-- The self-energy graphs `IsSetCSelfEnergy` of order `e⁶` are the first-order change of the 5
self-energy graphs of order `e⁴`. -/
theorem setCSelf_eq_varied (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    (hU : Uniform (flavors P) U 2) (h₃ : U.d₃ 0 = D.d₃ 0) (p : Momentum) (t : Ends) :
    selectedPart P (flavors P) U 1 0 (fun C g => IsOnePI C ∧ IsSetCSelfEnergy C g) 6
        ![p] ![p] ![] (fun _ => t.1) (fun _ => t.2.1) ![] =
      ∑ i, (graphSelf i).varied P U U D p p t := by
  refine (listed_formula (setCList Source.Sigma.table) _
    (fun C g hg => setC_selected Source.Sigma.complete C g hg) _ _ _ _ _ _ ?_ _ _ _).trans ?_
  · simp
  rw [← sum_spots h hd he h1 h₃ (fun i => (self_layout i).1.2.2.2) p p t fun x => by
      obtain ⟨N, e, he'⟩ := self_fits (.inl x)
      exact he'.regular (by decide) h.toRegulated hU he p t,
    ← sum_list self_nodup self_length]
  have key (n : ℕ) (es : List (Source.Entry 1 0 6 n)) (ss : List (Spot graphSelf))
      (h : List.Forall₂ SelfFits es ss) :
      ((es.map Source.Entry.sample).map fun r => ((fermionSign r.rep : ℤ) : ℂ) *
        contractionValue P (flavors P) U r.rep r.grad ![p] ![p] ![] (fun _ => t.1)
          (fun _ => t.2.1) ![]).sum = (ss.map fun s => s.value P U p p t).sum := by
    rw [List.map_map]
    exact congrArg _ (forall₂_map h _ _ fun e s h => h.value P U p t)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, setCList, sieve, Source.Sigma.table]
  have z0 : (Source.Sigma.rows 0).filter (fun e => decide (HasSetC e.rep e.grad)) = [] :=
    sigma_few 0
  have z1 : (Source.Sigma.rows 1).filter (fun e => decide (HasSetC e.rep e.grad)) = [] :=
    sigma_few 1
  rw [z0, z1, key 2 _ _ fitsSigma2, key 3 _ _ fitsSigma3, key 4 _ _ fitsSigma4,
    key 5 _ _ fitsSigma5, key 6 _ _ fitsSigma6]
  simp only [List.map_nil, List.sum_nil, zero_add, selfSpots, List.map_append, List.sum_append,
    add_assoc]

/-! ### The graph with one vertex -/

section Tree

open QED.Numerical.Level

variable {F : Type} [Fintype F] [DecidableEq F]

/-- The irreducible graphs with one vertex. -/
abbrev OneVertex (na : ℕ) : Shares.Selection 1 na := fun {N _} C _ => IsOnePI C ∧ N = 1

theorem oneVertex_proper (na : ℕ) : Proper (OneVertex na) :=
  ⟨fun _ _ h => h.1, fun _ _ h hn => ⟨h, hn⟩⟩

/-- At order `6` or `7` the counterterm of a graph with one vertex has level `2`. -/
theorem oneVertex_level {κ : Fin 1 → Wick.VertexKind} {g : Grading κ} {j : ℕ} (hj : j ≤ 1)
    (hg : gradedOrder κ g = 6 + j) : ∃ t, g t = 2 := by
  have hu : ∀ s t : Graded.CtVertex κ, s = t := fun s t => Subtype.ext (Subsingleton.elim _ _)
  have ho : gradedOrder κ g = (κ 0).order + ∑ t, 2 * g t := by
    unfold gradedOrder
    rw [Fin.sum_univ_one]
  by_cases h : κ 0 = .gauge
  · have : IsEmpty (Graded.CtVertex κ) := ⟨fun t => t.2 (by rw [Subsingleton.elim t.1 0]; exact h)⟩
    rw [ho, h, Fintype.sum_empty] at hg
    simp [Wick.VertexKind.order] at hg
    omega
  · let t : Graded.CtVertex κ := ⟨0, h⟩
    rw [ho, Fintype.sum_eq_single t fun s hs => absurd (hu s t) hs] at hg
    refine ⟨t, ?_⟩
    cases hk : κ 0 <;> simp [hk, Wick.VertexKind.order] at hg h <;> omega

omit [Fintype F] [DecidableEq F] in
/-- A member of a filtered set has the property, for every choice of the decision procedure. -/
theorem of_filter {A : Type} {q : A → Prop} {i : DecidablePred q} {S : Finset A} {x : A}
    (h : x ∈ @Finset.filter A q i S) : q x := (Finset.mem_filter.mp h).2

theorem oneVertex_cleared {na j : ℕ} (hj : j ≤ 1) (P : Params) (Φ : Lepton.Flavors F)
    (E : Counterterms F) (po pi : Fin 1 → Fin 4 → ℝ) (q : Fin na → Fin 4 → ℝ)
    (a b : Fin 1 → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P Φ (cleared E 2) 1 na (OneVertex na) (6 + j) po pi q a b μ = 0 := by
  unfold selectedPart
  refine Finset.sum_eq_zero fun N _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun κ _ =>
    Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun C hC => ?_)
  obtain ⟨-, rfl⟩ := of_filter hC
  obtain ⟨t, ht⟩ := oneVertex_level hj (Finset.mem_filter.mp hg).2
  have h := Source.at_cleared P Φ E C g t po pi q a b μ
  rw [ht] at h
  rw [h, mul_zero]

/-- A selection without the graph with one vertex, and this graph. -/
theorem selected_or {na K : ℕ} (S : Shares.Selection 1 na)
    (hS : ∀ {κ : Fin 1 → Wick.VertexKind} (C : Contraction 1 na κ) (g : Grading κ),
      gradedOrder κ g = K → IsOnePI C → ¬ S C g)
    (P : Params) (Φ : Lepton.Flavors F) (E : Counterterms F) (po pi : Fin 1 → Fin 4 → ℝ)
    (q : Fin na → Fin 4 → ℝ) (a b : Fin 1 → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P Φ E 1 na (fun {N _} C g => IsOnePI C ∧ (S C g ∨ N = 1)) K po pi q a b μ =
      selectedPart P Φ E 1 na (fun C g => IsOnePI C ∧ S C g) K po pi q a b μ +
        selectedPart P Φ E 1 na (OneVertex na) K po pi q a b μ := by
  classical
  simp only [selectedPart, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_)
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, and_or_left]
  · refine Finset.disjoint_left.mpr fun C h h' => ?_
    obtain ⟨hi, hc⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨-, rfl⟩ := (Finset.mem_filter.mp h').2
    exact hS C g (Finset.mem_filter.mp hg).2 hi hc

omit [Fintype F] [DecidableEq F] in
/-- Clearing the level `2` keeps the lower levels. -/
theorem agree_cleared (E : Counterterms F) : Agree E (cleared E 2) 2 :=
  ⟨fun f k hk => ⟨((below E 2 0).1 f k hk).1.symm, ((below E 2 0).1 f k hk).2.1.symm,
    ((below E 2 0).1 f k hk).2.2.symm⟩, fun k hk => ((below E 2 0).2 k hk).symm⟩

/-- The vertex graph with one vertex. -/
theorem oneVertex_vertex (P : Params) (Φ : Lepton.Flavors F) (E : Counterterms F)
    (p' p : Fin 4 → ℝ) (μ α β : Fin 4) :
    (1 / I) * selectedPart P Φ E 1 1 (OneVertex 1) 7 (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ) =
      ((P.e ^ 7 * E.d₁ Φ.openLine 2 : ℝ) : ℂ) * Dirac.gamma μ α β := by
  have h0 := congrFun (congrFun (vertex_add (k := 1) P Φ E (cleared E 2) (agree_cleared E)
    Φ.openLine p' p μ) α) β
  have h1 := difference (oneVertex_proper 1) (j := 1) le_rfl trees_vertex P Φ (agree_cleared E)
    (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)
  have h2 := oneVertex_cleared (na := 1) (j := 1) le_rfl P Φ E (fun _ => p') (fun _ => p)
    (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)
  have h3 : (cleared E 2).d₁ Φ.openLine 2 = 0 := by
    simp [cleared, replaceAt, Counterterms.withLevel]
  simp only [vertexPart, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.reduceAdd, Nat.reduceMul, h2, h3, sub_zero] at h0 h1 ⊢
  linear_combination h0 + (1 / I) * h1

/-- The self-energy graph with one vertex. -/
theorem oneVertex_self (P : Params) (Φ : Lepton.Flavors F) (E : Counterterms F)
    (p : Fin 4 → ℝ) (α β : Fin 4) :
    (1 / I) * selectedPart P Φ E 1 0 (OneVertex 0) 6 ![p] ![p] ![] ![α] ![β] ![] =
      -(((P.e ^ 6 * E.d₂ Φ.openLine 2 : ℝ) : ℂ) * Dirac.slash p α β +
        ((P.e ^ 6 * E.dm Φ.openLine 2 * Φ.mass Φ.openLine : ℝ) : ℂ) *
          (1 : Matrix (Fin 4) (Fin 4) ℂ) α β) := by
  have h0 := self_plus (k := 1) P Φ E (cleared E 2) (agree_cleared E) Φ.openLine p α β
  have h1 := difference (oneVertex_proper 0) (j := 0) (by decide) trees_self P Φ (agree_cleared E)
    ![p] ![p] ![] ![α] ![β] ![]
  have h2 := oneVertex_cleared (na := 0) (j := 0) (by decide) P Φ E ![p] ![p] ![] ![α] ![β] ![]
  have h3 : (cleared E 2).d₂ Φ.openLine 2 = 0 := by
    simp [cleared, replaceAt, Counterterms.withLevel]
  have h4 : (cleared E 2).dm Φ.openLine 2 = 0 := by
    simp [cleared, replaceAt, Counterterms.withLevel]
  simp only [fermionTree, selfEnergyPart, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Nat.reduceAdd, Nat.reduceMul, h2, h3, h4, mul_zero, zero_mul,
    ofReal_zero, add_zero, sub_zero] at h0 h1 ⊢
  linear_combination h0 + (1 / I) * h1

end Tree

/-! ### The two amplitudes of the shares -/

theorem gamma_one {κ : Fin 1 → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ)
    (hg : gradedOrder κ g = 7) (hi : IsOnePI C) : ¬ ThreeLoop.IsSetC C g := by
  intro h
  obtain ⟨r, hr, -⟩ := (setC_selected Source.Gamma.complete C g hg).mp ⟨hi, h⟩
  obtain ⟨e, he, -⟩ := List.mem_map.mp hr
  exact absurd ((gamma_few 1) ▸ he) List.not_mem_nil

theorem sigma_one {κ : Fin 1 → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Grading κ)
    (hg : gradedOrder κ g = 6) (hi : IsOnePI C) : ¬ IsSetCSelfEnergy C g := by
  intro h
  obtain ⟨r, hr, -⟩ := (setC_selected Source.Sigma.complete C g hg).mp ⟨hi, h⟩
  obtain ⟨e, he, -⟩ := List.mem_map.mp hr
  exact absurd ((sigma_few 1) ▸ he) List.not_mem_nil

/-- **The vertex that fixes the level-two share**, at finite regulators and for `0 < ε ≤ 1`: the
counterterm `σ` and the first-order change of the 11 vertex graphs of order `e⁵`. -/
theorem vertexThree_eq_varied (h : Physical P) (hd : lower P D) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1)
    (s σ : ℝ × ℝ × ℝ) (p' p : Momentum) (μ α β : Fin 4) :
    familyVertex { P with ε } (flavors P) (withLineShares D s σ) vertexThree 7 p' p μ α β =
      ((P.e ^ 7 * σ.1 : ℝ) : ℂ) * Dirac.gamma μ α β +
        (1 / I) * ∑ i, (graphTwo i).varied { P with ε } (withLineShares D s σ)
          (withLineShares D s σ) D p' p (α, β, μ) := by
  have h' : Physical { P with ε } :=
    ⟨⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩, h.hL, h.ht⟩
  have hd' : lower { P with ε } D := hd
  have e₁ := setC_eq_varied h' hd' he h1 (withLineShares_uniform (uniform hd' _) s σ)
    (withLineShares_photon D s σ) p' p (α, β, μ)
  have e₂ := oneVertex_vertex { P with ε } (flavors P) (withLineShares D s σ) p' p μ α β
  have e₃ : (withLineShares D s σ).d₁ (flavors P).openLine 2 = σ.1 := by
    simp [withLineShares, Counterterms.withLevel]
  rw [e₃] at e₂
  unfold familyVertex
  rw [Matrix.of_apply, selected_or (fun C g => ThreeLoop.IsSetC C g) gamma_one, mul_add,
    add_comm]
  exact congrArg₂ (· + ·) e₂ (congrArg _ e₁)

/-- **The self-energy that fixes the level-two share**, at finite regulators and for `0 < ε ≤ 1`:
the counterterm `σ` and the first-order change of the 5 self-energy graphs of order `e⁴`. -/
theorem selfThree_eq_varied (h : Physical P) (hd : lower P D) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1)
    (s σ : ℝ × ℝ × ℝ) (p : Momentum) (α β : Fin 4) :
    selfEnergySelPart { P with ε } (flavors P) (withLineShares D s σ) selfThree
        (flavors P).openLine 3 p α β =
      -(((P.e ^ 6 * σ.2.1 : ℝ) : ℂ) * Dirac.slash p α β +
        ((P.e ^ 6 * σ.2.2 * P.m : ℝ) : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β) +
        (1 / I) * ∑ i, (graphSelf i).varied { P with ε } (withLineShares D s σ)
          (withLineShares D s σ) D p p (α, β, 0) := by
  have h' : Physical { P with ε } :=
    ⟨⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩, h.hL, h.ht⟩
  have hd' : lower { P with ε } D := hd
  have e₁ := setCSelf_eq_varied h' hd' he h1 (withLineShares_uniform (uniform hd' _) s σ)
    (withLineShares_photon D s σ) p (α, β, 0)
  have e₂ := oneVertex_self { P with ε } (flavors P) (withLineShares D s σ) p α β
  have e₃ : (withLineShares D s σ).d₂ (flavors P).openLine 2 = σ.2.1 ∧
      (withLineShares D s σ).dm (flavors P).openLine 2 = σ.2.2 := by
    simp [withLineShares, Counterterms.withLevel]
  rw [e₃.1, e₃.2] at e₂
  unfold selfEnergySelPart
  rw [Matrix.of_apply, selected_or (fun C g => IsSetCSelfEnergy C g) sigma_one, mul_add, add_comm]
  have v (x : Fin 4) : (![x] : Fin 1 → Fin 4) = fun _ => x := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  refine congrArg₂ (· + ·) e₂ (congrArg _ ?_)
  rw [v α, v β]
  exact e₁

end QED.FourLoop.Rows

end
