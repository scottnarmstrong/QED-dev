/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Functions
public import QED.FourLoop.LoopA.Relations
public import QED.FourLoop.LoopB.ConvStored
public import QED.FourLoop.LoopB.Passage
public import QED.FourLoop.LoopB.NumberJoin

/-!
# Convergent labels of the two families

* `convLab`: the test of the convergence of a label at `d = 4`, by power counting;
* `LeafGood`, `CvSet.All`: patterns of convergent labels, and tables of them, as in
  `QED.FourLoop.LoopB`, with `CvSet.All.convLab`: a label which passes the test of a table
    converges;
* `stored_of_test`, `stored_of_table`: the tests of the stored lists of monomials;
* `analyticOnNhd_labVal`, `tendsto_lab`, `tendsto_deriv_lab`: the limit `labVal T κ` of a convergent
  label is analytic in `T > 0`, and the derivative of the label converges to its derivative.
-/

@[expose] public section

namespace QED.FourLoop.LoopA.Families

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage
  QED.FourLoop.LoopB.NumberB
open Filter Topology Asymptotics Set
open QED.Algebra.RowCert (sideVal)
open QED.Algebra.CompactCert (force force_eq rec_eq)
open QED.DimReg.GaussCert (CvAux CvLeaf numsL smallC basesOk multis)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour toFour_dims irr_of_dims)

/-- **The test of the convergence of a label** at `d = 4`: the family exists, and the power counting
holds for all sets of lines. -/
def convLab (κ : Nat) : Bool :=
  Nat.blt (κ / 16 ^ 14) 2 && prob.packConv 14 baseTable κ

theorem convLab_spec {κ : ℕ} (h : convLab κ = true) :
    κ / 16 ^ 14 < 2 ∧ prob.packConv 14 baseTable κ = true := by
  rw [convLab, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, h.2⟩

/-- A label that passes the test is bounded near `d = 4`. -/
theorem isBigO_convLab {L : ℕ} (h : convLab L = true) {x₀ : ℝ} (h0 : 0 < x₀) :
    (fun p : ℝ × ℝ => lab p.1 p.2 L) =O[toFour ×ˢ 𝓝 x₀]
      fun p => (((p.1 : ℂ) - 4))⁻¹ ^ 0 := by
  obtain ⟨h1, h2⟩ := convLab_spec h
  simp only [pow_zero]
  exact (ext_conv h1 h2 (l := toFour) nhdsWithin_le_nhds
    (toFour_dims.mono fun d hd => irr_of_dims hd) h0).isBigO_one nhdsWithin_le_nhds

/-! ### Patterns -/

/-- **The test of the numbers of a pattern**, with the data `a` for the program. -/
noncomputable def leafOk (a : CvAux) (l : CvLeaf) : Bool :=
  Nat.blt (l.base / 16 ^ 14) 2 && prob.leafRun 14 baseTable a l

/-- The numbers of a pattern belong to its base label, and the family exists. -/
def LeafGood (l : CvLeaf) : Prop :=
  Nat.blt (l.base / 16 ^ 14) 2 = true ∧ prob.CvOk 14 baseTable l

theorem LeafGood.of_run (a : CvAux) {l : CvLeaf} (h : leafOk a l = true) : LeafGood l := by
  rw [leafOk, Bool.and_eq_true] at h
  exact ⟨h.1, .of_run h.2⟩

/-- All numbers in the tree belong to their base labels. -/
def CvSet.All : CvSet → Prop
  | .nil => True
  | .node s l t => CvSet.All s ∧ LeafGood l ∧ CvSet.All t

theorem CvSet.All.node {s t : CvSet} {l : CvLeaf} (hs : CvSet.All s) (hl : LeafGood l) (ht :
    CvSet.All t) :
    CvSet.All (CvSet.node s l t) := ⟨hs, hl, ht⟩

/-- A label which passes the test of its pattern converges by power counting. -/
theorem convLab_of_leaf {l : CvLeaf} {κ : ℕ} (hl : LeafGood l) (h : l.ok κ = true) :
    convLab κ = true := by
  obtain ⟨h1, h2⟩ := hl.2.sound h
  rw [convLab, h1, hl.1, h2]
  rfl

theorem CvSet.All.of_look {q κ : ℕ} : ∀ {S : CvSet}, CvSet.All S → S.look q κ = true →
    convLab κ = true
  | .nil, _, h => absurd h Bool.false_ne_true
  | .node s l t, hS, h => by
    have h' : (cif Nat.beq q l.base then l.ok κ else cif Nat.blt q l.base then s.look q κ else
      t.look q κ) = true := h
    rw [rec_eq, rec_eq] at h'
    clear h
    split_ifs at h' with h1 h2
    · exact convLab_of_leaf hS.2.1 h'
    · exact of_look hS.1 h'
    · exact of_look hS.2.2 h'

/-- **A label which passes the test passes `convLab`.** -/
theorem CvSet.All.convLab {S : CvSet} (hS : CvSet.All S) (κ : ℕ) (h : S.has κ = true) :
    convLab κ = true :=
  hS.of_look ((force_eq (baseLabel κ) fun q => S.look q κ).symm.trans h)

/-! ### Stored lists -/

/-- **The test of the numbers of a pattern** with the family `k`, the numerators `z`, the stored
list `M`, and the set `p` of its lines. -/
noncomputable def leafSwap (k : ℕ) (z : List ℕ) (M : List (ℕ × ℕ × List (List (List ℕ)))) (p : ℕ)
    (l : CvLeaf) : Bool :=
  Nat.beq (l.base / 16 ^ 14) k && Nat.blt k 2 && decide (numsL 14 l.base = z) &&
    prob.leafSwap 14 baseTable M p l

/-- **The test of a stored list.** -/
def listOk (k : ℕ) (z : List ℕ) (M : List (ℕ × ℕ × List (List (List ℕ)))) : Bool :=
  decide (prob.fullC k z = M) && smallC M && basesOk 14 (baseTable k)

theorem stored_of_test {k : ℕ} {z : List ℕ} {M : List (ℕ × ℕ × List (List (List ℕ)))}
    (h : listOk k z M = true) : prob.Stored 14 baseTable k z M := .of_test h

/-- **The test of the tables of minors** of the family `k`. -/
def minorsOk (k : ℕ) (F : List (List ℕ × List ℤ))
    (T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))) : Bool :=
  let S := prob.sec k
  ((List.range S.N).all fun i => decide ((S.var i).u = (S.var i).v)) &&
    decide (((multis (List.range S.N) 3).map fun q => (q, S.cofW 3 q)) = F) &&
      decide (((multis (List.range S.N) 4).map fun q => (q, S.cofW 4 q, S.cofs 3 [] q)) = T)

theorem table_of_test {k : ℕ} {F : List (List ℕ × List ℤ)}
    {T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))} (h : minorsOk k F T = true) :
    (prob.sec k).Table 3 F T := .of_test h

/-- **The test of a stored list for one numerator** with the tables of minors. -/
def oneOk (k a : ℕ) (F : List (List ℕ × List ℤ))
    (T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ)))
    (M : List (ℕ × ℕ × List (List (List ℕ)))) : Bool :=
  let S := prob.sec k
  decide ([(1, 11, [(F.filter fun r => S.relF 3 a r.2).map Prod.fst]),
      (1, 10, [(T.filter fun r => S.relT 3 a r.2.1 r.2.2).map Prod.fst])] = M) && smallC M &&
    basesOk 14 (baseTable k)

theorem stored_of_table {k a : ℕ} {F : List (List ℕ × List ℤ)}
    {T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))}
    {M : List (ℕ × ℕ × List (List (List ℕ)))} (hT : (prob.sec k).Table 3 F T)
    (h : oneOk k a F T M = true) : prob.Stored 14 baseTable k [a] M := .of_table rfl hT h

theorem LeafGood.of_swap {k : ℕ} {z : List ℕ} {M : List (ℕ × ℕ × List (List (List ℕ)))}
    (hM : prob.Stored 14 baseTable k z M) {p : ℕ} {l : CvLeaf}
    (h : leafSwap k z M p l = true) : LeafGood l := by
  rw [leafSwap, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  subst h1 h3
  exact ⟨h2, .of_swap hM h4⟩

/-! ### The limit -/

variable {κ : ℕ}

/-- The real parts of functions which converge locally uniformly in `T`, with their derivatives. -/
theorem limit_re {l : Filter ℝ} [l.NeBot] {F : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hg : AnalyticOnNhd ℝ g (Ioi 0))
    (h : ∀ T : ℝ, 0 < T → Tendsto (fun x : ℝ × ℝ => F x.1 x.2) (l ×ˢ 𝓝 T) (𝓝 (g T)) ∧
      Tendsto (fun x : ℝ × ℝ => deriv (F x.1) x.2) (l ×ˢ 𝓝 T) (𝓝 (deriv g T))) :
    AnalyticOnNhd ℝ (fun T => limUnder l fun d => (F d T).re) (Ioi 0) ∧
    ∀ T : ℝ, 0 < T →
      Tendsto (fun d => (F d T).re) l (𝓝 (limUnder l fun d => (F d T).re)) ∧
      Tendsto (fun d => (deriv (F d) T).re) l
        (𝓝 (deriv (fun t => limUnder l fun d => (F d t).re) T)) := by
  have slice (T : ℝ) : Tendsto (fun d : ℝ => (d, T)) l (l ×ˢ 𝓝 T) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h4 (T : ℝ) (hT : 0 < T) : Tendsto (fun d => (F d T).re) l (𝓝 (g T).re) :=
    (Complex.continuous_re.tendsto _).comp ((h T hT).1.comp (slice T))
  have h5 : EqOn (fun T => limUnder l fun d => (F d T).re) (fun T => (g T).re) (Ioi 0) :=
    fun T hT => (h4 T hT).limUnder_eq
  have h6 : AnalyticOnNhd ℝ (fun T => (g T).re) (Ioi 0) := fun T hT =>
    (Complex.reCLM.analyticAt _).comp (hg T hT)
  refine ⟨h6.congr isOpen_Ioi h5.symm, fun T hT => ⟨tendsto_nhds_limUnder ⟨_, h4 T hT⟩, ?_⟩⟩
  have h7 : deriv (fun t => limUnder l fun d => (F d t).re) T = (deriv g T).re := by
    rw [(h5.eventuallyEq_of_mem (Ioi_mem_nhds hT)).deriv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt T
      (hg T hT).differentiableAt.hasDerivAt).deriv
  rw [h7]
  exact (Complex.continuous_re.tendsto _).comp ((h T hT).2.comp (slice T))

/-- The limit of a convergent label, its analyticity, and the limit of the derivative. -/
theorem limit_lab (h : convLab κ = true) : AnalyticOnNhd ℝ (fun T => labVal T κ) (Ioi 0) ∧
    ∀ T : ℝ, 0 < T → Tendsto (fun d => (lab d T κ).re) toFour (𝓝 (labVal T κ)) ∧
      Tendsto (fun d => (deriv (fun t => lab d t κ) T).re) toFour
        (𝓝 (deriv (fun t => labVal t κ) T)) := by
  obtain ⟨h1, h2⟩ := convLab_spec h
  obtain ⟨g, hg, h3⟩ := limit_conv h1 h2 (l := toFour) nhdsWithin_le_nhds
    (toFour_dims.mono fun d hd => irr_of_dims hd)
  exact limit_re (F := fun d t => lab d t κ) hg h3

theorem analyticOnNhd_labVal (h : convLab κ = true) :
    AnalyticOnNhd ℝ (fun T => labVal T κ) (Ioi 0) := (limit_lab h).1

theorem tendsto_lab (h : convLab κ = true) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun d => (lab d T κ).re) toFour (𝓝 (labVal T κ)) := ((limit_lab h).2 T hT).1

theorem tendsto_deriv_lab (h : convLab κ = true) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun d => (deriv (fun t => lab d t κ) T).re) toFour
      (𝓝 (deriv (fun t => labVal t κ) T)) := ((limit_lab h).2 T hT).2

/-- **The derivative of a label as a combination of labels** converges to the derivative of its
limit. -/
theorem tendsto_slope (h : convLab κ = true) (hs : seedsOk (one κ) = true) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun d : ℝ => (sideVal (lab d T) T ((d : ℂ) - 4) (slopeSide (one κ))).re) toFour
      (𝓝 (deriv (fun t => labVal t κ) T)) := by
  refine (tendsto_deriv_lab h hT).congr' ?_
  filter_upwards [toFour_dims] with d hd
  have h1 := hasDerivAt_sideVal (irr_of_dims hd) (zero_lt_four.trans hd.1) hT ((d : ℂ) - 4) hs
  simp only [sideVal_one] at h1
  exact congrArg Complex.re h1.deriv

end QED.FourLoop.LoopA.Families

end
