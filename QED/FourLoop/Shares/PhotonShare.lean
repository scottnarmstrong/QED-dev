/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Shares.LightReadings
public import QED.FourLoop.Shares.PhotonRows
public import QED.FourLoop.Shares.PortionB
public import QED.FourLoop.Shares.Conditions
public import QED.FourLoop.Statement.LevelTrees
public import QED.FourLoop.PowerCounting.OriginProof
public import QED.FourLoop.Roster.FeedReadings
public import QED.GradedProof.VP2Weights

/-!
# The counterterm share of the dressed vacuum polarization exists and is unique

At admissible regulators and for counterterms renormalized through order `e⁴`, there is exactly one
pair `((d₁, d₂, d_m), d₃)` with `IsDressedVPShareOnShell`. The electron part is that of group II(b).
For the photon part:
* the nine graphs of the dressed polarization have a prescription limit that vanishes at zero
  momentum in a transverse direction, so on the light cone it is a real multiple of `k^μ k^ν`;
* the four loops with a level-`1` electron counterterm are the loops with a level-`0` counterterm of
  the fourth-order vacuum polarization, whose light-cone limits are known;
* the level-`2` photon counterterm adds `e⁶ d₃ k^μ k^ν`.
-/

@[expose] public section
namespace QED.FourLoop.Shares
noncomputable section
open MeasureTheory Filter Topology Complex
open QED.Graded QED.GradedProof QED.GradedProof.GEx2 QED.GradedProof.VP2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.TwoLoop.Relabel QED.ChainProof.SetCLink
open QED.Numerical.Level QED.OrderNine QED.PowerCounting QED.PowerCounting.Plane
open QED.OrderNine.Campaign.Source QED.ChainPilot.KS
open QED.ChainPilot.Marked.Coil.Panel (Solitary.portion)
open scoped QED.TwoLoop.Enumeration QED.OrderNine.Campaign

/-- The dressed fourth-order vacuum polarization. -/
abbrev DressedSel : Selection 0 2 := fun C g => IsOnePI C ∧ IsDressedPolarization C g

/-- The insertions, among them the level-`2` photon counterterm. -/
abbrev InsertionSel : Selection 0 2 := fun C g => IsOnePI C ∧ IsPolarizationInsertion C g

/-- All graphs of the photon condition. -/
abbrev PhotonSel : Selection 0 2 := fun C g =>
  IsOnePI C ∧ (IsDressedPolarization C g ∨ IsPolarizationInsertion C g)

variable {P : Params} {D E : Ct}

/-! ### The rows -/

def dressedRows : ∀ N, List (Entry 0 2 6 N)
  | 5 => [itemP013, itemP015, itemP027, itemP028, itemP032, itemP033]
  | 6 => [itemP043, itemP054, itemP059]
  | _ => []

def insertionRows : ∀ N, List (Entry 0 2 6 N)
  | 1 => [itemP064, itemP063]
  | 2 => [itemP008, itemP012]
  | 3 => [itemP002, itemP006]
  | _ => []

theorem dressed_rows (n : ℕ) (hn : n < 7) :
    graded Pi.table (fun C g => IsDressedPolarization C g) n = dressedRows n := by
  interval_cases n
  · rfl
  · have h : ((Pi.table.rows 1).map fun e => decide (IsDressedPolarization e.rep e.grad)) =
        [false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 2).map fun e => decide (IsDressedPolarization e.rep e.grad)) =
        [false, false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 3).map fun e => decide (IsDressedPolarization e.rep e.grad)) =
        [false, false, false, false, false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 4).map fun e => decide (IsDressedPolarization e.rep e.grad)) =
        [false, false, false, false, false, false, false, false, false, false, false, false, false,
        false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 5).map fun e => decide (IsDressedPolarization e.rep e.grad)) =
        [false, true, false, true, false, false, false, false, false, true, true, false, false,
        true, true, false, false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 6).map fun e => decide (IsDressedPolarization e.rep e.grad)) =
        [false, true, false, false, false, false, false, false, false, false, false, false, false,
        true, false, false, false, false, true, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl

theorem insertion_rows (n : ℕ) (hn : n < 7) :
    graded Pi.table (fun C g => IsPolarizationInsertion C g) n = insertionRows n := by
  interval_cases n
  · rfl
  · have h : ((Pi.table.rows 1).map fun e => decide (IsPolarizationInsertion e.rep e.grad)) =
        [true, true] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 2).map fun e => decide (IsPolarizationInsertion e.rep e.grad)) =
        [true, false, true] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 3).map fun e => decide (IsPolarizationInsertion e.rep e.grad)) =
        [true, false, false, true, false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 4).map fun e => decide (IsPolarizationInsertion e.rep e.grad)) =
        [false, false, false, false, false, false, false, false, false, false, false, false, false,
        false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 5).map fun e => decide (IsPolarizationInsertion e.rep e.grad)) =
        [false, false, false, false, false, false, false, false, false, false, false, false, false,
        false, false, false, false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl
  · have h : ((Pi.table.rows 6).map fun e => decide (IsPolarizationInsertion e.rep e.grad)) =
        [false, false, false, false, false, false, false, false, false, false, false, false, false,
        false, false, false, false, false, false, false] := by
      decide +kernel
    rw [graded,pick_eq,h]
    rfl

/-- The signed value of a row with external photons `k` and `-k`. -/
def lightRow (P : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) {N : ℕ} (e : Entry 0 2 6 N) : ℂ :=
  ((fermionSign e.rep : ℤ) : ℂ) *
    contractionValue P (flavors P) D e.rep e.grad ![] ![] ![k,-k] ![] ![] ![μ,ν]

theorem dressed_sum (P : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    selectedPart P (flavors P) D 0 2 DressedSel 6 ![] ![] ![k,-k] ![] ![] ![μ,ν] =
      ∑ N ∈ Finset.range 7, ((dressedRows N).map (lightRow P D k μ ν)).sum := by
  refine (graded_formula Pi.table
    (fun C g => IsDressedPolarization C g)
    QED.OrderNine.Campaign.Source.Pi.complete (fun π h C g => dressed_relabel π h C g)
    P (flavors P) D ![] ![] ![k,-k] (by simp) ![] ![] ![μ,ν]).trans ?_
  exact Finset.sum_congr rfl fun N hN => by
    rw [dressed_rows N (Finset.mem_range.mp hN)]; rfl

theorem insertion_sum (P : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    selectedPart P (flavors P) D 0 2 InsertionSel 6 ![] ![] ![k,-k] ![] ![] ![μ,ν] =
      ∑ N ∈ Finset.range 7, ((insertionRows N).map (lightRow P D k μ ν)).sum := by
  refine (graded_formula Pi.table
    (fun C g => IsPolarizationInsertion C g)
    QED.OrderNine.Campaign.Source.Pi.complete (fun π h C g => insertion_relabel π h C g)
    P (flavors P) D ![] ![] ![k,-k] (by simp) ![] ![] ![μ,ν]).trans ?_
  exact Finset.sum_congr rfl fun N hN => by
    rw [insertion_rows N (Finset.mem_range.mp hN)]; rfl

/-! ### The dressed polarization vanishes at the origin -/

/-- The nine rows, in the three groups whose sums vanish at zero momentum. -/
def dressedList : List Polarization.Input :=
  Polarization.Book.rows_contact0 ++ Polarization.Book.rows_contact1 ++
    Polarization.Book.rows_double

theorem dressed_list (P : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    selectedPart P (flavors P) D 0 2 DressedSel 6 ![] ![] ![k,-k] ![] ![] ![μ,ν] =
      (dressedList.map fun r => lightRow P D k μ ν r.2).sum := by
  rw [dressed_sum]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,dressedRows,dressedList,
    Polarization.Book.rows_contact0,Polarization.Book.rows_contact1,
    Polarization.Book.rows_double,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.cons_append,List.nil_append]
  ring

theorem dressed_level : ∀ r ∈ dressedList, ∀ t : CtVertex r.2.kinds, r.2.grad t < 1 := by
  simp only [dressedList,Polarization.Book.rows_contact0,Polarization.Book.rows_contact1,
    Polarization.Book.rows_double,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,false_imp_iff,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The dressed polarization has only counterterms of level `0`. -/
theorem dressed_congr (h : Agree E D 1) (P : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) E DressedSel 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) D DressedSel 3 k μ ν := by
  have hl : (dressedList.map fun r => lightRow P E k μ ν r.2) =
      dressedList.map fun r => lightRow P D k μ ν r.2 := by
    refine List.map_congr_left fun r hr => ?_
    unfold lightRow
    rw [row_low P (flavors P) E D r.2.rep ![] ![] ![k,-k] ![] ![] ![μ,ν] h r.2.grad
      (dressed_level r hr)]
  have he := (dressed_list P E k μ ν).trans
    ((congrArg List.sum hl).trans (dressed_list P D k μ ν).symm)
  exact congrArg (fun z => (1/I) * z) he

theorem list_tendsto (hp : Regulated P) (hd : lower P D) (L : List Polarization.Input) :
    Tendsto (fun ε => (L.map fun r => lightRow {P with ε} (cleared D 2) 0 2 2 r.2).sum)
      (𝓝[>] 0) (𝓝 (Polarization.bill P D L)) := by
  refine tendsto_list _ _ _ fun r _ => ?_
  have h := (chosen_passage ![] ![] ![2,2] hp (.of_one r.2.irreducible (by decide))
    (lower_sources hd r.2.irreducible (g:=r.2.grad) (r.2.degree.le.trans (by decide)) _)
    (photon_clear hp r.2.irreducible (p:=0) (Origin.zero_bound hp))).limit.const_mul (r.2.sign:ℂ)
  refine h.congr fun ε => ?_
  rw [lightRow,r.2.actual]
  rfl

theorem dressed_zero (hp : Regulated P) (hd : lower P D) :
    Tendsto (fun ε => vacuumPolarizationSelPart {P with ε} (flavors P) (cleared D 2) DressedSel 3
      0 2 2) (𝓝[>] 0) (𝓝 0) := by
  have hb : Polarization.bill P D dressedList = 0 := by
    have ha (R S : List Polarization.Input) : Polarization.bill P D (R++S) =
        Polarization.bill P D R + Polarization.bill P D S := by
      simp only [Polarization.bill,List.map_append,List.sum_append]
    rw [dressedList,ha,ha,Polarization.Book.zero_contact0 hp hd,
      Polarization.Book.zero_contact1 hp hd,Polarization.Book.zero_double hp hd]
    simp
  have h := (list_tendsto hp hd dressedList).const_mul (1/I)
  rw [hb,mul_zero] at h
  refine h.congr fun ε => ?_
  exact congrArg _ (dressed_list {P with ε} (cleared D 2) 0 2 2).symm

theorem dressed_reading (hp : Regulated P) (hd : lower P D) (h : Agree E D 1) :
    ∃ b, LightReading P (flavors P) E DressedSel b := by
  obtain ⟨b,hb⟩ := light_reading (S:=DressedSel) hp
    (fun x j hj => cleared_uniform hd (flavors P) x j (by omega)) (fun _ _ h => h.1)
    (dressed_zero hp hd)
  refine ⟨b,fun k hk μ ν => (hb k hk μ ν).congr fun ε => ?_⟩
  exact (dressed_congr (P:={P with ε}) (below_trans h (below_symm
    ⟨fun f j hj => (below D 2 0).1 f j (by omega),fun j hj => (below D 2 0).2 j (by omega)⟩))
      k μ ν).symm

/-! ### The loops with a level-one electron counterterm -/

/-- The level-`1` counterterms, moved to level `0` with the factor `e²`. -/
def lowered (e : ℝ) (E : Ct) : Ct :=
  ⟨fun f _ => e^2 * E.d₁ f 1,fun f _ => e^2 * E.d₂ f 1,fun f _ => e^2 * E.dm f 1,
    fun _ => e^2 * E.d₃ 1⟩

/-- A row whose counterterms have level `1` is a graph of order `e⁴` at the lowered
counterterms. -/
theorem loop_row {N : ℕ} {κ : Fin N → Wick.VertexKind} (r : Entry 0 2 6 N) {R : Contraction 0 2 κ}
    (hR : IsOnePI R) (hs : r.sign = -1) (hg : ∀ t, r.grad t = 1)
    (h : Campaign.signature r.rep 0 = Campaign.signature R 0) (P : Params) (E : Ct)
    (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    lightRow P (cleared E 2) k μ ν r = -val0 P (flavors P) (lowered P.e E) k μ ν R := by
  obtain ⟨π,hκ,rfl,h0⟩ := (Campaign.identifies r.irreducible hR).mp h
  have h₁ := contractionValue_relabelK P (flavors P) (lowered P.e E) π hκ r.irreducible 0
    (pOut:=![]) (pIn:=![]) (kIn:=![k,-k]) (by simp) ![] ![] ![μ,ν]
  rw [← h0] at h₁
  have h₂ : contractionValue P (flavors P) (cleared E 2) r.rep r.grad ![] ![] ![k,-k] ![] ![]
      ![μ,ν] = contractionValue P (flavors P) (lowered P.e E) r.rep 0 ![] ![] ![k,-k] ![] ![]
      ![μ,ν] := by
    refine row_congr P (flavors P) (cleared E 2) (lowered P.e E) r.rep _ _ _ _ _ _ _ _ ?_
    intro f t
    simp only [hg,lowered,cleared,replaceAt,Counterterms.withLevel,Pi.zero_apply]
    norm_num
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  rw [lightRow,r.actual,hs,h₂,val0,h₁]
  simp

/-- The photon counterterm of level `2` is absent after clearing this level. -/
theorem tree_row {N : ℕ} (r : Entry 0 2 6 N) (t : CtVertex r.kinds) (ht : r.grad t = 2)
    (P : Params) (E : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    lightRow P (cleared E 2) k μ ν r = 0 := by
  have h := at_cleared P (flavors P) E r.rep r.grad t ![] ![] ![k,-k] ![] ![] ![μ,ν]
  rw [ht] at h
  rw [lightRow,h,mul_zero]

/-- The four loops with a counterterm in the fourth-order vacuum polarization. -/
def markedLoops (P : Params) (F : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  val0 P (flavors P) F k μ ν repG0 + val0 P (flavors P) F k μ ν repG1 +
    val0 P (flavors P) F k μ ν repF0 + val0 P (flavors P) F k μ ν repF1

theorem insertion_value (P : Params) (E : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) (cleared E 2) InsertionSel 3 k μ ν =
      I * markedLoops P (lowered P.e E) k μ ν := by
  have h : selectedPart P (flavors P) (cleared E 2) 0 2 InsertionSel 6 ![] ![] ![k,-k] ![] ![]
      ![μ,ν] = -markedLoops P (lowered P.e E) k μ ν := by
    rw [insertion_sum]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,insertionRows,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    rw [tree_row itemP064 ⟨0,by decide⟩ rfl,tree_row itemP063 ⟨0,by decide⟩ rfl,
      loop_row itemP008 repG0_isOnePI rfl (by decide +kernel) (by decide +kernel),
      loop_row itemP012 repG1_isOnePI rfl (by decide +kernel) (by decide +kernel),
      loop_row itemP002 repF1_isOnePI rfl (by decide +kernel) (by decide +kernel),
      loop_row itemP006 repF0_isOnePI rfl (by decide +kernel) (by decide +kernel),markedLoops]
    ring
  refine (congrArg (fun z => (1/I) * z) h).trans ?_
  rw [one_div,Complex.inv_I]
  ring

/-- Without counterterms the four loops vanish. -/
theorem marked_off (P : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    markedLoops P Reduction.off k μ ν = 0 := by
  have hz {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) (t : CtVertex κ) :
      val0 P (flavors P) Reduction.off k μ ν C = 0 := by
    have h := at_cleared P (flavors P) Reduction.off C 0 t ![] ![] ![k,-k] ![] ![] ![μ,ν]
    have he : cleared Reduction.off 0 = Reduction.off := by
      simp [Reduction.off,cleared,replaceAt,Counterterms.withLevel]
    rwa [Pi.zero_apply,he] at h
  rw [markedLoops,hz repG0 ⟨1,by decide⟩,hz repG1 ⟨1,by decide⟩,hz repF0 ⟨2,by decide⟩,
    hz repF1 ⟨2,by decide⟩]
  simp

theorem marked_eq (P : Params) (F : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    I * markedLoops P F k μ ν =
      vacuumPolarizationPart P (flavors P) (cleared F 1) 2 k μ ν -
        vacuumPolarizationPart P (flavors P) (cleared Reduction.off 1) 2 k μ ν := by
  have hc (G : Ct) {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) :
      val0 P (flavors P) (cleared G 1) k μ ν C = val0 P (flavors P) G k μ ν C := by
    refine contractionValue_zero_congr P _ _ _ ?_ ?_ ?_ ?_ C _ _ _ _ _ _ <;>
      simp [cleared,replaceAt,Counterterms.withLevel]
  have hd (G : Ct) : (cleared G 1).d₃ 1 = 0 := by
    simp [cleared,replaceAt,Counterterms.withLevel]
  have hp {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) (h : ∀ t, κ t = .gauge) :
      val0 P (flavors P) F k μ ν C = val0 P (flavors P) Reduction.off k μ ν C :=
    row_low P (flavors P) F Reduction.off C _ _ _ _ _ _ (k:=0)
      ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩ 0
      fun t => (t.2 (h t.1)).elim
  have hm := marked_off P k μ ν
  rw [markedLoops] at hm
  rw [vacuumPolarizationPart_two_eq,vacuumPolarizationPart_two_eq]
  simp only [hc,hd]
  rw [hp repVA (by decide),hp repVB (by decide),hp repVC (by decide),markedLoops]
  linear_combination I * hm

theorem insertion_reading (hp : Regulated P) (hu : ∀ f, E.d₁ f 1 = E.d₁ (leptonRep f) 1 ∧
    E.d₂ f 1 = E.d₂ (leptonRep f) 1 ∧ E.dm f 1 = E.dm (leptonRep f) 1) :
    ∃ b, LightReading P (flavors P) (cleared E 2) InsertionSel b := by
  have hF : Reduction.Allowed (lowered P.e E) := fun f => by
    obtain ⟨a,b,c⟩ := hu f
    simp only [lowered,a,b,c,and_self]
  obtain ⟨b,hb⟩ := Reduction.two_light hp _ hF
  obtain ⟨c,hc⟩ := Reduction.two_light hp _ Reduction.off_ok
  refine ⟨b-c,fun k hk μ ν => ?_⟩
  have h := (hb k hk μ ν).sub (hc k hk μ ν)
  rw [← ofReal_sub,← sub_mul] at h
  refine h.congr fun ε => ?_
  exact ((insertion_value {P with ε} E k μ ν).trans (marked_eq {P with ε} _ k μ ν)).symm

/-! ### The photon counterterm -/

theorem trees_photon : OnlyTrees 0 2 0 := by
  intro N κ C hc h
  obtain ⟨⟨t⟩,ho⟩ := h
  refine VP2.eq_one_of_grading_ne_zero (κ:=κ) (g:=fun _ => 1)
    (fun hh => one_ne_zero (congrFun hh t)) ?_ C hc
  rw [one_sum (by omega) t]
  omega

/-- The graphs of the photon condition, and all graphs with one vertex. At order `e⁶` this is the
same selection. -/
def TreeSel : Selection 0 2 := fun {N _} C g =>
  IsOnePI C ∧ (IsDressedPolarization C g ∨ IsPolarizationInsertion C g ∨ N = 1)

theorem tree_proper : Proper TreeSel :=
  ⟨fun _ _ h => h.1,fun _ _ h h₁ => ⟨h,.inr (.inr h₁)⟩⟩

theorem tree_sel {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ} {g : Grading κ}
    (hg : gradedOrder κ g = 6) : TreeSel C g ↔ PhotonSel C g := by
  refine and_congr Iff.rfl (or_congr Iff.rfl ⟨fun h => h.elim id fun h₁ => ?_,.inl⟩)
  subst h₁
  refine ⟨fun s t => .inl (Subsingleton.elim t s),?_⟩
  have hk : κ 0 ≠ .gauge := by
    intro h
    have : IsEmpty (CtVertex κ) := ⟨fun t => t.2 (by rw [Subsingleton.elim t.1 0,h])⟩
    simp [gradedOrder,h,Wick.VertexKind.order] at hg
  have h3 : (∑ t, (κ t).order) ≤ 3 := by
    rw [Fin.sum_univ_one]
    cases κ 0 <;> decide
  refine ⟨⟨0,hk⟩,?_⟩
  have := one_sum h3 ⟨0,hk⟩ g
  omega

theorem photon_reading {b : ℝ} (h : LightReading P (flavors P) (cleared E 2) PhotonSel b) :
    LightReading P (flavors P) E PhotonSel (b + P.e^6 * E.d₃ 2) := by
  intro k hk μ ν
  have hs : ∀ (Q : Params) (G : Ct), selectedPart Q (flavors P) G 0 2 PhotonSel 6 ![] ![] ![k,-k]
      ![] ![] ![μ,ν] = selectedPart Q (flavors P) G 0 2 TreeSel (6+0) ![] ![] ![k,-k] ![] ![]
      ![μ,ν] := by
    intro Q G
    unfold selectedPart
    refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr rfl fun g hg => ?_)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (tree_sel (Finset.mem_filter.mp hg).2).symm
  have hd (ε : ℝ) : vacuumPolarizationSelPart {P with ε} (flavors P) E PhotonSel 3 k μ ν =
      vacuumPolarizationSelPart {P with ε} (flavors P) (cleared E 2) PhotonSel 3 k μ ν +
        ((P.e^6 * E.d₃ 2 * (k μ * k ν) : ℝ) : ℂ) := by
    have ha : Agree E (cleared E 2) 2 := below_symm (below E 2 0)
    have h₁ := difference tree_proper (j:=0) (by decide) trees_photon {P with ε} (flavors P) ha
      ![] ![] ![k,-k] ![] ![] ![μ,ν]
    rw [← hs,← hs] at h₁
    have h₂ := photon_plus {P with ε} (flavors P) _ _ (k:=1) ha k μ ν
    have h₃ : (cleared E 2).d₃ 2 = 0 := by simp [cleared,replaceAt,Counterterms.withLevel]
    simp only [vacuumPolarizationPart,GEx2.vpT,hk,h₃,Nat.reduceAdd,Nat.reduceMul] at h₂
    have h₄ := congrArg (fun z => (1/I) * z) h₁
    simp only [mul_sub,Nat.add_zero] at h₄
    simp only [vacuumPolarizationSelPart]
    push_cast at h₂ ⊢
    linear_combination h₄ + h₂
  have h' := (h k hk μ ν).add (tendsto_const_nhds (x:=((P.e^6 * E.d₃ 2 * (k μ * k ν) : ℝ) : ℂ)))
  rw [← ofReal_add,← add_mul] at h'
  exact h'.congr fun ε => (hd ε).symm

theorem photon_split (P : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) D PhotonSel 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) D DressedSel 3 k μ ν +
        vacuumPolarizationSelPart P (flavors P) D InsertionSel 3 k μ ν := by
  unfold vacuumPolarizationSelPart
  rw [← mul_add]
  congr 1
  unfold selectedPart
  simp only [← Finset.sum_add_distrib,← mul_add]
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g _ => ?_)
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,PhotonSel,DressedSel,
      InsertionSel]
    tauto
  · refine Finset.disjoint_left.mpr fun C h h' => ?_
    obtain ⟨x,_,_,u',_,_,_,_,_,_,_,hn,-⟩ := (Finset.mem_filter.mp h).2.2
    exact hn ((Finset.mem_filter.mp h').2.2.1 x.1 u'.1)

theorem photon_iff {b : ℝ} (hb : LightReading P (flavors P) E PhotonSel b) :
    IsPhotonOnShellSelAt P (flavors P) E PhotonSel 3 ↔ b = 0 := by
  have h0 : LightReading P (flavors P) E PhotonSel 0 ↔
      IsPhotonOnShellSelAt P (flavors P) E PhotonSel 3 := by
    simp only [LightReading,IsPhotonOnShellSelAt,zero_mul,Complex.ofReal_zero]
  rw [← h0]
  exact ⟨fun h => light_unique hb h,fun h => h ▸ hb⟩

/-- **The counterterm share of the dressed vacuum polarization exists and is unique**, at
admissible regulators and for every choice of counterterms renormalized through order `e⁴`. Its
electron part is the share of group II(b). -/
theorem existsUnique_isDressedVPShareOnShell (hp : Physical P) (hd : lower P D) :
    ∃ w : ℝ, ∀ σ : (ℝ × ℝ × ℝ) × ℝ, IsDressedVPShareOnShell P (flavors P) D σ ↔
      σ = (triple (Solitary.portion P),w) := by
  set s := triple (Solitary.portion P) with hs
  let E₀ := withPhotonShare D (s,0)
  have ha (w : ℝ) : Agree (withPhotonShare D (s,w)) D 1 :=
    ⟨fun f j hj => by simp [withPhotonShare,Counterterms.withLevel,show j ≠ 1 by omega,
        show j ≠ 2 by omega],
      fun j hj => by simp [withPhotonShare,Counterterms.withLevel,show j ≠ 1 by omega,
        show j ≠ 2 by omega]⟩
  have hc (w : ℝ) : cleared (withPhotonShare D (s,w)) 2 = cleared E₀ 2 := by
    simp only [E₀,withPhotonShare,cleared,replaceAt,Counterterms.withLevel]
    congr 1
    funext j
    split_ifs <;> rfl
  have ha' : Agree (cleared E₀ 2) D 1 :=
    ⟨fun f j hj => ((below E₀ 2 0).1 f j (by omega)).imp (·.trans ((ha 0).1 f j hj).1)
        (And.imp (·.trans ((ha 0).1 f j hj).2.1) (·.trans ((ha 0).1 f j hj).2.2)),
      fun j hj => ((below E₀ 2 0).2 j (by omega)).trans ((ha 0).2 j hj)⟩
  obtain ⟨b,hb⟩ := dressed_reading hp.toRegulated hd ha'
  obtain ⟨c,hc'⟩ := insertion_reading (E:=E₀) hp.toRegulated fun f => by
    simp [E₀,withPhotonShare,Counterterms.withLevel]
  have h₀ : LightReading P (flavors P) (cleared E₀ 2) PhotonSel (b+c) := fun k hk μ ν => by
    have h := (hb k hk μ ν).add (hc' k hk μ ν)
    rw [← ofReal_add,← add_mul] at h
    exact h.congr fun ε => (photon_split {P with ε} _ k μ ν).symm
  have h₁ (w : ℝ) : LightReading P (flavors P) (withPhotonShare D (s,w)) PhotonSel
      (b + c + P.e^6 * w) := by
    have h := photon_reading (E:=withPhotonShare D (s,w)) (hc w ▸ h₀)
    rwa [show (withPhotonShare D (s,w)).d₃ 2 = w by
      simp [withPhotonShare,Counterterms.withLevel]] at h
  have he : P.e^6 ≠ 0 := pow_ne_zero _ hp.he
  refine ⟨-(b+c)/P.e^6,fun σ => ?_⟩
  obtain ⟨t,w⟩ := σ
  rw [IsDressedVPShareOnShell,isVPShareOnShell_iff_portion hp hd,
    Prod.mk.injEq t w s (-(b+c)/P.e^6)]
  change t = s ∧ _ ↔ t = s ∧ _
  refine and_congr_right fun ht => ?_
  subst ht
  refine (photon_iff (h₁ w)).trans ?_
  rw [eq_div_iff he]
  constructor <;> intro h <;> linarith

end
end QED.FourLoop.Shares
end
