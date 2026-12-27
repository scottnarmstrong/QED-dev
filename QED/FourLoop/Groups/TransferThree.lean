/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Groups.LabelsThree
public import QED.FourLoop.Groups.LevelOneCount
public import QED.FourLoop.Groups.SplitLevel
public import QED.FourLoop.Groups.ShareBridgeB
public import QED.FourLoop.Shares.DressedLine
public import QED.Frozen.ThreeLoop.NoLoopRemainder

/-!
# The split of the counterterms between the groups II(b), III and V

The electron counterterms of `D` of the levels `1` and `2` are split between groups:
* the 15 graphs of group III with a counterterm of level `1` go to group II(b) with the share `s` of
  it, and stay in group III with the rest (`isSetIII_transfer`);
* the 83 open-line graphs with a counterterm of level `1` or `2` go to group III with the shares `s`
  and `σ`, and stay in group V with the rest (`openLine_transfer`);
* the 5 open-line graphs with a counterterm of level `2` go to other groups with further shares
  (`openLine_levelTwo_transfer`).

These identities hold for all triples `s`, `σ`, all momenta and `ε > 0`, at admissible regulators
and for counterterms renormalized through order `e⁴`. Together they say that, for the five labels
II(a), II(b), II(c), III and V and for arbitrary triples, the split loses nothing and counts nothing
twice (`split_IIb_III_V`, `split_II_III_V`). The shares themselves are not checked here.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.FourLoop.Shares (withLineShares)
open QED.ThreeLoop (noLoopRemainder)
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}
  {P : Params} {D : Ct}

/-! ### The counterterms that stay -/

/-- `D` with `σ` subtracted from the electron counterterms of level `2`, for every flavour. -/
def levelTwoRemainder {F : Type} (D : Graded.Counterterms F) (σ : ℝ × ℝ × ℝ) :
    Graded.Counterterms F :=
  D.withLevel 2 (fun f => (D.d₁ f 2 - σ.1, D.d₂ f 2 - σ.2.1, D.dm f 2 - σ.2.2)) (D.d₃ 2)

/-- `D` with `s` subtracted from the electron counterterms of level `1` and `σ` from those of
level `2`. This is what group III leaves. It is not yet the share of group V: the groups II(a) and
II(c) take further parts of level `2` (`split_II_III_V`), and later the groups IV(c) and IV(d) are
to take parts of it too. -/
def lineRemainder {F : Type} (D : Graded.Counterterms F) (s σ : ℝ × ℝ × ℝ) :
    Graded.Counterterms F :=
  levelTwoRemainder (noLoopRemainder D s) σ

theorem split_levelOne (D : Ct) (s : ℝ × ℝ × ℝ) :
    SplitLevels (· = 1) D (noLoopRemainder D s) (atOne D s) := by
  constructor
  · funext n
    by_cases h : n = 1 <;> simp [noLoopRemainder, Graded.Counterterms.withLevel, h]
  · funext n
    by_cases h : n = 1 <;> simp [Graded.Counterterms.withLevel, h]
  · intro f
    simp [Graded.Counterterms.withLevel]
  · intro f n h
    simp [noLoopRemainder, Graded.Counterterms.withLevel, h]
  · rintro f n rfl
    simp [noLoopRemainder, Graded.Counterterms.withLevel]

theorem split_levelTwo (D : Ct) (σ : ℝ × ℝ × ℝ) :
    SplitLevels (· = 2) D (levelTwoRemainder D σ) (D.withLevel 2 (fun _ => σ) (D.d₃ 2)) := by
  constructor
  · funext n
    by_cases h : n = 2 <;> simp [levelTwoRemainder, Graded.Counterterms.withLevel, h]
  · funext n
    by_cases h : n = 2 <;> simp [Graded.Counterterms.withLevel, h]
  · intro f
    simp [Graded.Counterterms.withLevel]
  · intro f n h
    simp [levelTwoRemainder, Graded.Counterterms.withLevel, h]
  · rintro f n rfl
    simp [levelTwoRemainder, Graded.Counterterms.withLevel]

theorem split_lines (D : Ct) (s σ : ℝ × ℝ × ℝ) :
    SplitLevels (fun n => n = 1 ∨ n = 2) D (lineRemainder D s σ) (withLineShares D s σ) := by
  constructor
  · funext n
    by_cases h : n = 1 <;> by_cases h' : n = 2 <;>
      simp [lineRemainder, levelTwoRemainder, noLoopRemainder, Graded.Counterterms.withLevel, h, h']
  · funext n
    by_cases h : n = 1 <;> by_cases h' : n = 2 <;>
      simp [withLineShares, Graded.Counterterms.withLevel, h, h']
  · intro f
    simp [withLineShares, Graded.Counterterms.withLevel]
  · intro f n h
    obtain ⟨h, h'⟩ := not_or.mp h
    simp [lineRemainder, levelTwoRemainder, noLoopRemainder, Graded.Counterterms.withLevel, h, h']
  · rintro f n (rfl | rfl) <;>
      simp [lineRemainder, levelTwoRemainder, noLoopRemainder, withLineShares,
        Graded.Counterterms.withLevel]

/-! ### The levels `0` and `1` do not depend on the flavour -/

theorem uniform_noLoopRemainder (h : PowerCounting.Uniform (flavors P) D 2) (s : ℝ × ℝ × ℝ) :
    PowerCounting.Uniform (flavors P) (noLoopRemainder D s) 2 := by
  intro x j hj
  by_cases h₁ : j = 1
  · obtain ⟨a, b, c⟩ := h x 1 one_lt_two
    simp [noLoopRemainder, Graded.Counterterms.withLevel, h₁, a, b, c]
  · simpa [noLoopRemainder, Graded.Counterterms.withLevel, h₁] using h x j hj

theorem uniform_above (h : PowerCounting.Uniform (flavors P) D 2)
    (v : Fields → ℝ × ℝ × ℝ) (w : ℝ) :
    PowerCounting.Uniform (flavors P) (D.withLevel 2 v w) 2 := by
  intro x j hj
  simpa [Graded.Counterterms.withLevel, hj.ne] using h x j hj

/-! ### Group III and the 15 insertions of group II(b) -/

/-- A row with the label III has at most one counterterm vertex of level `1`. -/
theorem single_rowsThree : ∀ n : Fin 10, ∀ E ∈ (only roster .III).rows n.val,
    ∀ t u : Graded.CtVertex E.row.kinds, E.row.grad t = 1 → E.row.grad u = 1 → t = u := by
  decide +kernel

/-- **The counterterms of the 15 insertions**: one electron counterterm has level `1`, all other
counterterms have level `0`. -/
theorem IsLevelOneVPInsertion.single (h : IsLevelOneVPInsertion C g)
    (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) : SingleRaised (· = 1) g := by
  obtain ⟨t₀, ht, hk⟩ := ((isLevelOneVPInsertion_iff_touched hg hi).mp h).2
  refine ⟨t₀, hk, ht, fun t hn => ?_⟩
  refine (h.isSetIII.level hg hi t).resolve_right fun hr => hn ?_
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_III_iff_isSetIII hg hi).mpr h.isSetIII)
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  obtain ⟨t₀, rfl⟩ := (ctMap π hκ).surjective t₀
  simp only [gradMap, Equiv.symm_apply_apply] at ht hr
  exact congrArg _ (single_rowsThree ⟨N, size_lt E.degree⟩ E hE t t₀ hr.1 ht)

/-- **What group III gives to group II(b)**: group III at `D` is group III at the rest, plus the 15
insertions at the share `s`. -/
theorem isSetIII_transfer (hp : Regulated P) (hd : lower P D) (s : ℝ × ℝ × ℝ) (p' p : Momentum)
    {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsSetIII C g) P D p' p ε =
      shapeAmplitude (fun C g => IsSetIII C g) P (noLoopRemainder D s) p' p ε +
        shapeAmplitude (fun C g => IsLevelOneVPInsertion C g) P (atOne D s) p' p ε := by
  have hu := PowerCounting.uniform hd (flavors P)
  refine shapeAmplitude_transfer hp (split_levelOne D s) (by decide)
    (uniform_noLoopRemainder hu s) (Shares.uniform_withLevel hu s) (fun C g hg hi => ⟨fun h =>
      ⟨h.isSetIII, h.single hg hi⟩, fun h hn t hk ht => hn ?_⟩) p' p hε
  exact (isLevelOneVPInsertion_iff_touched hg hi).mpr ⟨h, t, ht, hk⟩

/-! ### Group V and the 83 insertions of group III -/

theorem electron_of_openLine (h : ThreeLoop.IsOpenLineOnly C) (t : Fin N) : κ t ≠ .photonCt := by
  obtain ⟨v, hv, -⟩ := h t
  exact hv ▸ v.2

/-- **The counterterms of the 83 insertions**: one electron counterterm has level `1` or `2`, all
other counterterms have level `0`. -/
theorem IsDressedLineInsertion.single (h : IsDressedLineInsertion C g)
    (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    SingleRaised (fun n => n = 1 ∨ n = 2) g := by
  rcases (isDressedLineInsertion_iff hg hi).mp h with h' | h'
  · obtain ⟨t, ht, hu⟩ := h'.unique hg hi
    exact ⟨t, electron_of_openLine h.1 t.1, .inl ht, hu⟩
  · obtain ⟨t, ht, hu⟩ := h'.2
    exact ⟨t, electron_of_openLine h.1 t.1, .inr ht, fun u hn => absurd (hu u) hn⟩

/-- Subtracting a triple at level `2` first does not change the counterterms of the insertions. -/
theorem withLineShares_levelTwoRemainder (D : Ct) (s σ a : ℝ × ℝ × ℝ) :
    withLineShares (levelTwoRemainder D a) s σ = withLineShares D s σ := by
  have h (n : ℕ) : (if n = 2 then D.d₃ 2 else D.d₃ n) = D.d₃ n := by
    split <;> simp_all
  unfold withLineShares levelTwoRemainder Graded.Counterterms.withLevel
  congr 1 <;> funext f <;> (try funext n) <;> simp only [h] <;> split_ifs <;> simp_all

/-- **What group V gives to group III**: the open-line graphs at `D` are the open-line graphs at the
rest, plus the 83 insertions at the shares `s` and `σ`. Only the levels `0` and `1` of `D` have to
be independent of the flavour, so `D` may be counterterms from which other groups have already taken
a share of level `2`. -/
theorem openLine_transfer (hp : Regulated P) (hu : PowerCounting.Uniform (flavors P) D 2)
    (s σ : ℝ × ℝ × ℝ) (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P D p' p ε =
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P (lineRemainder D s σ) p' p ε +
        shapeAmplitude (fun C g => IsDressedLineInsertion C g) P (withLineShares D s σ) p' p ε := by
  exact shapeAmplitude_transfer hp (split_lines D s σ) (by decide)
    (uniform_above (uniform_noLoopRemainder hu s) _ _) (uniform_above
      (Shares.uniform_withLevel hu s) _ _) (fun C g hg hi => ⟨fun h => ⟨h.1, h.single hg hi⟩,
        fun h hn t _ ht => hn ⟨h, t, ht⟩⟩) p' p hε

/-- **What group V gives to another group at level `2`**: the open-line graphs at `D` are the
open-line graphs at the rest, plus the five graphs with a level-`2` counterterm at the share `σ`.
Only the levels `0` and `1` of `D` have to be independent of the flavour. -/
theorem openLine_levelTwo_transfer (hp : Regulated P)
    (hu : PowerCounting.Uniform (flavors P) D 2) (σ : ℝ × ℝ × ℝ) (p' p : Momentum)
    {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P D p' p ε =
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P (levelTwoRemainder D σ) p' p ε +
        shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P
          (D.withLevel 2 (fun _ => σ) (D.d₃ 2)) p' p ε := by
  refine shapeAmplitude_transfer hp (split_levelTwo D σ) (by decide) (uniform_above hu _ _)
    (uniform_above hu _ _) (fun C g hg hi => ⟨fun h => ⟨h.1, ?_⟩, fun h hn t _ ht => hn
      (isLevelTwoInsertion_of_level hg hi h ht)⟩) p' p hε
  obtain ⟨t, ht, hv⟩ := h.2
  exact ⟨t, electron_of_openLine h.1 t.1, ht, fun u hn => absurd (hv u) hn⟩

/-! ### Nothing is lost and nothing is counted twice -/

/-- **The split between II(b), III and V.** The sum of
* group II(b) with its 15 insertions at the share `s`,
* group III with the rest of the level-`1` counterterm,
* the 83 insertions of group III at the shares `s` and `σ`,
* the open-line graphs with the rest of the counterterms of the levels `1` and `2`

is the sum of all graphs with the labels II(b), III and V at `D`. -/
theorem split_IIb_III_V (hp : Regulated P) (hd : lower P D) (s σ : ℝ × ℝ × ℝ) (p' p : Momentum)
    {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g) P (atOne D s) p' p ε +
        (shapeAmplitude (fun C g => IsSetIII C g) P (noLoopRemainder D s) p' p ε +
          shapeAmplitude (fun C g => IsDressedLineInsertion C g) P (withLineShares D s σ) p' p ε) +
        raw (lookup roster) .V P (lineRemainder D s σ) p' p ε =
      raw (lookup roster) .IIb P D p' p ε + raw (lookup roster) .III P D p' p ε +
        raw (lookup roster) .V P D p' p ε := by
  have h₁ := isSetIII_transfer hp hd s p' p hε
  have h₂ := family_isSetIIb_or_levelOne hp hd s p' p hε
  rw [← insertion_eq_transfer hp hd s p' p hε] at h₂
  rw [h₂, raw_V, raw_IIb, raw_III_shape, h₁,
    openLine_transfer hp (PowerCounting.uniform hd _) s σ p' p hε]
  abel

/-- A set of graphs `S` that are not open-line graphs and have no level-`2` counterterm, together
with the five graphs, at a level-`2` triple `σ`. -/
theorem group_or_levelTwo_add {S : Selection}
    (h₂ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → S C g → ∀ t, g t ≠ 2)
    (hn : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      S C g → ¬ ThreeLoop.IsOpenLineOnly C)
    (P : Params) (D : Ct) (σ : ℝ × ℝ × ℝ) (p' p : Momentum) (ε : ℝ) :
    shapeAmplitude (fun C g => S C g ∨ IsLevelTwoInsertion C g) P
        (D.withLevel 2 (fun _ => σ) (D.d₃ 2)) p' p ε =
      shapeAmplitude S P D p' p ε + shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P
        (D.withLevel 2 (fun _ => σ) (D.d₃ 2)) p' p ε := by
  have ho : Donor.Only (D.withLevel 2 (fun _ => σ) (D.d₃ 2)) D := fun n hn => by
    simp [Graded.Counterterms.withLevel, hn]
  rw [← congrFun (congrFun (congrFun (shapeAmplitude_only h₂ ho P) p') p) ε,
    shapeAmplitude_split _ S]
  refine congrArg₂ _ ?_ ?_
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.2, fun h => ⟨.inl h, h⟩⟩) P) _) p') p) ε
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun hs =>
        hn C g hs h.1⟩⟩) P) _) p') p) ε

/-- The five graphs do not read level `1`. -/
theorem levelTwo_congr {X Y : Ct} (ho : Spectator.Only X Y) (P : Params) :
    shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P X =
      shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P Y := by
  refine shapeAmplitude_untouched (fun C g _ _ h ht => ?_) ho P
  obtain ⟨t, ht, -⟩ := ht
  obtain ⟨-, t₀, h₀, hu⟩ := h
  rw [hu t, h₀] at ht
  exact absurd ht (by decide)

/-- **The split between the groups II(a), II(b), II(c), III and V.** Let `a` and `c` be the
level-`2` shares of the groups II(a) and II(c). The sum of
* the groups II(a) and II(c), each with the five graphs with a level-`2` counterterm at its share,
* group II(b) with its 15 insertions at `s`,
* group III with the rest of the level-`1` counterterm, and its 83 insertions at `s` and `σ`,
* the open-line graphs with the counterterms that are left: level `1` minus `s`, level `2` minus
  `σ`, `a` and `c`

is the sum of all graphs with the labels II(a), II(b), II(c), III and V at `D`. -/
theorem split_II_III_V (hp : Regulated P) (hd : lower P D) (s σ a c : ℝ × ℝ × ℝ)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g) P
          (D.withLevel 2 (fun _ => a) (D.d₃ 2)) p' p ε +
        shapeAmplitude (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g) P
          (D.withLevel 2 (fun _ => c) (D.d₃ 2)) p' p ε +
        shapeAmplitude (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g) P (atOne D s) p' p ε +
        (shapeAmplitude (fun C g => IsSetIII C g) P (noLoopRemainder D s) p' p ε +
          shapeAmplitude (fun C g => IsDressedLineInsertion C g) P (withLineShares D s σ) p' p ε) +
        raw (lookup roster) .V P
          (levelTwoRemainder (levelTwoRemainder (lineRemainder D s σ) a) c) p' p ε =
      raw (lookup roster) .IIa P D p' p ε + raw (lookup roster) .IIc P D p' p ε +
        raw (lookup roster) .IIb P D p' p ε + raw (lookup roster) .III P D p' p ε +
        raw (lookup roster) .V P D p' p ε := by
  have hu := PowerCounting.uniform hd (flavors P)
  have hv : PowerCounting.Uniform (flavors P) (lineRemainder D s σ) 2 :=
    uniform_above (uniform_noLoopRemainder hu s) _ _
  have hw : PowerCounting.Uniform (flavors P) (levelTwoRemainder (lineRemainder D s σ) a) 2 :=
    uniform_above hv _ _
  have only (X : Ct) (h₃ : X.d₃ = D.d₃) (hX : ∀ f n, n ≠ 1 → n ≠ 2 →
      X.d₁ f n = D.d₁ f n ∧ X.d₂ f n = D.d₂ f n ∧ X.dm f n = D.dm f n) (v : ℝ × ℝ × ℝ) :
      Spectator.Only (X.withLevel 2 (fun _ => v) (X.d₃ 2)) (D.withLevel 2 (fun _ => v) (D.d₃ 2)) :=
    ⟨by simp [Graded.Counterterms.withLevel, h₃], fun f n hn => by
      by_cases h : n = 2
      · simp [Graded.Counterterms.withLevel, h]
      · simpa [Graded.Counterterms.withLevel, h] using hX f n hn h⟩
  have hX := split_lines D s σ
  have hY := split_levelTwo (lineRemainder D s σ) a
  have h₁ := openLine_levelTwo_transfer hp hv a p' p hε
  have h₂ := openLine_levelTwo_transfer hp hw c p' p hε
  rw [levelTwo_congr (only _ hX.photonB (fun f n h h' => hX.keep f n (not_or.mpr ⟨h, h'⟩)) a) P]
    at h₁
  rw [levelTwo_congr (only _ (hY.photonB.trans hX.photonB) (fun f n h h' => by
    obtain ⟨x, y, z⟩ := hX.keep f n (not_or.mpr ⟨h, h'⟩)
    obtain ⟨x', y', z'⟩ := hY.keep f n h'
    exact ⟨x'.trans x, y'.trans y, z'.trans z⟩) c) P] at h₂
  have h := split_IIb_III_V hp hd s σ p' p hε
  have ha : raw (lookup roster) .IIa = shapeAmplitude fun C g => IsSetIIa C g := raw_IIa
  have hc : raw (lookup roster) .IIc = shapeAmplitude fun C g => IsSetIIc C g := raw_IIc
  rw [group_or_levelTwo_add (S := fun C g => IsSetIIa C g) (fun _ _ hg _ h => h.level_ne_two hg)
      (fun _ _ h => h.not_openLineOnly) P D a p' p ε,
    group_or_levelTwo_add (S := fun C g => IsSetIIc C g) (fun _ _ hg _ h => h.level_ne_two hg)
      (fun _ _ h => h.not_openLineOnly) P D c p' p ε, ha, hc]
  rw [raw_V] at h ⊢
  rw [add_assoc, add_assoc, ← sub_eq_zero] at h ⊢
  rw [h₁, h₂] at h
  rw [← h]
  abel

end QED.FourLoop

end
