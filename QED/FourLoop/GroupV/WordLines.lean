/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.JointHost

/-!
# Hosts given by the photons over their lines

A Gaussian integral with four photon lines and electron lines, each given by the set of the photons
over it (`HasLines`). For given numbers of lines with the same momentum, `HasLines.host` is the host
that keeps only the lines that occur. Words whose lines are lines of the host live together on it
(`HasLines.exists_liveTogether`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The momentum of an electron line over the photons `T`. -/
def momentumOf (T : Finset Photon) : Fin 5 → ℝ := Fin.snoc (fun i => if i ∈ T then 1 else 0) 1

/-- `E` has the variables: four photons, `q` electron lines with the photons `mask j`, `M`
numerators. -/
structure HasLines {q M : ℕ} (E : GaussForm 4 (4 + q + M)) (mask : Fin q → Finset Photon) :
    Prop where
  sym : ∀ b, (E.B b).IsSymm
  photon : ∀ i : Fin 4, E.B (Fin.castAdd M (Fin.castAdd q i)) =
    Matrix.vecMulVec (Pi.single i.castSucc 1) (Pi.single i.castSucc 1) ∧
        E.m (Fin.castAdd M (Fin.castAdd q i)) = 0
  electron : ∀ j : Fin q, E.B (Fin.castAdd M (Fin.natAdd 4 j)) =
      Matrix.vecMulVec (momentumOf (mask j)) (momentumOf (mask j)) ∧
    E.m (Fin.castAdd M (Fin.natAdd 4 j)) = 1
  inj : Function.Injective mask
  nonempty : ∀ j, (mask j).Nonempty
  /-- In some order of the lines each photon is active for a single interval. -/
  shape : ∃ p : Fin q ↪ ℕ, ∀ i j k, p i ≤ p j → p j ≤ p k → mask i ∩ mask k ⊆ mask j

/-- The powers of a run with `μ j` lines on the electron line `j`. -/
def linePowers (q M : ℕ) (μ : Fin q → ℕ) : Fin (4 + q + M) → ℤ :=
  Fin.addCases (Fin.addCases (fun _ => 1) fun j => (μ j : ℤ)) fun _ => 0

/-- The electron lines that occur. -/
def usedLines {q : ℕ} (μ : Fin q → ℕ) : Finset (Fin q) := Finset.univ.filter fun j => 0 < μ j

/-- The power of a photon line. -/
theorem powers_photon {q M : ℕ} (μ : Fin q → ℕ) (i : Fin 4) :
    linePowers q M μ (Fin.castAdd M (Fin.castAdd q i)) = 1 := by
  simp [linePowers]

/-- The power of an electron line. -/
theorem powers_electron {q M : ℕ} (μ : Fin q → ℕ) (j : Fin q) :
    linePowers q M μ (Fin.castAdd M (Fin.natAdd 4 j)) = μ j := by simp [linePowers]

/-- A numerator has the power zero. -/
theorem powers_numerator {q M : ℕ} (μ : Fin q → ℕ) (j : Fin M) : linePowers q M μ (Fin.natAdd (4 +
    q) j) = 0 := by
  simp [linePowers]

/-- The coefficient of the external momentum. -/
theorem lineOf_last (T : Finset Photon) : momentumOf T (Fin.last 4) = 1 := Fin.snoc_last (α :=
    fun _ => ℝ) _ _

/-- The coefficient of a loop momentum. -/
theorem lineOf_castSucc (T : Finset Photon) (i : Photon) : momentumOf T i.castSucc =
    if i ∈ T then 1 else 0 :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

/-- The momenta of the lines: the photons, then the electron lines. -/
def momentumRows {q : ℕ} (mask : Fin q → Finset Photon) : Fin (4 + q) → Fin 5 → ℝ :=
  Fin.addCases (fun i => Pi.single i.castSucc 1) fun j => momentumOf (mask j)

/-- The momentum of a photon line. -/
theorem rowsOf_photon {q : ℕ} (mask : Fin q → Finset Photon) (i : Fin 4) :
    momentumRows mask (Fin.castAdd q i) = Pi.single i.castSucc 1 := by simp [momentumRows]

/-- The momentum of an electron line. -/
theorem rowsOf_electron {q : ℕ} (mask : Fin q → Finset Photon) (j : Fin q) :
    momentumRows mask (Fin.natAdd 4 j) = momentumOf (mask j) := by simp [momentumRows]

/-- The lines that are kept: the photons, then the electron lines that occur. -/
def keptLine {q : ℕ} (μ : Fin q → ℕ) : Fin (4 + (usedLines μ).card) → Fin (4 + q) :=
  Fin.addCases (fun i => Fin.castAdd q i) fun j => Fin.natAdd 4 ((usedLines μ).orderEmbOfFin rfl j)

/-- The photon lines come first. -/
theorem keepFun_photon {q : ℕ} (μ : Fin q → ℕ) (i : Fin 4) : keptLine μ (Fin.castAdd _ i) =
    Fin.castAdd q i := by
  simp [keptLine]

/-- The electron lines that occur come after the photon lines. -/
theorem keepFun_electron {q : ℕ} (μ : Fin q → ℕ) (j : Fin (usedLines μ).card) :
    keptLine μ (Fin.natAdd 4 j) = Fin.natAdd 4 ((usedLines μ).orderEmbOfFin rfl j) :=
        by simp [keptLine]

/-- `keptLine` as an embedding. -/
def keptLines {q : ℕ} (μ : Fin q → ℕ) : Fin (4 + (usedLines μ).card) ↪ Fin (4 + q) where
  toFun := keptLine μ
  inj' := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j =>
        ?_) (fun j => ?_) b
    · rw [keepFun_photon, keepFun_photon]
      intro h; simpa using h
    · rw [keepFun_photon, keepFun_electron]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · rw [keepFun_photon, keepFun_electron]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · rw [keepFun_electron, keepFun_electron]
      intro h; simpa using h

/-- The photon lines come first. -/
theorem keepOf_photon {q : ℕ} (μ : Fin q → ℕ) (i : Fin 4) : keptLines μ (Fin.castAdd _ i) =
    Fin.castAdd q i :=
  keepFun_photon μ i

/-- The electron lines that occur come after the photon lines. -/
theorem keepOf_electron {q : ℕ} (μ : Fin q → ℕ) (j : Fin (usedLines μ).card) :
    keptLines μ (Fin.natAdd 4 j) = Fin.natAdd 4 ((usedLines μ).orderEmbOfFin rfl j) :=
  keepFun_electron μ j

/-- The lines are in the order of a word. -/
theorem HasLines.hasIntervalRows {q M : ℕ} {E : GaussForm 4 (4 + q + M)} {mask : Fin q →
    Finset Photon} (F : HasLines E mask) :
    HasIntervalRows (momentumRows mask) := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [rowsOf_photon, Pi.single_apply]; split_ifs <;> simp
    · rw [rowsOf_electron]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · right; exact lineOf_last _
      · rw [lineOf_castSucc]; split_ifs <;> simp
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro _
      refine ⟨i, funext fun j => ?_⟩
      simp [rowsOf_photon, LineCone.loopPart, Pi.single_apply]
    · rw [rowsOf_electron]
      intro h
      exact absurd (h.symm.trans (lineOf_last _)) (by norm_num)
  · obtain ⟨p, hp⟩ := F.shape
    let f : Fin (4 + q) → ℕ := Fin.addCases (fun i => 2 * i.val) fun j => 2 * p j + 1
    have hf (j : Fin q) : f (Fin.natAdd 4 j) = 2 * p j + 1 := Fin.addCases_right (motive := fun _ =>
        ℕ) j
    have hf0 (i : Fin 4) : f (Fin.castAdd q i) = 2 * i.val := Fin.addCases_left (motive := fun _ =>
        ℕ) i
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro a b
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j =>
          ?_) (fun j => ?_) b
      · rw [hf0, hf0]
        intro h
        rw [Fin.ext (show i.val = j.val by omega)]
      · rw [hf0, hf]
        intro h; omega
      · rw [hf0, hf]
        intro h; omega
      · rw [hf, hf]
        intro h
        rw [p.injective (show p i = p j by omega)]
    · intro a b c
      have h0 (i : Fin 4) : (momentumRows mask (Fin.castAdd q i)) (Fin.last 4) = 0 := by
        rw [rowsOf_photon, Pi.single_apply, ite_eq_right (Fin.castSucc_lt_last i).ne']
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · intro _ _ h; exact absurd ((h0 i).symm.trans h) (by norm_num)
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b
      · intro _ _ _ h; exact absurd ((h0 j).symm.trans h) (by norm_num)
      refine Fin.addCases (fun k => ?_) (fun k => ?_) c
      · intro _ _ _ _ h; exact absurd ((h0 k).symm.trans h) (by norm_num)
      simp only [rowsOf_electron, lineOf_castSucc]
      change f _ ≤ f _ → f _ ≤ f _ → _
      rw [hf, hf, hf]
      intro h1 h2 _ _ _ x h3 h4
      have h5 := hp i j k (by omega) (by omega)
      have h6 : x ∈ mask i := by by_contra h; simp [h] at h3
      have h7 : x ∈ mask k := by by_contra h; simp [h] at h4
      rw [ite_eq_left (h5 (Finset.mem_inter.mpr ⟨h6, h7⟩))]

/-- **The host of a run** with `μ j` lines on the electron line `j`: only the lines that occur are
kept. -/
def HasLines.host {q M : ℕ} {E : GaussForm 4 (4 + q + M)} {mask : Fin q → Finset Photon} (F :
    HasLines E mask) (μ : Fin q → ℕ) : Host where
  L := 4
  K := 4 + q + M
  N := 4 + q
  q := (usedLines μ).card
  E := E
  H := Fin.castAddEmb M
  keep := keptLines μ
  u := momentumRows mask
  shape := F.hasIntervalRows
  loop i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro h
      have := congrFun h i
      simp [rowsOf_photon, LineCone.loopPart] at this
    · intro h
      obtain ⟨x, hx⟩ := F.nonempty i
      have := congrFun h x
      simp [rowsOf_electron, LineCone.loopPart, lineOf_castSucc, hx] at this
  sym := F.sym
  line i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [rowsOf_photon]; exact (F.photon i).1
    · rw [rowsOf_electron]; exact (F.electron i).1
  mass i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [rowsOf_photon, Pi.single_apply, ite_eq_right (Fin.castSucc_lt_last i).ne']
      exact (F.photon i).2.trans (by norm_num)
    · rw [rowsOf_electron, lineOf_last]; exact (F.electron i).2.trans (by norm_num)
  photon i := by rw [keepOf_photon, rowsOf_photon]
  electron i := by rw [keepOf_electron, rowsOf_electron, lineOf_last]
  ν := linePowers q M μ
  pos i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [keepOf_photon]; exact (powers_photon μ i).ge
    · rw [keepOf_electron]
      have h : (usedLines μ).orderEmbOfFin rfl i ∈ usedLines μ := Finset.orderEmbOfFin_mem _ _ _
      have h1 := (Finset.mem_filter.mp h).2
      exact (by exact_mod_cast h1 : (1 : ℤ) ≤ μ _).trans (powers_electron μ _).ge
  off b := by
    refine Fin.addCases (fun a => ?_) (fun i => ?_) b
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · intro h
        exact absurd ⟨Fin.castAdd _ i, by simp [keepOf_photon]⟩ h
      · intro h
        rw [powers_electron]
        by_contra h1
        have h2 : i ∈ usedLines μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (usedLines μ) rfl] at h2
        obtain ⟨j, rfl⟩ := h2
        exact h ⟨Fin.natAdd 4 j, by simp [keepOf_electron]⟩
    · intro _; exact powers_numerator μ i

/-- The number of lines on the electron line `j` of the host. -/
def lineLoad {q m : ℕ} (mask : Fin q → Finset Photon) (v : Fin m → List (Point 4)) (j : Fin q) :
    ℕ :=
  ∑ a, ((Finset.range (lineCount (v a))).filter fun e => photonsOver (v a) e = mask j).card

/-- All lines of the word are lines of the host. -/
def LinesIn {q : ℕ} (mask : Fin q → Finset Photon) (v : List (Point 4)) : Prop := ∀ e < lineCount v,
    ∃ j, mask j = photonsOver v e

/-- Counting over a word's line indices gives the same count as over its range of gaps. -/
private theorem load_eq_sum_fin {q m : ℕ} (mask : Fin q → Finset Photon) (v : Fin m →
    List (Point 4))
    (j : Fin q) :
    lineLoad mask v j =
      ∑ a, (Finset.univ.filter fun e : Fin (lineCount (v a)) => photonsOver (v a) e =
          mask j).card := by
  unfold lineLoad
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  refine Finset.card_nbij Fin.val ?_ Fin.val_injective.injOn ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, (Finset.mem_filter.mp he).2⟩
  · intro e he
    obtain ⟨heRange, heCover⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, Finset.mem_range.mp heRange⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heCover⟩,
        rfl⟩

/-- An electron line is kept exactly when it occurs in some word. -/
private theorem mem_used_load {q m : ℕ} (mask : Fin q → Finset Photon) (v : Fin m → List (Point 4))
    (j : Fin q) :
    j ∈ usedLines (lineLoad mask v) ↔ ∃ (a : Fin m) (e : Fin (lineCount (v a))),
        photonsOver (v a) e = mask j := by
  simp only [usedLines, Finset.mem_filter, Finset.mem_univ, true_and, load_eq_sum_fin,
    Finset.sum_pos_iff, Finset.card_pos, Finset.Nonempty]

/-- **Words whose lines are lines of the host live together on the host with their powers.** -/
theorem HasLines.exists_liveTogether {q M m : ℕ} {E : GaussForm 4 (4 + q + M)} {mask : Fin q →
    Finset Photon}
    (F : HasLines E mask) (v : Fin m → List (Point 4)) (hshare : SharePhotons v)
    (hboth : ∀ a i, (v a).count (.photon i) = 0 ∨ (v a).count (.photon i) = 2)
    (hcovered : ∀ a, ∀ e < lineCount (v a), (photonsOver (v a) e).Nonempty) (hfits : ∀ a,
        LinesIn mask (v a)) :
    ∃ c, LiveTogether (F.host (lineLoad mask v)) v c := by
  let μ := lineLoad mask v
  let keepLine : Fin (usedLines μ).card ↪o Fin q := (usedLines μ).orderEmbOfFin rfl
  have hkeep (j : Fin q) : j ∈ usedLines μ ↔ j ∈ Set.range keepLine := by
    rw [Finset.range_orderEmbOfFin]
    rfl
  have hfit (a : Fin m) (e : Fin (lineCount (v a))) :
      ∃ j : Fin (usedLines μ).card, mask (keepLine j) = photonsOver (v a) e := by
    obtain ⟨j, hj⟩ := hfits a e.val e.isLt
    obtain ⟨k, rfl⟩ := (hkeep j).mp ((mem_used_load mask v j).mpr ⟨a, e, hj.symm⟩)
    exact ⟨k, hj⟩
  choose c hc using hfit
  have hmatch (j : Fin (usedLines μ).card) (a : Fin m) (e : Fin (lineCount (v a))) :
      photonsOver (v a) e = mask (keepLine j) ↔ c a e = j := by
    rw [← hc a e]
    exact (F.inj.comp keepLine.injective).eq_iff
  refine ⟨c, ⟨hshare, hboth, hcovered, ?_, ?_, ?_, ?_⟩⟩
  · change ∀ j : Fin (usedLines μ).card, ∃ a e, c a e = j
    intro j
    obtain ⟨a, e, he⟩ := (mem_used_load mask v (keepLine j)).mp
      (Finset.orderEmbOfFin_mem (usedLines μ) rfl j)
    exact ⟨a, e, (hmatch j a e).mp he⟩
  · intro a e
    change momentumRows mask (keptLines μ (Fin.natAdd 4 (c a e))) = lineCoefficients (v a) e
    rw [keepOf_electron, rowsOf_electron]
    exact congrArg momentumOf (hc a e)
  · change ∀ j : Fin (usedLines μ).card,
      linePowers q M μ (Fin.castAdd M (keptLines μ (Fin.natAdd 4 j))) =
        ∑ a, ((Finset.univ.filter fun e => c a e = j).card : ℤ)
    intro j
    rw [keepOf_electron, powers_electron]
    change (lineLoad mask v (keepLine j) : ℤ) = _
    rw [load_eq_sum_fin, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.filter_congr fun e _ => hmatch j a e]
  · change ∀ i : Fin 4,
      linePowers q M μ (Fin.castAdd M (keptLines μ (Fin.castAdd (usedLines μ).card i))) = 1
    intro i
    rw [keepOf_photon, powers_photon]

end

end QED.FourLoop.GroupV.Word

end
