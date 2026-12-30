/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.RunTerm
public import QED.FourLoop.GroupV.TraceLabels.ChargeFactors
public import QED.FourLoop.LineTrace.PackedClosedTests

/-! # The value of one line of a factor from its run

A factor of a product is a sum of electron lines, one for each way to put in its unit points.
* `lineLabels`: the value of one line; `factorLabels_lines`: **a factor is the sum of its lines**;
* `closed_value`: **accepted parts that end in registers without open indices** give the traces of
  any list of closed terms with the same inverse lines; the change to labels may start from several
  registers;
* `pauli_line`, `mass_line`, `charge_line`: **the last register of a run gives the line**. -/

@[expose] public section

open Finset Polynomial QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (Point Gram dataAt gramOf reading lineNos lineInv massSum massTerms
    massTerms_sum chargeSum
  chargeTerms chargeTerms_sum matchAll matchAll_sum closed)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest.Lab

/-! ### The test of the traces -/
/-- The registers `rs` have only closed words after the parts, and all their words together are
`terms`, without the inverse lines `base`. Beside each register stand its notes for the change to
labels. -/
def okRunsC (base : List ℕ) (terms : List Term) (ps : List Part) (rs : List (ℕ × List (ℕ × ℕ))) :
    Bool :=
  match wparts ps [(0, (.start, 0))] with
  | some S => rs.all (fun r => match S.lookup r.1 with
      | some x => decide (x.2 ≤ 13 ∧ x.1.o = []) && x.1.ws.all fun t => closed t.q t.w
      | none => false) &&
    matchAll base (rs.flatMap fun r => match S.lookup r.1 with | some x => x.1.ws | none => [])
        terms
  | none => false
/-! ### What they give -/
/-- The registers `rs` together have the traces of the words `terms`, up to the inverse lines and a
factor 4. -/
theorem runs_closed {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    {base : List ℕ} {terms : List Term}
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {rs : List (ℕ × List (ℕ × ℕ))}
    (hw : okRunsC base terms ps rs = true) :
    (∀ r ∈ rs, ∃ a : WS, a.2 ≤ 13 ∧ Stored a (T.reg r.1).1 (T.reg r.1).2.1 (T.reg r.1).2.2) ∧
      (terms.map (Term.trace Δ)).sum = 4 * (base.map Δ.inv).prod *
          (rs.map fun r => Phi Δ (st (T.reg r.1).2.2) 0).sum := by
  unfold okRunsC at hw
  split at hw
  · next S hS =>
    have hk := parts_stored ht (known_start h0) hS
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp hw
    have h4 : ∀ r ∈ rs, ∃ a : WS, S.lookup r.1 = some a ∧ a.2 ≤ 13 ∧ a.1.o = [] ∧
        (∀ t ∈ a.1.ws, closed t.q t.w = true) ∧
        Stored a (T.reg r.1).1 (T.reg r.1).2.1 (T.reg r.1).2.2 := fun r hr => by
      have h5 := List.all_eq_true.mp h2 r hr
      split at h5
      · next a ha =>
        obtain ⟨h6, h7⟩ := Bool.and_eq_true_iff.mp h5
        have h6 := of_decide_eq_true h6
        obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.mp ha
        exact ⟨a, ha, h6.1, h6.2, List.all_eq_true.mp h7, hk (r.1, a) (by simp [e])⟩
      · cases h5
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨a, -, h5, -, -, h6⟩ := h4 r hr
      exact ⟨a, h5, h6⟩
    · have h5 : ∀ t ∈ rs.flatMap fun r =>
          match S.lookup r.1 with | some x => x.1.ws | none => [], closed t.q t.w = true :=
        fun t ht => by
          obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
          obtain ⟨a, ha, -, -, h6, -⟩ := h4 r hr
          rw [ha] at ht
          exact h6 t ht
      rw [matchAll_sum hs h5 h3, mul_comm 4, mul_assoc]
      congr 1
      clear h2 h3 h5 hw
      induction rs with
      | nil => simp
      | cons r l ih =>
        obtain ⟨a, ha, -, h6, h7, h8⟩ := h4 r List.mem_cons_self
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            mul_add,
          ih fun r hr => h4 r (List.mem_cons_of_mem _ hr), ha, wd_trace h8.2 h6 h7 hs h1]
  · cases hw

section Labels
variable {K : Type*} [CommRing K] {δ : K} {two : Kˣ} {u : ℕ → Kˣ} {P : Par}
/-- The change to labels: the registers `rs` together have the value of the last register `e`. -/
theorem labels_closed (hn : Nums δ two u P) {T : Table} {rs : List (ℕ × List (ℕ × ℕ))}
    (hY : ∀ r ∈ rs, ∃ a : WS, a.2 ≤ 13 ∧ Stored a (T.reg r.1).1 (T.reg r.1).2.1 (T.reg r.1).2.2)
        (hc : Cleaned T rs) {e : ℕ}
    {qs : List LabPart} (ht : Tested T (qs.map (·.part))) (hl : okLabC P T rs qs e = true) :
    (rs.map fun r => Phi (dataAt δ u P.G) (st (T.reg r.1).2.2) 0).sum = finVal δ two u P
        (st (T.reg e).2.2) := by
  rw [okLabC, Bool.and_eq_true] at hl
  obtain ⟨h1, h2⟩ := hl
  split at h2
  · cases h2
  · next B hB =>
    have hk : ∀ r ∈ rs, (∃ a : WS, Stored a (T.reg r.1).1 (T.reg r.1).2.1 (T.reg r.1).2.2) ∧
        Keyed (ok (.start r.2 .one)) (st (T.reg r.1).2.2) := by
      clear hB
      induction rs with
      | nil => exact fun _ h => absurd h List.not_mem_nil
      | cons r l ih =>
        rw [List.all_cons, Bool.and_eq_true] at h1
        obtain ⟨⟨N, hN⟩, hc⟩ := hc
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨a, ha, hS⟩ := hY x List.mem_cons_self
          exact ⟨⟨a, hS⟩, start_closed hS ha h1.1 hN⟩
        · exact ih (fun r hr => hY r (List.mem_cons_of_mem _ hr)) hc h1.2 x hx
    obtain ⟨-, h4⟩ := parts_value hn hB ht fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨a, hS⟩, h5⟩ := hk r hr
      exact ⟨hS.1, h5⟩
    rw [okEnd_spec h2, bval, List.map_map] at h4
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun r hr => ?_)) h4
    rw [Function.comp_apply, rv, value_closed (hk r hr).2]
end Labels

noncomputable section
/-- **From the records to a value**: the last layout has the photons `ph`, the lines `base` and the
lines `ls`. -/
theorem value_of_keys {G : Gram} {d : ℝ} {v₀ : List (Word.Point 4)} {ph base ls : List ℕ}
    (hb : monoOk v₀ ph (base ++ ls) = true)
    {s : Finset ℕ} {c : ℕ → HostLabels} {V : HostLabels} (h : V = 4 *
        (base.map (dataAt (scalar d) runUnits G).inv).prod *
      ∑ k ∈ s, c k * ((∏ i ∈ range 14,
          ((two labelCount * runUnits (i + 1) : HostLabelsˣ) : HostLabels) ^
        (k / 2 ^ LastRegister.place i % 32)) *
            (((ls.map fun l => two labelCount * runUnits (l + 1)).prod⁻¹ : HostLabelsˣ) :
            HostLabels) *
        (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) ^ 6)) :
    (monomial (baseExponents ph (base ++ ls)) : HostLabels) * LastRegister.keySum s c =
      ((2 ^ 6 / (4 * 2 ^ base.length) : ℚ) : ℝ) • (photonMonomial (q := 7) 3 v₀ * V) := by
  simp only [monoOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
  have h2 : monomial (baseExponents ph (base ++ ls)) = monomial (fun i => if i ∈ ph then 1 else 0) *
      ((monomial fun i => base.count i) * monomial fun i => ls.count i) := by
    rw [← monomial_add, ← monomial_add]
    exact congrArg monomial (funext fun i => by rw [baseExponents, List.count_append])
  have h3 : (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) ^ 6 = scalar ((1 / 2) ^ 6) := by
    have h4 : (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) = scalar (1 / 2) := by
      rw [one_div]
      rfl
    rw [h4, ← map_pow]
  have h5 : ∑ k ∈ s, c k * ((∏ i ∈ range 14,
      ((two labelCount * runUnits (i + 1) : HostLabelsˣ) : HostLabels) ^
        (k / 2 ^ LastRegister.place i % 32)) *
            (((ls.map fun l => two labelCount * runUnits (l + 1)).prod⁻¹ : HostLabelsˣ) :
            HostLabels) *
        (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) ^ 6) =
      scalar ((1 / 2) ^ 6) * ((monomial fun i => ls.count i : HostLabelsˣ) *
          LastRegister.keySum s c) := by
    rw [LastRegister.keySum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [LastRegister.keyMonomial_eq, LastRegister.lines_eq fun j hj =>
        hb3 j (List.mem_append_right _ hj), h3]
    ring
  have h6 : (2 : HostLabels) ^ base.length = scalar (2 ^ base.length) := by
    rw [scalar, map_pow, map_ofNat]
  have h7 : (4 : HostLabels) = scalar 4 := by rw [scalar, map_ofNat]
  rw [h, h5, photonMonomial_eq v₀ ph hb1 hb2, inv_prod_eq _ _ fun j hj =>
      hb3 j (List.mem_append_left _ hj), h2, h6, h7,
    Algebra.smul_def, Units.val_mul, Units.val_mul]
  have h9 : algebraMap ℝ HostLabels ((2 ^ 6 / (4 * 2 ^ base.length) : ℚ) : ℝ) *
      (scalar 4 * scalar (2 ^ base.length) * scalar ((1 / 2) ^ 6)) = 1 := by
    rw [scalar, scalar, scalar, ← map_mul, ← map_mul, ← map_mul,
        ← map_one (algebraMap ℝ HostLabels)]
    congr 1
    push_cast
    have : (2 : ℝ) ^ base.length ≠ 0 := by positivity
    field_simp
  generalize algebraMap ℝ HostLabels _ = q at h9 ⊢
  linear_combination (-(monomial (fun i => if i ∈ ph then 1 else 0) : HostLabels) *
      (monomial fun i => base.count i : HostLabelsˣ) *
    (monomial fun i => ls.count i : HostLabelsˣ) * LastRegister.keySum s c) * h9

/-! ### The lines of a factor -/
section Lines
variable {q M : ℕ} (mask : Fin q → Finset Photon) (D : Fin 5 → Fin 5 →
    MvPolynomial (Fin (4 + q + M)) ℝ)
/-- The words of the line `v` of a factor. -/
def lineWords : ReadingFactor → List (Word.Point 4) → List WeightedWord
  | .mass _ _, v => [(1, .mass, v)]
  | .vertex false _ _ _ _, v => [(1, .charge, v)]
  | .vertex true _ _ _ _, v => (1, .rest, v) :: transferWords v
/-- **The value of the line `v` of the factor `x`.** -/
def lineLabels (d : ℝ) (x : ReadingFactor) (v : List (Word.Point 4)) : LabelSum (4 + q + M) :=
  ((lineWords x v).map (wordLabels mask D d)).sum
/-- **A factor is the sum of its lines.** -/
theorem factorLabels_lines (d : ℝ) (x : ReadingFactor) :
    factorLabels mask D d x = ((factorWords x).map (lineLabels mask D d x)).sum := by
  have key (f : List (Word.Point 4) → List WeightedWord) (l : List (List (Word.Point 4))) :
      ((l.flatMap f).map (wordLabels mask D d)).sum =
          (l.map fun v => ((f v).map (wordLabels mask D d)).sum).sum := by
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]; rfl
  have one (f : List (Word.Point 4) → WeightedWord) (l : List (List (Word.Point 4))) :
      ((l.map f).map (wordLabels mask D d)).sum =
          (l.map fun v => (([f v]).map (wordLabels mask D d)).sum).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun v _ =>
        by rw [List.map_singleton, List.sum_singleton]; rfl)
  cases x with
  | mass w j => exact one _ _
  | vertex b w p j k =>
    cases b with
    | false => exact one _ _
    | true => exact key _ _
end Lines

/-! ### From the run to the line -/
variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ}
  {M : List (List (List (ℕ × ℤ)))} {num : List (ℕ × ℤ) → ℕ} {d : ℝ}

/-- **The traces of closed terms from the tests of a run.** -/
theorem closed_value {P : Par} (hG : P.G = tab M) (hg : okGram M = true) {v₀ : List (Word.Point 4)}
    {ph base : List ℕ}
    (hb : monoOk v₀ ph (base ++ P.ls) = true) {terms : List Term}
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {rs : List (ℕ × List (ℕ × ℕ))}
    (hw : okRunsC base terms ps rs = true) (hc : Cleaned T rs) {qs : List LabPart}
        (hq : Tested T (qs.map (·.part))) {e : ℕ}
    (hlab : okLabC P T rs qs e = true) {t : PackedTest.Blk} (et : (T.reg e).2.2 = t) :
    (monomial (baseExponents ph (base ++ P.ls)) : HostLabels) * labelValue d t =
        ((2 ^ 6 / (4 * 2 ^ base.length) : ℚ) : ℝ) •
      (photonMonomial (q := 7) 3 v₀ *
          (terms.map (Term.trace (dataAt (scalar d) runUnits (gramOf M)))).sum) := by
  subst et
  have hN : Nums (scalar d) (two labelCount) runUnits P := nums_of hg hG (two_val labelCount)
  have hG' : gramOf M = P.G := hG.symm
  obtain ⟨h1, h2⟩ := runs_closed hN.symm hN.one h0 ht hw
  rw [labels_closed hN h1 hc hq hlab, finVal_eq] at h2
  rw [hG']
  exact value_of_keys hb h2

/-- **The line of a self-energy** from its run. -/
theorem mass_line (hm : Matches mask D (dataAt (scalar d) runUnits (gramOf M)) num d)
    (hi : Function.Injective mask)
    {v : List (Word.Point 4)} (hv : HasLinesIn mask v) {P : Par} (hG : P.G = tab M) (hg : okGram M =
        true) {ph : List ℕ}
    (hb : monoOk v ph (lineNos num (v.map toLinePoint) ++ P.ls) = true)
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {rs : List (ℕ × List (ℕ × ℕ))}
    (hw : okRunsC (lineNos num (v.map toLinePoint)) (massTerms num 1 (v.map toLinePoint)) ps rs =
        true) (hc : Cleaned T rs)
    {qs : List LabPart} (hq : Tested T (qs.map (·.part))) {e : ℕ} (hlab : okLabC P T rs qs e = true)
        {t : PackedTest.Blk}
    (et : (T.reg e).2.2 = t) (w : List Photon) (j : ℕ) :
    (monomial (baseExponents ph (lineNos num (v.map toLinePoint) ++ P.ls)) : HostLabels) *
        labelValue d t =
      ((16 : ℚ) : ℝ) • lineLabels mask D d (.mass w j) v := by
  rw [closed_value hG hg hb h0 ht hw hc hq hlab et, massTerms_sum, Int.cast_one, one_mul,
      lineLabels, lineWords, List.map_singleton,
    List.sum_singleton, wordLabels_mass hm hi hv, smul_smul]
  congr 1
  have h1 : (lineNos num (v.map toLinePoint)).length = lineCount v := by simp [lineNos, lineCount]
  rw [h1]; push_cast; rw [one_div, inv_pow]; field_simp; norm_num

/-- **The line of a vertex with the charge reading** from its run. The two words may stand in one
register or in two. -/
theorem charge_line (hm : Matches mask D (dataAt (scalar d) runUnits (gramOf M)) num d)
    (hi : Function.Injective mask)
    {v : List (Word.Point 4)} (hv : HasLinesIn mask v) (h1 : (v.map toLinePoint).count .probe = 1)
        {P : Par} (hG : P.G = tab M)
    (hg : okGram M = true) {ph : List ℕ} (hb : monoOk v ph (lineNos num (v.map toLinePoint) ++ P.ls)
        = true)
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {rs : List (ℕ × List (ℕ × ℕ))}
    (hw : okRunsC (lineNos num (v.map toLinePoint)) (chargeTerms num 1 (v.map toLinePoint)) ps rs =
        true) (hc : Cleaned T rs)
    {qs : List LabPart} (hq : Tested T (qs.map (·.part))) {e : ℕ} (hlab : okLabC P T rs qs e = true)
        {t : PackedTest.Blk}
    (et : (T.reg e).2.2 = t) (w : List Photon) (p j k : ℕ) :
    (monomial (baseExponents ph (lineNos num (v.map toLinePoint) ++ P.ls)) : HostLabels) *
        labelValue d t =
      ((16 : ℚ) : ℝ) • lineLabels mask D d (.vertex false w p j k) v := by
  rw [closed_value hG hg hb h0 ht hw hc hq hlab et, chargeTerms_sum num 1 h1, Int.cast_one, one_mul,
      lineLabels, lineWords,
    List.map_singleton, List.sum_singleton, wordLabels_charge hm hi hv, smul_smul]
  congr 1
  have h1 : (lineNos num (v.map toLinePoint)).length = lineCount v := by simp [lineNos, lineCount]
  rw [h1]; push_cast; rw [one_div, inv_pow]; field_simp; norm_num

/-- **The line of a vertex with the Pauli projection** from its run, unit points allowed. -/
theorem pauli_line (hm : Matches mask D (dataAt (scalar d) runUnits (gramOf M)) num d)
    (hi : Function.Injective mask)
    {v : List (Word.Point 4)} (hv : ∀ y ∈ ((1, .rest, v) :: transferWords v : List WeightedWord),
        HasLinesIn mask y.2.2) {P : Par}
    (hG : P.G = tab M) (hg : okGram M = true) {ph : List ℕ}
        (hb : monoOk v ph (lineNos num (v.map toLinePoint) ++ P.ls) = true)
    (hL : okLines P num (v.map toLinePoint) = true) (hT : okTransfer P num (v.map toLinePoint) =
        true)
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {i j e : ℕ}
    (hw : okRunsL num (lineNos num (v.map toLinePoint)) 1 (v.map toLinePoint) ps i j = true)
    {FY FX : List (ℕ × ℕ)} {tY tX t : PackedTest.Blk} (eY : (T.reg i).2.2 = tY)
        (eX : (T.reg j).2.2 = tX) (et : (T.reg e).2.2 = t)
    {N N' : ℕ} (cY : PackedTest.clean N (bad FY .one) tY = true)
        (cX : PackedTest.clean N' (bad FX (.opn five)) tX = true)
    {qs : List LabPart} (hq : Tested T (qs.map (·.part))) (hlab : okLab P T FY FX qs i j e = true)
        (w : List Photon) (p a b : ℕ) :
    (monomial (baseExponents ph (lineNos num (v.map toLinePoint) ++ P.ls)) : HostLabels) *
        labelValue d t =
      ((64 : ℚ) : ℝ) • lineLabels mask D d (.vertex true w p a b) v := by
  subst eY eX et
  have hN : Nums (scalar d) (two labelCount) runUnits P := nums_of hg hG (two_val labelCount)
  have hG' : gramOf M = P.G := hG.symm
  rw [hG'] at hm
  obtain ⟨x, y, hY, hX, -, h1, h2, h3, h4⟩ := runs_words hN.symm hN.one (lines_spec hL) h0 ht hw
  rw [labels_value hN hT hY hX h1 h2 h3 cY cX hq hlab, finVal_eq, Int.cast_one, one_mul] at h4
  refine (value_of_keys hb h4).trans ?_
  rw [lineLabels, lineWords, wordLabels_reading hm hi hv, smul_smul]
  congr 1
  have h1 : (lineNos num (v.map toLinePoint)).length = lineCount v := by simp [lineNos, lineCount]
  rw [h1]; push_cast; rw [one_div, inv_pow, pow_add]; field_simp; norm_num
end
end QED.FourLoop.LineTrace.PackedSound
