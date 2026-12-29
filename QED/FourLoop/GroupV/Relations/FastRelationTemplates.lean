/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationTemplateEncoding

/-!
# Fast Relation Templates

Shows that the template test produces valid relation segments in each sector.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations

open RelationTemplateProof

private theorem relS_nil (O st cE s : ℕ) :
    relS O ⟨st, cE, []⟩ s =
      if cE = 0 then [] else
        [Sg.E (O * ((digs (2 ^ 14 - 1) 2 + (16 * 63 * 4 + 2) * 2 ^ 133 + cE) * 2 ^ 192))] := by
  have hc : digs (2 ^ 14 - 1) 2 + (16 * 63 * 4 + 2) * 2 ^ 133 =
      0x1f84002020202020202020202020202020000 := rfl
  rw [hc]
  by_cases h : cE = 0
  · subst cE
    rfl
  · have hb : Nat.beq cE 0 = false := by
      change (cE == 0) = false
      exact beq_eq_false_iff_ne.mpr h
    simp only [h, ite_false]
    change Bool.rec (motive := fun _ => List Sg) [Sg.E (O * ((0x1f84002020202020202020202020202020000
      + cE) <<< 192))]
      [] (Nat.beq cE 0) = _
    rw [hb]
    exact congrArg (fun z => [Sg.E (O * z)]) (Nat.shiftLeft_eq ..)

private theorem relS_cons (O st cE s : ℕ) (r : RSg) (l : List RSg) :
    relS O ⟨st, cE, r :: l⟩ s =
      vaS r.v s r.k r.m 0 0 (fun k m x y => Sg.I r.o (O * k) x y (O * m)) ::
        relS O ⟨st, cE, l⟩ s := by
  cases r
  rfl

private theorem relS_map (st cE s : ℕ) (l : List RSg) :
    relS (ones (192 * st) 32) ⟨st, cE, l⟩ s =
      (l.map fun r => vaS r.v s r.k r.m 0 0 (fun k m x y =>
        Sg.I r.o (ones (192 * st) 32 * k) x y (ones (192 * st) 32 * m))) ++
      if cE = 0 then [] else [encE st cE] := by
  induction l with
  | nil =>
    simpa only [List.map_nil, List.nil_append, encE] using relS_nil (ones (192 * st) 32) st cE s
  | cons r l ih =>
    rw [relS_cons, ih, List.map_cons, List.cons_append]

private theorem relS_encR {C : List (List RelTerm)} {R : RN} (s : ℕ)
    (hR : R.segs = C.zipIdx.map fun p => rsgOf p.2 p.1)
    (h : ∀ l ∈ C, ∀ u ∈ l, termOk u = true) :
    relS (ones (192 * R.st) 32) R s = encR s R.st R.cE (gsS C s) := by
  obtain ⟨st, cE, segs⟩ := R
  change segs = _ at hR
  subst segs
  rw [relS_map]
  simp only [encR, gsS, List.zipIdx_map, List.map_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, id_eq]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hl : p.1 ∈ C := by
    simpa only [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hp
  exact segment_eq s st p.2 p.1 (h p.1 hl)

/-- Uses the template test to certify the packed representation of a relation in each sector. -/
theorem relC_ok {P : Prob} {k : ℕ} {q : Scal} {i j : ℕ} {A B : ℤ}
    {C : List (List RelTerm)} {R : RN} (h : relC P k q i j A B C R = true)
    (hN : (P.sec k).N = 11) {s : ℕ} (hs : s < 2 ^ 11) :
    relOk P k q i j A B s R.st R.cE (gsS C s) (relS (ones (192 * R.st) 32) R s) = true ∧
      relLab 11 (gsS C s) = true := by
  simp only [relC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, hA⟩, hst⟩, hcE⟩, hC⟩, hchecks⟩, hcoeff⟩ := h
  have hc : ∀ l ∈ C, (laneCount l < R.st ∧ laneCount l ≤ 32) ∧
      ∀ u ∈ l, termOk u = true := by
    intro l hl
    have hh := List.all_eq_true.mp hchecks l hl
    change (decide (laneCount l < R.st) && decide (laneCount l ≤ 32) &&
      l.all termOk) = true at hh
    simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hh
  have hterm (l : List RelTerm) (hl : l ∈ C) (v : Ln) (hv : v ∈ l.flatMap (RelTerm.at s)) :
      laneOk v = true ∧ laneLab v = true := by
    obtain ⟨u, hu, hvu⟩ := List.mem_flatMap.mp hv
    exact term_lanes_ok ((hc l hl).2 u hu) s v hvu
  have henc := relS_encR s hR (fun l hl => (hc l hl).2)
  have hbounds : ((gsS C s).all fun l => decide (l.length < R.st) &&
      decide (l.length ≤ 32) && l.all laneOk) = true := by
    simp only [gsS, List.all_map, Function.comp_def, List.all_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, lanes_length]
    exact fun l hl => ⟨(hc l hl).1, fun v hv => (hterm l hl v hv).1⟩
  have hsize : (gsS C s).length ≤ 63 := by simpa only [gsS, List.length_map] using hC
  refine ⟨?_, ?_⟩
  · change (decide (_ = _) && decide (A ≠ 0) && decide (2 ≤ R.st) &&
      decide (s < 2 ^ (P.sec k).N) && decide (R.cE < 2 ^ 16) &&
      decide ((gsS C s).length ≤ 63) && ((gsS C s).all fun l =>
        decide (l.length < R.st) && decide (l.length ≤ 32) && l.all laneOk) &&
      sameL A B (entI s R.cE (gsS C s)) (entT (P.relTerms k q 0 i j))) = true
    simpa only [henc, hst, hN, hs, hcE, hsize, hbounds, sameL_lanes hcoeff,
      eq_self, decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq] using hA
  · change ((gsS C s).all fun l => l.all laneLab) = true
    simp only [gsS, List.all_map, Function.comp_def, List.all_eq_true]
    exact fun l hl v hv => (hterm l hl v hv).2

end QED.FourLoop.GroupV.Relations
