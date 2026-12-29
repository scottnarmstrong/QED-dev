/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationSemantics
public import QED.FourLoop.GroupV.Relations.RelationLinearForms

/-!
# Integration By Parts Rows

Why each checked integration-by-parts row evaluates to zero.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert


namespace QED.FourLoop.GroupV.Relations.RelationRowProof

private theorem sum_indexed {α R : Type*} [AddCommMonoid R] {l : List α} {n : ℕ} (h : l.length ≤ n)
    (g : α → R) : ∑ i ∈ range n, indexed 0 l (fun a _ => g a) i = (l.map g).sum := by
  conv_rhs =>
    rw [← List.zipIdx_map_fst 0 l, List.map_map]
    rw [show (g ∘ Prod.fst : α × ℕ → R) = fun u => g u.1 by rfl, zip_sum l (fun a _ => g a) 0]
  symm
  refine sum_subset (range_mono h) fun i _ hi => ?_
  exact indexed_none _ _ _ (by simpa only [mem_range, not_lt] using hi)

/-- The sum of a row is the sum of the values of all lanes of all segments of its chunk. -/
theorem sum_row {T : Tr} {c r : ℕ} (hc : c < NC) (hr : r < 32) (V : ℕ → ℂ) (e : ℂ) :
    rowSum T V e c r =
      ∑ g ∈ range (dat T c).s.length, ∑ t ∈ range (dat T c).st, valueAt T V e ⟨c,g,r,t⟩ := by
  let emb : ℕ × ℕ ↪ Pl := ⟨fun x => ⟨c,x.1,r,x.2⟩, by
    rintro ⟨g,t⟩ ⟨g',t'⟩ h
    simp only [Pl.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2⟩
  have he : (allPl T).filter (fun p => p.c = c ∧ p.r = r) =
      ((range (dat T c).s.length) ×ˢ (range (dat T c).st)).map emb := by
    ext p
    rcases p with ⟨c',g,r',t⟩
    constructor
    · intro h
      have ⟨hm,hc',hr'⟩ := mem_filter.mp h
      change c' = c at hc'
      change r' = r at hr'
      subst c'; subst r'
      exact mem_map.mpr ⟨(g,t), mem_product.mpr ⟨mem_range.mpr (mem_allPl.mp hm).2.1,
        mem_range.mpr (mem_allPl.mp hm).2.2.2⟩, rfl⟩
    · intro h
      obtain ⟨⟨g',t'⟩, hm, he⟩ := mem_map.mp h
      change Pl.mk c g' r t' = Pl.mk c' g r' t at he
      cases he
      obtain ⟨hg, ht⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_allPl.mpr ⟨hc, mem_range.mp hg, hr, mem_range.mp ht⟩, rfl, rfl⟩
  unfold rowSum
  rw [he, sum_map]
  exact sum_product' (range (dat T c).s.length) (range (dat T c).st) (fun g t => valueAt T V e
      ⟨c,g,r,t⟩)

/-- A segment before the extra one of an encoded template is the encoding of the corresponding
list of terms. -/
theorem get_seg_I {a : Dat} {s cE : ℕ} {gs : List (List Ln)} (h : a.s = encR s a.st cE gs)
    {g : ℕ} (hg : g < gs.length) :
    a.s[g]? = some (encI s a.st (32 * g) gs[g]) := by
  rw [h, encR, List.getElem?_append_left (by simpa)]
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hg]
  simp only [Nat.zero_add, Option.map_some]

/-- The segment after the lists of terms of an encoded template is the extra segment, if it is
present. -/
theorem get_seg_E {a : Dat} {s cE : ℕ} {gs : List (List Ln)} (h : a.s = encR s a.st cE gs)
    (hE : cE ≠ 0) : a.s[gs.length]? = some (encE a.st cE) := by
  rw [h, encR, ite_eq_right hE, List.getElem?_append_right (by simp),
    List.length_map, List.length_zipIdx]
  simp

/-- The number of segments of an encoded template is the number of lists of terms, plus one if
there is an extra segment. -/
theorem segments_len {a : Dat} {s cE : ℕ} {gs : List (List Ln)} (h : a.s = encR s a.st cE gs) :
    a.s.length = gs.length + if cE = 0 then 0 else 1 := by
  rw [h, encR, List.length_append, List.length_map, List.length_zipIdx]
  split <;> rfl

private theorem row_decode {T : Tr} {c r s f cE : ℕ} {gs : List (List Ln)} {P : Prob} {fam : List ℕ}
    {d : ℝ} {k : ℕ}
    (hc : c < NC) (hr : r < 32) (hf : fam.getD f 0 = k)
    (H : Seeds (dat T c) s f c)
    (hS : (dat T c).s = encR s (dat T c).st cE gs)
    (h₂ : 2 ≤ (dat T c).st) (hE : cE < 2 ^ 16) (hg : gs.length ≤ 63)
    (hl : ∀ l ∈ gs, l.length < (dat T c).st ∧ l.length ≤ 32 ∧ ∀ u ∈ l, LaneOk u) :
    let U := upSeed (dat T c) s r
    let D := downSeed (dat T c) s r
    let κ := seedLabel k U D
    rowSum T (labVal P fam d) ((d : ℂ) - 4) c r =
      if r < (dat T c).n then
        (gs.flatten.map (laneVal P d κ s U D)).sum -
          (cE : ℂ) * ((d : ℂ) - 4) * shiftedVal P d κ (List.replicate 14 0)
      else 0 := by
  let a := dat T c
  let U := upSeed a s r
  let D := downSeed a s r
  let κ := seedLabel k U D
  let L := laneVal P d κ s U D
  let E := -(cE : ℂ) * ((d : ℂ) - 4) * shiftedVal P d κ (List.replicate 14 0)
  let F := fun g t => valueAt T (labVal P fam d) ((d : ℂ) - 4) ⟨c,g,r,t⟩
  change rowSum _ _ _ _ _ = if r < a.n then (gs.flatten.map L).sum -
    (cE : ℂ) * ((d : ℂ) - 4) * shiftedVal P d κ (List.replicate 14 0) else 0
  have hEE : (gs.flatten.map L).sum -
      (cE : ℂ) * ((d : ℂ) - 4) * shiftedVal P d κ (List.replicate 14 0) =
      (gs.flatten.map L).sum + E := by dsimp only [E]; ring
  rw [hEE, sum_row hc hr, segments_len hS]
  change ∑ g ∈ range (gs.length + (if cE = 0 then 0 else 1)), ∑ t ∈ range a.st, F g t = _
  have hst : 2 ≤ a.st := h₂
  have hI (g : ℕ) (hg' : g < gs.length) :
      ∑ t ∈ range a.st, F g t =
        if r < a.n then (gs[g].map L).sum else 0 := by
    have hLane := hl _ (List.getElem_mem hg')
    have hLen : gs[g].length < a.st := hLane.1
    have hp (t : ℕ) (ht : t < a.st) := value_I (r := r) hc ht hf H h₂ (by omega : 32 * g < 32 * 63)
      (get_seg_I hS hg') hLane.1 hLane.2.1 hLane.2.2 (P := P) (d := d)
    cases ha : a.st with
    | zero => omega
    | succ b =>
      by_cases hn : r < a.n
      · have hn' : r < (dat T c).n := hn
        rw [ite_eq_left hn, sum_range_succ']
        have he : F g 0 = 0 := by
          have h := hp 0 (by omega)
          simp only [ite_eq_left hn'] at h
          exact h
        rw [he, add_zero, ← sum_indexed (l := gs[g]) (n := b) (by omega) L]
        exact sum_congr rfl fun j hj => by
          have h := hp (j + 1) (by have := mem_range.mp hj; omega)
          simp only [ite_eq_left hn'] at h
          exact h
      · have hn' : ¬ r < (dat T c).n := hn
        rw [ite_eq_right hn]
        exact sum_eq_zero fun t ht => by
          have he := hp t (by have := mem_range.mp ht; omega)
          simpa only [ite_eq_right hn'] using he
  have hE' (hne : cE ≠ 0) : ∑ t ∈ range a.st, F gs.length t = if r < a.n then E else 0 := by
    have hp (t : ℕ) (ht : t < a.st) := value_E (r := r) hc ht hf H h₂ hE (get_seg_E hS hne) (P := P)
        (d := d)
    have hsum := sum_eq_single_of_mem (f := F gs.length) 1 (mem_range.mpr (show 1 < a.st by omega))
      (fun t ht hne => by simpa [hne] using hp t (mem_range.mp ht))
    rw [hsum]
    simpa only [eq_self_iff_true, and_true] using hp 1 (by omega)
  have hflatten : ∑ g ∈ range gs.length, (if r < a.n then (indexed 0 gs (fun l _ => (l.map L).sum)
      g) else 0) =
      if r < a.n then (gs.flatten.map L).sum else 0 := by
    by_cases h : r < a.n
    · simp only [ite_eq_left h]
      rw [sum_indexed le_rfl]
      simp [List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    · simp [h]
  have hSum : ∑ g ∈ range gs.length, ∑ t ∈ range a.st, F g t =
      if r < a.n then (gs.flatten.map L).sum else 0 := by
    rw [← hflatten]
    exact sum_congr rfl fun g hg => by
      rw [hI _ (mem_range.mp hg), indexed_eq _ _ _ (mem_range.mp hg)]
  by_cases h : cE = 0
  · rw [ite_eq_left h, add_zero, hSum]
    simp [E, h]
  · rw [ite_eq_right h, sum_range_succ, hSum, hE' h]
    split <;> simp_all

private theorem comp_seed {k : ℕ} {U D : ℕ → ℕ} (hU : ∀ j < 14, U j ≤ 7)
    (hD : ∀ j < 14, D j ≤ 5) {j : ℕ} (hj : j < 14) :
    comp (idx 14 (seedLabel k U D)) j = (U j : ℤ) - D j := by
  have hbase (i : ℕ) (hi : i < 14) : base U D i < 16 := by
    unfold base
    have := hU i hi
    omega
  rw [comp, dite_eq_left hj, idx, seedLabel, packed_digit hbase hj]
  simp only [base]
  have := hD j hj
  omega

private theorem laneEntries_eval {a : Dat} {k s f c r : ℕ} {u : Ln} {P : Prob} {d : ℝ}
    (hs : s < 2 ^ 14) (H : Seeds a s f c) (hr : r < a.n) (hu : LaneOk u) :
    let U := upSeed a s r
    let D := downSeed a s r
    let κ := seedLabel k U D
    let sh := shift u.up
    evalEntries ((sh, 14, false, sgn u.neg * u.c) ::
        u.f.map (fun w => (sh, w.1, false, sgn u.neg * w.2 * if s.testBit w.1 then 1 else -1)))
      (keyVal (idx 14 κ) ((d : ℂ) - 4) (shiftedVal P d κ)) = laneVal P d κ s U D u := by
  let U := upSeed a s r
  let D := downSeed a s r
  let κ := seedLabel k U D
  let V := shiftedVal P d κ (shift u.up)
  let z : ℂ := sgn u.neg
  have he (p : ℕ × ℕ) (hp : p ∈ u.f) :
      ((sgn u.neg * (p.2 : ℤ) * (if s.testBit p.1 then 1 else -1) : ℤ) : ℂ) *
        ((comp (idx 14 κ) p.1 : ℂ) * V) =
      z * ((p.2 * (if s.testBit p.1 then U p.1 else D p.1) : ℕ) : ℂ) * V := by
    have hj := hu.index_lt p hp
    rw [comp_seed (k := k) (U := U) (D := D) (fun _ _ => seedU_le ..) (H.d_five r hr) hj]
    by_cases h : s.testBit p.1 = true
    · have hD : D p.1 = 0 := seedD_zero hs hj h
      simp [h, hD, z, mul_assoc]
    · have hU : U p.1 = 0 := by
        unfold U upSeed seedU
        rw [ite_eq_right h]
      simp [h, hU, z, mul_assoc]
  dsimp only
  simp only [evalEntries, List.map_cons, List.sum_cons, List.map_map, keyVal,
    entryKey, Bool.false_eq_true, ite_false, mul_one, comp_last, Int.cast_one, one_mul,
    Function.comp_def]
  rw [show ((sgn u.neg * (u.c : ℤ) : ℤ) : ℂ) = z * (u.c : ℂ) by push_cast; rfl]
  change z * (u.c : ℂ) * V + _ = laneVal P d κ s U D u
  conv_lhs =>
    rhs
    rw [List.map_congr_left he]
  rw [List.sum_map_mul_right, List.sum_map_mul_left]
  unfold laneVal coeffI weighted
  change z * (u.c : ℂ) * V + z * _ * V = _
  simp only [Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def, V, z]
  ring

private theorem eval_entI {a : Dat} {k s f c cE r : ℕ} {gs : List (List Ln)} {P : Prob} {d : ℝ}
    (hs : s < 2 ^ 14) (H : Seeds a s f c) (hr : r < a.n) (hl : ∀ l ∈ gs, ∀ u ∈ l, LaneOk u) :
    let U := upSeed a s r
    let D := downSeed a s r
    let κ := seedLabel k U D
    evalEntries (entI s cE gs) (keyVal (idx 14 κ) ((d : ℂ) - 4) (shiftedVal P d κ)) =
      (gs.flatten.map (laneVal P d κ s U D)).sum -
        (cE : ℂ) * ((d : ℂ) - 4) * shiftedVal P d κ (List.replicate 14 0) := by
  let U := upSeed a s r
  let D := downSeed a s r
  let κ := seedLabel k U D
  let F := keyVal (idx 14 κ) ((d : ℂ) - 4) (shiftedVal P d κ)
  let entries := fun u : Ln => let sh := shift u.up; (sh, 14, false, sgn u.neg * u.c) ::
    u.f.map (fun w => (sh, w.1, false, sgn u.neg * w.2 * if s.testBit w.1 then 1 else -1))
  have h : ∀ u ∈ gs.flatten, LaneOk u := by
    intro u hu
    obtain ⟨l, hl', hu'⟩ := List.mem_flatten.mp hu
    exact hl l hl' u hu'
  have hsum (l : List Ln) (hh : ∀ u ∈ l, LaneOk u) :
      evalEntries (l.flatMap entries) F = (l.map (laneVal P d κ s U D)).sum := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      have he : evalEntries (entries u) F = laneVal P d κ s U D u :=
        laneEntries_eval hs H hr (hh u (by simp)) (P := P) (d := d) (k := k)
      rw [List.flatMap_cons]
      have happ (x y : List Ent) : evalEntries (x ++ y) F = evalEntries x F + evalEntries y F := by
        simp only [evalEntries, List.map_append, List.sum_append]
      rw [happ, he, ih (fun u hu => hh u (by simp [hu])), List.map_cons, List.sum_cons]
  change evalEntries (gs.flatten.flatMap entries ++ _) F =
    (gs.flatten.map (laneVal P d κ s U D)).sum -
      (cE : ℂ) * ((d : ℂ) - 4) * shiftedVal P d κ (List.replicate 14 0)
  unfold evalEntries
  rw [List.map_append, List.sum_append]
  change evalEntries (gs.flatten.flatMap entries) F + _ = _
  rw [hsum _ h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, F, keyVal,
      entryKey,
    comp_last, Int.cast_one, one_mul, ite_true, Int.cast_neg, Int.cast_natCast]
  ring

end QED.FourLoop.GroupV.Relations.RelationRowProof

namespace QED.FourLoop.GroupV.Relations

open RelationRowProof

/-- A checked integration-by-parts row evaluates to zero at the packed integral values. -/
theorem rel_row {T : Tr} {c r : ℕ} (hc : c < NC) (hr : r < 32) {P : Prob} {fam : List ℕ} {d : ℝ}
    {k : ℕ} {q : Scal} {i j : ℕ} {A B : ℤ} {s cE f : ℕ} {gs : List (List Ln)}
    (hs : P.scalOk k q = true) (hF : P.Fine d 1 k) (hK : (P.sec k).K = 14)
    (hi : i < P.L) (hj : j ≤ P.L) (hf : fam.getD f 0 = k)
    (h1 : relOk P k q i j A B s (dat T c).st cE gs (dat T c).s = true)
    (h2 : seedOk s f c (dat T c) = true) :
    rowSum T (labVal P fam d) ((d : ℂ) - 4) c r = 0 := by
  have ok := templateOk h1
  have H := seeds ok.st_ge h2
  let a := dat T c
  let U := upSeed a s r
  let D := downSeed a s r
  let κ := seedLabel k U D
  have hRow := row_decode hc hr hf H ok.segments ok.st_ge ok.exchange_lt ok.length_le ok.lanes (P :=
      P) (d := d)
  by_cases h : r < a.n
  · dsimp only at hRow
    rw [ite_eq_left h] at hRow
    have hN : (P.sec k).N ≤ 14 := by
      have hk : (P.sec k).N + (P.sec k).M = 14 := hK
      omega
    have hS : s < 2 ^ 14 := ok.mask_lt.trans_le (Nat.pow_le_pow_right (by decide) hN)
    have hseed : P.Seed 14 k κ := seedLabel_valid (fun _ _ => seedU_le ..) (H.d_five r h)
      (fun j _ hj => by
        have hb : s.testBit j = false :=
          Nat.testBit_lt_two_pow (ok.mask_lt.trans_le (Nat.pow_le_pow_right (by decide) hj))
        unfold U upSeed seedU
        rw [hb]
        rfl)
    let F := keyVal (idx 14 κ) ((d : ℂ) - 4) (shiftedVal P d κ)
    have hl := sameL_eval ok.linear F
    have hL : evalEntries (entI s cE gs) F = rowSum T (labVal P fam d) ((d : ℂ) - 4) c r :=
      (eval_entI hS H h (fun l hl => (ok.lanes l hl).2.2)).trans hRow.symm
    have hR : evalEntries (entT (P.relTerms k q 0 i j)) F = 0 := by
      rw [eval_entT (fun _ hu _ hp => relTerms_lin hu hp)]
      simpa [shiftedVal] using P.relTerms_pack hs hF hK hseed 0 hi hj
    rw [hL, hR, mul_zero] at hl
    exact (mul_eq_zero.mp hl).resolve_left (by exact_mod_cast ok.scale_ne)
  · rw [hRow, ite_eq_right h]


end QED.FourLoop.GroupV.Relations
