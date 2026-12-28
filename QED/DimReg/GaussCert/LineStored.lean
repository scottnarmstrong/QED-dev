/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSwapRun

/-!
# The numbers of a pattern from stored lists of monomials

The monomials of a pattern are those monomials of the family with the same numerators which have
only lines of the pattern. So the lists for all lines are computed once for each family and each
choice of the numerators, and a pattern only selects from them.

* `multis_filter`, `Prob.mons_filter`: the lists for some of the lines;
* `Prob.fullC`, `Prob.choices_eq`: **the choices of a pattern from those for all lines**;
* `Prob.Stored`: `M` is the stored list for a family and given numerators;
* `Prob.leafSwap`, `Prob.CvOk.of_swap`: **the test of the numbers of a pattern**.
-/

@[expose] public section

open QED.Algebra.CompactCert (dgt force force_eq rec_eq)
open QED.Algebra.RowCert.ByLabel (Digs)

namespace QED.DimReg.GaussCert

/-! ### Lists for some of the lines -/

/-- **The lists of elements with a property** are the lists whose elements all have it. -/
theorem multis_filter (q : ℕ → Bool) : ∀ (l : List ℕ) (n : ℕ),
    multis (l.filter q) n = (multis l n).filter fun m => m.all q
  | [], n => by cases n <;> rfl
  | i :: l, n => by
    have h (j : ℕ) : ((multis l (n - j)).map fun m => List.replicate j i ++ m).filter
        (fun m => m.all q) = bif (List.replicate j i).all q then
          (multis (l.filter q) (n - j)).map fun m => List.replicate j i ++ m else [] := by
      rw [List.filter_map, multis_filter q l]
      cases h1 : (List.replicate j i).all q
      · rw [Bool.cond_false, List.filter_eq_nil_iff.2, List.map_nil]
        intro m _
        simp only [Function.comp, List.all_append, h1, Bool.false_and, Bool.false_eq_true,
          not_false_eq_true]
      · rw [Bool.cond_true]
        congr 2
        funext m
        simp only [Function.comp, List.all_append, h1, Bool.true_and]
    rw [multis, List.filter_flatMap]
    simp only [h]
    cases hi : q i
    · rw [List.filter_cons_of_neg (by rw [hi]; exact Bool.false_ne_true), List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map]
      have h1 : (List.range n).flatMap (fun j => bif (List.replicate j.succ i).all q then
          (multis (l.filter q) (n - j.succ)).map fun m => List.replicate j.succ i ++ m else []) =
            [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j _
        rw [List.replicate_succ, List.all_cons, hi, Bool.false_and, Bool.cond_false]
      rw [h1, List.append_nil]
      simp
    · rw [List.filter_cons_of_pos hi, multis]
      congr 1
      funext j
      have h1 : (List.replicate j i).all q = true := List.all_eq_true.2 fun a ha => by
        rw [List.eq_of_mem_replicate ha, hi]
      rw [h1, Bool.cond_true]

/-- **The monomials with lines from a part of the lines.** -/
theorem Prob.mons_filter (P : Prob) (k : ℕ) (q : ℕ → Bool) (l z : List ℕ) (ty : Bool) :
    P.mons k (l.filter q) z ty = (P.mons k l z ty).filter fun m => m.all q := by
  rw [Prob.mons, Prob.mons]
  cases Nat.blt (degT P.L ty) z.length
  · rw [Bool.cond_false, Bool.cond_false, multis_filter, List.filter_filter, List.filter_filter]
    congr 1
    funext m
    exact Bool.and_comm _ _
  · rfl

/-! ### The selection -/

noncomputable section

/-- All lines of a monomial are in the set `p`. -/
def subM (p : Nat) (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun i _ ih => cif Nat.testBit p i then ih else false) m

/-- The monomials with lines in the set `p`. -/
def filtM (p : Nat) (M : List (List Nat)) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) [] (fun m _ ih => cif subM p m then m :: ih else ih)
    M

/-- The lists of a choice with lines in the set `p`. -/
def filtL (p : Nat) (Ms : List (List (List Nat))) : List (List (List Nat)) :=
  List.rec (motive := fun _ => List (List (List Nat))) [] (fun M _ ih => filtM p M :: ih) Ms

/-- No list is empty. -/
def noNil (Ms : List (List (List Nat))) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun M _ ih => List.rec (motive := fun _ => Bool) false (fun _ _ _ => ih) M) Ms

/-- The choices with lines in the set `p` for which every factor has a monomial. -/
def filtC (p : Nat) (C : List (Nat × Nat × List (List (List Nat)))) :
    List (Nat × Nat × List (List (List Nat))) :=
  List.rec (motive := fun _ => List (Nat × Nat × List (List (List Nat)))) []
    (fun c _ ih => cif noNil (filtL p c.2.2) then (c.1, c.2.1, filtL p c.2.2) :: ih else ih) C

end

theorem subM_eq (p : ℕ) : ∀ m : List ℕ, subM p m = m.all fun i => Nat.testBit p i
  | [] => rfl
  | i :: m => by
    change (cif Nat.testBit p i then subM p m else false) = _
    rw [rec_eq, subM_eq p m, List.all_cons]
    cases Nat.testBit p i <;> simp

theorem filtM_eq (p : ℕ) : ∀ M : List (List ℕ),
    filtM p M = M.filter fun m => m.all fun i => Nat.testBit p i
  | [] => rfl
  | m :: M => by
    change (cif subM p m then m :: filtM p M else filtM p M) = _
    rw [rec_eq, subM_eq, filtM_eq p M, List.filter_cons]

theorem filtL_eq (p : ℕ) : ∀ Ms : List (List (List ℕ)), filtL p Ms = Ms.map (filtM p)
  | [] => rfl
  | M :: Ms => congrArg (filtM p M :: ·) (filtL_eq p Ms)

theorem noNil_eq : ∀ Ms : List (List (List ℕ)), noNil Ms = !(Ms.any fun M => M.isEmpty)
  | [] => rfl
  | [] :: Ms => rfl
  | (_ :: _) :: Ms => by
    change noNil Ms = _
    rw [noNil_eq Ms, List.any_cons, List.isEmpty_cons, Bool.false_or]

theorem filtC_eq (p : ℕ) : ∀ C : List (ℕ × ℕ × List (List (List ℕ))),
    filtC p C = (C.map fun c => (c.1, c.2.1, c.2.2.map (filtM p))).filter
      fun c => !(c.2.2.any fun M => M.isEmpty)
  | [] => rfl
  | c :: C => by
    change (cif noNil (filtL p c.2.2) then _ :: filtC p C else filtC p C) = _
    rw [rec_eq, filtC_eq p C, noNil_eq, filtL_eq, List.map_cons, List.filter_cons]

/-! ### The choices for all lines -/

/-- The choices for the numerators `z` with the monomials in all lines of the family. -/
def Prob.fullC (P : Prob) (k : ℕ) (z : List ℕ) : List (ℕ × ℕ × List (List (List ℕ))) :=
  ((groups z).flatMap typesL).map fun ch => (ch.length,
    (2 + ch.length) * (P.L + 1) - Nat.succ (ch.map fun g => degT P.L g.2 - g.1.length).sum,
    ch.map fun g => P.mons k (List.range (P.sec k).N) g.1 g.2)

/-- **The choices for some of the lines**, selected from those for all lines. -/
theorem Prob.choices_eq (P : Prob) (k p : ℕ) (q : ℕ → Bool) (z : List ℕ)
    (h : ∀ i < (P.sec k).N, q i = Nat.testBit p i) :
    P.choices k ((List.range (P.sec k).N).filter q) z = filtC p (P.fullC k z) := by
  have h1 : (List.range (P.sec k).N).filter q =
      (List.range (P.sec k).N).filter fun i => Nat.testBit p i :=
    List.filter_congr fun i hi => h i (List.mem_range.1 hi)
  rw [h1, filtC_eq, Prob.choices, Prob.fullC, List.map_map]
  congr 1
  refine List.map_congr_left fun ch _ => ?_
  simp only [Function.comp, List.map_map]
  congr 2
  refine List.map_congr_left fun g _ => ?_
  rw [Function.comp, filtM_eq, Prob.mons_filter]

/-! ### Stored lists -/

/-- The sizes in a stored list: few factors, and short monomials. -/
def smallC (M : List (ℕ × ℕ × List (List (List ℕ)))) : Bool :=
  M.all fun c => Nat.ble c.1 4 && Nat.ble c.2.2.length 4 &&
    c.2.2.all fun M => M.all fun m => Nat.ble m.length 7

/-- The bases of a family have at most seven lines, and these are among the first `N`. -/
def basesOk (N : ℕ) (cs : List (List ℕ)) : Bool :=
  cs.all fun b => Nat.ble b.length 7 && b.all fun i => Nat.blt i N

/-- `M` is the list of the choices for the family `k` and the numerators `z`, with all lines. -/
structure Prob.Stored (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (k : ℕ) (z : List ℕ)
    (M : List (ℕ × ℕ × List (List (List ℕ)))) : Prop where
  /-- The list is the computed one. -/
  eq : P.fullC k z = M
  /-- The sizes are small. -/
  small : smallC M = true
  /-- The bases are short. -/
  bases : basesOk N (bs k) = true

theorem Prob.Stored.of_test {P : Prob} {N : ℕ} {bs : ℕ → List (List ℕ)} {k : ℕ} {z : List ℕ}
    {M : List (ℕ × ℕ × List (List (List ℕ)))}
    (h : (decide (P.fullC k z = M) && smallC M && basesOk N (bs k)) = true) :
    P.Stored N bs k z M := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### The test -/

/-- The conditions of `Prob.baseOk` without the one for the bases of the family. -/
def Prob.baseHd (P : Prob) (N : ℕ) (cs : List (List ℕ)) (κ m : ℕ) : Bool :=
  ((List.range N).all fun i => Nat.ble (dgt κ i) 7 &&
      (Nat.blt i (P.sec (κ / 16 ^ N)).N || Nat.ble (dgt κ i) 6) &&
        Nat.beq (dgt m i) (bif Nat.beq (dgt κ i) 7 then 7 else 0)) &&
    Nat.ble (P.sec (κ / 16 ^ N)).N N && Nat.blt m (16 ^ N) && !cs.isEmpty &&
      Nat.ble (numsL N κ).length 2 &&
        Nat.ble (8 * (P.posL N κ).length + 7 * ((P.upL N κ).map Prod.snd).sum) 1000

noncomputable section

/-- The numbers of a pattern which need no counting. -/
def CvLeaf.hdOk (l : CvLeaf) (ls : List ℕ) (us : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  Nat.beq (ls.map fun i => 7 * 16 ^ i).sum l.m && Nat.beq ls.length l.n && Nat.beq v l.v &&
    Nat.beq (2048 * laneOnes ls.length) l.gl && Nat.beq (2048 * laneOnes us.length) l.gu &&
      digsEq (laneDigs (ls.map fun i => (i, 1)) 1) l.low && digsEq (laneDigs us 1) l.up

/-- The constants of the inequalities, compared with the stored numbers. -/
def CvLeaf.laneOk (l : CvLeaf) (us : List (ℕ × ℕ)) (cs : List (List ℕ))
    (chs : List (ℕ × ℕ × List (List (List ℕ)))) : Bool :=
  Nat.beq (lowA l.gl (Nat.shiftRight l.gl 11) l.low cs chs) l.cl &&
    upA l.gu (Nat.shiftRight l.gu 11) (laneDigs (us.map fun e => (e.1, 1)) 1) l.up cs chs
      fun u d => Nat.beq u l.cu && Nat.beq d l.d

/-- **The test of the numbers of a pattern** with the stored list `M` and the set `p` of the lines
with positive powers. -/
def Prob.leafSwap (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ))
    (M : List (ℕ × ℕ × List (List (List ℕ)))) (p : ℕ) (l : CvLeaf) : Bool :=
  let k := l.base / 16 ^ N
  let us := P.upL N l.base
  let cs := filtM p (bs k)
  let chs := filtC p M
  ((List.range N).all fun i => (Nat.testBit p i).beq (Nat.blt 0 (dgt l.base i - 6))) &&
    P.baseHd N cs l.base l.m && !chs.isEmpty &&
      (us.all fun e => Nat.beq e.2 (1 + bif Nat.testBit ((P.sec k).phot P.L) e.1 then 1 else 0)) &&
        Nat.ble (us.map Prod.snd).sum 100 &&
          l.hdOk (P.posL N l.base) us ((chs.map fun c => c.2.1).foldr Nat.max 0) &&
            l.laneOk us cs chs

end

/-! ### Correctness -/

variable {P : Prob} {N : ℕ} {bs : ℕ → List (List ℕ)}

theorem Sec.weight_fst {S : Sec} {L i : ℕ} {n : ℕ → ℕ} {e : ℕ × ℕ}
    (h : S.weight L n i = some e) : e.1 = i := by
  rw [Sec.weight] at h
  cases h1 : decide ((S.var i).u.getD L 0 = 0)
  · rw [h1, Bool.cond_false, Option.some.injEq] at h
    rw [← h]
  · rw [h1, Bool.cond_true] at h
    cases h2 : decide ((S.var i).a = 0) && decide ((S.var i).b = 0)
    · rw [h2, Bool.cond_false] at h
      exact absurd h (by simp)
    · rw [h2, Bool.cond_true, Option.some.injEq] at h
      rw [← h]

theorem nodup_weight {S : Sec} {L : ℕ} {n : ℕ → ℕ} : ∀ {l : List ℕ}, l.Nodup →
    ((l.filterMap (S.weight L n)).map Prod.fst).Nodup := by
  intro l h
  have key : ∀ (l : List ℕ), ((l.filterMap (S.weight L n)).map Prod.fst).Sublist l := fun l => by
    induction l with
    | nil => exact .slnil
    | cons i l ih =>
      rw [List.filterMap_cons]
      split
      · exact ih.cons _
      · next e h =>
        rw [List.map_cons, Sec.weight_fst h]
        exact ih.cons_cons _
  exact (key l).nodup h

theorem smallC_filt {p : ℕ} {M : List (ℕ × ℕ × List (List (List ℕ)))} (h : smallC M = true) :
    SmallC (filtC p M) := fun c hc => by
  rw [filtC_eq, List.mem_filter, List.mem_map] at hc
  obtain ⟨⟨c, hc, rfl⟩, h1⟩ := hc
  have h2 := List.all_eq_true.1 h c hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at h2
  refine ⟨Nat.le_of_ble_eq_true h2.1.1, ?_, fun A hA => ⟨fun h3 => ?_, fun m hm => ?_⟩⟩
  · rw [List.length_map]
    exact Nat.le_of_ble_eq_true h2.1.2
  · rw [Bool.not_eq_true', List.any_eq_false] at h1
    exact h1 A hA (by rw [h3]; rfl)
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
    rw [filtM_eq] at hm
    exact Nat.le_of_ble_eq_true
      (List.all_eq_true.1 (List.all_eq_true.1 h2.2 B hB) m (List.mem_filter.1 hm).1)

/-- **The test of the numbers of a pattern is correct.** -/
theorem Prob.CvOk.of_swap {M : List (ℕ × ℕ × List (List (List ℕ)))} {p : ℕ} {l : CvLeaf}
    (hM : P.Stored N bs (l.base / 16 ^ N) (numsL N l.base) M)
    (h : P.leafSwap N bs M p l = true) : P.CvOk N bs l := by
  simp only [Prob.leafSwap, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hb⟩, h0⟩, hw⟩, hs⟩, hd⟩, hl⟩ := h
  have hp' : ∀ i < N, Nat.testBit p i = Nat.blt 0 (dgt l.base i - 6) := fun i hi =>
    beq_iff_eq.1 (List.all_eq_true.1 hp i (List.mem_range.2 hi))
  -- the bases
  have hB : ∀ b ∈ bs (l.base / 16 ^ N), b.length ≤ 7 ∧ ∀ i ∈ b, i < N := fun b hb => by
    have h1 := List.all_eq_true.1 hM.bases b hb
    rw [Bool.and_eq_true] at h1
    exact ⟨Nat.le_of_ble_eq_true h1.1, fun i hi =>
      Nat.le_of_ble_eq_true (List.all_eq_true.1 h1.2 i hi)⟩
  have hcs : filtM p (bs (l.base / 16 ^ N)) = posBases N bs l.base := by
    rw [filtM_eq, posBases]
    refine List.filter_congr fun b hb => ?_
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun i hi => by rw [hp' i ((hB b hb).2 i hi)]
  rw [hcs] at hb hl
  have h7 : ∀ b ∈ posBases N bs l.base, b.length ≤ 7 := fun b hb =>
    (hB b (List.mem_filter.1 hb).1).1
  have hbase : P.baseOk N bs l.base l.m = true := by
    rw [Prob.baseOk, Bool.and_eq_true]
    refine ⟨hb, List.all_eq_true.2 fun b hb => List.all_eq_true.2 fun i hi => ?_⟩
    exact Nat.ble_eq_true_of_le ((hB b hb).2 i hi)
  simp only [Prob.baseHd, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨-, hN⟩, -⟩, hne⟩, -⟩, hsz⟩ := hb
  have hN := Nat.le_of_ble_eq_true hN
  have hsz := Nat.le_of_ble_eq_true hsz
  have hne : posBases N bs l.base ≠ [] := fun h1 => by
    rw [h1] at hne; exact absurd hne (by decide)
  -- the choices
  have hch : filtC p M = P.choices (l.base / 16 ^ N) (P.posL N l.base) (numsL N l.base) := by
    rw [← hM.eq, Prob.posL]
    exact (P.choices_eq _ p _ _ fun i hi => (hp' i (hi.trans_le hN)).symm).symm
  have hsm := smallC_filt (p := p) hM.small
  rw [hch] at h0 hd hl hsm
  have h0 : P.choices (l.base / 16 ^ N) (P.posL N l.base) (numsL N l.base) ≠ [] := fun h1 => by
    rw [h1] at h0; exact absurd h0 (by decide)
  have hn : (P.posL N l.base).Nodup := List.nodup_range.filter _
  -- the numbers
  simp only [CvLeaf.hdOk, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩ := hd
  have hO (x : ℕ) : Nat.shiftRight (2048 * x) 11 = x := by
    change (2048 * x) >>> 11 = x
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left x (by norm_num)
  rw [CvLeaf.laneOk, ← Nat.eq_of_beq_eq_true d4, ← Nat.eq_of_beq_eq_true d5, ← digsEq_eq d6,
    ← digsEq_eq d7, hO, hO, lowA_eq hn (by omega) hne h7 h0 hsm,
    upA_eq (us := P.upL N l.base) (ph := (P.sec (l.base / 16 ^ N)).phot P.L) (nodup_weight hn)
      (fun e he => Nat.eq_of_beq_eq_true (List.all_eq_true.1 hw e he))
      (Nat.le_of_ble_eq_true hs) h7 h0 hsm, Bool.and_eq_true, Bool.and_eq_true] at hl
  refine ⟨hbase, ?_⟩
  simp only [CvLeaf.eq, Prob.mkCv, Bool.and_eq_true, List.length_map]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Nat.beq_refl _, d1⟩, d2⟩, d3⟩, hl.1⟩, d4⟩, hl.2.1⟩, hl.2.2⟩, d5⟩, d6⟩, d7⟩

end QED.DimReg.GaussCert

end
