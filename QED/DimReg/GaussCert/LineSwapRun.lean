/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSwap

/-!
# The numbers of a pattern, computed in all lanes at once

* `lowA`, `lowA_eq`: **the constants of the lower inequalities** for all sets of lines;
* `upA`, `upA_eq`: **the constants of the upper inequalities**, and the factors of the excess.

A monomial has at most seven lines, so the counts are small. The values are computed with an offset
such that no lane becomes negative or reaches the highest bit before the comparison.
-/

@[expose] public section

open QED.Algebra.CompactCert (dgt force force_eq rec_eq)
open QED.Algebra.RowCert.ByLabel (Digs)

namespace QED.DimReg.GaussCert

/-! ### The sum of the weights of a set -/

/-- The sum of the weights of the lines in the set `s`. -/
def sumE (s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => (bif Nat.testBit s e.1 then e.2 else 0) + sumE s es

/-- The sum of the numbers in a list of weights. -/
noncomputable def sumD (W : Digs) : Nat :=
  Digs.rec (motive := fun _ => Nat) 0 (fun _ x _ ih => Nat.add x ih) W

theorem sumE_le (s : ℕ) : ∀ es : List (ℕ × ℕ), sumE s es ≤ (es.map Prod.snd).sum
  | [] => le_rfl
  | e :: es => by
    have h := sumE_le s es
    rw [sumE, List.map_cons, List.sum_cons]
    cases Nat.testBit s e.1 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem bit_false_of {l : List ℕ} {i s s' : ℕ} (h : Btw l s s') (hs : Nat.testBit s i = false)
    (hi : i ∉ l) : Nat.testBit s' i = false := by
  cases h1 : Nat.testBit s' i
  · rfl
  · rcases (h i).2 h1 with h2 | h2
    · rw [hs] at h2; exact h2.symm
    · exact absurd h2 hi

theorem bit_lor_false {es : List (ℕ × ℕ)} {e : ℕ × ℕ} {s : ℕ} (hn : e.1 ∉ es.map Prod.fst)
    (hs : ∀ a ∈ es, Nat.testBit s a.1 = false) :
    ∀ a ∈ es, Nat.testBit (Nat.lor s (2 ^ e.1)) a.1 = false := fun a ha => by
  rw [testBit_lor_pow, hs a ha, Bool.false_or]
  exact decide_eq_false fun h => hn (h ▸ List.mem_map_of_mem ha)

theorem bit_lor_true {l : List ℕ} {i s s' : ℕ} (h : Btw l (Nat.lor s (2 ^ i)) s') :
    Nat.testBit s' i = true :=
  (h i).1 (by rw [testBit_lor_pow, decide_eq_true rfl, Bool.or_true])

/-- The lanes with the weight of the set as a function of the set. -/
theorem lanes_eq_lan (f : ℕ → ℕ → ℕ) (Q : ℕ) : ∀ (es : List (ℕ × ℕ)) (s q : ℕ),
    (es.map Prod.fst).Nodup → (∀ e ∈ es, Nat.testBit s e.1 = false) →
      lanes f Q es s q = lan (fun s' => f s' (q + Q * sumE s' es)) (es.map Prod.fst) s
  | [], _, _, _, _ => rfl
  | e :: es, s, q, hn, hs => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hs' := fun a ha => hs a (List.mem_cons_of_mem _ ha)
    rw [lanes, List.map_cons, lan, lanes_eq_lan f Q es s q hn.2 hs',
      lanes_eq_lan f Q es _ _ hn.2 (bit_lor_false hn.1 hs'), List.length_map]
    congr 1
    · refine lan_congr fun s' h => ?_
      rw [sumE, bit_false_of h (hs e List.mem_cons_self) hn.1, Bool.cond_false, zero_add]
    · congr 1
      refine lan_congr fun s' h => ?_
      rw [sumE, bit_lor_true h, Bool.cond_true, mul_add, add_assoc]

theorem sumD_laneDigs : ∀ (es : List (ℕ × ℕ)) (c s : ℕ), (es.map Prod.fst).Nodup →
    (∀ e ∈ es, Nat.testBit s e.1 = false) →
      sumD (laneDigs es c) = c * lan (fun s' => sumE s' es) (es.map Prod.fst) s
  | [], c, s, _, _ => (Nat.mul_zero c).symm
  | e :: es, c, s, hn, hs => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hs' := fun a ha => hs a (List.mem_cons_of_mem _ ha)
    have h1 := sumD_laneDigs es 1 s hn.2 hs'
    have h2 := sumD_laneDigs es 1 _ hn.2 (bit_lor_false hn.1 hs')
    rw [one_mul] at h1 h2
    change Nat.add _ (sumD (laneDigs es _)) = _
    have h3 : lan (fun s' => sumE s' (e :: es)) (es.map Prod.fst) s =
        lan (fun s' => sumE s' es) (es.map Prod.fst) s := lan_congr fun s' h => by
      rw [sumE, bit_false_of h (hs e List.mem_cons_self) hn.1, Bool.cond_false, zero_add]
    have h4 : lan (fun s' => sumE s' (e :: es)) (es.map Prod.fst) (Nat.lor s (2 ^ e.1)) =
        e.2 * laneOnes (es.map Prod.fst).length +
          lan (fun s' => sumE s' es) (es.map Prod.fst) (Nat.lor s (2 ^ e.1)) := by
      rw [← lan_const e.2 _ (Nat.lor s (2 ^ e.1)), ← lan_add]
      exact lan_congr fun s' h => by rw [sumE, bit_lor_true h, Bool.cond_true]
    rw [List.map_cons, lan, h3, h4, ← h2, ← h1, sumD_laneDigs es _ s hn.2 hs', ← h1,
      List.length_map, Nat.add_eq]
    ring

/-! ### The smallest and the largest count -/

theorem foldl_min_eq (f : List ℕ → ℕ) : ∀ (M : List (List ℕ)) (v : ℕ),
    M.foldl (fun v m => min v (f m)) v = minL f v M
  | [], _ => rfl
  | _ :: M, _ => foldl_min_eq f M _

theorem foldl_min_least {f : List ℕ → ℕ} {M : List (List ℕ)} (h0 : M ≠ []) {c : ℕ}
    (h : ∀ m ∈ M, f m ≤ c) : M.foldl (fun v m => min v (f m)) c = leastL f M := by
  rw [foldl_min_eq]
  cases M with
  | nil => exact absurd rfl h0
  | cons m M => exact congrArg (minL f · M) (Nat.min_eq_right (h m List.mem_cons_self))

theorem foldl_max_eq (f : List ℕ → ℕ) : ∀ (M : List (List ℕ)) (v : ℕ),
    M.foldl (fun v m => max v (f m)) v = max v (maxL f M)
  | [], v => (Nat.max_eq_left (Nat.zero_le v)).symm
  | m :: M, v => by
    rw [List.foldl_cons, foldl_max_eq f M]
    exact Nat.max_assoc _ _ _

theorem foldl_congr_mem {o : ℕ → ℕ → ℕ} {f g : List ℕ → ℕ} : ∀ {M : List (List ℕ)} (v : ℕ),
    (∀ m ∈ M, f m = g m) → M.foldl (fun v m => o v (f m)) v = M.foldl (fun v m => o v (g m)) v
  | [], _, _ => rfl
  | m :: M, v, h => by
    rw [List.foldl_cons, List.foldl_cons, h m List.mem_cons_self]
    exact foldl_congr_mem _ fun m hm => h m (List.mem_cons_of_mem _ hm)

theorem wtL_le {c i : ℕ} : ∀ {es : List (ℕ × ℕ)}, (∀ e ∈ es, e.2 ≤ c) → wtL i es ≤ c
  | [], _ => Nat.zero_le c
  | e :: es, h => by
    rw [wtL]
    split_ifs
    · exact h e List.mem_cons_self
    · exact wtL_le fun e he => h e (List.mem_cons_of_mem _ he)

theorem cntE_le {c s : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.2 ≤ c) : ∀ m : List ℕ,
    cntE es s m ≤ c * m.length
  | [] => Nat.zero_le _
  | i :: m => by
    have h1 := cntE_le h (s := s) m
    have h2 := wtL_le (i := i) h
    rw [cntE, List.length_cons, mul_add, mul_one]
    cases Nat.testBit s i <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem wtL_eq {i c : ℕ} : ∀ {es : List (ℕ × ℕ)}, i ∈ es.map Prod.fst →
    (∀ e ∈ es, e.1 = i → e.2 = c) → wtL i es = c
  | e :: es, h, hc => by
    rw [wtL]
    split_ifs with h1
    · exact hc e List.mem_cons_self h1.symm
    · exact wtL_eq ((List.mem_cons.1 h).resolve_left h1) fun e he =>
        hc e (List.mem_cons_of_mem _ he)

/-- The counts with the weights `1`, or `2` for the lines in `ph`. -/
theorem cntE_eq {ph s : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.2 = 1 + bif Nat.testBit ph e.1 then 1 else 0)
    (hs : Btw (es.map Prod.fst) 0 s) : ∀ m : List ℕ,
      cntE es s m = cntM s m + cntM (Nat.land s ph) m
  | [] => rfl
  | i :: m => by
    rw [cntE, cntM, cntM, cntE_eq he hs m]
    have h1 : Nat.testBit (Nat.land s ph) i = (Nat.testBit s i && Nat.testBit ph i) :=
      Nat.testBit_and _ _ _
    rw [h1]
    cases h2 : Nat.testBit s i
    · simp
    · have h3 : i ∈ es.map Prod.fst := ((hs i).2 h2).resolve_left (by simp)
      rw [Bool.cond_true, wtL_eq h3 fun e h4 h5 => h5 ▸ he e h4]
      cases Nat.testBit ph i <;> simp <;> omega

/-- The counts with the weight `1`. -/
theorem cntE_one {s : ℕ} {ls : List ℕ} (hs : Btw ls 0 s) (m : List ℕ) :
    cntE (ls.map fun i => (i, 1)) s m = cntM s m := by
  have h0 : ∀ m : List ℕ, cntM 0 m = 0 := fun m => by
    induction m with
    | nil => rfl
    | cons i m ih => rw [cntM, Nat.zero_testBit, Bool.cond_false, ih]
  have h1 : (ls.map fun i => ((i, 1) : ℕ × ℕ)).map Prod.fst = ls := by
    rw [List.map_map]; exact List.map_id _
  have h2 := cntE_eq (ph := 0) (es := ls.map fun i => (i, 1)) (s := s) (fun e he => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    simp) (by rwa [h1]) m
  have h3 : Nat.land s 0 = 0 := Nat.and_zero s
  rw [h2, h3, h0, add_zero]

/-! ### The program -/

noncomputable section

/-- The sum of a function on a list. -/
def sumA (g : List (List Nat) → Nat) (l : List (List (List Nat))) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun M _ ih => Nat.add (g M) ih) l

/-- The smallest value of the choices in each lane, starting with `v`. -/
def foldC (H : Nat) (X : Nat × Nat × List (List (List Nat)) → Nat)
    (chs : List (Nat × Nat × List (List (List Nat)))) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun v => v)
    (fun c _ ih v => force (X c) fun x => force (minA H v x) fun v => ih v) chs

/-- **The constants of the lower inequalities**: `O` has the ones, `H` the highest bits. -/
def lowA (H O : Nat) (W : Digs) (cs : List (List Nat))
    (chs : List (Nat × Nat × List (List (List Nat)))) : Nat :=
  force (Nat.mul 15 O) fun top => force (foldA (minA H) W cs top) fun b =>
    force (Nat.add (Nat.mul 63 O) (sumD W)) fun z =>
      Nat.succ (Nat.add (foldC H (fun c => Nat.sub
        (Nat.add z (sumA (fun M => foldA (minA H) W M top) c.2.2)) (Nat.mul (Nat.add 2 c.1) b)) chs
          (Nat.mul 64 O)) (Nat.mul 1984 O))

/-- **The constants of the upper inequalities and the factors of the excess**: `W` has the weights,
and `W₁` the weight one for each line. -/
def upA (H O : Nat) (W₁ W : Digs) (cs : List (List Nat))
    (chs : List (Nat × Nat × List (List (List Nat)))) (k : Nat → Nat → Bool) : Bool :=
  force (foldA (maxA H) W₁ cs 0) fun b => force (Nat.mul 8 (sumD W)) fun q =>
    k (Nat.succ (Nat.add (foldC H (fun c => Nat.sub
        (Nat.add (Nat.mul 1023 O) (Nat.mul (Nat.mul 2 (Nat.add 2 c.1)) b))
          (Nat.add q (sumA (fun M => foldA (maxA H) W M 0) c.2.2))) chs
            (Nat.mul 1024 O)) (Nat.mul 1024 O)))
      (minA H (Nat.mul 8 O) (Nat.sub (Nat.mul 2 b) (foldA (maxA H) W cs 0)))

end

/-! ### Correctness -/

/-- The conditions on the choices: few factors with short monomials, and no empty list. -/
def SmallC (chs : List (ℕ × ℕ × List (List (List ℕ)))) : Prop :=
  ∀ c ∈ chs, c.1 ≤ 4 ∧ c.2.2.length ≤ 4 ∧ ∀ M ∈ c.2.2, M ≠ [] ∧ ∀ m ∈ M, m.length ≤ 7

theorem sumA_eq {g : List (List ℕ) → ℕ} {G : List (List ℕ) → ℕ → ℕ} {l : List ℕ} {s : ℕ} :
    ∀ {Ms : List (List (List ℕ))}, (∀ M ∈ Ms, g M = lan (G M) l s) →
      sumA g Ms = lan (fun s => sumL (fun M => G M s) Ms) l s
  | [], _ => ((lan_const 0 _ _).trans (zero_mul _)).symm
  | M :: Ms, h => by
    change Nat.add (g M) (sumA g Ms) = _
    rw [h M List.mem_cons_self, sumA_eq fun M hM => h M (List.mem_cons_of_mem _ hM), Nat.add_eq,
      ← lan_add]
    rfl

theorem sumL_le {f : List (List ℕ) → ℕ} {c : ℕ} : ∀ {Ms : List (List (List ℕ))},
    (∀ M ∈ Ms, f M ≤ c) → sumL f Ms ≤ c * Ms.length
  | [], _ => Nat.zero_le _
  | M :: Ms, h => by
    have h1 := h M List.mem_cons_self
    have h2 := sumL_le fun M hM => h M (List.mem_cons_of_mem _ hM)
    rw [sumL, List.length_cons, mul_add, mul_one]
    omega

theorem sumL_congr {f g : List (List ℕ) → ℕ} : ∀ {Ms : List (List (List ℕ))},
    (∀ M ∈ Ms, f M = g M) → sumL f Ms = sumL g Ms
  | [], _ => rfl
  | M :: Ms, h => by
    rw [sumL, sumL, h M List.mem_cons_self,
      sumL_congr fun M hM => h M (List.mem_cons_of_mem _ hM)]

theorem foldC_eq {X : ℕ × ℕ × List (List (List ℕ)) → ℕ}
    {Y : ℕ × ℕ × List (List (List ℕ)) → ℕ → ℕ} {l : List ℕ} :
    ∀ {chs : List (ℕ × ℕ × List (List (List ℕ)))} {F : ℕ → ℕ}, (∀ s, F s < 2048) →
      (∀ c ∈ chs, X c = lan (Y c) l 0 ∧ ∀ s, Y c s < 2048) →
        foldC (2048 * laneOnes l.length) X chs (lan F l 0) =
          lan (fun s => chs.foldl (fun v c => min v (Y c s)) (F s)) l 0
  | [], _, _, _ => rfl
  | c :: chs, F, hF, h => by
    obtain ⟨h1, h2⟩ := h c List.mem_cons_self
    change (force (X c) fun x => force (minA _ (lan F l 0) x) fun v => foldC _ X chs v) = _
    rw [force_eq, force_eq, h1, lan_min hF h2, foldC_eq (fun s => (Nat.min_le_left _ _).trans_lt
      (hF s)) fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

/-- The smallest value of the choices with an offset. -/
theorem foldl_least {f g : ℕ × ℕ × List (List (List ℕ)) → ℕ} {a : ℕ} :
    ∀ {chs : List (ℕ × ℕ × List (List (List ℕ)))} {v : ℕ}, (∀ c ∈ chs, f c + a = g c) →
      v + a ≤ 2048 →
        chs.foldl (fun v c => min v (f c)) v + a = min (v + a) (least2048 g chs)
  | [], v, _, hv => (Nat.min_eq_left hv).symm
  | c :: chs, v, h, hv => by
    rw [List.foldl_cons, foldl_least (fun c hc => h c (List.mem_cons_of_mem _ hc))
      ((Nat.add_le_add_right (Nat.min_le_left _ _) a).trans hv), least2048,
      ← h c List.mem_cons_self]
    change _ = min (v + a) (min (f c + a) _)
    omega

theorem foldl_least' {f g : ℕ × ℕ × List (List (List ℕ)) → ℕ} {a v : ℕ}
    {chs : List (ℕ × ℕ × List (List (List ℕ)))} (h : ∀ c ∈ chs, f c + a = g c)
    (hv : v + a = 2048) : chs.foldl (fun v c => min v (f c)) v + a = least2048 g chs := by
  rw [foldl_least h hv.le, hv]
  exact Nat.min_eq_right least2048_le

theorem least2048_const {f : ℕ × ℕ × List (List (List ℕ)) → ℕ} {a : ℕ} (ha : a ≤ 2048) :
    ∀ {chs : List (ℕ × ℕ × List (List (List ℕ)))}, chs ≠ [] → (∀ c ∈ chs, f c = a) →
      least2048 f chs = a
  | [c], _, h => by
    rw [least2048, h c List.mem_cons_self]
    exact Nat.min_eq_left ha
  | c :: c' :: chs, _, h => by
    rw [least2048, h c List.mem_cons_self, least2048_const ha (List.cons_ne_nil _ _)
      fun c hc => h c (List.mem_cons_of_mem _ hc)]
    exact Nat.min_self a

theorem cntM_zero : ∀ m : List ℕ, cntM 0 m = 0
  | [] => rfl
  | i :: m => by rw [cntM, Nat.zero_testBit, Bool.cond_false, cntM_zero m]

theorem maxL_zero {f : List ℕ → ℕ} (h : ∀ m, f m = 0) : ∀ M : List (List ℕ), maxL f M = 0
  | [] => rfl
  | m :: M => by rw [maxL, h m, maxL_zero h M]; rfl

theorem sumL_zero {f : List (List ℕ) → ℕ} : ∀ {Ms : List (List (List ℕ))},
    (∀ M ∈ Ms, f M = 0) → sumL f Ms = 0
  | [], _ => rfl
  | M :: Ms, h => by
    rw [sumL, h M List.mem_cons_self, sumL_zero fun M hM => h M (List.mem_cons_of_mem _ hM)]

theorem leastL_zero {M : List (List ℕ)} (h : M ≠ []) : leastL (cntM 0) M = 0 := by
  obtain ⟨b, -, hb⟩ := exists_leastL (f := cntM 0) h
  rw [← hb, cntM_zero]

variable {cs : List (List ℕ)} {chs : List (ℕ × ℕ × List (List (List ℕ)))}

/-- **The program computes the constants of the lower inequalities.** -/
theorem lowA_eq {ls : List ℕ} (hn : ls.Nodup) (hl : ls.length ≤ 125) (hcs : cs ≠ [])
    (h7 : ∀ b ∈ cs, b.length ≤ 7) (h0 : chs ≠ []) (hc : SmallC chs) :
    lowA (2048 * laneOnes ls.length) (laneOnes ls.length) (laneDigs (ls.map fun i => (i, 1)) 1)
      cs chs = lanes (laneLow cs chs) 1 (ls.map fun i => (i, 1)) 0 0 := by
  set es : List (ℕ × ℕ) := ls.map fun i => (i, 1) with hes
  have h1 : es.map Prod.fst = ls := by rw [hes, List.map_map]; exact List.map_id _
  have hn' : (es.map Prod.fst).Nodup := by rwa [h1]
  have hw : ∀ e ∈ es, e.2 ≤ 1 := fun e he => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; exact le_rfl
  have hz : ∀ e ∈ es, Nat.testBit 0 e.1 = false := fun e _ => Nat.zero_testBit _
  have hq (s : ℕ) : sumE s es ≤ 125 := by
    refine (sumE_le s es).trans ?_
    have h3 : ∀ l : List ℕ, ((l.map fun i => ((i, 1) : ℕ × ℕ)).map Prod.snd).sum = l.length :=
      fun l => by
        induction l with
        | nil => rfl
        | cons i l ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons,
            Nat.add_comm]
    exact (h3 ls).trans_le hl
  -- the smallest counts
  let D (M : List (List ℕ)) (s : ℕ) : ℕ := M.foldl (fun v m => min v (cntE es s m)) 15
  have hD (M : List (List ℕ)) (hM : ∀ m ∈ M, m.length ≤ 7) :
      foldA (minA (2048 * laneOnes ls.length)) (laneDigs es 1) M (15 * laneOnes ls.length) =
        lan (D M) ls 0 := by
    have h2 := foldA_eq (op := minA (2048 * laneOnes ls.length)) (o := min) hn'
      (fun F G hF hG => by rw [h1]; exact lan_min hF hG)
      (fun a b ha _ => (Nat.min_le_left a b).trans_lt ha) (M := M) (F := fun _ => 15)
      (fun _ => by norm_num) fun m hm s => (cntE_le hw m).trans_lt (by have := hM m hm; omega)
    rw [h1, lan_const] at h2
    exact h2
  have hD15 (M : List (List ℕ)) (s : ℕ) : D M s ≤ 15 := by
    change M.foldl _ 15 ≤ 15
    rw [foldl_min_eq (cntE es s)]
    exact minL_le.1
  have hDl {M : List (List ℕ)} (h2 : M ≠ []) (hM : ∀ m ∈ M, m.length ≤ 7) {s : ℕ}
      (hs : Btw ls 0 s) : D M s = leastL (cntM s) M := by
    change M.foldl _ 15 = _
    rw [foldl_congr_mem (o := min) 15 fun m _ => cntE_one hs m]
    exact foldl_min_least h2 fun m hm => ((cntM_le s m).trans (hM m hm)).trans (by norm_num)
  have hD7 {M : List (List ℕ)} (h2 : M ≠ []) (hM : ∀ m ∈ M, m.length ≤ 7) (s : ℕ) :
      D M s ≤ 7 := by
    change M.foldl _ 15 ≤ 7
    rw [foldl_min_least h2 fun m hm => (cntE_le hw m).trans (by have := hM m hm; omega)]
    obtain ⟨b, hb, h3⟩ := exists_leastL (f := cntE es s) h2
    rw [← h3]
    exact (cntE_le hw b).trans (by have := hM b hb; omega)
  -- the values of the choices
  let Y (c : ℕ × ℕ × List (List (List ℕ))) (s : ℕ) : ℕ :=
    63 + sumE s es + sumL (fun M => D M s) c.2.2 - (2 + c.1) * D cs s
  have hsub (c : ℕ × ℕ × List (List (List ℕ))) (h : c ∈ chs) (s : ℕ) :
      (2 + c.1) * D cs s ≤ 63 := by
    have h2 := (hc c h).1
    exact (Nat.mul_le_mul (show 2 + c.1 ≤ 6 by omega) (hD7 hcs h7 s)).trans (by norm_num)
  have hY : foldC (2048 * laneOnes ls.length) (fun c => Nat.sub (Nat.add (Nat.add
      (Nat.mul 63 (laneOnes ls.length)) (sumD (laneDigs es 1))) (sumA (fun M => foldA
        (minA (2048 * laneOnes ls.length)) (laneDigs es 1) M (15 * laneOnes ls.length)) c.2.2))
          (Nat.mul (Nat.add 2 c.1) (lan (D cs) ls 0))) chs (Nat.mul 64 (laneOnes ls.length)) =
        lan (fun s => chs.foldl (fun v c => min v (Y c s)) 64) ls 0 := by
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    rw [← lan_const 64 ls 0]
    refine foldC_eq (fun _ => by norm_num) fun c h => ⟨?_, fun s => ?_⟩
    · rw [sumA_eq (G := D) fun M hM => hD M ((hc c h).2.2 M hM).2, sumD_laneDigs es 1 0 hn' hz,
        h1, one_mul]
      rw [← lan_const 63 ls 0, ← lan_add, ← lan_add, ← lan_mul]
      exact lan_sub fun s _ => (hsub c h s).trans (by omega)
    · have h2 := sumL_le (Ms := c.2.2) fun M _ => hD15 M s
      have h3 := (hc c h).2.1
      have h4 := hq s
      change 63 + sumE s es + sumL (fun M => D M s) c.2.2 - _ < 2048
      omega
  rw [lowA, force_eq, force_eq, force_eq]
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.succ_eq_add_one] at hY ⊢
  rw [hD cs h7, hY, ← lan_const 1984 ls 0, ← lan_add, lanes_eq_lan _ 1 es 0 0 hn' hz, h1]
  refine (lan_zero (fun s hs hb => ?_) ?_).symm
  · rw [zero_add, one_mul, laneLow, Bool.eq_false_iff.2 fun h => hs (Nat.eq_of_beq_eq_true h),
      Bool.cond_false]
    refine (foldl_least' (fun c h => ?_) (by norm_num)).symm
    have h2 : sumL (fun M => D M s) c.2.2 = sumL (leastL (cntM s)) c.2.2 :=
      sumL_congr fun M hM => hDl ((hc c h).2.2 M hM).1 ((hc c h).2.2 M hM).2 hb
    have h3 := hsub c h s
    change 63 + sumE s es + sumL (fun M => D M s) c.2.2 - (2 + c.1) * D cs s + 1984 = _
    rw [hDl hcs h7 hb] at h3 ⊢
    rw [h2]
    omega
  · have h2 : sumE 0 es = 0 := by
      have h3 : ∀ es : List (ℕ × ℕ), sumE 0 es = 0 := fun es => by
        induction es with
        | nil => rfl
        | cons e es ih => rw [sumE, Nat.zero_testBit, Bool.cond_false, ih]
      exact h3 es
    have h3 : chs.foldl (fun v c => min v (Y c 0)) 64 + 1984 = 2047 := by
      rw [foldl_least' (g := fun _ => 2047) (fun c h => ?_) (by norm_num)]
      · exact least2048_const (by norm_num) h0 fun _ _ => rfl
      · have h4 : sumL (fun M => D M 0) c.2.2 = 0 := sumL_zero fun M hM => by
          rw [hDl ((hc c h).2.2 M hM).1 ((hc c h).2.2 M hM).2 (.refl _ _)]
          exact leastL_zero ((hc c h).2.2 M hM).1
        change 63 + sumE 0 es + sumL (fun M => D M 0) c.2.2 - (2 + c.1) * D cs 0 + 1984 = _
        rw [h2, h4, hDl hcs h7 (.refl _ _), leastL_zero hcs]
        simp
    rw [h3]
    rfl

/-- **The program computes the constants of the upper inequalities.** -/
theorem upA_eq {us : List (ℕ × ℕ)} {ph : ℕ} (hn : (us.map Prod.fst).Nodup)
    (he : ∀ e ∈ us, e.2 = 1 + bif Nat.testBit ph e.1 then 1 else 0)
    (hu : (us.map Prod.snd).sum ≤ 100) (h7 : ∀ b ∈ cs, b.length ≤ 7) (h0 : chs ≠ [])
    (hc : SmallC chs) (k : ℕ → ℕ → Bool) :
    upA (2048 * laneOnes us.length) (laneOnes us.length)
      (laneDigs (us.map fun e => (e.1, 1)) 1) (laneDigs us 1) cs chs k =
        k (lanes (laneUp ph cs chs) 8 us 0 0) (lanes (fun s _ => laneExc ph cs s) 8 us 0 0) := by
  set ls := us.map Prod.fst with hls
  have hlen : us.length = ls.length := (List.length_map _).symm
  have h1 : (us.map fun e => (e.1, 1)) = ls.map fun i => (i, 1) := by
    rw [hls, List.map_map]; rfl
  have h2 : (ls.map fun i => ((i, 1) : ℕ × ℕ)).map Prod.fst = ls := by
    rw [List.map_map]; exact List.map_id _
  have hw : ∀ e ∈ us, e.2 ≤ 2 := fun e h => by
    rw [he e h]; cases Nat.testBit ph e.1 <;> simp
  have hw1 : ∀ e ∈ ls.map fun i => ((i, 1) : ℕ × ℕ), e.2 ≤ 1 := fun e h => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact le_rfl
  have hz : ∀ e ∈ us, Nat.testBit 0 e.1 = false := fun e _ => Nat.zero_testBit _
  -- the largest counts, with the weights in `es`
  let D (es : List (ℕ × ℕ)) (M : List (List ℕ)) (s : ℕ) : ℕ :=
    M.foldl (fun v m => max v (cntE es s m)) 0
  have hD (es : List (ℕ × ℕ)) (h3 : es.map Prod.fst = ls) (h4 : ∀ e ∈ es, e.2 ≤ 2)
      (M : List (List ℕ)) (hM : ∀ m ∈ M, m.length ≤ 7) :
      foldA (maxA (2048 * laneOnes ls.length)) (laneDigs es 1) M 0 = lan (D es M) ls 0 := by
    have h5 := foldA_eq (op := maxA (2048 * laneOnes ls.length)) (o := max) (es := es)
      (by rwa [h3]) (fun F G hF hG => by rw [h3]; exact lan_max hF hG)
      (fun a b ha hb => Nat.max_lt.2 ⟨ha, hb⟩) (M := M) (F := fun _ => 0)
      (fun _ => by norm_num) fun m hm s => (cntE_le h4 m).trans_lt (by have := hM m hm; omega)
    rw [h3, lan_const, zero_mul] at h5
    exact h5
  have hDe (es : List (ℕ × ℕ)) (M : List (List ℕ)) (s : ℕ) : D es M s = maxL (cntE es s) M := by
    change M.foldl _ 0 = _
    rw [foldl_max_eq]
    exact Nat.max_eq_right (Nat.zero_le _)
  have hD14 (es : List (ℕ × ℕ)) (a : ℕ) (h4 : ∀ e ∈ es, e.2 ≤ a) (M : List (List ℕ))
      (hM : ∀ m ∈ M, m.length ≤ 7) (s : ℕ) : D es M s ≤ a * 7 := by
    rw [hDe]
    exact maxL_le fun m hm => (cntE_le h4 m).trans (Nat.mul_le_mul_left _ (hM m hm))
  have hDX (M : List (List ℕ)) {s : ℕ} (hs : Btw ls 0 s) :
      D (ls.map fun i => (i, 1)) M s = maxL (cntM s) M := by
    change M.foldl _ 0 = _
    rw [foldl_congr_mem (o := max) 0 fun m _ => cntE_one hs m, foldl_max_eq]
    exact Nat.max_eq_right (Nat.zero_le _)
  have hDZ (M : List (List ℕ)) {s : ℕ} (hs : Btw ls 0 s) :
      D us M s = maxL (fun b => cntM s b + cntM (Nat.land s ph) b) M := by
    change M.foldl _ 0 = _
    rw [foldl_congr_mem (o := max) 0 fun m _ => cntE_eq he hs m, foldl_max_eq]
    exact Nat.max_eq_right (Nat.zero_le _)
  set X := D (ls.map fun i => (i, 1)) cs with hX
  let Y (c : ℕ × ℕ × List (List (List ℕ))) (s : ℕ) : ℕ :=
    1023 + 2 * (2 + c.1) * X s - (8 * sumE s us + sumL (fun M => D us M s) c.2.2)
  have hsub (c : ℕ × ℕ × List (List (List ℕ))) (h : c ∈ chs) (s : ℕ) :
      8 * sumE s us + sumL (fun M => D us M s) c.2.2 ≤ 1023 := by
    have h3 := sumL_le (Ms := c.2.2) fun M hM => hD14 us 2 hw M ((hc c h).2.2 M hM).2 s
    have h4 := (hc c h).2.1
    have h5 := (sumE_le s us).trans hu
    omega
  have hY : foldC (2048 * laneOnes ls.length) (fun c => Nat.sub (Nat.add (Nat.mul 1023
      (laneOnes ls.length)) (Nat.mul (Nat.mul 2 (Nat.add 2 c.1)) (lan X ls 0))) (Nat.add
        (Nat.mul 8 (sumD (laneDigs us 1))) (sumA (fun M => foldA
          (maxA (2048 * laneOnes ls.length)) (laneDigs us 1) M 0) c.2.2))) chs
            (Nat.mul 1024 (laneOnes ls.length)) =
        lan (fun s => chs.foldl (fun v c => min v (Y c s)) 1024) ls 0 := by
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    rw [← lan_const 1024 ls 0]
    refine foldC_eq (fun _ => by norm_num) fun c h => ⟨?_, fun s => ?_⟩
    · rw [sumA_eq (G := D us) fun M hM => hD us hls.symm hw M ((hc c h).2.2 M hM).2,
        sumD_laneDigs us 1 0 hn hz, ← hls, one_mul]
      rw [← lan_const 1023 ls 0, ← lan_mul, ← lan_add, ← lan_mul, ← lan_add]
      exact lan_sub fun s _ => (hsub c h s).trans (by omega)
    · have h3 := hD14 _ 1 hw1 cs h7 s
      have h4 := (hc c h).1
      have h5 : 2 * (2 + c.1) * X s ≤ 12 * 7 := Nat.mul_le_mul (by omega) (by rw [hX]; omega)
      change 1023 + 2 * (2 + c.1) * X s - _ < 2048
      omega
  have hb : Btw ls 0 0 := .refl _ _
  have hz2 : Nat.land 0 ph = 0 := Nat.zero_and _
  rw [upA, force_eq, force_eq, h1, hlen]
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.succ_eq_add_one] at hY ⊢
  rw [hD _ h2 (fun e h => (hw1 e h).trans (by norm_num)) cs h7, hY, hD us hls.symm hw cs h7]
  congr 1
  · rw [← lan_const 1024 ls 0, ← lan_add, lanes_eq_lan _ 8 us 0 0 hn hz, ← hls]
    refine (lan_zero (fun s hs hb => ?_) ?_).symm
    · rw [zero_add, laneUp, Bool.eq_false_iff.2 fun h => hs (Nat.eq_of_beq_eq_true h),
        Bool.cond_false]
      refine (foldl_least' (fun c h => ?_) (by norm_num)).symm
      have h4 := hsub c h s
      have h3 : sumL (fun M => D us M s) c.2.2 =
          sumL (maxL fun b => cntM s b + cntM (Nat.land s ph) b) c.2.2 :=
        sumL_congr fun M _ => hDZ M hb
      change 1023 + 2 * (2 + c.1) * X s - (8 * sumE s us + sumL (fun M => D us M s) c.2.2) +
        1024 = _
      rw [h3] at h4 ⊢
      rw [show X s = maxL (cntM s) cs from hDX cs hb]
      omega
    · have h3 : ∀ es : List (ℕ × ℕ), sumE 0 es = 0 := fun es => by
        induction es with
        | nil => rfl
        | cons e es ih => rw [sumE, Nat.zero_testBit, Bool.cond_false, ih]
      have h4 : chs.foldl (fun v c => min v (Y c 0)) 1024 + 1024 = 2047 := by
        rw [foldl_least' (g := fun _ => 2047) (fun c h => ?_) (by norm_num)]
        · exact least2048_const (by norm_num) h0 fun _ _ => rfl
        · have h5 : sumL (fun M => D us M 0) c.2.2 = 0 := sumL_zero fun M _ => by
            rw [hDZ M hb, hz2]
            exact maxL_zero (fun m => by rw [cntM_zero]) M
          change 1023 + 2 * (2 + c.1) * X 0 - (8 * sumE 0 us + sumL (fun M => D us M 0) c.2.2) +
            1024 = _
          rw [h3, h5, show X 0 = maxL (cntM 0) cs from hDX cs hb, maxL_zero cntM_zero]
          simp
      rw [h4]
      rfl
  · have h3 (s : ℕ) : D us cs s ≤ 2 * X s := by
      rw [hX, hDe, hDe]
      refine maxL_le fun m hm => ?_
      refine le_trans ?_ (Nat.mul_le_mul_left 2 (le_maxL hm))
      have h4 (i : ℕ) : wtL i us ≤ 2 * wtL i (ls.map fun i => (i, 1)) := by
        by_cases h5 : i ∈ ls
        · have h6 : wtL i (ls.map fun i => (i, 1)) = 1 := wtL_eq (by rwa [h2]) fun e h7 _ => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.1 h7; rfl
          rw [h6]
          exact wtL_le hw
        · rw [wtL_eq_zero (by rwa [hls] at h5)]
          exact Nat.zero_le _
      clear hm
      induction m with
      | nil => exact Nat.zero_le _
      | cons i m ih =>
        have h5 := h4 i
        rw [cntE, cntE]
        cases Nat.testBit s i <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    rw [lanes_eq_lan _ 8 us 0 0 hn hz, ← hls, ← lan_const 8 ls 0, ← lan_mul,
      lan_sub fun s _ => h3 s, lan_min (fun _ => by norm_num) fun s => ?_]
    · refine lan_congr fun s hs => ?_
      rw [laneExc, show X s = maxL (cntM s) cs from hDX cs hs, hDZ cs hs]
    · have h4 := hD14 _ 1 hw1 cs h7 s
      have h5 : X s ≤ 7 := by rw [hX]; omega
      omega

end QED.DimReg.GaussCert

end
