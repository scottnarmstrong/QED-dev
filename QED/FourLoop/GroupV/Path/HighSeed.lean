/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound

/-!
# Relations with a power 8 in the seed

The test `checkSource` allows powers up to 7 in the seed of a relation of integration by parts, that
is digits up to 13, because it may change the loop momenta afterwards. A few relations have a seed
with the power 8. Here is a second test for them, without a change of the momenta. It writes the
relation of integration by parts for the seed `x` and the given relation as lists of monomials, each
with its label. For each label with a power of `z` and a power of `d - 4` the sum of the integers
must be zero, or the label belongs to a sector in which all integrals are zero.

* `relationTrue_of_checkHighSource`: a relation that passes the test is true.
* `SectorTest.result_high`: the result of a sector in which some relations have this test.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter Topology QED.DimReg QED.DimReg.GaussCert QED.Algebra.RatCert.Replay
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (Term comp dgt idx var)
open QED.Algebra.RowCert (Poly)

/-! ### Lists of monomials -/

/-- A sum over a list is the sum over the entries with a property and over the others. -/
private theorem sum_filter_add {α : Type} (p : α → Bool) (g : α → ℂ) : ∀ L : List α,
    ((L.filter p).map g).sum + ((L.filter fun u => !p u).map g).sum = (L.map g).sum
  | [] => by simp
  | u :: L => by
    rw [List.map_cons, List.sum_cons, ← sum_filter_add p g L]
    cases h : p u <;> simp [h] <;> ring

/-- If for each key the integers with this key have the sum zero, or the value of the key is zero,
then the whole sum is zero. -/
private theorem sum_eq_zero_of_keys {α : Type} [DecidableEq α] (g : α → ℂ) :
    ∀ (n : ℕ) (L : List (α × ℤ)), L.length ≤ n →
      (∀ u ∈ L, g u.1 = 0 ∨ ((L.filter fun v => decide (v.1 = u.1)).map Prod.snd).sum = 0) →
        (L.map fun u => (u.2 : ℂ) * g u.1).sum = 0
  | _, [], _, _ => by simp
  | n + 1, u :: L, hn, h => by
    have hn' : L.length ≤ n := by simpa using hn
    set K := u :: L with hK
    rw [← sum_filter_add (fun v => decide (v.1 = u.1))]
    have h1 : ((K.filter fun v => decide (v.1 = u.1)).map fun v => (v.2 : ℂ) * g v.1).sum = 0 := by
      have h2 : ((K.filter fun v => decide (v.1 = u.1)).map fun v => (v.2 : ℂ) * g v.1).sum =
          (((K.filter fun v => decide (v.1 = u.1)).map Prod.snd).sum : ℤ) * g u.1 := by
        rw [Int.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
        refine congrArg _ (List.map_congr_left fun v hv => ?_)
        rw [of_decide_eq_true (List.mem_filter.1 hv).2]
        rfl
      rw [h2]
      rcases h u List.mem_cons_self with h3 | h3 <;> simp [h3]
    rw [h1, zero_add]
    have h4 : (K.filter fun v => !decide (v.1 = u.1)).length ≤ n := by
      rw [hK, List.filter_cons]
      simpa using (List.length_filter_le _ L).trans hn'
    refine sum_eq_zero_of_keys g n _ h4 fun v hv => ?_
    obtain ⟨h5, h6⟩ := List.mem_filter.1 hv
    refine (h v h5).imp_right fun h7 => ?_
    rw [List.filter_filter, ← h7]
    refine congrArg (fun l => (List.map Prod.snd l).sum) (List.filter_congr fun w _ => ?_)
    by_cases h8 : w.1 = v.1
    · have h9 : ¬ v.1 = u.1 := by simpa using h6
      simp [h8, h9]
    · simp [h8]

/-! ### The test -/

/-- A label with a power of `z` and a power of `d - 4`, and an integer. -/
abbrev Monomial := (ℕ × ℕ × ℕ) × ℤ

/-- The value of a label with its powers. -/
noncomputable def keyValue (F : ℕ → ℂ) (z e : ℂ) (k : ℕ × ℕ × ℕ) : ℂ :=
  z ^ k.2.1 * e ^ k.2.2 * F k.1

/-- The monomials of the terms `l` of a relation of integration by parts for the seed `x`, times
`b`. -/
def templateMonomials (x : ℕ) (b : ℤ) (l : List Term) : List Monomial :=
  l.flatMap fun u => u.lin.map fun w =>
    ((x + shNum 14 u.sh - 16 ^ 14, if w.1 = 2 then 1 else 0, if w.1 = 1 then 1 else 0),
      b * (w.2.2 * comp (idx 14 x) w.2.1))

/-- The monomials of a relation between labels, times `a`. -/
def relationMonomials (a : ℤ) (r : Relation) : List Monomial :=
  r.list.flatMap fun u => (u.2.1.poly u.1).map fun v => ((u.2.2.key, v.1, v.2.1), a * v.2.2)

/-- The label `x` of the host `k` has digits from 1 to 14, the last three at most 6. -/
def checkSeed (k : Fin 17) (x : ℕ) : Bool :=
  decide (x / 16 ^ 14 = k) && (List.range 14).all fun a =>
    decide (1 ≤ dgt x a) && (decide (dgt x a ≤ 14) && decide (11 ≤ a → dgt x a ≤ 6))

/-- The label `x` belongs to a sector of the host `k` in which all integrals are zero: only lines of
the sector have a positive power. The digits may be 15. -/
def checkZeroLabel (k : Fin 17) (x : ℕ) : Bool :=
  decide (x / 16 ^ 14 = k) && (((List.range 14).all fun a => decide (11 ≤ a → dgt x a ≤ 6)) &&
    (zeros k).any fun y => (List.range 11).all fun a =>
      y.1.testBit a || decide (dgt x a ≤ 6))

/-- **The test of a relation with a power up to 8 in the seed.** The entries `x`, `al`, `be` and
`sw` of `m` are used as in `checkSource`: `al` times the relation is `be` times the relation of
integration by parts for the seed `x`, with the other sign if `sw` is true. The pair `o` has the
numbers of the derivative and of the vector. -/
def checkHighSource (m : RelationSource) (o : ℕ × ℕ) : Bool :=
  if h : m.x / 16 ^ 14 < 17 then
    let l := prob.relTerms (m.x / 16 ^ 14) (scal ⟨m.x / 16 ^ 14, h⟩) 0 o.1 o.2
    let L := relationMonomials m.al m.r ++ templateMonomials m.x (bif m.sw then m.be else -m.be) l
    decide (o.1 < 4) && (decide (o.2 ≤ 4) && (decide (m.al ≠ 0) &&
      (checkSeed ⟨m.x / 16 ^ 14, h⟩ m.x && ((l.all fun u => u.lin.all fun w => decide (w.1 < 3)) &&
        L.all fun u => checkZeroLabel ⟨m.x / 16 ^ 14, h⟩ u.1.1 ||
          decide (((L.filter fun v => decide (v.1 = u.1)).map Prod.snd).sum = 0)))))
  else false

/-! ### Its meaning -/

/-- An integral with a label that passes the test is zero. -/
private theorem packVal_eq_zero {d z : ℝ} (hd : Irr d) (h0 : 0 < d) (hz : z < 1) {k : Fin 17}
    {x : ℕ} (h : checkZeroLabel k x = true) : prob.packVal 14 d z x = 0 := by
  simp only [checkZeroLabel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨hk, hn, y, hy, hm⟩ := h
  have hK := sec_K k
  have hN := sec_N k
  rw [Prob.packVal_eq hK hk]
  refine (below k).val_zero (zerosOk k) hd h0 hz hy
    (off_idx hK fun a ha h => hn a ha (by rwa [hN] at h)) fun i hi => ?_
  have h1 := (hm i (by omega)).resolve_left (by simp [hi])
  change ((dgt x i : ℕ) : ℤ) - 6 ≤ 0
  omega

/-- The value of the monomials of the terms of a relation of integration by parts. -/
private theorem templateMonomials_sum (F : ℕ → ℂ) (z e : ℂ) (x : ℕ) (b : ℤ) (l : List Term)
    (h : ∀ u ∈ l, ∀ w ∈ u.lin, w.1 < 3) :
    ((templateMonomials x b l).map fun u => (u.2 : ℂ) * keyValue F z e u.1).sum =
      b * (l.map fun u => u.coeff e z 0 (idx 14 x) * F (x + shNum 14 u.sh - 16 ^ 14)).sum := by
  induction l with
  | nil => simp [templateMonomials]
  | cons u l ih =>
    have h1 : templateMonomials x b (u :: l) = (u.lin.map fun w =>
        ((x + shNum 14 u.sh - 16 ^ 14, if w.1 = 2 then 1 else 0, if w.1 = 1 then 1 else 0),
          b * (w.2.2 * comp (idx 14 x) w.2.1))) ++ templateMonomials x b l := rfl
    rw [h1, List.map_append, List.sum_append, ih fun v hv => h v (List.mem_cons_of_mem _ hv),
      List.map_cons, List.sum_cons, mul_add, Term.coeff, ← List.sum_map_mul_right]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    refine congrArg List.sum ?_
    refine List.map_congr_left fun w hw => ?_
    have h2 := h u List.mem_cons_self w hw
    simp only [Function.comp_apply, keyValue]
    obtain ⟨v, j, c⟩ := w
    simp only at h2
    interval_cases v <;> simp [var] <;> ring

/-- The value of the monomials of a relation between labels. -/
private theorem relationMonomials_sum (F : ℕ → ℂ) (d z : ℝ) (a : ℤ) (r : Relation) :
    ((relationMonomials a r).map fun u => (u.2 : ℂ) * keyValue F z ((d : ℂ) - 4) u.1).sum =
      a * (r.list.map fun u => pv (u.2.1.poly u.1) d z * F u.2.2.key).sum := by
  rw [relationMonomials]
  induction r.list with
  | nil => simp
  | cons u l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      mul_add, pv, Poly.eval, ← List.sum_map_mul_right]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    refine congrArg List.sum ?_
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, keyValue]
    push_cast
    ring

/-- **A relation that passes the test is true.** -/
theorem relationTrue_of_checkHighSource {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {m : RelationSource} {o : ℕ × ℕ} (h : checkHighSource m o = true) : RelationTrue l m.r := by
  intro Tb htb
  unfold checkHighSource at h
  split_ifs at h with hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set k : Fin 17 := ⟨m.x / 16 ^ 14, hk⟩
  refine ⟨∅, fun z h0 h7 _ => ?_⟩
  filter_upwards [hi, hl (lt_mem_nhds (by norm_num : (0 : ℝ) < 4))] with d hd h0d
  have hseed : prob.Seed 14 k m.x := by
    simp only [checkSeed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h4
    refine ⟨h4.1, fun a ha => ⟨(h4.2 a ha).1, (h4.2 a ha).2.1⟩, ?_⟩
    rw [sec_N k]
    exact fun a ha => (h4.2 a ha).2.2
  have h8 := relation_pack hd h7 k 0 h1 h2 hseed
  have h9 := sum_eq_zero_of_keys (keyValue (prob.packVal 14 d z) z ((d : ℂ) - 4)) _ _ le_rfl
    fun u hu => (h6 u hu).imp_left fun h10 => ?_
  · rw [List.map_append, List.sum_append, relationMonomials_sum,
      templateMonomials_sum _ _ _ _ _ _ h5] at h9
    have h10 : (m.al : ℂ) * (m.r.list.map fun u => pv (u.2.1.poly u.1) d z *
        prob.packVal 14 d z u.2.2.key).sum = 0 := by
      have h11 : ((prob.relTerms (m.x / 16 ^ 14) (scal k) 0 o.1 o.2).map fun u =>
          u.coeff ((d : ℂ) - 4) z 0 (idx 14 m.x) *
            prob.packVal 14 d z (m.x + shNum 14 u.sh - 16 ^ 14)).sum = 0 := h8
      rw [h11, mul_zero, add_zero] at h9
      exact_mod_cast h9
    rw [← (mul_eq_zero.1 h10).resolve_left (by exact_mod_cast h3), Relation.rel, List.map_map]
    refine congrArg _ (List.map_congr_left fun u hu => ?_)
    simp only [Function.comp_apply, id, htb u hu]
  · rw [keyValue, packVal_eq_zero hd h0d h7 h10, mul_zero]

/-! ### A sector with such relations -/

/-- The entries of `H` are put into the list `l`: each entry of `G` is the number of entries of `l`
before the next entry of `H`. -/
def insertAt {α : Type} : List ℕ → List α → List α → List α
  | g :: G, x :: H, l => l.take g ++ x :: insertAt G H (l.drop g)
  | _, _, l => l

/-- An entry of the new list comes from one of the two lists. -/
theorem mem_insertAt {α : Type} {y : α} : ∀ {G : List ℕ} {H l : List α}, y ∈ insertAt G H l →
    y ∈ H ∨ y ∈ l
  | [], _, _, h => .inr (by simpa [insertAt] using h)
  | _ :: _, [], _, h => .inr (by simpa [insertAt] using h)
  | g :: G, x :: H, l, h => by
    rw [insertAt, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact .inr (List.mem_of_mem_take h)
    · exact .inl List.mem_cons_self
    · exact (mem_insertAt h).imp (List.mem_cons_of_mem _) List.mem_of_mem_drop

/-- The test of all entries of `H`, each with its pair of `O`. -/
def checkHighSources : List RelationSource → List (ℕ × ℕ) → Bool
  | [], [] => true
  | m :: H, o :: O => checkHighSource m o && checkHighSources H O
  | _, _ => false

/-- An entry of an accepted list passes the test. -/
theorem checkHighSources_mem : ∀ {H : List RelationSource} {O : List (ℕ × ℕ)},
    checkHighSources H O = true → ∀ m ∈ H, ∃ o, checkHighSource m o = true
  | m :: H, o :: O, h, m', hm => by
    rw [checkHighSources, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    exacts [⟨o, h.1⟩, checkHighSources_mem h.2 m' hm]
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: _, [], h, _, _ => absurd (show false = true from h) (by simp)

/-- The labels that connect a sector with the other sectors, the list `Q` with the meanings of most
of its relations, and the list `H` with the meanings of the others. -/
structure HighLinkTest (N M : ℕ) (Tb : ℕ → Label) (R : List (List Relation))
    (Q : List (List RelationSource)) (H : List RelationSource) (O : List (ℕ × ℕ)) (G : List ℕ)
    (S : List (List StoredLabel)) (X Y : List (ℕ × StoredValue)) : Prop
    extends LabelTest N M Tb S X Y where
  /-- The meanings belong to the relations. -/
  sources : R.flatten = insertAt G (H.map RelationSource.r) (Q.flatten.map RelationSource.r)
  /-- The relations of the list `H` pass their test. -/
  high : checkHighSources H O = true

/-- **The result of a sector in which some relations have a seed with the power 8.** -/
theorem SectorTest.result_high {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ} {a b : ℕ}
    {R : List (List Relation)} {Q : List (List RelationSource)} {S : List (List StoredLabel)}
    {N M : ℕ} {Tb : ℕ → Label} {B : List RelationBlock} {X Y : List (ℕ × StoredValue)}
    {H : List RelationSource} {O : List (ℕ × ℕ)} {K : List ℕ}
    (h : SectorTest F t m q p G T a b R Q S) (hB : EliminationTest N M Tb R B)
    (hL : HighLinkTest N M Tb R Q H O K S X Y) : SectorResult F t m q X Y :=
  h.result_of_relations hB hL.toLabelTest fun l ha r hr => by
    rw [hL.sources] at hr
    rcases mem_insertAt hr with hr | hr
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      obtain ⟨o, ho⟩ := checkHighSources_mem hL.high u hu
      exact relationTrue_of_checkHighSource ha.le ha.irr ho
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      exact h.relationTrue ha.le ha.irr ha.sources u hu

end QED.FourLoop.GroupV.Path

end
