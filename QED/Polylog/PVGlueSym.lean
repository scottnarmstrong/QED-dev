/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue
public import QED.Polylog.PVGlue

/-!
# Symbolic evaluation of words with vanishing letters

`mwordGlueInf a V w` is a sum of products of words at infinity in nonnegative letters. Here the
letters are numbered and the kernel computes this sum. A `RootTable` lists, for one root `a`, the
letter `-a`, the letter `0`, the letters `c / (a + c)` and the letters `c + a`.
`symGlue_value` is the soundness theorem; it iterates over several roots.

`pathSum` replaces every letter of a word by its poles in one variable; `pathSum_eq` gives the
value in numbered letters.
-/

@[expose] public section

open Real Polynomial

namespace QED.Polylog

/-- Formal sum of products of words at infinity. -/
abbrev WordSum := List (ℤ × List (List ℕ))

/-- Value of a formal sum. -/
noncomputable def symVal (L : ℕ → ℝ) (S : WordSum) : ℝ :=
  (S.map fun p => (p.1 : ℝ) * (p.2.map fun w => mwordInf (w.map L)).prod).sum

/-- Product of formal sums. -/
def symMul (S T : WordSum) : WordSum :=
  S.flatMap fun p => T.map fun q => (p.1 * q.1, p.2 ++ q.2)

/-- Deconcatenation product with formal sums as values. -/
def symConv (f g : List ℕ → WordSum) : List ℕ → WordSum
  | [] => symMul (f []) (g [])
  | a :: w => symMul (f []) (g (a :: w)) ++ symConv (fun u => f (a :: u)) g w

/-- The operations on numbered letters at a root. -/
structure RootTable where
  /-- The root `a`. -/
  root : ℕ
  /-- The letter `1`. -/
  one : ℕ
  /-- The letters `-a`. -/
  vanish : ℕ → Bool
  /-- The letters `0`. -/
  zero : ℕ → Bool
  /-- The letter `c / (a + c)`. -/
  quot : ℕ → ℕ
  /-- The letter `c + a`. -/
  shift : ℕ → ℕ

/-- Symbolic form of `mwordMoebV`. -/
def symMoeb (T : RootTable) : List ℕ → List (ℤ × List ℕ)
  | [] => [(1, [])]
  | c :: w => (bif T.vanish c then [] else (symMoeb T w).map fun p => (p.1, T.quot c :: p.2)) ++
      (symMoeb T w).map fun p => (-p.1, T.one :: p.2)

/-- Symbolic form of `mwordTan`. -/
def symTan (T : RootTable) (w : List ℕ) : WordSum :=
  bif w.all T.zero then [((-1) ^ w.length, [List.replicate w.length T.root])] else []

/-- Symbolic form of `mwordTanV`. -/
def symTanV (T : RootTable) (w : List ℕ) : WordSum :=
  bif w.all T.vanish then [(1, [List.replicate w.length T.root])] else []

/-- Symbolic form of `mwordAt`. -/
def symAt (T : RootTable) : List ℕ → WordSum :=
  symConv (symTanV T) (symConv (fun u => (symMoeb T u).map fun p => (p.1, [p.2])) (symTan T))

/-- Symbolic form of `mwordGlueInf`. -/
def symGlue (T : RootTable) (V : List ℕ → WordSum) : List ℕ → WordSum :=
  symConv (fun x => V (x.map T.shift)) (symAt T)

/-- Remove empty words, which have the value `1`, and products with a word in the letter `o` only,
which vanish if `o = 1`. -/
def symPrune (o : ℕ) (S : WordSum) : WordSum :=
  S.filterMap fun p => bif p.2.any (fun w => !w.isEmpty && w.all (Nat.beq o)) then none else
    some (p.1, p.2.filter fun w => !w.isEmpty)

/-- A word at infinity. -/
def symInf (w : List ℕ) : WordSum := [(1, [w])]

variable {L : ℕ → ℝ}

theorem symVal_append (S T : WordSum) : symVal L (S ++ T) = symVal L S + symVal L T := by
  simp [symVal]

theorem symVal_mul (S T : WordSum) : symVal L (symMul S T) = symVal L S * symVal L T := by
  induction S with
  | nil => simp [symVal, symMul]
  | cons p S ih =>
    have h : symVal L (T.map fun q => (p.1 * q.1, p.2 ++ q.2)) =
        (p.1 : ℝ) * (p.2.map fun w => mwordInf (w.map L)).prod * symVal L T := by
      rw [symVal, symVal, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, List.map_append, List.prod_append, Int.cast_mul]
      ring
    rw [symMul, List.flatMap_cons, symVal_append, h, ← symMul, ih]
    simp only [symVal, List.map_cons, List.sum_cons]
    ring

theorem symConv_value {f g : List ℕ → WordSum} {F G : List ℝ → ℝ} {w : List ℕ}
    (h : ∀ u v, u ++ v = w → symVal L (f u) = F (u.map L) ∧ symVal L (g v) = G (v.map L)) :
    symVal L (symConv f g w) = mwordConv F G (w.map L) := by
  induction w generalizing f F with
  | nil => rw [symConv, symVal_mul, (h [] [] rfl).1, (h [] [] rfl).2]; rfl
  | cons a w ih =>
    rw [symConv, symVal_append, symVal_mul, (h [] _ rfl).1, (h [] _ rfl).2,
      ih (F := fun u => F (L a :: u)) fun u v huv => ⟨(h (a :: u) v (by simp [huv])).1,
        (h (a :: u) v (by simp [huv])).2⟩]
    rfl

/-- A word in one positive letter. -/
theorem mwordInf_replicate {a : ℝ} (ha : 0 < a) (n : ℕ) :
    mwordInf (List.replicate n a) = (-log a) ^ n / (n.factorial : ℝ) := by
  have hs (n : ℕ) : HPL.shuffle [a] (List.replicate n a) =
      List.replicate (n + 1) (List.replicate (n + 1) a) := by
    induction n with
    | zero => simp [HPL.shuffle, HPL.shuffleAux]
    | succ n ih =>
      rw [HPL.shuffle] at ih ⊢
      rw [List.replicate_succ (n := n), HPL.shuffleAux, ih]
      simp [List.replicate_succ]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mwordInf_mul [a] (List.replicate n a) (by simpa using ha.le)
      (fun r hr => (List.eq_of_mem_replicate hr) ▸ ha.le)
    rw [hs, mwordInf_singleton ha, ih, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, eq_div_iff (by positivity)]
    have h2 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp at h
    linarith

theorem symPrune_value {o : ℕ} (ho : L o = 1) (S : WordSum) :
    symVal L (symPrune o S) = symVal L S := by
  have h1 (l : List (List ℕ)) : ((l.filter fun w => !w.isEmpty).map fun w =>
      mwordInf (w.map L)).prod = (l.map fun w => mwordInf (w.map L)).prod := by
    induction l with
    | nil => rfl
    | cons w l ih => cases w <;> simp [ih]
  induction S with
  | nil => rfl
  | cons p S ih =>
    have e : symVal L (p :: S) = p.1 * (p.2.map fun w => mwordInf (w.map L)).prod + symVal L S := by
      simp [symVal]
    rw [symPrune, List.filterMap_cons, e, ← ih, symPrune]
    cases hb : p.2.any fun w => !w.isEmpty && w.all (Nat.beq o) with
    | false => simp [symVal, h1]
    | true =>
      obtain ⟨w, hw, h2⟩ := List.any_eq_true.1 hb
      rw [Bool.and_eq_true, List.all_eq_true] at h2
      have h3 : w.map L = List.replicate w.length 1 := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun r hr => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
        rw [← Nat.eq_of_beq_eq_true (h2.2 i hi), ho]
      have h4 : w.length ≠ 0 := fun h => by simp [List.length_eq_zero_iff.1 h] at h2
      have h5 : (p.2.map fun w => mwordInf (w.map L)).prod = 0 := by
        refine List.prod_eq_zero (List.mem_map.2 ⟨w, hw, ?_⟩)
        rw [h3, mwordInf_replicate one_pos, log_one, neg_zero, zero_pow h4, zero_div]
      simp [h5]

/-- The table is correct for the letters in `S`. -/
structure RootTable.Ok (T : RootTable) (L : ℕ → ℝ) (S : List ℕ) : Prop where
  pos : 0 < L T.root
  one : L T.one = 1
  vanish : ∀ i ∈ S, T.vanish i = true ↔ L i = -L T.root
  zero : ∀ i ∈ S, T.zero i = true ↔ L i = 0
  quot : ∀ i ∈ S, T.vanish i = false → L (T.quot i) = L i / (L T.root + L i)

variable {T : RootTable} {S : List ℕ} {w : List ℕ}

theorem symMoeb_value (h : T.Ok L S) (hw : ∀ i ∈ w, i ∈ S) (F : List ℝ → ℝ) :
    ((symMoeb T w).map fun p => (p.1 : ℝ) * F (p.2.map L)).sum =
      mwordComb (mwordMoebV (L T.root) (w.map L)) F := by
  induction w generalizing F with
  | nil => simp [symMoeb, mwordMoebV, mwordComb]
  | cons c w ih =>
    have ih := ih fun i hi => hw i (List.mem_cons_of_mem _ hi)
    have hc := hw c List.mem_cons_self
    rw [List.map_cons, mwordMoebV_cons, ← ih, ← ih, symMoeb, List.map_append, List.sum_append,
      sub_eq_add_neg]
    congr 1
    · cases hv : T.vanish c with
      | true =>
        have := (h.vanish c hc).1 hv
        simp [this]
      | false =>
        have h1 : L T.root + L c ≠ 0 := fun h' => by
          have := (h.vanish c hc).2 (by linarith)
          simp [hv] at this
        simp [h1, h.quot c hc hv, Function.comp_def]
    · rw [← neg_one_mul, ← List.sum_map_mul_left]
      simp [Function.comp_def, h.one]

theorem all_zeros {f : ℕ → Bool} {x : ℝ} (h : ∀ i ∈ w, f i = true ↔ L i = x) :
    w.all f = true ↔ MwordZeros x (w.map L) := by
  rw [List.all_eq_true]
  simp only [MwordZeros, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr h

theorem symAt_value (h : T.Ok L S) (hw : ∀ i ∈ w, i ∈ S) :
    symVal L (symAt T w) = mwordAt (L T.root) (w.map L) := by
  refine symConv_value fun u v huv => ⟨?_, symConv_value fun x y hxy => ⟨?_, ?_⟩⟩
  · have e := all_zeros (w := u) fun i hi => h.vanish i (hw i (huv ▸ List.mem_append_left _ hi))
    rw [symTanV, mwordTanV]
    by_cases hz : MwordZeros (-L T.root) (u.map L)
    · rw [e.2 hz, ite_eq_left hz]
      simp [symVal, mwordInf_replicate h.pos]
    · rw [Bool.eq_false_iff.2 fun h' => hz (e.1 h'), ite_eq_right hz]
      simp [symVal]
  · have hx : ∀ i ∈ x, i ∈ S := fun i hi =>
      hw i (huv ▸ List.mem_append_right _ (hxy ▸ List.mem_append_left _ hi))
    rw [mwordVal, ← symMoeb_value h hx]
    simp [symVal, Function.comp_def]
  · have e := all_zeros (w := y) fun i hi => h.zero i
      (hw i (huv ▸ List.mem_append_right _ (hxy ▸ List.mem_append_right _ hi)))
    rw [symTan, mwordTan]
    by_cases hz : MwordZeros 0 (y.map L)
    · rw [e.2 hz, ite_eq_left hz]
      simp only [Bool.cond_true, symVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.prod_cons, List.prod_nil, List.map_replicate, mwordInf_replicate h.pos,
        List.length_map, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [neg_pow (log _), add_zero, mul_one, mul_div_assoc, ← mul_assoc, ← mul_pow]
      simp
    · rw [Bool.eq_false_iff.2 fun h' => hz (e.1 h'), ite_eq_right hz]
      simp [symVal]

/-- **Soundness.** -/
theorem symGlue_value (h : T.Ok L S) (hw : ∀ i ∈ w, i ∈ S) {V : List ℕ → WordSum}
    {W : List ℝ → ℝ} {S' : List ℕ}
    (hS : ∀ i ∈ S, T.shift i ∈ S' ∧ L (T.shift i) = L i + L T.root)
    (hV : ∀ v, (∀ i ∈ v, i ∈ S') → symVal L (V v) = W (v.map L)) :
    symVal L (symGlue T V w) = mwordGlueInf (L T.root) W (w.map L) := by
  refine symConv_value fun u v huv => ⟨?_, symAt_value h fun i hi =>
    hw i (huv ▸ List.mem_append_right _ hi)⟩
  have hu : ∀ i ∈ u, i ∈ S := fun i hi => hw i (huv ▸ List.mem_append_left _ hi)
  rw [hV _ fun i hi => ?_]
  · rw [List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun i hi => (hS i (hu i hi)).2
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (hS j (hu j hj)).1

theorem symInf_value (w : List ℕ) : symVal L (symInf w) = mwordInf (w.map L) := by
  simp [symVal, symInf]

/-! ### Words along a path -/

/-- Replace every letter by its poles. A letter without poles gives `0`. -/
noncomputable def pathSum (r : ℕ → List ℝ) (F : List ℝ → ℝ) : List ℕ → ℝ
  | [] => F []
  | i :: w => ((r i).map fun c => pathSum r (fun v => F (c :: v)) w).sum

/-- All choices of poles. -/
def pathWords (r : ℕ → List ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | i :: w => (r i).flatMap fun k => (pathWords r w).map (k :: ·)

/-- All cuts of a word in two. -/
def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | a :: w => ([], a :: w) :: (splits w).map fun p => (a :: p.1, p.2)

theorem pathSum_eq (r : ℕ → List ℕ) (F : List ℝ → ℝ) (w : List ℕ) :
    pathSum (fun i => (r i).map L) F w = ((pathWords r w).map fun v => F (v.map L)).sum := by
  induction w generalizing F with
  | nil => simp [pathSum, pathWords]
  | cons i w ih =>
    simp only [pathSum, pathWords, ih, List.map_map, Function.comp_def, List.map_flatMap]
    generalize r i = l
    induction l with
    | nil => simp
    | cons k l ihl =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons] at ihl ⊢
      rw [ihl]

theorem mwordConv_splits (f g : List ℕ → ℝ) (w : List ℕ) :
    mwordConv f g w = ((splits w).map fun p => f p.1 * g p.2).sum := by
  induction w generalizing f with
  | nil => simp [mwordConv, splits]
  | cons a w ih => simp [mwordConv, splits, ih, Function.comp_def]

end QED.Polylog
