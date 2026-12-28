/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineSplit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the open line with two spatial insertions

Each spatial insertion has a factor of the photon momentum of its line, after the sum over its
index and the external momentum.

* `pair_apart`, `pair_apart_same`, `pair_joint`, `pair_joint_same`: the two insertions on two lines
  or on one line, with the two indices of the external projection or with one index in common;
* `split_two`: the open line with two spatial insertions is the sum of `twoTerms`.
-/

@[expose] public section

open QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom Term ix sl el IsForm one countF_site one_idx one_vec)

namespace QED.FourLoop.LoopD

variable {F : Type*} [Field F]

section Words

variable {V : Type*} [AddCommGroup V]

/-- The word with two insertions on two lines and two indices. -/
def wordA (d : F) (B : V → V → F) (p k k' : V) (a b c e : List (Factor V)) (i i' : Fin 2)
    (g h : Fin 3) : F :=
  wordTrace d B 1 (a ++ spat p 4 i :: spat p 5 i' ::
    (b ++ (side p k g).1 :: spat p 4 i :: (side p k g).2 ::
      (c ++ (side p k' h).1 :: spat p 5 i' :: (side p k' h).2 :: e)))

/-- The word with two insertions on two lines and one index. -/
def wordJ (d : F) (B : V → V → F) (p k k' : V) (a b c e : List (Factor V)) (i : Fin 2)
    (g h : Fin 3) : F :=
  wordTrace d B 1 (a ++ (b ++ (side p k g).1 :: spat p 4 i :: (side p k g).2 ::
    (c ++ (side p k' h).1 :: spat p 4 i :: (side p k' h).2 :: e)))

/-- The word with two insertions on one line and two indices. -/
def wordA₁ (d : F) (B : V → V → F) (p k v : V) (a b c e : List (Factor V)) (i i' : Fin 2)
    (g : Fin 3) : F :=
  wordTrace d B 1 (a ++ spat p 4 i :: spat p 5 i' ::
    (b ++ (side p k g).1 :: spat p 4 i :: (side p k g).2 ::
      spat p 5 i' :: .prop v :: (c ++ e)))

/-- The word with two insertions on one line and one index. -/
def wordJ₁ (d : F) (B : V → V → F) (p k v : V) (a b c e : List (Factor V)) (i : Fin 2)
    (g : Fin 3) : F :=
  wordTrace d B 1 (a ++ (b ++ (side p k g).1 :: spat p 4 i :: (side p k g).2 ::
    spat p 4 i :: .prop v :: (c ++ e)))

variable {B : V → V → F} (hB : IsForm B) (d : F)
  {p k k' : V} {a b c e : List (Factor V)}

omit [AddCommGroup V] in
theorem countF_spat (p : V) (q s : ℕ) (i : Fin 2) (w : List (Factor V)) :
    countF s (spat p q i :: w) = (if i = 0 ∧ q = s then 1 else 0) + countF s w := by
  fin_cases i <;> simp [spat, countF_site]

theorem countF_side₁ (s : ℕ) (g : Fin 3) (w : List (Factor V)) :
    countF s ((side p k g).1 :: w) = countF s w := (countF_side s g w).1

theorem countF_side₂ (s : ℕ) (g : Fin 3) (w : List (Factor V)) :
    countF s ((side p k g).2 :: w) = countF s w := (countF_side s g w).2

include hB

/-- One insertion with its second place in front. -/
theorem move_front (hp1 : B p p = -1) (q : ℕ) (hp : PairedF (a ++ (b ++ c)))
    (hq : countF q (a ++ (b ++ c)) = 0) : ∑ i, wordTrace d B 1 (a ++ spat p q i ::
        (b ++ (side p k 0).1 :: spat p q i :: (side p k 0).2 :: c)) =
      -∑ i, ∑ g : Fin 2, wordTrace d B 1 (a ++ spat p q i ::
        (b ++ (side p k g.succ).1 :: spat p q i :: (side p k g.succ).2 :: c)) := by
  have h := sum_front hB d (k := k) hp1 hp hq
  rw [Finset.sum_congr rfl fun i _ => Fin.sum_univ_succ _, Finset.sum_add_distrib] at h
  exact eq_neg_of_add_eq_zero_left h

/-- One insertion with its second place later in the word. -/
theorem move_later (hp1 : B p p = -1) (q : ℕ) (hp : PairedF (a ++ (b ++ c)))
    (hq : countF q (a ++ (b ++ c)) = 0) : ∑ i, wordTrace d B 1 (a ++ (side p k 0).1 ::
        spat p q i :: (side p k 0).2 :: (b ++ spat p q i :: c)) =
      -∑ i, ∑ g : Fin 2, wordTrace d B 1 (a ++ (side p k g.succ).1 ::
        spat p q i :: (side p k g.succ).2 :: (b ++ spat p q i :: c)) := by
  have h := sum_later hB d (k := k) hp1 hp hq
  rw [Finset.sum_congr rfl fun i _ => Fin.sum_univ_succ _, Finset.sum_add_distrib] at h
  exact eq_neg_of_add_eq_zero_left h

variable (hp1 : B p p = -1) (hp : PairedF (a ++ (b ++ (c ++ e))))
  (h4 : countF 4 (a ++ (b ++ (c ++ e))) = 0) (h5 : countF 5 (a ++ (b ++ (c ++ e))) = 0)
include hp1 hp h4 h5

/-- **Two insertions on two lines**, with two indices. -/
theorem pair_apart :
    let w := wordA d B p k k' a b c e
    ∑ i, ∑ i', w i i' 0 0 = ∑ i, ∑ i', ∑ g : Fin 2, ∑ h : Fin 2, w i i' g.succ h.succ := by
  intro w
  have e1 (i' : Fin 2) : ∑ i, w i i' 0 0 = -∑ i, ∑ g : Fin 2, w i i' g.succ 0 :=
    move_front hB d hp1 4 (a := a) (b := spat p 5 i' :: b)
      (c := c ++ (side p k' 0).1 :: spat p 5 i' :: (side p k' 0).2 :: e) (fun s => by
        have h1 := hp s
        simp only [countF_append, countF_spat, countF_side₁, countF_side₂, List.cons_append] at *
        split_ifs with h
        · obtain ⟨-, rfl⟩ := h; omega
        · omega) (by
        simp only [countF_append, countF_spat, countF_side₁, countF_side₂, List.cons_append] at *
        simp only [show ¬(5 : ℕ) = 4 by decide, and_false, ite_false]; omega)
  have e2 (i g : Fin 2) : ∑ i', w i i' g.succ 0 = -∑ i', ∑ h : Fin 2, w i i' g.succ h.succ := by
    have := move_front hB d hp1 5 (k := k') (a := a ++ [spat p 4 i])
      (b := b ++ (side p k g.succ).1 :: spat p 4 i :: (side p k g.succ).2 :: c) (c := e)
      (fun s => by
        have h1 := hp s
        simp only [countF_append, countF_spat, countF_side₁, countF_side₂, countF_nil] at *
        split_ifs with h
        · obtain ⟨-, rfl⟩ := h; omega
        · omega) (by
        simp only [countF_append, countF_spat, countF_side₁, countF_side₂, countF_nil] at *
        simp only [show ¬(4 : ℕ) = 5 by decide, and_false, ite_false]; omega)
    simpa only [w, wordA, wordJ, wordA₁, wordJ₁, List.append_assoc, List.cons_append,
      List.nil_append] using this
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i' _ => e1 i', Finset.sum_neg_distrib,
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ => e2 i g, Finset.sum_neg_distrib, neg_neg,
    Finset.sum_comm]

omit h5 in
/-- **Two insertions on two lines**, with one index in common. -/
theorem pair_joint :
    let w := wordJ d B p k k' a b c e
    ∑ i, w i 0 0 = ∑ i, ∑ g : Fin 2, ∑ h : Fin 2, w i g.succ h.succ := by
  intro w
  have e1 : ∑ i, w i 0 0 = -∑ i, ∑ g : Fin 2, w i g.succ 0 := by
    have := move_later hB d hp1 4 (k := k) (a := a ++ b) (b := c ++ [(side p k' 0).1])
      (c := (side p k' 0).2 :: e) (fun s => by
        have h1 := hp s
        simp only [countF_append, countF_side₁, countF_side₂, countF_nil] at *
        omega) (by
        simp only [countF_append, countF_side₁, countF_side₂, countF_nil] at *
        omega)
    simpa only [w, wordA, wordJ, wordA₁, wordJ₁, List.append_assoc, List.cons_append,
      List.nil_append] using this
  have e2 (g : Fin 2) : ∑ i, w i g.succ 0 = -∑ i, ∑ h : Fin 2, w i g.succ h.succ := by
    have := move_front hB d hp1 4 (k := k') (a := a ++ (b ++ [(side p k g.succ).1]))
      (b := (side p k g.succ).2 :: c) (c := e) (fun s => by
        have h1 := hp s
        simp only [countF_append, countF_side₁, countF_side₂, countF_nil, List.cons_append] at *
        omega) (by
        simp only [countF_append, countF_side₁, countF_side₂, countF_nil, List.cons_append] at *
        omega)
    simpa only [w, wordA, wordJ, wordA₁, wordJ₁, List.append_assoc, List.cons_append,
      List.nil_append] using this
  rw [e1, Finset.sum_comm, Finset.sum_congr rfl fun g _ => e2 g, Finset.sum_neg_distrib, neg_neg,
    Finset.sum_comm]

/-- **Two insertions on one line**, with two indices. -/
theorem pair_apart_same (v : V) :
    let w := wordA₁ d B p k v a b c e
    ∑ i, ∑ i', w i i' 0 = -∑ i, ∑ i', ∑ g : Fin 2, w i i' g.succ := by
  intro w
  have e1 (i' : Fin 2) : ∑ i, w i i' 0 = -∑ i, ∑ g : Fin 2, w i i' g.succ :=
    move_front hB d hp1 4 (a := a) (b := spat p 5 i' :: b)
      (c := spat p 5 i' :: .prop v :: (c ++ e)) (fun s => by
        have h1 := hp s
        simp only [countF_append, countF_spat, countF_prop, List.cons_append] at *
        split_ifs with h
        · obtain ⟨-, rfl⟩ := h; omega
        · omega) (by
        simp only [countF_append, countF_spat, countF_prop, List.cons_append] at *
        simp only [show ¬(5 : ℕ) = 4 by decide, and_false, ite_false]; omega)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i' _ => e1 i', Finset.sum_neg_distrib,
    Finset.sum_comm]

omit h5 in
/-- **Two insertions on one line**, with one index in common. -/
theorem pair_joint_same (v : V) :
    let w := wordJ₁ d B p k v a b c e
    ∑ i, w i 0 = -∑ i, ∑ g : Fin 2, w i g.succ := by
  intro w
  have := move_later hB d hp1 4 (k := k) (a := a ++ b) (b := []) (c := .prop v :: (c ++ e))
    (fun s => by
      have h1 := hp s
      simp only [countF_append, countF_prop, List.nil_append] at *
      omega) (by
      simp only [countF_append, countF_prop, List.nil_append] at *
      omega)
  simpa only [w, wordA, wordJ, wordA₁, wordJ₁, List.append_assoc, List.nil_append] using this

end Words

/-! ### The open line -/

/-- The two values of a spatial insertion as factors of the open line. -/
def sp (q : ℕ) : Fin 2 → Factor Mom := ![ix q, pp]

/-- The two terms of `gain`. -/
def gainT (j : Fin 3) (z : Factor Mom) : Fin 2 → Term :=
  ![⟨-1, [sl (k j), z, el (k j)], [4 + j.val, 4 + j.val]⟩,
    ⟨-1, [.prop LoopC.ext, z, sl (k j)], [4 + j.val, 4 + j.val]⟩]

/-- The two terms of `gainTwo`. -/
def gainS (j : Fin 3) (z z' : Factor Mom) (g : Fin 2) : Term :=
  join (gainT j z g) ⟨1, [z', el (k j)], [4 + j.val]⟩

/-- One insertion on each of two lines. -/
def two (i j : Fin 3) (s t : Term) : Fin 3 → Term :=
  Function.update (Function.update plain i s) j t

/-- Two insertions on one line. -/
def same (i : Fin 3) (s : Term) : Fin 3 → Term := Function.update plain i s

theorem pairPlain_eq (f : List (Factor Mom)) (z z' : Factor Mom) : pairPlain f z z' =
    [openTerm f (same 0 (insert₂ 0 z z')), openTerm f (two 0 1 (insert₁ 0 z) (insert₁ 1 z')),
      openTerm f (two 0 2 (insert₁ 0 z) (insert₁ 2 z')), openTerm f (same 1 (insert₂ 1 z z')),
      openTerm f (two 1 2 (insert₁ 1 z) (insert₁ 2 z')), openTerm f (same 2 (insert₂ 2 z z'))] :=
  rfl

theorem pairTerms_eq (f : List (Factor Mom)) (z z' : Factor Mom) : pairTerms f z z' =
    let s (i : Fin 3) (g : Fin 2) := openTerm f (same i (gainS i z z' g))
    let t (i j : Fin 3) (g h : Fin 2) := openTerm f (two i j (gainT i z g) (gainT j z' h))
    [s 0 0, s 0 1, t 0 1 0 0, t 0 1 0 1, t 0 1 1 0, t 0 1 1 1, t 0 2 0 0, t 0 2 0 1, t 0 2 1 0,
      t 0 2 1 1, s 1 0, s 1 1, t 1 2 0 0, t 1 2 0 1, t 1 2 1 0, t 1 2 1 1, s 2 0, s 2 1] := rfl

variable {d : F} {B : Mom → Mom → F} {ℓ : ℕ → F} {σ : ℕ → Letter Mom}

section Sums

variable {x : F}

theorem sum_scale₃ {u : Fin 2 → Fin 2 → F} {v : Fin 2 → Fin 2 → Fin 2 → Fin 2 → F}
    {w : Fin 2 → Fin 2 → Fin 3 → Fin 3 → F} (x : F)
    (h : ∑ i, ∑ i', w i i' 0 0 = ∑ i, ∑ i', ∑ g : Fin 2, ∑ h : Fin 2, w i i' g.succ h.succ)
    (hu : ∀ i i', u i i' = x * w i i' 0 0)
    (hv : ∀ i i' g h, v i i' g h = x * w i i' g.succ h.succ) :
    ∑ i, ∑ i', u i i' = ∑ i, ∑ i', ∑ g, ∑ h, v i i' g h := by
  simp only [hu, hv, ← Finset.mul_sum, h]

theorem sum_scale₂ {u : Fin 2 → F} {v : Fin 2 → Fin 2 → Fin 2 → F}
    {w : Fin 2 → Fin 3 → Fin 3 → F} (x : F)
    (h : ∑ i, w i 0 0 = ∑ i, ∑ g : Fin 2, ∑ h : Fin 2, w i g.succ h.succ)
    (hu : ∀ i, u i = x * w i 0 0) (hv : ∀ i g h, v i g h = x * w i g.succ h.succ) :
    ∑ i, u i = ∑ i, ∑ g, ∑ h, v i g h := by
  simp only [hu, hv, ← Finset.mul_sum, h]

theorem sum_scale₁ {u : Fin 2 → Fin 2 → F} {v : Fin 2 → Fin 2 → Fin 2 → F}
    {w : Fin 2 → Fin 2 → Fin 3 → F} (x : F)
    (h : ∑ i, ∑ i', w i i' 0 = -∑ i, ∑ i', ∑ g : Fin 2, w i i' g.succ)
    (hu : ∀ i i', u i i' = x * w i i' 0) (hv : ∀ i i' g, v i i' g = -x * w i i' g.succ) :
    ∑ i, ∑ i', u i i' = ∑ i, ∑ i', ∑ g, v i i' g := by
  simp only [hu, hv, ← Finset.mul_sum, h]
  ring

theorem sum_scale₀ {u : Fin 2 → F} {v : Fin 2 → Fin 2 → F}
    {w : Fin 2 → Fin 3 → F} (x : F) (h : ∑ i, w i 0 = -∑ i, ∑ g : Fin 2, w i g.succ)
    (hu : ∀ i, u i = x * w i 0) (hv : ∀ i g, v i g = -x * w i g.succ) :
    ∑ i, u i = ∑ i, ∑ g, v i g := by
  simp only [hu, hv, ← Finset.mul_sum, h]
  ring

end Sums

theorem sub_sp (hσ : Outer σ) (i : Fin 2) : (sp 4 i).sub σ = spat LoopC.ext 4 i ∧
    (sp 5 i).sub σ = spat LoopC.ext 5 i := by
  fin_cases i
  · exact ⟨congrArg Factor.site hσ.four, congrArg Factor.site hσ.five⟩
  · exact ⟨rfl, rfl⟩

theorem sub_el (j : Fin 3) : (el (k j)).sub σ = .prop (LoopC.ext + k j) := rfl

/-- What the words need of the letters. -/
theorem outer_words (hσ : Outer σ) {w : List (Factor Mom)} (hw : ∀ q, countF q w =
    one q (σ 0) + one q (σ 1) + one q (σ 2) + one q (σ 3)) :
    PairedF w ∧ countF 4 w = 0 ∧ countF 5 w = 0 :=
  ⟨outer_pairs hσ hw, by rw [hw]; exact hσ.free 4 (.inl rfl),
    by rw [hw]; exact hσ.free 5 (.inr rfl)⟩

/-- The words of the open line with insertions, written out. -/
local macro "open_word " h:term : tactic => `(tactic| (
  simp only [wordA, wordJ, wordA₁, wordJ₁, termVal_open, two, same,
    Function.update_apply, insert₁, insert₂, gainT, gainS, join, plain, side,
    Matrix.cons_val, sub_el, noIdx_prop, noIdx_sl, (sub_sp $h _).1, (sub_sp $h _).2,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.prod_cons,
    List.prod_nil, Fin.isValue, Fin.reduceEq, ite_true, ite_false, Fin.reduceSucc,
    Fin.zero_eta, Fin.mk_one, Int.cast_one, Int.cast_neg, Int.cast_mul]
  ring))

section Apart

variable (hB : IsForm B) (hp1 : B LoopC.ext LoopC.ext = -1) (hσ : Outer σ)
include hB hp1 hσ

/-- Two indices, the lines `0` and `1`. -/
theorem apart_01 :
    ∑ i, ∑ i', termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (two 0 1 (insert₁ 0 (sp 4 i)) (insert₁ 1 (sp 5 i')))) =
    ∑ i, ∑ i', ∑ g, ∑ h, termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (two 0 1 (gainT 0 (sp 4 i) g) (gainT 1 (sp 5 i') h))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0)] ++
    ([.site (σ 1)] ++
      [.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)]))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₃ ((ℓ (4 + (0 : Fin 3).val))⁻¹ ^ 2 * (ℓ (4 + (1 : Fin 3).val))⁻¹ ^ 2 *
    (ℓ (4 + (2 : Fin 3).val))⁻¹)
    (pair_apart hB d hp1 (k := k 0) (k' := k 1)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0)])
    (c := [.site (σ 1)])
    (e := [.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)])
    h h4 h5) ?_ ?_
  · intro i i'
    open_word hσ
  · intro i i' g h
    fin_cases g <;> fin_cases h
    all_goals open_word hσ

/-- One index, the lines `0` and `1`. -/
theorem joint_01 :
    ∑ i, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (two 0 1 (insert₁ 0 (sp 4 i)) (insert₁ 1 (sp 4 i)))) =
    ∑ i, ∑ g, ∑ h, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (two 0 1 (gainT 0 (sp 4 i) g) (gainT 1 (sp 4 i) h))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0)] ++
    ([.site (σ 1)] ++
      [.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)]))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₂ ((ℓ (4 + (0 : Fin 3).val))⁻¹ ^ 2 * (ℓ (4 + (1 : Fin 3).val))⁻¹ ^ 2 *
    (ℓ (4 + (2 : Fin 3).val))⁻¹)
    (pair_joint hB d hp1 (k := k 0) (k' := k 1)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0)])
    (c := [.site (σ 1)])
    (e := [.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)])
    h h4) ?_ ?_
  · intro i
    open_word hσ
  · intro i g h
    fin_cases g <;> fin_cases h
    all_goals open_word hσ

/-- Two indices, the lines `0` and `2`. -/
theorem apart_02 :
    ∑ i, ∑ i', termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (two 0 2 (insert₁ 0 (sp 4 i)) (insert₁ 2 (sp 5 i')))) =
    ∑ i, ∑ i', ∑ g, ∑ h, termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (two 0 2 (gainT 0 (sp 4 i) g) (gainT 2 (sp 5 i') h))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0)] ++
    ([.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2)] ++
      [.site (σ 3)]))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₃ ((ℓ (4 + (0 : Fin 3).val))⁻¹ ^ 2 * (ℓ (4 + (2 : Fin 3).val))⁻¹ ^ 2 *
    (ℓ (4 + (1 : Fin 3).val))⁻¹)
    (pair_apart hB d hp1 (k := k 0) (k' := k 2)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0)])
    (c := [.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2)])
    (e := [.site (σ 3)])
    h h4 h5) ?_ ?_
  · intro i i'
    open_word hσ
  · intro i i' g h
    fin_cases g <;> fin_cases h
    all_goals open_word hσ

/-- One index, the lines `0` and `2`. -/
theorem joint_02 :
    ∑ i, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (two 0 2 (insert₁ 0 (sp 4 i)) (insert₁ 2 (sp 4 i)))) =
    ∑ i, ∑ g, ∑ h, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (two 0 2 (gainT 0 (sp 4 i) g) (gainT 2 (sp 4 i) h))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0)] ++
    ([.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2)] ++
      [.site (σ 3)]))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₂ ((ℓ (4 + (0 : Fin 3).val))⁻¹ ^ 2 * (ℓ (4 + (2 : Fin 3).val))⁻¹ ^ 2 *
    (ℓ (4 + (1 : Fin 3).val))⁻¹)
    (pair_joint hB d hp1 (k := k 0) (k' := k 2)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0)])
    (c := [.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2)])
    (e := [.site (σ 3)])
    h h4) ?_ ?_
  · intro i
    open_word hσ
  · intro i g h
    fin_cases g <;> fin_cases h
    all_goals open_word hσ

/-- Two indices, the lines `1` and `2`. -/
theorem apart_12 :
    ∑ i, ∑ i', termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (two 1 2 (insert₁ 1 (sp 4 i)) (insert₁ 2 (sp 5 i')))) =
    ∑ i, ∑ i', ∑ g, ∑ h, termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (two 1 2 (gainT 1 (sp 4 i) g) (gainT 2 (sp 5 i') h))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0),
    .prop (LoopC.ext + k 0), .site (σ 1)] ++
    ([.site (σ 2)] ++
      [.site (σ 3)]))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₃ ((ℓ (4 + (1 : Fin 3).val))⁻¹ ^ 2 * (ℓ (4 + (2 : Fin 3).val))⁻¹ ^ 2 *
    (ℓ (4 + (0 : Fin 3).val))⁻¹)
    (pair_apart hB d hp1 (k := k 1) (k' := k 2)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0), .prop (LoopC.ext + k 0), .site (σ 1)])
    (c := [.site (σ 2)])
    (e := [.site (σ 3)])
    h h4 h5) ?_ ?_
  · intro i i'
    open_word hσ
  · intro i i' g h
    fin_cases g <;> fin_cases h
    all_goals open_word hσ

/-- One index, the lines `1` and `2`. -/
theorem joint_12 :
    ∑ i, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (two 1 2 (insert₁ 1 (sp 4 i)) (insert₁ 2 (sp 4 i)))) =
    ∑ i, ∑ g, ∑ h, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (two 1 2 (gainT 1 (sp 4 i) g) (gainT 2 (sp 4 i) h))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0),
    .prop (LoopC.ext + k 0), .site (σ 1)] ++
    ([.site (σ 2)] ++
      [.site (σ 3)]))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₂ ((ℓ (4 + (1 : Fin 3).val))⁻¹ ^ 2 * (ℓ (4 + (2 : Fin 3).val))⁻¹ ^ 2 *
    (ℓ (4 + (0 : Fin 3).val))⁻¹)
    (pair_joint hB d hp1 (k := k 1) (k' := k 2)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0), .prop (LoopC.ext + k 0), .site (σ 1)])
    (c := [.site (σ 2)])
    (e := [.site (σ 3)])
    h h4) ?_ ?_
  · intro i
    open_word hσ
  · intro i g h
    fin_cases g <;> fin_cases h
    all_goals open_word hσ

/-- Two indices, both on the line `0`. -/
theorem apart_00 :
    ∑ i, ∑ i', termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (same 0 (insert₂ 0 (sp 4 i) (sp 5 i')))) =
    ∑ i, ∑ i', ∑ g, termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (same 0 (gainS 0 (sp 4 i) (sp 5 i') g))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0)] ++
    ([.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)] ++
      []))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₁ ((ℓ (4 + (0 : Fin 3).val))⁻¹ ^ 3 * (ℓ (4 + (1 : Fin 3).val))⁻¹ *
    (ℓ (4 + (2 : Fin 3).val))⁻¹)
    (pair_apart_same hB d hp1 (k := k 0)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0)])
    (c := [.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2), .prop (LoopC.ext + k 2),
      .site (σ 3)])
    (e := [])
    h h4 h5 (LoopC.ext + k 0)) ?_ ?_
  · intro i i'
    open_word hσ
  · intro i i' g
    fin_cases g
    all_goals open_word hσ

/-- One index, both insertions on the line `0`. -/
theorem joint_00 :
    ∑ i, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (same 0 (insert₂ 0 (sp 4 i) (sp 4 i)))) =
    ∑ i, ∑ g, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (same 0 (gainS 0 (sp 4 i) (sp 4 i) g))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0)] ++
    ([.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)] ++
      []))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₀ ((ℓ (4 + (0 : Fin 3).val))⁻¹ ^ 3 * (ℓ (4 + (1 : Fin 3).val))⁻¹ *
    (ℓ (4 + (2 : Fin 3).val))⁻¹)
    (pair_joint_same hB d hp1 (k := k 0)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0)])
    (c := [.site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2), .prop (LoopC.ext + k 2),
      .site (σ 3)])
    (e := [])
    h h4 (LoopC.ext + k 0)) ?_ ?_
  · intro i
    open_word hσ
  · intro i g
    fin_cases g
    all_goals open_word hσ

/-- Two indices, both on the line `1`. -/
theorem apart_11 :
    ∑ i, ∑ i', termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (same 1 (insert₂ 1 (sp 4 i) (sp 5 i')))) =
    ∑ i, ∑ i', ∑ g, termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (same 1 (gainS 1 (sp 4 i) (sp 5 i') g))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0),
    .prop (LoopC.ext + k 0), .site (σ 1)] ++
    ([.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)] ++
      []))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₁ ((ℓ (4 + (1 : Fin 3).val))⁻¹ ^ 3 * (ℓ (4 + (0 : Fin 3).val))⁻¹ *
    (ℓ (4 + (2 : Fin 3).val))⁻¹)
    (pair_apart_same hB d hp1 (k := k 1)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0), .prop (LoopC.ext + k 0), .site (σ 1)])
    (c := [.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)])
    (e := [])
    h h4 h5 (LoopC.ext + k 1)) ?_ ?_
  · intro i i'
    open_word hσ
  · intro i i' g
    fin_cases g
    all_goals open_word hσ

/-- One index, both insertions on the line `1`. -/
theorem joint_11 :
    ∑ i, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (same 1 (insert₂ 1 (sp 4 i) (sp 4 i)))) =
    ∑ i, ∑ g, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (same 1 (gainS 1 (sp 4 i) (sp 4 i) g))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0),
    .prop (LoopC.ext + k 0), .site (σ 1)] ++
    ([.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)] ++
      []))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₀ ((ℓ (4 + (1 : Fin 3).val))⁻¹ ^ 3 * (ℓ (4 + (0 : Fin 3).val))⁻¹ *
    (ℓ (4 + (2 : Fin 3).val))⁻¹)
    (pair_joint_same hB d hp1 (k := k 1)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0), .prop (LoopC.ext + k 0), .site (σ 1)])
    (c := [.site (σ 2), .prop (LoopC.ext + k 2), .site (σ 3)])
    (e := [])
    h h4 (LoopC.ext + k 1)) ?_ ?_
  · intro i
    open_word hσ
  · intro i g
    fin_cases g
    all_goals open_word hσ

/-- Two indices, both on the line `2`. -/
theorem apart_22 :
    ∑ i, ∑ i', termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (same 2 (insert₂ 2 (sp 4 i) (sp 5 i')))) =
    ∑ i, ∑ i', ∑ g, termVal d B ℓ σ (openTerm [.prop LoopC.ext, sp 4 i, sp 5 i']
      (same 2 (gainS 2 (sp 4 i) (sp 5 i') g))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0),
    .prop (LoopC.ext + k 0), .site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2)] ++
    ([.site (σ 3)] ++
      []))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₁ ((ℓ (4 + (2 : Fin 3).val))⁻¹ ^ 3 * (ℓ (4 + (0 : Fin 3).val))⁻¹ *
    (ℓ (4 + (1 : Fin 3).val))⁻¹)
    (pair_apart_same hB d hp1 (k := k 2)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0), .prop (LoopC.ext + k 0), .site (σ 1), .prop (LoopC.ext + k 1),
      .site (σ 2)])
    (c := [.site (σ 3)])
    (e := [])
    h h4 h5 (LoopC.ext + k 2)) ?_ ?_
  · intro i i'
    open_word hσ
  · intro i i' g
    fin_cases g
    all_goals open_word hσ

/-- One index, both insertions on the line `2`. -/
theorem joint_22 :
    ∑ i, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (same 2 (insert₂ 2 (sp 4 i) (sp 4 i)))) =
    ∑ i, ∑ g, termVal d B ℓ σ (openTerm [.prop LoopC.ext]
      (same 2 (gainS 2 (sp 4 i) (sp 4 i) g))) := by
  obtain ⟨h, h4, h5⟩ := outer_words hσ (w := [.prop LoopC.ext] ++ ([.site (σ 0),
    .prop (LoopC.ext + k 0), .site (σ 1), .prop (LoopC.ext + k 1), .site (σ 2)] ++
    ([.site (σ 3)] ++
      []))) fun q => by
    simp only [countF_append, countF_site, countF_prop, countF_nil]; omega
  refine sum_scale₀ ((ℓ (4 + (2 : Fin 3).val))⁻¹ ^ 3 * (ℓ (4 + (0 : Fin 3).val))⁻¹ *
    (ℓ (4 + (1 : Fin 3).val))⁻¹)
    (pair_joint_same hB d hp1 (k := k 2)
    (a := [.prop LoopC.ext])
    (b := [.site (σ 0), .prop (LoopC.ext + k 0), .site (σ 1), .prop (LoopC.ext + k 1),
      .site (σ 2)])
    (c := [.site (σ 3)])
    (e := [])
    h h4 (LoopC.ext + k 2)) ?_ ?_
  · intro i
    open_word hσ
  · intro i g
    fin_cases g
    all_goals open_word hσ

/-- **Two insertions**: the open line with two spatial insertions is the sum of the convergent
products. -/
theorem split_two :
    (lineM.map (termVal d B ℓ σ)).sum = (twoTerms.map (termVal d B ℓ σ)).sum := by
  have a00 := apart_00 (d := d) (ℓ := ℓ) hB hp1 hσ
  have a11 := apart_11 (d := d) (ℓ := ℓ) hB hp1 hσ
  have a22 := apart_22 (d := d) (ℓ := ℓ) hB hp1 hσ
  have a01 := apart_01 (d := d) (ℓ := ℓ) hB hp1 hσ
  have a02 := apart_02 (d := d) (ℓ := ℓ) hB hp1 hσ
  have a12 := apart_12 (d := d) (ℓ := ℓ) hB hp1 hσ
  have j00 := joint_00 (d := d) (ℓ := ℓ) hB hp1 hσ
  have j11 := joint_11 (d := d) (ℓ := ℓ) hB hp1 hσ
  have j22 := joint_22 (d := d) (ℓ := ℓ) hB hp1 hσ
  have j01 := joint_01 (d := d) (ℓ := ℓ) hB hp1 hσ
  have j02 := joint_02 (d := d) (ℓ := ℓ) hB hp1 hσ
  have j12 := joint_12 (d := d) (ℓ := ℓ) hB hp1 hσ
  simp only [Fin.sum_univ_two, sp, Matrix.cons_val]
    at a00 a11 a22 a01 a02 a12 j00 j11 j22 j01 j02 j12
  have e (q : ℕ) : spatial q = [ix q, pp] := rfl
  simp only [lineM, twoTerms, e, pairPlain_eq, pairTerms_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil]
  linear_combination a00 + a11 + a22 + a01 + a02 + a12 +
    j00 + j11 + j22 + j01 + j02 + j12

end Apart

end QED.FourLoop.LoopD

end
