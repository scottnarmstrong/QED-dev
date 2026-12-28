/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceColsExec

/-!
# Words with one more vector

The numbers of the letters have digits for three vectors. A fourth vector `p`, which is a generator,
can enter as an index that is already open: its site has the digit `6` or `7`, and the state at the
start has the component of `p` as a tag. The step at this site then gives the product with the
slashed vector `p`.

* `openTag`: the tags at the start;
* `OpenAt`: the number `r` has the letters of a word; the digits `6`, `7` are the vector `p`;
* `exec_put`: the sum over the directions of an open index, with the components of a vector, puts
  this vector in the place of the index;
* `runC_exec_open`: **the model computes the sum over the words**, for such a start.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.DimReg.FormalTrace
open QED.FourLoop.TraceModel (State Cols Quad Data dg Fine StepsOk isOpen kinds kind Paired)
open QED.FourLoop.TraceKernel (Steps)

variable {V' : Type*}

/-! ### The numbers of the letters -/

/-- The tags of the open indices: the generator `j` at each of them. -/
def openTag (j r : ℕ) : ℕ :=
  (if opn r 0 then j + 1 else 0) + 8 * if opn r 1 then j + 1 else 0

/-- The indices with both sites to come. -/
def two (r : ℕ) : Finset ℕ := (nms r).filter fun q => opn r q = false

/-- **The number `r` has the letters `z` of a word** at the sites in `P`. The digits `1`, `3`, `5`
are the vectors `y 1`, `y 3`, `y 5`, and the digits `6`, `7` are the vector `p`. The index `8 + j`
of the number has the name `σ j` in the word. The other sites have been passed. -/
structure OpenAt (P : Finset ℕ) (y : ℕ → V') (p : V') (r : ℕ) (σ : ℕ → ℕ) (z : ℕ → Letter V') :
    Prop where
  fine : Fine r
  start : ∀ s ∈ P, dg r s ≠ 0
  pass : Passed r P
  read : ∀ s ∈ P, z s = if dg r s ≤ 5 then .vec (y (dg r s)) else
    if dg r s ≤ 7 then .vec p else .idx (σ (dg r s - 8))
  inj : Set.InjOn σ (two r)

theorem kind_unique : ∀ a0 a1 a2 a3 a4 : Fin 3, let a : Fin 5 → Fin 3 := ![a0, a1, a2, a3, a4]
    Paired a = true → ∀ s, a s = 1 → ∀ t, a t ≠ 0 → t = s := by decide +kernel

/-- An open index has only one site. -/
theorem open_site {r q : ℕ} (hr : Fine r) (hq : q < 2) (h : opn r q = true) :
    ∃ s < 5, dg r s = 6 + q ∧ ∀ t < 5, dg r t = 6 + q ∨ dg r t = 8 + q → t = s := by
  rw [opn_lt hq] at h
  obtain ⟨s, hs⟩ := of_decide_eq_true h
  have h1 := kind_unique (kinds r q 0) (kinds r q 1) (kinds r q 2) (kinds r q 3) (kinds r q 4)
  have h2 : ![kinds r q 0, kinds r q 1, kinds r q 2, kinds r q 3, kinds r q 4] = kinds r q := by
    funext t; fin_cases t <;> rfl
  simp only [h2] at h1
  refine ⟨s, s.is_lt, TraceModel.kind_one.1 hs, fun t ht h3 => ?_⟩
  refine congrArg Fin.val (h1 (hr.pair q hq) s hs ⟨t, ht⟩ ?_)
  change kind q (dg r t) ≠ 0
  rcases h3 with h3 | h3
  · rw [TraceModel.kind_one.2 h3]; decide
  · rw [TraceModel.kind_two.2 h3]; decide

theorem mem_two {r q : ℕ} : q ∈ two r ↔ q ∈ nms r ∧ opn r q = false := mem_filter

theorem mem_two_of_digit {r s q : ℕ} (hr : Fine r) (hs : s < 5) (hq : q < 2)
    (h : dg r s = 8 + q) : q ∈ two r := by
  have h1 : q ∈ nms r := (mem_nms hq).2 (decide_eq_true ⟨⟨s, hs⟩, by
    change kind q (dg r s) ≠ 0
    rw [TraceModel.kind_two.2 h]; decide⟩)
  refine mem_two.2 ⟨h1, ?_⟩
  by_contra h2
  rw [Bool.not_eq_false] at h2
  obtain ⟨t, -, h3, h4⟩ := open_site hr hq h2
  have h5 := h4 s hs (.inr h)
  subst h5
  omega

theorem mem_nms_of_open {r q : ℕ} (hq : q < 2) (h : opn r q = true) : q ∈ nms r := by
  rw [opn_lt hq] at h
  obtain ⟨s, hs⟩ := of_decide_eq_true h
  exact (mem_nms hq).2 (decide_eq_true ⟨s, by rw [hs]; decide⟩)

theorem lt_two_of_mem {r q : ℕ} (h : q ∈ nms r) : q < 2 := mem_range.1 (mem_filter.1 h).1

/-! ### Steps with other letters -/

section Letters

variable {D : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {G : Gammas ℂ A D} {M : ℂ}
  {v : V' → Fin D → ℂ} {q : ℕ → V'} (x x' : Letter V')

/-- The steps depend only on the matrices of the letters. -/
theorem exec_letters {i i' : ℕ → Fin D} {z z' : ℕ → Letter V'} : ∀ {l : Steps}, Plain l →
    (∀ s ∈ sites l, letterEnd G v i (z s) = letterEnd G v i' (z' s)) → ∀ s : Four A,
      exec G M v i x x' (toSteps q z l) s = exec G M v i' x x' (toSteps q z' l) s
  | .done, _, _, _ => rfl
  | .line _ _, hn, _, _ => absurd hn id
  | .prop _ t, hn, h, _ => exec_letters (l := t) hn h _
  | .site k t, hn, h, s => by
    rw [toSteps, toSteps, exec_cons, exec_cons,
      exec_letters (l := t) hn fun s hs => h s (mem_insert_of_mem hs)]
    simp only [act, factorEnd, h k (mem_insert_self k _)]
  | .photon t, hn, h, _ => exec_letters (l := t) hn h _
  | .flip t, hn, h, _ => exec_letters (l := t) hn h _
  | .square _ t, hn, h, _ => exec_letters (l := t) hn h _

/-- The steps are linear in the last matrix. -/
theorem exec_linear (i : ℕ → Fin D) (z : ℕ → Letter V') : ∀ {l : Steps}, Plain l →
    ∃ Φ : A →ₗ[ℂ] A, ∀ s : Four A, (exec G M v i x x' (toSteps q z l) s).both = Φ s.both
  | .done, _ => ⟨LinearMap.id, fun _ => rfl⟩
  | .line _ _, hn => absurd hn id
  | .prop k t, hn => by
    obtain ⟨Φ, h⟩ := exec_linear i z (l := t) hn
    refine ⟨Φ ∘ₗ LinearMap.mulRight ℂ (factorEnd G M v i (.prop (q k))), fun s => ?_⟩
    rw [toSteps, exec_cons, h]
    simp only [act, Four.both_mul, Four.of, mul_zero, add_zero, sub_zero, LinearMap.comp_apply,
      LinearMap.mulRight_apply]
  | .site k t, hn => by
    obtain ⟨Φ, h⟩ := exec_linear i z (l := t) hn
    refine ⟨Φ ∘ₗ LinearMap.mulRight ℂ (factorEnd G M v i (.site (z k))), fun s => ?_⟩
    rw [toSteps, exec_cons, h]
    simp only [act, Four.both_mul, Four.of, mul_zero, add_zero, sub_zero, LinearMap.comp_apply,
      LinearMap.mulRight_apply]
  | .photon t, hn => by
    obtain ⟨Φ, h⟩ := exec_linear i z (l := t) hn
    refine ⟨Φ ∘ₗ aroundA G, fun s => ?_⟩
    rw [toSteps, exec_cons, h]
    simp only [act, photon, LinearMap.comp_apply, aroundA_apply]
  | .flip t, hn => by
    obtain ⟨Φ, h⟩ := exec_linear i z (l := t) hn
    exact ⟨Φ, fun s => by rw [toSteps, exec_cons, h]; simp only [act, Four.flip]⟩
  | .square k t, hn => by
    obtain ⟨Φ, h⟩ := exec_linear i z (l := t) hn
    refine ⟨Φ ∘ₗ (norm M v (q k) ^ 2 • LinearMap.id), fun s => ?_⟩
    rw [toSteps, exec_cons, h]
    simp only [act, scale, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- **A vector in the place of an index**: the sum over the directions of an index with one site,
with the components of the vector `p`. -/
theorem exec_put (τ : A →ₗ[ℂ] ℂ) {β : ℕ → Fin D} {z z' : ℕ → Letter V'} {n k : ℕ} {p : V'}
    (hk : z k = .idx n) (hk' : z' k = .vec p) : ∀ {l : Steps}, Once l → Plain l → k ∈ sites l →
    (∀ s ∈ sites l, s ≠ k → z s ≠ .idx n ∧ z' s = z s) → ∀ s : Four A,
      ∑ a, v p a * τ (exec G M v (Function.update β n a) x x' (toSteps q z l) s).both =
        τ (exec G M v β x x' (toSteps q z' l) s).both
  | .done, _, _, h, _, _ => absurd h (notMem_empty _)
  | .line _ _, _, hn, _, _, _ => absurd hn id
  | .prop j t, h1, hn, h, hz, s => by
    have e (a : Fin D) : act G M v (Function.update β n a) x x' (.factor (.prop (q j))) s =
        act G M v β x x' (.factor (.prop (q j))) s := by simp only [act, factorEnd]
    simp only [toSteps, exec_cons, e]
    exact exec_put τ hk hk' (l := t) h1 hn h hz _
  | .photon t, h1, hn, h, hz, _ => exec_put τ hk hk' (l := t) h1 hn h hz _
  | .flip t, h1, hn, h, hz, _ => exec_put τ hk hk' (l := t) h1 hn h hz _
  | .square _ t, h1, hn, h, hz, _ => exec_put τ hk hk' (l := t) h1 hn h hz _
  | .site j t, h1, hn, h, hz, s => by
    have same (a : Fin D) {s : ℕ} (h2 : z s ≠ .idx n ∧ z' s = z s) :
        letterEnd G v (Function.update β n a) (z s) = letterEnd G v β (z' s) := by
      rw [h2.2]
      rcases hs : z s with u | m
      · rfl
      · have h3 : m ≠ n := fun e => h2.1 (by rw [hs, e])
        exact congrArg G.g (Function.update_of_ne h3 _ _)
    simp only [toSteps, exec_cons]
    by_cases hj : j = k
    · subst hj
      have e (a : Fin D) := exec_letters (G := G) (M := M) (v := v) (q := q) x x' (l := t) hn
        (i := Function.update β n a) (i' := β) (z := z) (z' := z') fun s hs => same a
          (hz s (mem_insert_of_mem hs) fun e => h1.1 (e ▸ hs))
      obtain ⟨Φ, hΦ⟩ := exec_linear (G := G) (M := M) (v := v) (q := q) x x' β z' (l := t) hn
      have e1 (a : Fin D) : (act G M v (Function.update β n a) x x' (.factor (.site (z j)))
          s).both = s.both * G.g a := by
        rw [hk]
        simp only [act, factorEnd, letterEnd, Function.update_self, Four.both_mul, Four.of,
          mul_zero, add_zero, sub_zero]
      have e2 : (act G M v β x x' (.factor (.site (z' j))) s).both =
          s.both * G.slash (v p) := by
        rw [hk']
        simp only [act, factorEnd, letterEnd, Four.both_mul, Four.of, mul_zero, add_zero, sub_zero]
      simp only [e, hΦ, e1, e2, G.slash_apply, mul_sum, mul_smul_comm, map_sum, map_smul,
        smul_eq_mul]
    · have h2 := hz j (mem_insert_self j _) hj
      have e (a : Fin D) : act G M v (Function.update β n a) x x' (.factor (.site (z j))) s =
          act G M v β x x' (.factor (.site (z' j))) s := by
        simp only [act, factorEnd, same a h2]
      simp only [e]
      exact exec_put τ hk hk' (l := t) h1.2 hn ((mem_insert.1 h).resolve_left (Ne.symm hj))
        (fun s hs => hz s (mem_insert_of_mem hs)) _

end Letters

/-! ### The start -/

/-- The sum over the directions of indices with other names. -/
theorem sum_image {D : ℕ} {Q : Finset ℕ} {σ : ℕ → ℕ} (hσ : Set.InjOn σ Q) (i₀ : Fin D)
    {f : (ℕ → Fin D) → ℂ} (hf : ∀ β β', (∀ q ∈ Q, β q = β' q) → f β = f β') :
    ∑ i : Q → Fin D, f (names Q i₀ i) =
      ∑ i : ↥(Q.image σ) → Fin D, f fun j => names (Q.image σ) i₀ i (σ j) := by
  classical
  let e : Q ≃ ↥(Q.image σ) := Equiv.ofBijective
    (fun j => ⟨σ j, mem_image_of_mem σ j.2⟩)
    ⟨fun j k h => Subtype.ext (hσ j.2 k.2 (congrArg Subtype.val h)), fun j => by
      obtain ⟨k, hk, h⟩ := mem_image.1 j.2
      exact ⟨⟨k, hk⟩, Subtype.ext h⟩⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun i => ?_
  refine hf _ _ fun j hj => ?_
  have h1 : σ j ∈ Q.image σ := mem_image_of_mem σ hj
  rw [names, dite_eq_left hj, names, dite_eq_left h1]
  change _ = i (e.symm ⟨σ j, h1⟩)
  rw [show (⟨σ j, h1⟩ : ↥(Q.image σ)) = e ⟨j, hj⟩ from rfl, e.symm_apply_apply]

section Start

variable {D : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {G : Gammas ℂ A D} {V : ℕ → Fin D → ℂ}

/-- The letters of the number, with the vector `p` for the open indices in `o`. -/
def rawLetter (y : ℕ → V') (p : V') (r : ℕ) (o : ℕ → Bool) (s : ℕ) : Letter V' :=
  if dg r s ≤ 5 then .vec (y (dg r s)) else
    if dg r s ≤ 7 then if o (dg r s - 6) then .vec p else .idx (dg r s - 6) else .idx (dg r s - 8)

theorem val_openTag {j : ℕ} (hj : j < 5) (r : ℕ) (β : ℕ → Fin D) :
    val G V β (.single (128 * openTag j r) 1) =
      ((if opn r 0 then V j (β 0) else 1) * if opn r 1 then V j (β 1) else 1) • (1 : A) := by
  have h := val_single G V β (t := openTag j r) (b := 0) (by norm_num) 1
  rw [add_zero] at h
  have h1 : blade (vecs V β) 0 = 1 := by
    rw [blade, show bits 0 = [] by decide]
    rfl
  rw [h, h1, G.blade_one, one_mul]
  congr 1
  have h2 : ∀ j < 5, ∀ a b : Bool,
      let t := (if a then j + 1 else 0) + 8 * if b then j + 1 else 0
      dig 0 t = (if a then j + 1 else 0) ∧ dig 1 t = (if b then j + 1 else 0) ∧
        t.testBit 6 = false := by decide +kernel
  obtain ⟨h3, h4, h5⟩ := h2 j hj (opn r 0) (opn r 1)
  rw [tagVal, openTag, h3, h4, h5]
  cases opn r 0 <;> cases opn r 1 <;> simp [digit]

theorem leg_openTag {j : ℕ} (hj : j < 5) (r : ℕ) :
    (Finsupp.single (128 * openTag j r) 1 : State ℂ) ∈ Leg ℂ (opn r) := by
  have h2 : ∀ j < 5, ∀ a b : Bool,
      let t := (if a then j + 1 else 0) + 8 * if b then j + 1 else 0
      t < 128 ∧ (slot a (Nat.testBit 0 5) (dig 0 t) (t.testBit 6) &&
        slot b (Nat.testBit 0 6) (dig 1 t) (t.testBit 6)) = true := by decide +kernel
  obtain ⟨h3, h4⟩ := h2 j hj (opn r 0) (opn r 1)
  exact single_mem_leg (t := openTag j r) (b := 0) h3 (by norm_num) h4 1

variable {τ : A →ₗ[ℂ] ℂ} {W Q : ℕ → Fin D → ℂ} {E : Data ℂ} {v : V' → Fin D → ℂ} {y q : ℕ → V'}
  {l : Steps} {p : V'}

/-- **One word at the start.** -/
theorem word_open (hW : ∀ s, W s = v (y s)) (hl : StepsOk l) (h1 : Once l) (hn : Plain l)
    (hq : AllLines (fun k => v (q k) = Q k ∧ E.x k = norm E.mass v (q k)) l) {j : ℕ} (hj : j < 5)
    (hp : V j = v p) {r : ℕ} {σ : ℕ → ℕ} {z : ℕ → Letter V'} (h : OpenAt (sites l) y p r σ z)
    (x x' : Letter V') (i₀ : Fin D) :
    ∑ i : nms r → Fin D, (rests G τ W Q E.mass E.x l).f3 r (names (nms r) i₀ i)
        (val G V (names (nms r) i₀ i) (.single (128 * openTag j r) 1)) =
      ∑ i : ↥((two r).image σ) → Fin D, τ (exec G E.mass v (names ((two r).image σ) i₀ i) x x'
        (toSteps q z l) ⟨0, 0, 0, 1⟩).both := by
  have hs5 := sites_lt hl
  have digits (s) (hs : s ∈ sites l) : dg r s ≤ 5 ∨ (∃ n < 2, dg r s = 6 + n) ∨
      ∃ n < 2, dg r s = 8 + n := by
    have := h.fine.le s (hs5 s hs)
    rcases Nat.lt_or_ge (dg r s) 6 with h2 | h2
    · exact .inl (by omega)
    · rcases Nat.lt_or_ge (dg r s) 8 with h3 | h3
      · exact .inr (.inl ⟨dg r s - 6, by omega, by omega⟩)
      · exact .inr (.inr ⟨dg r s - 8, by omega, by omega⟩)
  -- the function of the directions, with the vector for the open indices in `o`
  let f (o : ℕ → Bool) (β : ℕ → Fin D) : ℂ := τ (exec G E.mass v β x x'
    (toSteps q (rawLetter y p r o) l) ⟨0, 0, 0, 1⟩).both
  have e1 (β : ℕ → Fin D) : (rests G τ W Q E.mass E.x l).f3 r β 1 = f (fun _ => false) β := by
    refine rests_exec_plain x x' hl h1 hn hq h.fine (fun s hs => ⟨hs5 s hs, ?_⟩) h.pass ⟨0, 0, 0, 1⟩
    rcases digits s hs with h2 | ⟨n, hn, h2⟩ | ⟨n, hn, h2⟩
    · rw [rawLetter, ite_eq_left h2, letterAt_vec W h2, hW]
      rfl
    · simp only [rawLetter, letterAt, h2, show ¬6 + n ≤ 5 by omega, show 6 + n ≤ 7 by omega,
        ite_true, ite_false, Bool.false_eq_true]
      rfl
    · simp only [rawLetter, letterAt, h2, show ¬8 + n ≤ 5 by omega, show ¬8 + n ≤ 7 by omega,
        ite_false]
      rfl
  -- one open index
  have e2 (o : ℕ → Bool) {n : ℕ} (hn2 : n < 2) (ho : opn r n = true) (h3 : o n = false)
      (β : ℕ → Fin D) : ∑ a, V j a * f o (Function.update β n a) =
        f (Function.update o n true) β := by
    obtain ⟨s, hs, h4, h5⟩ := open_site h.fine hn2 ho
    have hsl : s ∈ sites l := by
      by_contra h6
      have := h.pass s hs h6
      omega
    rw [hp]
    refine exec_put (k := s) x x' τ ?_ ?_ h1 hn hsl (fun t ht hts => ?_) _
    · rw [rawLetter, ite_eq_right (by omega), ite_eq_left (by omega), h4, Nat.add_sub_cancel_left,
        h3]
      rfl
    · rw [rawLetter, ite_eq_right (by omega), ite_eq_left (by omega), h4, Nat.add_sub_cancel_left,
        Function.update_self]
      rfl
    · rcases digits t ht with h6 | ⟨m, hm, h6⟩ | ⟨m, hm, h6⟩
      · simp only [rawLetter, ite_eq_left h6]
        exact ⟨by simp, trivial⟩
      · have h7 : m ≠ n := fun e => hts (h5 t (hs5 t ht) (.inl (by omega)))
        simp only [rawLetter, h6, show ¬6 + m ≤ 5 by omega, show 6 + m ≤ 7 by omega, ite_true,
          ite_false, Nat.add_sub_cancel_left, Function.update_of_ne h7]
        refine ⟨?_, trivial⟩
        split_ifs
        · simp
        · simpa using h7
      · have h7 : m ≠ n := fun e => hts (h5 t (hs5 t ht) (.inr (by omega)))
        simp only [rawLetter, h6, show ¬8 + m ≤ 5 by omega, show ¬8 + m ≤ 7 by omega, ite_false,
          Nat.add_sub_cancel_left]
        exact ⟨by simpa using h7, trivial⟩
  -- the end: all open indices are replaced
  have e3 : ∑ i : two r → Fin D, f (opn r) (names (two r) i₀ i) =
      ∑ i : ↥((two r).image σ) → Fin D, τ (exec G E.mass v (names ((two r).image σ) i₀ i) x x'
        (toSteps q z l) ⟨0, 0, 0, 1⟩).both := by
    have h2 (s) (hs : s ∈ sites l) : rawLetter y p r (opn r) s = if dg r s ≤ 5 then
        .vec (y (dg r s)) else if dg r s ≤ 7 then .vec p else .idx (dg r s - 8) := by
      rcases digits s hs with h2 | ⟨n, hn, h2⟩ | ⟨n, hn, h2⟩
      · simp only [rawLetter, ite_eq_left h2]
      · have h3 : opn r n = true := by
          rw [opn_lt hn]
          exact decide_eq_true ⟨⟨s, hs5 s hs⟩, TraceModel.kind_one.2 h2⟩
        simp only [rawLetter, h2, Nat.add_sub_cancel_left, h3, ite_true]
      · simp only [rawLetter, h2, show ¬8 + n ≤ 7 by omega, ite_false]
    rw [sum_image h.inj i₀ fun β β' hβ => ?_]
    · refine sum_congr rfl fun i _ => ?_
      refine congrArg (fun s : Four A => τ s.both) (exec_letters x x' hn (fun s hs => ?_) _)
      rw [h2 s hs, h.read s hs]
      split_ifs <;> rfl
    · refine congrArg (fun s : Four A => τ s.both) (exec_letters x x' hn (fun s hs => ?_) _)
      rw [h2 s hs]
      rcases digits s hs with h3 | ⟨n, hn, h3⟩ | ⟨n, hn, h3⟩
      · rw [ite_eq_left h3]; rfl
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), h3, Nat.add_sub_cancel_left]
        exact congrArg G.g (hβ n (mem_two_of_digit h.fine (hs5 s hs) hn h3))
  rw [← e3]
  simp only [val_openTag hj, map_smul, smul_eq_mul, e1]
  -- the four cases
  have out {n : ℕ} (hn2 : n < 2) (ho : opn r n = true) : n ∉ two r := fun h2 => by
    rw [(mem_two.1 h2).2] at ho
    exact absurd ho (by simp)
  have oe : ∀ n, 2 ≤ n → opn r n = false := fun n hn2 => by simp [opn, Nat.not_lt.2 hn2]
  have mem (n) : n ∈ nms r ↔ n < 2 ∧ (n ∈ two r ∨ opn r n = true) := by
    refine ⟨fun h2 => ⟨lt_two_of_mem h2, ?_⟩, fun h2 => h2.2.elim (fun h3 => (mem_two.1 h3).1)
      fun h3 => mem_nms_of_open h2.1 h3⟩
    by_cases h3 : opn r n = true
    · exact .inr h3
    · exact .inl (mem_two.2 ⟨h2, by simpa using h3⟩)
  rcases a0 : opn r 0 with _ | _ <;> rcases a1 : opn r 1 with _ | _
  · have h2 : nms r = two r := by
      ext n
      rw [mem n]
      refine ⟨fun h3 => h3.2.resolve_right fun h4 => ?_, fun h3 =>
        ⟨lt_two_of_mem (mem_two.1 h3).1, .inl h3⟩⟩
      have h5 := h3.1
      interval_cases n <;> simp_all
    have h3 : opn r = fun _ => false := by
      funext n
      rcases n with _ | _ | n
      exacts [a0, a1, oe _ (by omega)]
    rw [h2, h3]
    simp
  · have h2 : nms r = insert 1 (two r) := by
      ext n
      rw [mem n, mem_insert]
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · obtain ⟨h4, h5 | h5⟩ := h3
        · exact .inr h5
        · interval_cases n
          · simp_all
          · exact .inl rfl
      · rcases h3 with rfl | h3
        · exact ⟨by norm_num, .inr a1⟩
        · exact ⟨lt_two_of_mem (mem_two.1 h3).1, .inl h3⟩
    have h3 : opn r = Function.update (fun _ => false) 1 true := by
      funext n
      rcases n with _ | _ | n
      · rw [a0, Function.update_of_ne (by omega)]
      · rw [a1, Function.update_self]
      · rw [oe _ (by omega), Function.update_of_ne (by omega)]
    rw [h2, sum_names (out (by norm_num) a1) i₀ fun β => (((if (false : Bool) then V j (β 0) else 1)
      * if (true : Bool) then V j (β 1) else 1) * f (fun _ => false) β), h3]
    refine sum_congr rfl fun i _ => ?_
    rw [← e2 (fun _ => false) (by norm_num) a1 rfl]
    simp
  · have h2 : nms r = insert 0 (two r) := by
      ext n
      rw [mem n, mem_insert]
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · obtain ⟨h4, h5 | h5⟩ := h3
        · exact .inr h5
        · interval_cases n
          · exact .inl rfl
          · simp_all
      · rcases h3 with rfl | h3
        · exact ⟨by norm_num, .inr a0⟩
        · exact ⟨lt_two_of_mem (mem_two.1 h3).1, .inl h3⟩
    have h3 : opn r = Function.update (fun _ => false) 0 true := by
      funext n
      rcases n with _ | _ | n
      · rw [a0, Function.update_self]
      · rw [a1, Function.update_of_ne (by omega)]
      · rw [oe _ (by omega), Function.update_of_ne (by omega)]
    rw [h2, sum_names (out (by norm_num) a0) i₀ fun β => (((if (true : Bool) then V j (β 0) else 1)
      * if (false : Bool) then V j (β 1) else 1) * f (fun _ => false) β), h3]
    refine sum_congr rfl fun i _ => ?_
    rw [← e2 (fun _ => false) (by norm_num) a0 rfl]
    simp
  · have h2 : nms r = insert 0 (insert 1 (two r)) := by
      ext n
      rw [mem n, mem_insert, mem_insert]
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · obtain ⟨h4, h5 | h5⟩ := h3
        · exact .inr (.inr h5)
        · interval_cases n
          · exact .inl rfl
          · exact .inr (.inl rfl)
      · rcases h3 with rfl | rfl | h3
        · exact ⟨by norm_num, .inr a0⟩
        · exact ⟨by norm_num, .inr a1⟩
        · exact ⟨lt_two_of_mem (mem_two.1 h3).1, .inl h3⟩
    have h3 : opn r = Function.update (Function.update (fun _ => false) 0 true) 1 true := by
      funext n
      rcases n with _ | _ | n
      · rw [a0, Function.update_of_ne (by omega), Function.update_self]
      · rw [a1, Function.update_self]
      · rw [oe _ (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have h0 : 0 ∉ insert 1 (two r) := by
      rw [mem_insert]
      exact fun h4 => h4.elim (by norm_num) (out (by norm_num) a0)
    rw [h2, sum_names h0 i₀ fun β => (((if (true : Bool) then V j (β 0) else 1)
      * if (true : Bool) then V j (β 1) else 1) * f (fun _ => false) β),
      sum_names (out (by norm_num) a1) i₀ fun β => ∑ μ, (((if (true : Bool) then
        V j (Function.update β 0 μ 0) else 1) * if (true : Bool) then
          V j (Function.update β 0 μ 1) else 1) * f (fun _ => false) (Function.update β 0 μ)), h3]
    refine sum_congr rfl fun i _ => ?_
    rw [← e2 _ (by norm_num) a1 (Function.update_of_ne (by norm_num) _ _)]
    refine sum_congr rfl fun a _ => ?_
    rw [← e2 (fun _ => false) (by norm_num) a0 rfl, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Function.update_self, Function.update_of_ne (by norm_num), Function.update_self]
    simp only [ite_true]
    ring

variable (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (h4 : τ 1 = 4) {e : ℕ → ℕ → ℂ}
  (hE : IsData V W Q e E)

include hD hτ h4 hE in
/-- **The model computes the sum over the words**, for a list without insertions and a start in
which the vector `p`, the generator `j`, is at the open indices. -/
theorem runC_exec_open (hW : ∀ s, W s = v (y s)) (hl : StepsOk l) (h1 : Once l) (hn : Plain l)
    (hq : AllLines (fun k => v (q k) = Q k ∧ E.x k = norm E.mass v (q k)) l) {j : ℕ} (hj : j < 5)
    (hp : V j = v p) {ι : Type*} (S : Finset ι) {r : ι → ℕ} {σ : ι → ℕ → ℕ}
    {z : ι → ℕ → Letter V'} (hS : ∀ w ∈ S, OpenAt (sites l) y p (r w) (σ w) (z w)) (c : ι → ℂ)
    (i₀ : Fin D) (x x' : Letter V') :
    4 * (E.runC e l ⟨0, 0, 0, ∑ w ∈ S, c w • .single (r w)
        (.single (128 * openTag j (r w)) 1)⟩).s3 0 0 =
      ∑ w ∈ S, c w * ∑ i : ↥((two (r w)).image (σ w)) → Fin D,
        τ (exec G E.mass v (names ((two (r w)).image (σ w)) i₀ i) x x'
          (toSteps q (z w) l) ⟨0, 0, 0, 1⟩).both := by
  have hg : Good (sites l) (∑ w ∈ S, c w • (Finsupp.single (r w)
      (Finsupp.single (128 * openTag j (r w)) 1) : Cols ℂ)) :=
    good_sum _ _ fun w hw => Good.smul _ (good_single ⟨(hS w hw).fine, (hS w hw).start⟩
      (leg_openTag hj _))
  obtain ⟨h5, h6⟩ := tot_runC_plain (G := G) (i₀ := i₀) hD hτ hE hl h1 hn
    (X := ⟨0, 0, 0, ∑ w ∈ S, c w • .single (r w) (.single (128 * openTag j (r w)) 1)⟩) hg
  rw [tot_end hD hτ h4 h6] at h5
  rw [h5, map_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [map_smul, smul_eq_mul, tot_single, word_open hW hl h1 hn hq hj hp (hS w hw) x x' i₀]

end Start

end QED.FourLoop.TraceBlade.Code

end
