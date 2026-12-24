/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterSplit
public import QED.ThreeLoopE.SetEMassFac
import QED.ThreeLoopE.SetESplitEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Letters with a massive two-loop block

A term of the data with three photons whose blocks are a one-loop block (massive or sharp, one or
two lines) and a massive two-loop block.

* `massVal q N d a b`: the integral of the polynomial `N` in the atoms of `massTwoTab q` against
  `det ^ (-d/2) * exp (-H S)`, at the photon parameters `a`, `b`.
* `massVal_comb`: a polynomial in `d / 2` times one numerator plus another times a second.
* `letterEq_mass`: the kernel check of the split and the algebra of the values give `LetterEq`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.OneLetter
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- The value of the numerator `N` on the massive two-loop block `q`. -/
noncomputable def massVal (q : List (ℤ × ℤ)) (N : CPoly) (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin q.length), N.eval (fun i => mtAtom q a b (d / 2) i x) *
    massTwoW q a b (d / 2) x

/-- The value as a factor of `LVal`. -/
noncomputable def massC (q : List (ℤ × ℤ)) (N : CPoly) (d : ℂ) (a b : ℝ) : ℂ :=
  (massVal q N d.re a b : ℝ)

/-- The lines of the block are on the mass shell and have momenta in the positive quadrant. -/
def massOK (q : List (ℤ × ℤ)) : Bool :=
  q.all fun k => decide (0 ≤ k.1) && (decide (0 ≤ k.2) && decide (0 < k.1 + k.2))

theorem massOK_iff {q : List (ℤ × ℤ)} (h : massOK q = true) :
    ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2 := by
  simpa [massOK] using h

/-- Two numerators with coefficients that are polynomials in `d / 2`. -/
theorem massVal_comb {q : List (ℤ × ℤ)} (hq : massOK q = true) {N P₁ P₂ c₁ c₂ : CPoly}
    (h : ∀ v, N.eval v = c₁.eval v * P₁.eval v + c₂.eval v * P₂.eval v)
    (h₁ : c₁.usesOnly [q.length + 7] = true) (h₂ : c₂.usesOnly [q.length + 7] = true)
    {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal q N d a b = c₁.eval (fun _ => d / 2) * massVal q P₁ d a b +
      c₂.eval (fun _ => d / 2) * massVal q P₂ d a b := by
  have i (P : CPoly) : IntegrableOn (fun x => P.eval (fun i => mtAtom q a b (d / 2) i x) *
      massTwoW q a b (d / 2) x) (orth (Fin q.length)) :=
    (massTwoBlock q a b (d / 2) ha hb (by linarith) (massOK_iff hq)).integrable P
  have e {c : CPoly} (hc : c.usesOnly [q.length + 7] = true) (x : Fin q.length → ℝ) :
      c.eval (fun i => mtAtom q a b (d / 2) i x) = c.eval (fun _ => d / 2) :=
    CPoly.eval_of_usesOnly hc fun j hj => by
      obtain rfl := List.mem_singleton.1 hj
      rw [mtAtom_add]; rfl
  simp only [massVal]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i P₁).const_mul _) ((i P₂).const_mul _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [h, e h₁, e h₂]
  change _ = _ * (_ * massTwoW q a b (d / 2) x) + _ * (_ * massTwoW q a b (d / 2) x)
  ring

/-- The permutation `0, 1, 2 ↦ 2, 0, 1`. -/
def rot : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- The two blocks: the one-loop block with the photon `i` and the lines `l₁`, and the massive
two-loop block with the photons `j, k`, the momenta `q` and the lines `l₂`. -/
def massFs (N i j k : ℕ) (m : Bool) (l₁ : List ℕ) (q : List (ℤ × ℤ)) (l₂ : List ℕ) : List Fac :=
  [Blk.fac N ⟨i, l₁, m⟩, massTwoFac N j k q l₂]

/-- **`LetterEq` for a letter with a one-loop block and a massive two-loop block.** The permutation
`t` sends `0, 1, 2` to the photon of the one-loop block and the photons of the two-loop block. -/
theorem letterEq_massV {w : ℝ} {D : ThmR.Data} {r n : ℕ} (t : Equiv.Perm (Fin 3)) {m : Bool}
    {l₁ l₂ : List ℕ} {q : List (ℤ × ℤ)} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)}
    {num : List (CPoly × CPoly)} {ks : List ℕ} {L : List LVal}
    (h : Split.Valid ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      num.map fun p => [p.1, p.2]⟩ D (D.terms.getD r ⟨0, [], []⟩))
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      num.map fun p => [p.1, p.2]⟩ D (D.terms.getD r ⟨0, [], []⟩) ks = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : num.all (fun p => p.1.usesOnly (List.range (l₁.length + 3))) = true)
    (hL : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      ((w * (Real.exp (-(ks.map (ph a)).sum) * (num.map fun p =>
        oneVal m l₁.length d (a (t 0)) p.1 * massVal q p.2 d (a (t 1)) (a (t 2))).sum) : ℝ) : ℂ) =
          lsum L d (a ∘ t)) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) L := by
  refine letterEq_split_valid t (fun _ => (w : ℂ)) (fun d α _ => rfl) h (cst_eq hc)
    (fun d a => num.map fun p => [oneVal m l₁.length d (a (t 0)) p.1,
      massVal q p.2 d (a (t 1)) (a (t 2))]) (fun d h4 _ a ha => ?_) fun d h4 h5 a ha => ?_
  · obtain ⟨S, hS, hv⟩ := exists_block h1 (Nat.le_add_right 3 n) h4 ha
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp' b
    match b with
    | ⟨0, _⟩ =>
      have hu' := List.all_eq_true.1 hu p hp'
      have k := hS.val_eq (P := p.1) (by
        rw [show (Blk.fac (3 + n) ⟨t 0, l₁, m⟩).atoms.length = l₁.length + 3 by simp [Blk.fac]]
        exact hu')
      refine ⟨k.1, k.2.trans ((hv p.1).trans ?_)⟩
      simp [ph]
    | ⟨1, _⟩ =>
      exact massTwoFac_val (t 1).2 (t 2).2 hn hd hp (Nat.le_add_right 3 n) ha
        (by linarith : 0 ≤ d / 2) (massOK_iff hq) p.2
  · have e : ((num.map fun p => [oneVal m l₁.length d (a (t 0)) p.1,
        massVal q p.2 d (a (t 1)) (a (t 2))]).map fun vs => ∏ b : Fin 2, vs.getD b 0) =
        num.map fun p => oneVal m l₁.length d (a (t 0)) p.1 *
          massVal q p.2 d (a (t 1)) (a (t 2)) := by
      rw [List.map_map]
      exact List.map_congr_left fun p _ => by simp [Fin.prod_univ_two]
    rw [← hL d h4 h5 a ha, ← Complex.ofReal_mul]
    exact congrArg (fun x : List ℝ => ((w * (Real.exp (-(ks.map (ph a)).sum) * x.sum) : ℝ) : ℂ)) e

/-- `letterEq_massV` with the plain check of the split. -/
theorem letterEq_mass {w : ℝ} {D : ThmR.Data} {r n : ℕ} (t : Equiv.Perm (Fin 3)) {m : Bool}
    {l₁ l₂ : List ℕ} {q : List (ℤ × ℤ)} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)}
    {num : List (CPoly × CPoly)} {ks : List ℕ} {L : List LVal}
    (h : Split.check ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      num.map fun p => [p.1, p.2]⟩ D (D.terms.getD r ⟨0, [], []⟩) = true)
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      num.map fun p => [p.1, p.2]⟩ D (D.terms.getD r ⟨0, [], []⟩) ks = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : num.all (fun p => p.1.usesOnly (List.range (l₁.length + 3))) = true)
    (hL : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      ((w * (Real.exp (-(ks.map (ph a)).sum) * (num.map fun p =>
        oneVal m l₁.length d (a (t 0)) p.1 * massVal q p.2 d (a (t 1)) (a (t 2))).sum) : ℝ) : ℂ) =
          lsum L d (a ∘ t)) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) L :=
  letterEq_massV t (.of_check h) hc h1 hn hd hp hq hu hL

/-- The damping of the photon of a one-loop block: none for a massive block, `exp (-b)` for a sharp
one. -/
noncomputable def damp (m : Bool) (b : ℝ) : ℝ := bif m then 1 else Real.exp (-b)

theorem damp_eq (m : Bool) {i : ℕ} (hi : i < 3) (a : Fin 3 → ℝ) :
    Real.exp (-((bif m then [] else [i]).map (ph a)).sum) = damp m (a ⟨i, hi⟩) := by
  cases m <;> simp [damp, ph, hi]

theorem lsum_massC {q : List (ℤ × ℤ)} {G : CPoly} {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (t : Equiv.Perm (Fin 3)) (d : ℝ) (a : Fin 3 → ℝ) :
    lsum [.two c (cx f) (massC q G)] d (a ∘ t) =
      c d * (f d (a (t 0)) * massVal q G d (a (t 1)) (a (t 2))) := by
  simp [lsum, LVal.val, cx, massC]

section Values

variable {w : ℝ} {D : ThmR.Data} {r n : ℕ} (t : Equiv.Perm (Fin 3)) {m : Bool}
  {l₁ l₂ : List ℕ} {q : List (ℤ × ℤ)} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)}

/-- **One summand**: the value of the one-loop block with its damping and the weight is
`c d * f d b`. -/
theorem letterEq_mass₁V {P G : CPoly}
    (h : Split.Valid ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩))
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩) (bif m then [] else [(t 0 : ℕ)]) = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : P.usesOnly (List.range (l₁.length + 3)) = true) {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (hv : ∀ d b : ℝ, 4 < d → 0 < b →
      ((w * (damp m b * oneVal m l₁.length d b P) : ℝ) : ℂ) = c d * f d b) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) [.two c (cx f) (massC q G)] :=
  letterEq_massV t (num := [(P, G)]) h hc h1 hn hd hp hq (by simpa using hu)
    fun d h4 _ a ha => by
      rw [damp_eq m (t 0).2, lsum_massC, Fin.eta]
      have e := hv d (a (t 0)) h4 (ha _)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      push_cast at e ⊢
      linear_combination (massVal q G d (a (t 1)) (a (t 2)) : ℂ) * e

/-- `letterEq_mass₁V` with the plain check of the split. -/
theorem letterEq_mass₁ {P G : CPoly}
    (h : Split.check ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩) = true)
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩) (bif m then [] else [(t 0 : ℕ)]) = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : P.usesOnly (List.range (l₁.length + 3)) = true) {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (hv : ∀ d b : ℝ, 4 < d → 0 < b →
      ((w * (damp m b * oneVal m l₁.length d b P) : ℝ) : ℂ) = c d * f d b) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) [.two c (cx f) (massC q G)] :=
  letterEq_mass₁V t (.of_check h) hc h1 hn hd hp hq hu hv

/-- **One summand** with the value zero. -/
theorem letterEq_mass₀V {P G : CPoly}
    (h : Split.Valid ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩))
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩) (bif m then [] else [(t 0 : ℕ)]) = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : P.usesOnly (List.range (l₁.length + 3)) = true)
    (hv : ∀ d b : ℝ, 4 < d → 0 < b → oneVal m l₁.length d b P = 0) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) [] :=
  letterEq_massV t (num := [(P, G)]) h hc h1 hn hd hp hq (by simpa using hu)
    fun d h4 _ a ha => by simp [lsum, hv d (a (t 0)) h4 (ha _)]

/-- `letterEq_mass₀V` with the plain check of the split. -/
theorem letterEq_mass₀ {P G : CPoly}
    (h : Split.check ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩) = true)
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps, [[P, G]]⟩ D
      (D.terms.getD r ⟨0, [], []⟩) (bif m then [] else [(t 0 : ℕ)]) = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : P.usesOnly (List.range (l₁.length + 3)) = true)
    (hv : ∀ d b : ℝ, 4 < d → 0 < b → oneVal m l₁.length d b P = 0) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) [] :=
  letterEq_mass₀V t (.of_check h) hc h1 hn hd hp hq hu hv

/-- **Two summands** whose one-loop values are proportional: the numerators of the two-loop block
are combined with the coefficients `c₁`, `c₂`, polynomials in `d / 2`. -/
theorem letterEq_mass₂V {P₁ G₁ P₂ G₂ N c₁ c₂ : CPoly}
    (h : Split.Valid ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      [[P₁, G₁], [P₂, G₂]]⟩ D (D.terms.getD r ⟨0, [], []⟩))
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      [[P₁, G₁], [P₂, G₂]]⟩ D (D.terms.getD r ⟨0, [], []⟩)
        (bif m then [] else [(t 0 : ℕ)]) = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : (P₁.usesOnly (List.range (l₁.length + 3)) &&
      P₂.usesOnly (List.range (l₁.length + 3))) = true)
    (hN : ∀ v, N.eval v = c₁.eval v * G₁.eval v + c₂.eval v * G₂.eval v)
    (k₁ : c₁.usesOnly [q.length + 7] = true) (k₂ : c₂.usesOnly [q.length + 7] = true)
    {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (v₁ : ∀ d b : ℝ, 4 < d → 0 < b → ((w * (damp m b * oneVal m l₁.length d b P₁) : ℝ) : ℂ) =
      c d * f d b * (c₁.eval fun _ => d / 2 : ℝ))
    (v₂ : ∀ d b : ℝ, 4 < d → 0 < b → ((w * (damp m b * oneVal m l₁.length d b P₂) : ℝ) : ℂ) =
      c d * f d b * (c₂.eval fun _ => d / 2 : ℝ)) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) [.two c (cx f) (massC q N)] :=
  letterEq_massV t (num := [(P₁, G₁), (P₂, G₂)]) h hc h1 hn hd hp hq (by simpa using hu)
    fun d h4 _ a ha => by
      rw [damp_eq m (t 0).2, lsum_massC, Fin.eta,
        massVal_comb hq hN k₁ k₂ (by linarith) (ha _) (ha _)]
      have e₁ := v₁ d (a (t 0)) h4 (ha _)
      have e₂ := v₂ d (a (t 0)) h4 (ha _)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      push_cast at e₁ e₂ ⊢
      linear_combination (massVal q G₁ d (a (t 1)) (a (t 2)) : ℂ) * e₁ +
        (massVal q G₂ d (a (t 1)) (a (t 2)) : ℂ) * e₂

/-- `letterEq_mass₂V` with the plain check of the split. -/
theorem letterEq_mass₂ {P₁ G₁ P₂ G₂ N c₁ c₂ : CPoly}
    (h : Split.check ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      [[P₁, G₁], [P₂, G₂]]⟩ D (D.terms.getD r ⟨0, [], []⟩) = true)
    (hc : cstOK ⟨3, n, massFs (3 + n) (t 0) (t 1) (t 2) m l₁ q l₂, ex, reps,
      [[P₁, G₁], [P₂, G₂]]⟩ D (D.terms.getD r ⟨0, [], []⟩)
        (bif m then [] else [(t 0 : ℕ)]) = true)
    (h1 : Blk.ok 3 (3 + n) ⟨t 0, l₁, m⟩ = true) (hn : l₂.length = q.length) (hd : l₂.Nodup)
    (hp : ∀ l ∈ l₂, 3 ≤ l ∧ l < 3 + n) (hq : massOK q = true)
    (hu : (P₁.usesOnly (List.range (l₁.length + 3)) &&
      P₂.usesOnly (List.range (l₁.length + 3))) = true)
    (hN : CPoly.eqv N (CPoly.add (CPoly.mul c₁ G₁) (CPoly.mul c₂ G₂)) = true)
    (k₁ : c₁.usesOnly [q.length + 7] = true) (k₂ : c₂.usesOnly [q.length + 7] = true)
    {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (v₁ : ∀ d b : ℝ, 4 < d → 0 < b → ((w * (damp m b * oneVal m l₁.length d b P₁) : ℝ) : ℂ) =
      c d * f d b * (c₁.eval fun _ => d / 2 : ℝ))
    (v₂ : ∀ d b : ℝ, 4 < d → 0 < b → ((w * (damp m b * oneVal m l₁.length d b P₂) : ℝ) : ℂ) =
      c d * f d b * (c₂.eval fun _ => d / 2 : ℝ)) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) [.two c (cx f) (massC q N)] :=
  letterEq_mass₂V t (.of_check h) hc h1 hn hd hp hq hu (fun v => by
    rw [CPoly.eval_of_eqv hN v, CPoly.eval_add, CPoly.eval_mul, CPoly.eval_mul]) k₁ k₂ v₁ v₂

end Values

end QED.ChainProof.SetECrossMaj
