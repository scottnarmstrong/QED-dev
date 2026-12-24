/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterSplit
public import QED.ThreeLoopE.SetEMassFac
public import QED.ThreeLoopE.SetEEnginePack
import QED.ChainProof.SetECrossDeduce
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Letters with a massive two-loop block

A term of the data with three photons whose blocks are a one-loop block and a massive two-loop
block on the mass shell.

* `massVal q V d a b`: the integral of the polynomial `V` in the atoms of `massTwoTab q`.
* `massVal_cert`: the value of a certificate that passes `packedCheck`.
* `letterEq_mass`: the kernel check of the split and the values of the two blocks give `LetterEq`.
* `letter_mass`: the electron integral of a term with two photons that is one massive block.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- The value of the numerator `V` on the massive two-loop block `q`. -/
noncomputable def massVal (q : List (ℤ × ℤ)) (V : CPoly) (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin q.length), V.eval (fun i => mtAtom q a b (d / 2) i x) *
    massTwoW q a b (d / 2) x

/-- The value of the block as a factor of `LVal`. -/
noncomputable def massTwo (q : List (ℤ × ℤ)) (V : CPoly) (d : ℂ) (a b : ℝ) : ℂ :=
  (massVal q V d.re a b : ℝ)

/-- **The value of a certificate** on a massive two-loop block. -/
theorem massVal_cert {q : List (ℤ × ℤ)} {C : LetterCert} {p : Pack.Par}
    (h : C.packedCheck p (massTwoTab q) = true) (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2)
    {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) (x₀ : Fin q.length → ℝ)
    (hx : x₀ ∈ orth (Fin q.length)) (hD : C.kDen.eval (fun i => mtAtom q a b (d / 2) i x₀) ≠ 0) :
    massVal q C.data d a b = C.kNum.eval (fun i => mtAtom q a b (d / 2) i x₀) /
      C.kDen.eval (fun i => mtAtom q a b (d / 2) i x₀) * massVal q C.value d a b :=
  (LetterCert.packedCheck_sound p _ C
    (massTwoBlock q a b (d / 2) ha hb (by linarith) hq) h x₀ hx hD).2

/-- `LetterEq` with another form of the value. -/
theorem LetterEq.congr_val {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} {L L' : List LVal}
    (h : LetterEq T L) (e : ∀ (d : ℝ) (a : Fin 3 → ℝ), 4 < d → (∀ i, 0 < a i) →
      lsum L d a = lsum L' d a) : LetterEq T L' := by
  refine ⟨h.1, h.2.mono₂ (phAll_of (P := fun d a => photonSym (lsum L d) a =
    photonSym (lsum L' d) a) fun d h4 _ a ha => ?_) fun d a _ k k' => k.trans k'⟩
  exact photonSym_congr fun s => e d _ h4 fun i => ha _

/-- The split into a one-loop block and a massive two-loop block with the photons `j`, `k`. -/
def massSplit (B : OneLetter.Blk) (j k n : ℕ) (q : List (ℤ × ℤ)) (ls : List ℕ)
    (ex : List (List ℕ)) (reps : List (ℕ × CPoly)) (P Q : CPoly) : Split :=
  ⟨3, n, [B.fac (3 + n), massTwoFac (3 + n) j k q ls], ex, reps, [[P, Q]]⟩

theorem usesOnly_of_check {C : Split} {D : ThmR.Data} {X : ThmR.Term} (h : C.check D X = true)
    {Ns : List CPoly} (hN : Ns ∈ C.num) {b : ℕ} (hb : b < C.fs.length) :
    (Ns.getD b []).usesOnly (List.range (C.fac b).atoms.length) = true := by
  simp only [Split.check, Bool.and_eq_true] at h
  obtain ⟨-, -, -, -, -, -, hu, -⟩ := h
  exact List.all_eq_true.1 (List.all_eq_true.1 hu Ns hN) b (List.mem_range.2 hb)

/-- **`LetterEq` for a letter with a massive two-loop block.** The one-loop block has the photon
`t 0`; it is massive for `m = true`, and else sharp with the damping of its photon. -/
theorem letterEq_mass {w : ℂ → ℂ} (v : ℝ → ℝ) (hw : ∀ d : ℝ, w d = v d) {D : ThmR.Data} {r : ℕ}
    (t : Equiv.Perm (Fin 3)) {m : Bool} {n : ℕ}
    {q : List (ℤ × ℤ)} {ks ls : List ℕ} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)}
    {P Q V : CPoly}
    (h : (massSplit ⟨t 0, ks, m⟩ (t 1) (t 2) n q ls ex reps P Q).check D
      (D.terms.getD r ⟨0, [], []⟩) = true)
    (hc : OneLetter.cstOK (massSplit ⟨t 0, ks, m⟩ (t 1) (t 2) n q ls ex reps P Q) D
      (D.terms.getD r ⟨0, [], []⟩) (bif m then [] else [(t 0 : ℕ)]) = true)
    (hB : OneLetter.Blk.ok 3 (3 + n) ⟨t 0, ks, m⟩ = true) (hn : ls.length = q.length)
    (hd : ls.Nodup) (hp : ∀ l ∈ ls, 3 ≤ l ∧ l < 3 + n)
    (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) {κ : ℝ → ℝ}
    (hQ : ∀ d a b : ℝ, 4 < d → 0 < a → 0 < b → massVal q Q d a b = κ d * massVal q V d a b)
    {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (hP : ∀ d b : ℝ, 4 < d → 0 < b → ((v d * ((bif m then 1 else Real.exp (-b)) *
      (OneLetter.oneVal m ks.length d b P * κ d)) : ℝ) : ℂ) = c d * f d b) :
    LetterEq (q := n) (dataLetter w D r) [.two c (cx f) (massTwo q V)] := by
  refine letterEq_split t w (fun _ _ _ => rfl) h hc
    (fun d a => [[OneLetter.oneVal m ks.length d (a (t 0)) P,
      massVal q Q d (a (t 1)) (a (t 2))]]) (fun d h4 _ a ha => ?_) fun d h4 _ a ha => ?_
  · refine .cons (fun b => ?_) .nil
    match b with
    | 0 =>
      obtain ⟨S, hS, hv⟩ := OneLetter.exists_block (a := a) hB (Nat.le_add_right 3 n) h4 ha
      have h1 := hS.val_eq (P := P)
        (usesOnly_of_check h (Ns := [P, Q]) List.mem_cons_self (b := 0) two_pos)
      refine ⟨h1.1, (h1.2.trans (hv P)).trans ?_⟩
      simp [OneLetter.ph]
    | 1 =>
      exact massTwoFac_val (t 1).2 (t 2).2 hn hd hp (Nat.le_add_right 3 n) ha
        (by linarith : 0 ≤ d / 2) hq Q
  · have hs : Real.exp (-((bif m then [] else [(t 0 : ℕ)]).map (OneLetter.ph a)).sum) =
        bif m then 1 else Real.exp (-(a (t 0))) := by
      cases m <;> simp [OneLetter.ph]
    have e := hP d (a (t 0)) h4 (ha _)
    rw [hw, hs, List.map_cons, List.map_nil, List.sum_singleton]
    change _ * ((_ * ∏ b : Fin 2, _ : ℝ) : ℂ) = _
    rw [Fin.prod_univ_two, lsum, List.map_cons, List.map_nil, List.sum_singleton]
    simp only [LVal.val, cx, massTwo, Complex.ofReal_re, Function.comp_apply]
    rw [← mul_assoc (c _), ← e]
    change _ * ((_ * (OneLetter.oneVal m ks.length d (a (t 0)) P *
      massVal q Q d (a (t 1)) (a (t 2))) : ℝ) : ℂ) = _
    rw [hQ d _ _ h4 (ha _) (ha _)]
    push_cast
    ring

/-- **A term with two photons which is one massive two-loop block**: its electron integral is the
value of its numerator. -/
theorem letter_mass {D : ThmR.Data} {X : ThmR.Term} {n : ℕ} {q : List (ℤ × ℤ)} {ls : List ℕ}
    {reps : List (ℕ × CPoly)} {Q : CPoly}
    (h : Split.check ⟨2, n, [massTwoFac (2 + n) 0 1 q ls], [[0]], reps, [[Q]]⟩ D X = true)
    (hn : ls.length = q.length) (hd : ls.Nodup) (hp : ∀ l ∈ ls, 2 ≤ l ∧ l < 2 + n)
    (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) {d : ℝ} (h0 : 0 < d) {a : Fin 2 → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin n), D.letter X d (Fin.append a y) = (massVal q Q d (a 0) (a 1) : ℝ) := by
  have hv := massTwoFac_val (N := 2 + n) (i := 0) (j := 1) two_pos one_lt_two hn hd hp
    (Nat.le_add_right 2 n) ha (by linarith : 0 ≤ d / 2) hq Q
  obtain ⟨i, e⟩ := Split.sound _ D X h d a ha fun Ns hN b hb => by
    obtain rfl := List.mem_singleton.1 hN
    match b, hb with
    | 0, _ => exact hv.1
  refine ⟨i, e.trans (congrArg Complex.ofReal ?_)⟩
  have hx : X.ex.length = 1 := by
    simp only [Split.check, Bool.and_eq_true] at h
    obtain ⟨-, -, -, -, hx, -⟩ := h
    simp only [Split.exOK, Bool.and_eq_true, beq_iff_eq] at hx
    simpa using hx.1
  obtain ⟨p, hp'⟩ := List.length_eq_one_iff.1 hx
  have hz : Split.cst ⟨2, n, [massTwoFac (2 + n) 0 1 q ls], [[0]], reps, [[Q]]⟩ D X a = 0 := by
    simp [Split.cst, hp']
  rw [hz, neg_zero, Real.exp_zero, one_mul]
  change [∏ b : Fin 1, _].sum = _
  rw [List.sum_singleton, Fin.prod_univ_one]
  exact hv.2

end QED.ChainProof.SetECrossMaj
