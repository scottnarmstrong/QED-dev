/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterVtx
public import QED.ThreeLoopE.SetESplitSound
import QED.ChainProof.SetECrossDeduce
import QED.ThreeLoopE.SetESplitEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.GetD

/-!
# From a split to `LetterEq`

* `letterEq_split`: a term `T` that is a function of `d` times a letter of a data set, a split that
  passes the check, and the values of its blocks give `LetterEq T L`. The blocks are arbitrary, and
  so is the number of summands of the split.
* `letterEq_split_valid`: the same for `Split.Valid`, without `Split.check`.
* `cstSum`: the constant pieces of the exponent, when a piece is a sum of photon parameters.
* `LetterEq.congr`: only the values at positive parameters matter.
* `letterEq_vtx_of`: `letterEq_vtx` for a term `T` that is a constant times a letter of a data set.
* `LetterEq.rename`: the same letter with other names of the parameters.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

theorem forall₂_exists {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : ∀ x ∈ l, ∃ y, R x y := by
  induction h with
  | nil => simp
  | cons h1 _ ih => exact List.forall_mem_cons.2 ⟨⟨_, h1⟩, ih⟩

theorem forall₂_sum {α β : Type*} {F : α → ℝ} {G : β → ℝ} {l : List α} {m : List β}
    (h : List.Forall₂ (fun x y => F x = G y) l m) : (l.map F).sum = (m.map G).sum := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp only [List.map_cons, List.sum_cons, h1, ih]

/-- The constant pieces of the exponent have the denominator `1`, and their sum is the sum of the
photon parameters `ks`. A piece may be a sum of photon parameters, other than in
`OneLetter.cstOK`. -/
def cstSum (C : Split) (D : ThmR.Data) (X : ThmR.Term) (ks : List ℕ) : Bool :=
  let l := (X.ex.zip C.ex).filter fun q => q.2.isEmpty
  l.all (fun q => CPoly.eqv (D.p q.1.2) CPoly.one) && (ks.all (fun k => decide (k < C.p)) &&
    CPoly.eqv (l.flatMap fun q => D.p q.1.1) (ks.flatMap CPoly.var))

theorem cstSum_eq {C : Split} {D : ThmR.Data} {X : ThmR.Term} {ks : List ℕ}
    (h : cstSum C D X ks = true) (a : Fin C.p → ℝ) :
    C.cst D X a = (ks.map (OneLetter.ph a)).sum := by
  simp only [cstSum, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : ∀ l : List ((ℕ × ℕ) × List ℕ),
      (∀ q ∈ l.filter fun q => q.2.isEmpty, CPoly.eqv (D.p q.1.2) CPoly.one = true) →
      (l.map fun q => if q.2 = [] then (CPoly.eval (D.p q.1.1) (place a [] Fin.elim0)) /
        (CPoly.eval (D.p q.1.2) (place a [] Fin.elim0)) else 0).sum =
      ((l.filter fun q => q.2.isEmpty).map fun q =>
        CPoly.eval (D.p q.1.1) (place a [] Fin.elim0)).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons q l ih =>
      intro hl
      rcases hq : q.2 with _ | ⟨u, v⟩
      · simp only [List.filter_cons, hq, List.isEmpty_nil, ite_true, List.forall_mem_cons] at hl
        simp [hq, ih hl.2, CPoly.eval_of_eqv hl.1, CPoly.eval_one]
      · simp only [List.filter_cons, hq, List.isEmpty_cons] at hl
        simp [hq, ih hl]
  rw [Split.cst, e _ h1, ← CPoly.eval_flatMap, CPoly.eval_of_eqv h3, CPoly.eval_flatMap]
  refine congrArg _ (List.map_congr_left fun k hk => ?_)
  rw [CPoly.eval_var, OneLetter.place_photon (ls := []) (h2 k hk)]

/-- **From a valid split to `LetterEq`**, with any proof of the equality of the numerators and of
the value of the constant exponent pieces.
The list `v d a` contains, for each summand of the split, the values of its blocks. The
permutation `t` puts the photon names in the order of `LVal`: the first factor of `LVal` has the
photon `t 0`. -/
theorem letterEq_split_valid {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} {D : ThmR.Data} {X : ThmR.Term}
    {fs : List Fac} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {num : List (List CPoly)}
    {ks : List ℕ} {L : List LVal} (t : Equiv.Perm (Fin 3)) (w : ℂ → ℂ)
    (hT : ∀ (d : ℂ) (α : Fin (3 + q) → ℝ), (∀ i, 0 < α i) → T d α = w d * D.letter X d α)
    (h : Split.Valid ⟨3, q, fs, ex, reps, num⟩ D X)
    (hc : ∀ a : Fin 3 → ℝ, Split.cst ⟨3, q, fs, ex, reps, num⟩ D X a =
      (ks.map (OneLetter.ph a)).sum)
    (v : ℝ → (Fin 3 → ℝ) → List (List ℝ))
    (hv : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      List.Forall₂ (fun Ns vs => ∀ b : Fin fs.length,
        IntegrableOn (fun x => (Ns.getD b []).eval (fs[b].pt (3 + q) (d / 2) a x) *
          fs[b].w (d / 2) a x) (orth _) ∧
        fs[b].val (3 + q) (d / 2) a (Ns.getD b []) = vs.getD b 0) num (v d a))
    (hL : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      w d * ((Real.exp (-(ks.map (OneLetter.ph a)).sum) *
        ((v d a).map fun vs => ∏ b : Fin fs.length, vs.getD b 0).sum : ℝ) : ℂ) =
          lsum L d (a ∘ t)) :
    LetterEq T L := by
  have key : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q)) ∧
        eInt (T d) a = lsum L d (a ∘ t) := fun d h4 h5 a ha => by
    have hV := hv d h4 h5 a ha
    have hf (b : Fin fs.length) : Split.fac ⟨3, q, fs, ex, reps, num⟩ b = fs[b] :=
      List.getD_eq_getElem _ _ b.2
    obtain ⟨i, e⟩ := h.sound d a ha fun Ns hN b hb => by
      obtain ⟨vs, hb'⟩ := forall₂_exists hV Ns hN
      have := (hb' ⟨b, hb⟩).1
      rw [hf ⟨b, hb⟩]
      exact this
    have e' : ∀ y ∈ orth (Fin q), w d * D.letter X d (Fin.append a y) = T d (Fin.append a y) :=
      fun y hy => (hT d _ ((Fin.forall_fin_add _).2
        ⟨fun i => by simpa using ha i, fun i => by simpa using mem_orth.1 hy i⟩)).symm
    refine ⟨IntegrableOn.congr_fun (i.const_mul (w d)) e' measurableSet_orth, ?_⟩
    rw [eInt, ← setIntegral_congr_fun measurableSet_orth e', integral_const_mul, ← hL d h4 h5 a ha]
    refine congrArg _ (e.trans (congrArg Complex.ofReal ?_))
    rw [hc a]
    refine congrArg _ (forall₂_sum (hV.imp fun Ns vs k => Finset.prod_congr rfl fun b _ => ?_))
    exact (congrArg (fun f : Fac => f.val (3 + q) (d / 2) a _) (hf b)).trans (k b).2
  refine ⟨phAll_of fun d h4 h5 a ha => (key d h4 h5 a ha).1, phAll_of fun d h4 h5 a ha => ?_⟩
  rw [← photonSym_comp (lsum L d) a t]
  exact photonSym_congr fun s => (key d h4 h5 _ fun i => ha _).2

/-- **From a split to `LetterEq`**, with any proof of the value of the constant exponent pieces.
The list `v d a` contains, for each summand of the split, the values of its blocks. The
permutation `t` puts the photon names in the order of `LVal`: the first factor of `LVal` has the
photon `t 0`. -/
theorem letterEq_split_of {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} {D : ThmR.Data} {X : ThmR.Term}
    {fs : List Fac} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {num : List (List CPoly)}
    {ks : List ℕ} {L : List LVal} (t : Equiv.Perm (Fin 3)) (w : ℂ → ℂ)
    (hT : ∀ (d : ℂ) (α : Fin (3 + q) → ℝ), (∀ i, 0 < α i) → T d α = w d * D.letter X d α)
    (h : Split.check ⟨3, q, fs, ex, reps, num⟩ D X = true)
    (hc : ∀ a : Fin 3 → ℝ, Split.cst ⟨3, q, fs, ex, reps, num⟩ D X a =
      (ks.map (OneLetter.ph a)).sum)
    (v : ℝ → (Fin 3 → ℝ) → List (List ℝ))
    (hv : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      List.Forall₂ (fun Ns vs => ∀ b : Fin fs.length,
        IntegrableOn (fun x => (Ns.getD b []).eval (fs[b].pt (3 + q) (d / 2) a x) *
          fs[b].w (d / 2) a x) (orth _) ∧
        fs[b].val (3 + q) (d / 2) a (Ns.getD b []) = vs.getD b 0) num (v d a))
    (hL : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      w d * ((Real.exp (-(ks.map (OneLetter.ph a)).sum) *
        ((v d a).map fun vs => ∏ b : Fin fs.length, vs.getD b 0).sum : ℝ) : ℂ) =
          lsum L d (a ∘ t)) :
    LetterEq T L :=
  letterEq_split_valid t w hT (Split.Valid.of_check h) hc v hv hL

/-- **From a split to `LetterEq`.** The list `v d a` contains, for each summand of the split, the
values of its blocks. The permutation `t` puts the photon names in the order of `LVal`: the first
factor of `LVal` has the photon `t 0`. -/
theorem letterEq_split {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} {D : ThmR.Data} {X : ThmR.Term}
    {fs : List Fac} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {num : List (List CPoly)}
    {ks : List ℕ} {L : List LVal} (t : Equiv.Perm (Fin 3)) (w : ℂ → ℂ)
    (hT : ∀ (d : ℂ) (α : Fin (3 + q) → ℝ), (∀ i, 0 < α i) → T d α = w d * D.letter X d α)
    (h : Split.check ⟨3, q, fs, ex, reps, num⟩ D X = true)
    (hc : OneLetter.cstOK ⟨3, q, fs, ex, reps, num⟩ D X ks = true)
    (v : ℝ → (Fin 3 → ℝ) → List (List ℝ))
    (hv : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      List.Forall₂ (fun Ns vs => ∀ b : Fin fs.length,
        IntegrableOn (fun x => (Ns.getD b []).eval (fs[b].pt (3 + q) (d / 2) a x) *
          fs[b].w (d / 2) a x) (orth _) ∧
        fs[b].val (3 + q) (d / 2) a (Ns.getD b []) = vs.getD b 0) num (v d a))
    (hL : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      w d * ((Real.exp (-(ks.map (OneLetter.ph a)).sum) *
        ((v d a).map fun vs => ∏ b : Fin fs.length, vs.getD b 0).sum : ℝ) : ℂ) =
          lsum L d (a ∘ t)) :
    LetterEq T L :=
  letterEq_split_of t w hT h (OneLetter.cst_eq hc) v hv hL

/-- **The same letter with other names of the parameters**: `t` for the photons, `s` for the
electrons. -/
theorem LetterEq.rename {q : ℕ} {T T' : ℂ → (Fin (3 + q) → ℝ) → ℂ} {L : List LVal}
    (h : LetterEq T L) (t : Equiv.Perm (Fin 3)) (s : Equiv.Perm (Fin q))
    (e : ∀ d a y, T' d (Fin.append a y) = T d (Fin.append (a ∘ t) (y ∘ s))) : LetterEq T' L := by
  have m := volume_preserving_arrowCongr' s⁻¹ (MeasurableEquiv.refl ℝ) (.id _)
  have hp : orth (Fin q) = (fun y : Fin q → ℝ => y ∘ s) ⁻¹' orth (Fin q) := by
    ext y
    simp only [mem_preimage, mem_orth, Function.comp_apply]
    exact ⟨fun h i => h _, fun h i => by simpa using h (s.symm i)⟩
  have me := (MeasurableEquiv.arrowCongr' s⁻¹ (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hm (d a) : eInt (T' d) a = eInt (T d) (a ∘ t) := by
    simp only [eInt, e]
    conv_lhs => rw [hp]
    exact m.setIntegral_preimage_emb me (fun y => T d (Fin.append (a ∘ t) y)) _
  refine ⟨h.1.perm.mono fun d a _ k => ?_, h.2.mono fun d a _ k => ?_⟩
  · simp only [e]
    rw [hp]
    exact (m.integrableOn_comp_preimage me).2 (k t)
  · rw [← k, ← photonSym_comp (eInt (T d)) a t]
    exact photonSym_congr fun s => hm d _

/-- Only the values at positive parameters matter. -/
theorem LetterEq.congr {q : ℕ} {T T' : ℂ → (Fin (3 + q) → ℝ) → ℂ} {L : List LVal}
    (h : LetterEq T L) (e : ∀ d α, (∀ i, 0 < α i) → T' d α = T d α) : LetterEq T' L := by
  have k (d : ℂ) (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) : ∀ y ∈ orth (Fin q),
      T d (Fin.append a y) = T' d (Fin.append a y) := fun y hy => (e d _ ((Fin.forall_fin_add _).2
    ⟨fun i => by simpa using ha i, fun i => by simpa using mem_orth.1 hy i⟩)).symm
  refine ⟨h.1.mono fun d a ha i => i.congr_fun (k d a ha) measurableSet_orth,
    h.2.mono fun d a ha i => ?_⟩
  rw [← i]
  exact photonSym_congr fun s =>
    (setIntegral_congr_fun measurableSet_orth (k d _ fun i => ha (s i))).symm

/-- **`letterEq_vtx` for a landed term** `T`, which is `w` times a letter of a data set. -/
theorem letterEq_vtx_of {w : ℝ} {D : ThmR.Data} {X : ThmR.Term} (t : Equiv.Perm (Fin 3)) {l n : ℕ}
    {T : ℂ → (Fin (3 + n) → ℝ) → ℂ}
    (hT : ∀ (d : ℂ) (α : Fin (3 + n) → ℝ), (∀ i, 0 < α i) → T d α = w * D.letter X d α)
    {q : List (ℤ × ℤ)} {ls : List ℕ} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {P Q V : CPoly}
    {st : List (ℕ × ℕ)} {m : ℤ}
    (h : (vtxSplit (t 0) l (t 1) (t 2) n q ls ex reps P Q).check D X = true)
    (hc : cstSum (vtxSplit (t 0) l (t 1) (t 2) n q ls ex reps P Q) D X [t 1, t 2] = true)
    (hl : 3 ≤ l) (hl' : l < 3 + n) (hn : ls.length = q.length) (hd : ls.Nodup)
    (hp : ∀ l ∈ ls, 3 ≤ l ∧ l < 3 + n) (hC : VtxValue q (liftCert (vtxTable q) V st) m)
    (hV : liftEq q V st [([], 1)] [([1], 1)] Q = true) {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (hP : ∀ d b : ℝ, 4 < d → 0 < b → ((w * ((∫ x in Ioi 0, P.eval (oneVar (d / 2) b x) *
      OneFix.oneW d b x) * (2 / d * m)) : ℝ) : ℂ) = c d * f d b) :
    LetterEq T [.two c (cx f) (vtxDamp q V)] := by
  refine letterEq_split_of t (fun _ => w) hT h (cstSum_eq hc) (fun d a =>
    [[∫ x in Ioi 0, P.eval (oneVar (d / 2) (a (t 0)) x) * OneFix.oneW d (a (t 0)) x,
      2 / d * (m * vtxVal q V d (a (t 1)) (a (t 2)))]]) (fun d h4 _ a ha => ?_)
    fun d h4 _ a ha => ?_
  · refine .cons (fun b => ?_) .nil
    match b with
    | 0 => exact oneFac_val ha (t 0).2 hl hl' (by linarith : 0 < d) P
    | 1 =>
      refine vtxFac_val (t 1).2 (t 2).2 hn hd hp ha (by linarith : 2 < d / 2) hC fun x => ?_
      have e := eval_of_liftEq hV (a (t 1)) (a (t 2)) (d / 2) x
      have e0 : vtxVar q (a (t 1)) (a (t 2)) (d / 2) x 0 = d / 2 := rfl
      simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil, e0] at e
      change Q.eval (vtxVar q (a (t 1)) (a (t 2)) (d / 2) x) = 2 / d *
        (liftAll (vtxTable q) V st).eval fun i => vtxAtom q (a (t 1)) (a (t 2)) (d / 2) i x
      have hd0 : d ≠ 0 := by linarith
      push_cast at e
      field_simp
      linarith
  · have hk (i : Fin 3) : OneLetter.ph a i = a i := by simp [OneLetter.ph]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hk, add_zero]
    change (w : ℂ) * ((Real.exp (-(a (t 1) + a (t 2))) * ∏ b : Fin 2, _ : ℝ) : ℂ) = _
    rw [Fin.prod_univ_two]
    simp only [lsum, LVal.val, cx, vtxDamp, Complex.ofReal_re, Function.comp_apply, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero,
      Fin.val_zero, Fin.val_one, List.getD_cons_succ]
    rw [← mul_assoc (c _), ← hP d (a (t 0)) h4 (ha _)]
    push_cast
    ring

end QED.ChainProof.SetECrossMaj
