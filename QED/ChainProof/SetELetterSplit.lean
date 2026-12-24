/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterVtx
public import QED.ThreeLoopE.SetESplitSound
import QED.ChainProof.SetECrossDeduce
import Mathlib.Data.List.GetD

/-!
# From a split to `LetterEq`

* `letterEq_split`: a term `T` that is a function of `d` times a letter of a data set, a split that
  passes the check, and the values of its blocks give `LetterEq T L`. The blocks are arbitrary, and
  so is the number of summands of the split.
* `LetterEq.congr`: only the values at positive parameters matter.
* `letterEq_vtx_of`: `letterEq_vtx` for a term `T` that is a constant times a letter of a data set.
* `LetterEq.rename`: the same letter with other names of the parameters.
-/

public section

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
    LetterEq T L := by
  have key : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q)) ∧
        eInt (T d) a = lsum L d (a ∘ t) := fun d h4 h5 a ha => by
    have hV := hv d h4 h5 a ha
    have hf (b : Fin fs.length) : Split.fac ⟨3, q, fs, ex, reps, num⟩ b = fs[b] :=
      List.getD_eq_getElem _ _ b.2
    obtain ⟨i, e⟩ := Split.sound ⟨3, q, fs, ex, reps, num⟩ D X h d a ha fun Ns hN b hb => by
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
    rw [OneLetter.cst_eq hc a]
    refine congrArg _ (forall₂_sum (hV.imp fun Ns vs k => Finset.prod_congr rfl fun b _ => ?_))
    exact (congrArg (fun f : Fac => f.val (3 + q) (d / 2) a _) (hf b)).trans (k b).2
  refine ⟨phAll_of fun d h4 h5 a ha => (key d h4 h5 a ha).1, phAll_of fun d h4 h5 a ha => ?_⟩
  rw [← photonSym_comp (lsum L d) a t]
  exact photonSym_congr fun s => (key d h4 h5 _ fun i => ha _).2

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
    (hc : OneLetter.cstOK (vtxSplit (t 0) l (t 1) (t 2) n q ls ex reps P Q) D X [t 1, t 2] = true)
    (hl : 3 ≤ l) (hl' : l < 3 + n) (hn : ls.length = q.length) (hd : ls.Nodup)
    (hp : ∀ l ∈ ls, 3 ≤ l ∧ l < 3 + n) (hC : VtxValue q (liftCert (vtxTable q) V st) m)
    (hV : liftEq q V st [([], 1)] [([1], 1)] Q = true) {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (hP : ∀ d b : ℝ, 4 < d → 0 < b → ((w * ((∫ x in Ioi 0, P.eval (oneVar (d / 2) b x) *
      OneFix.oneW d b x) * (2 / d * m)) : ℝ) : ℂ) = c d * f d b) :
    LetterEq T [.two c (cx f) (vtxDamp q V)] :=
  (letterEq_vtx (D := ⟨D.P, D.atoms, D.nu, [X]⟩) (r := 0) t h hc hl hl' hn hd hp hC hV hP).congr hT

end QED.ChainProof.SetECrossMaj
