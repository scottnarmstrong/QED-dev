/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossLetters
public import QED.ThreeLoopE.SetEF3hDataEq

/-!
# The crossed remainder from the letters: the deduction

* `crossEq_of_letters`: `LetterIds ct b g W` gives the identity `CrossEq ct b g` with the finite
  sum.
* `crossDominated_of_letters`: with the bounds for f3b and f3g and the convergence at `d = 4` it
  gives `CrossDominated ct`.
* `FamEq.of_letters`: one family from its letters, or from groups of letters that converge
  together.
* `FamEq.of_data`: the same for a density of Theorem R. The first term of the data is the
  unsubtracted density up to a factor, and the other terms are divided into groups.
* `famH_of_letters`: `FamH` from the groups of terms of the f3h data.
* `PhAll.of_pMaj`: the bound of Theorem R gives the convergence that `FamEq.of_data` needs.
-/

public section

open MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.ThreeLoopE QED.ChainProof.SetECrossDom
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ThreeLoopE.SetESep (SepDom)

namespace QED.ChainProof.SetECrossMaj

/-! ### Rules for `PhAll` -/

namespace PhAll

section
variable {p : ℕ} {P Q R : ℂ → (Fin p → ℝ) → Prop}

theorem mono₂ (h : PhAll P) (h' : PhAll Q)
    (i : ∀ (d : ℂ) (a : Fin p → ℝ), (∀ i, 0 < a i) → P d a → Q d a → R d a) : PhAll R := by
  obtain ⟨r, hr, b⟩ := h
  obtain ⟨s, hs, b'⟩ := h'
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [b, b', ae_restrict_mem measurableSet_orth] with a b b' ha d hd h1 h2
  have h3 := min_le_left r s
  have h4 := min_le_right r s
  exact i d a (mem_orth.1 ha) (b d hd h1 (by linarith)) (b' d hd h1 (by linarith))

theorem mono (h : PhAll P) (i : ∀ (d : ℂ) (a : Fin p → ℝ), (∀ i, 0 < a i) → P d a → R d a) :
    PhAll R := h.mono₂ h fun d a ha h _ => i d a ha h

theorem and (h : PhAll P) (h' : PhAll Q) : PhAll fun d a => P d a ∧ Q d a :=
  h.mono₂ h' fun _ _ _ h h' => ⟨h, h'⟩

theorem list {ι : Type*} (L : List ι) {P : ι → ℂ → (Fin p → ℝ) → Prop}
    (h : ∀ i ∈ L, PhAll (P i)) : PhAll fun d a => ∀ i ∈ L, P i d a := by
  induction L with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons i L ih =>
    refine (h i List.mem_cons_self).mono₂ (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) ?_
    exact fun d a _ h h' => List.forall_mem_cons.2 ⟨h, h'⟩

/-- All renamings of the photons at once. -/
theorem perm (h : PhAll P) : PhAll fun d a => ∀ s : Equiv.Perm (Fin p), P d (a ∘ s) := by
  obtain ⟨r, hr, b⟩ := h
  refine ⟨r, hr, ?_⟩
  filter_upwards [ae_all_iff.2 fun s : Equiv.Perm (Fin p) =>
    (mp_perm s).quasiMeasurePreserving.ae b] with a h d hd h1 h2 s
  exact h s d hd h1 h2

end

variable {m n : ℕ}

theorem fst {P : ℂ → (Fin m → ℝ) → Prop} (h : PhAll P) :
    PhAll (p := m + n) fun d a => P d (a ∘ Fin.castAdd n) := by
  obtain ⟨r, hr, b⟩ := h
  refine ⟨r, hr, ae_append.2 ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae b] with x b
  rwa [show Fin.append x.1 x.2 ∘ Fin.castAdd n = x.1 by ext; simp]

theorem snd {P : ℂ → (Fin n → ℝ) → Prop} (h : PhAll P) :
    PhAll (p := m + n) fun d a => P d (a ∘ Fin.natAdd m) := by
  obtain ⟨r, hr, b⟩ := h
  refine ⟨r, hr, ae_append.2 ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae b] with x b
  rwa [show Fin.append x.1 x.2 ∘ Fin.natAdd m = x.2 by ext; simp]

end PhAll

/-! ### The mean over the photon names -/

section Sym

variable (g h : (Fin 3 → ℝ) → ℂ) (a : Fin 3 → ℝ)

theorem photonSym_add : photonSym (fun x => g x + h x) a = photonSym g a + photonSym h a := by
  simp only [photonSym, Finset.sum_add_distrib, mul_add]

theorem photonSym_sub : photonSym (fun x => g x - h x) a = photonSym g a - photonSym h a := by
  simp only [photonSym, Finset.sum_sub_distrib, mul_sub]

theorem photonSym_mul (c : ℂ) : photonSym (fun x => c * g x) a = c * photonSym g a := by
  simp only [photonSym, ← Finset.mul_sum]; ring

theorem photonSym_zero : photonSym (fun _ => 0) a = 0 := by simp [photonSym]

theorem photonSym_sum {ι : Type*} (L : List ι) (f : ι → (Fin 3 → ℝ) → ℂ) :
    photonSym (fun x => (L.map fun i => f i x).sum) a = (L.map fun i => photonSym (f i) a).sum := by
  induction L with
  | nil => simpa using photonSym_zero a
  | cons i L ih => simp only [List.map_cons, List.sum_cons, photonSym_add, ih]

variable {g h a} in
theorem photonSym_congr (e : ∀ s : Equiv.Perm (Fin 3), g (a ∘ s) = h (a ∘ s)) :
    photonSym g a = photonSym h a := by
  simp only [photonSym, e]

theorem photonSym_comp (t : Equiv.Perm (Fin 3)) :
    photonSym (fun x => g (x ∘ t)) a = photonSym g a := by
  simp only [photonSym]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight t) fun s : Equiv.Perm (Fin 3) => g (a ∘ s)

/-- In a product, the mean over the two photons of the second factor is contained in the mean. -/
theorem photonSym_two (f : ℝ → ℂ) (g : (Fin 2 → ℝ) → ℂ) :
    photonSym (fun x => f (x 0) * photonSym₂ g ![x 1, x 2]) a =
      photonSym (fun x => f (x 0) * g ![x 1, x 2]) a := by
  have h := photonSym_comp (fun x => f (x 0) * g ![x 1, x 2]) a (Equiv.swap 1 2)
  have e : (fun x : Fin 3 → ℝ => f (x 0) * photonSym₂ g ![x 1, x 2]) = fun x =>
      1 / 2 * (f (x 0) * g ![x 1, x 2]) + 1 / 2 * (f ((x ∘ Equiv.swap (1 : Fin 3) 2) 0) *
        g ![(x ∘ Equiv.swap (1 : Fin 3) 2) 1, (x ∘ Equiv.swap (1 : Fin 3) 2) 2]) := by
    funext x
    have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    simp only [photonSym₂, Function.comp_apply, e0, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e, photonSym_add, photonSym_mul, photonSym_mul, h]
  ring

end Sym

/-! ### The products -/

theorem natAdd_eq (x : Fin 3 → ℝ) : (x ∘ Fin.natAdd 1 : Fin 2 → ℝ) = ![x 1, x 2] := by
  ext i; fin_cases i <;> rfl

/-- A product with a lower function of two photons. -/
theorem photonSym_low {A B : ETerm 2} {g : ℂ → ℝ → ℝ → ℂ} {d : ℂ} {a : Fin 3 → ℝ} (f : ℝ → ℂ)
    (h : ∀ s : Equiv.Perm (Fin 3), photonSym₂ (fun v => A.val d v + B.val d v)
      ((a ∘ s) ∘ Fin.natAdd 1) = photonSym₂ (fun v => g d (v 0) (v 1)) ((a ∘ s) ∘ Fin.natAdd 1)) :
    photonSym (fun x => f (x 0) * (A.val d ![x 1, x 2] + B.val d ![x 1, x 2])) a =
      photonSym (fun x => f (x 0) * g d (x 1) (x 2)) a := by
  have h1 := photonSym_two a f fun v => A.val d v + B.val d v
  have h2 := photonSym_two a f fun v => g d (v 0) (v 1)
  refine h1.symm.trans (Eq.trans (photonSym_congr fun s => ?_) h2)
  have h3 := h s
  rw [natAdd_eq] at h3
  rw [h3]

/-! ### The deduction -/

/-- The products of `crossSum` from the values of the lower functions. -/
theorem crossProd_eq {W : LetterVals} (h1 : LowJ₁ W) (h2 : LowF W) (h3 : LowF' W) (h4 : LowJ₂ W)
    (h5 : LowY₂ W) (h6 : LowA₂ W) : PhAll fun d a => photonSym (fun x => (crossProd.map fun T =>
      T.1.val d (x ∘ Fin.castAdd 2) * T.2.val d (x ∘ Fin.natAdd 1)).sum) a =
        photonSym (W.low d) a := by
  unfold LowJ₁ LowEq₁ at h1
  unfold LowF LowEq₁ at h2
  unfold LowF' LowEq₁ at h3
  unfold LowJ₂ LowEq₂ at h4
  unfold LowY₂ LowEq₂ at h5
  unfold LowA₂ LowEq₂ at h6
  have k1 := ((h1.fst (n := 2)).perm.and ((h2.fst (n := 2)).perm.and (h3.fst (n := 2)).perm))
  have k2 := ((h4.snd (m := 1)).perm.and ((h5.snd (m := 1)).perm.and (h6.snd (m := 1)).perm))
  refine k1.mono₂ k2 fun d a _ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩ => ?_
  have e1 := photonSym_low (W.j₁ d) h6
  have e2 := photonSym_low (W.F d) h4
  have e3 := photonSym_low (W.F' d) h5
  have e : photonSym (W.low d) a = -projP d *
      (photonSym (fun x => W.j₁ d (x 0) * W.a₂ d (x 1) (x 2)) a +
        photonSym (fun x => W.F d (x 0) * W.j₂ d (x 1) (x 2)) a -
          photonSym (fun x => W.F' d (x 0) * W.y₂ d (x 1) (x 2)) a) := by
    rw [← photonSym_add, ← photonSym_sub, ← photonSym_mul]
    rfl
  rw [e, ← e1, ← e2, ← e3, ← photonSym_add, ← photonSym_sub, ← photonSym_mul]
  refine photonSym_congr fun s => ?_
  have h1 := h1 s
  have h2 := h2 s
  have h3 := h3 s
  simp only [ETerm.val, Pi.one_apply, one_mul] at h1 h2 h3
  simp only [Function.comp_apply (f := a ∘ s) (g := Fin.castAdd 2)] at h1 h2 h3
  simp only [crossProd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ETerm.val,
    natAdd_eq, Pi.one_apply, one_mul]
  rw [show (a ∘ s) 0 = (a ∘ s) (Fin.castAdd 2 0) from rfl, ← h1, ← h2, ← h3]
  ring

/-- **The deduction**: the identity with the finite sum from the letters of the eight families, the
lower functions, and the algebraic statement. -/
theorem crossEq_of_letters {ct : ℂ → (Fin 3 → ℝ) → ℂ} {b g : ETerm 3} {W : LetterVals}
    (H : LetterIds ct b g W) : CrossEq ct b g := by
  obtain ⟨hA, hB, hC, hD, hG, hH, hI, hJ, h1, h2, h3, h4, h5, h6, hL⟩ := H
  unfold FamA FamEq at hA
  unfold FamB FamEq at hB
  unfold FamC FamEq at hC
  unfold FamD FamEq at hD
  unfold FamG FamEq at hG
  unfold FamH FamEq at hH
  unfold FamI FamEq at hI
  unfold FamJ FamEq at hJ
  unfold LetterAlg at hL
  have k1 := (hA.and hB).and ((hC.and hD).and (hG.and hH))
  have k2 := (hI.and hJ).and (hL.and (crossProd_eq h1 h2 h3 h4 h5 h6))
  refine k1.mono₂ k2 fun d a _ ⟨⟨hA, hB⟩, ⟨hC, hD⟩, hG, hH⟩ ⟨⟨hI, hJ⟩, hL, hP⟩ => ?_
  simp only [photonSym_sub, photonSym_mul] at hA hB hC hD hG hH hI hJ
  simp only [LetterVals.fam, photonSym_add, photonSym_mul] at hL
  have e : (fun x => ∑ f, bareRho d f x + ct d x) = fun x =>
      eInt (q := 5) (SetEF3a.aTerm .one d) x + eInt (q := 4) (SetEF3b.bTerm .one false d) x +
        eInt (q := 5) (SetEF3c.cBare d) x + 2 * eInt (q := 5) (SetEF3d.dTerm .one d) x +
        1 / 2 * eInt (q := 4) (SetEF3g.fgTerm .one d) x +
        1 / 6 * eInt (q := 3) (SetEF3h.fhBare d) x +
        1 / 2 * eInt (q := 4) (SetEF3i.iTerm .one false d) x +
        1 / 4 * eInt (q := 3) (SetEF3j.jBare d) x + ct d x := by
    funext x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, bareRho, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  rw [crossB, e, CrossSum.val]
  simp only [crossSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [photonSym_add, photonSym_mul, hP]
  linear_combination -hL - hA - hB - hC - hD - hG - hH - hI - hJ

/-- **`CrossDominated` from the letters.** -/
theorem crossDominated_of_letters {ct : ℂ → (Fin 3 → ℝ) → ℂ} {b g : ETerm 3} {W : LetterVals}
    (H : LetterIds ct b g W) (hb : b.Dom) (hg : g.Dom)
    (hc : ∀ᵐ a ∂volume.restrict (orth (Fin 3)),
      Tendsto (fun ε : ℂ => crossB ct (4 - 2 * ε) a) QED.DimReg.irrNearNeg (𝓝 (crossB ct 4 a))) :
    CrossDominated ct :=
  ⟨crossB_dom_of_sum (crossSum_dom hb hg) (crossEq_of_letters H), hc⟩

/-! ### One family from its letters -/

/-- The electron integral of a dominated and measurable density converges at almost every `a`. -/
theorem PhAll.of_sepDom {q : ℕ} {f : ℂ → (Fin (3 + q) → ℝ) → ℂ} {N : Set ℂ} (hN : N ∈ 𝓝 (4 : ℂ))
    (h : SepDom volume (orth (Fin (3 + q))) N f) (hm : ∀ d, Measurable (f d)) :
    PhAll fun d a => IntegrableOn (fun y => f d (Fin.append a y)) (orth (Fin q)) := by
  obtain ⟨r, hr, hd⟩ := eventually_real hN
  obtain ⟨g, hg, b⟩ := h
  refine ⟨r, hr, ?_⟩
  filter_upwards [(integrableOn_append.1 hg).prod_right_ae, ae_restrict_mem measurableSet_orth]
    with a h2 ha d _ h3 h4
  have m : Measurable fun y : Fin q → ℝ => Fin.append a y := by
    have := (appendE 3 q).measurable.comp (measurable_prodMk_left (x := a))
    simpa only [Function.comp_def, appendE_apply] using this
  refine Integrable.mono' h2 ((hm d).comp m).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_orth).mono fun y hy => ?_)
  refine b d (hd d h3 h4) _ (mem_orth.2 ((Fin.forall_fin_add _).2 ⟨fun i => ?_, fun i => ?_⟩))
  exacts [by simpa using mem_orth.1 ha i, by simpa using mem_orth.1 hy i]

/-- The electron integral of a finite sum. -/
theorem integral_list {q : ℕ} (Ls : List ((ℂ → (Fin (3 + q) → ℝ) → ℂ) × List LVal)) (d : ℂ)
    (x : Fin 3 → ℝ)
    (i1 : ∀ l ∈ Ls, IntegrableOn (fun y => l.1 d (Fin.append x y)) (orth (Fin q))) :
    IntegrableOn (fun y => (Ls.map fun l => l.1 d (Fin.append x y)).sum) (orth (Fin q)) ∧
      ∫ y in orth (Fin q), (Ls.map fun l => l.1 d (Fin.append x y)).sum =
        (Ls.map fun l => eInt (l.1 d) x).sum := by
  induction Ls with
  | nil => simp
  | cons l L ih =>
    obtain ⟨j1, j2⟩ := ih fun l hl => i1 l (List.mem_cons_of_mem _ hl)
    have j3 := i1 l List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨j3.add j1, by rw [integral_add j3 j1, j2]; rfl⟩

/-- **One family from its letters.** `Ls` is a list of densities, each a letter with its sign or a
group of letters that converge together, with their values. -/
theorem FamEq.of_letters {q : ℕ} {c : ℂ → ℂ} {f B : ℂ → (Fin (3 + q) → ℝ) → ℂ} {w : ℂ} (hw : w ≠ 0)
    (Ls : List ((ℂ → (Fin (3 + q) → ℝ) → ℂ) × List LVal))
    (hf : PhAll (p := 3) fun d a => IntegrableOn (fun y => f d (Fin.append a y)) (orth (Fin q)))
    (hL : ∀ l ∈ Ls, LetterEq l.1 l.2)
    (h : ∀ (d : ℂ) (α : Fin (3 + q) → ℝ), (∀ i, 0 < α i) →
      c d * f d α = w * (B d α + (Ls.map fun l => l.1 d α).sum)) :
    FamEq ⟨q, c, f⟩ w B (Ls.flatMap Prod.snd) := by
  have k1 := (hf.and (PhAll.list Ls fun l hl => (hL l hl).1)).perm
  have k2 := PhAll.list Ls fun l hl => (hL l hl).2
  refine k1.mono₂ k2 fun d a ha k1 k2 => ?_
  have e1 : photonSym (lsum (Ls.flatMap Prod.snd) d) a =
      photonSym (fun x => (Ls.map fun l => eInt (l.1 d) x).sum) a := by
    rw [photonSym_sum, List.map_congr_left k2, ← photonSym_sum]
    congr 1
    funext x
    simp only [lsum, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  rw [e1, ← photonSym_mul]
  refine photonSym_congr fun s => ?_
  obtain ⟨i0, i1⟩ := k1 s
  have hs : ∀ i, 0 < (a ∘ s) i := fun i => ha (s i)
  generalize a ∘ s = x at i0 i1 hs
  have i2 := integral_list Ls d x i1
  have e2 : ∀ y ∈ orth (Fin q), B d (Fin.append x y) = c d / w * f d (Fin.append x y) -
      (Ls.map fun l => l.1 d (Fin.append x y)).sum := fun y hy => by
    have := h d (Fin.append x y) ((Fin.forall_fin_add _).2
      ⟨fun i => by simpa using hs i, fun i => by simpa using mem_orth.1 hy i⟩)
    field_simp
    linear_combination -this
  have e3 : eInt (B d) x = c d / w * partInt (f d) x - (Ls.map fun l => eInt (l.1 d) x).sum := by
    rw [eInt, setIntegral_congr_fun measurableSet_orth e2, integral_sub (i0.const_mul _) i2.1,
      integral_const_mul, i2.2]
    rfl
  rw [e3, ETerm.val]
  field_simp
  ring

/-- The term with the number `k` of the data of Theorem R, with the powers of the parameters. -/
@[expose] noncomputable def dterm (S : ThmR.Data) {n : ℕ} (k : ℕ) (d : ℂ) (α : Fin n → ℝ) : ℂ :=
  (∏ i : Fin n, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) * S.tval (S.tm k) d (ThmR.ext α)

theorem dterm_eq (S : ThmR.Data) {n : ℕ} (k : ℕ) (d : ℂ) (α : Fin n → ℝ) : dterm S k d α =
    (∏ i : Fin n, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) * S.tval (S.tm k) d (ThmR.ext α) := rfl

/-- The density is the sum of its terms. -/
theorem dens_eq_sum (S : ThmR.Data) {n : ℕ} (d : ℂ) (α : Fin n → ℝ) :
    S.dens d α = ((List.range S.terms.length).map fun k => dterm S k d α).sum := by
  have e : S.terms = (List.range S.terms.length).map S.tm := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ThmR.Data.tm, List.getD, List.getElem?_eq_getElem h1,
      Option.getD_some]
  rw [ThmR.Data.dens]
  conv_lhs => rw [e]
  simp only [dterm, List.sum_map_mul_left, List.map_map, Function.comp_def]

theorem measurable_ev (P : ThmR.Poly) {n : ℕ} :
    Measurable fun α : Fin n → ℝ => ThmR.ev P (ThmR.ext α) := by
  have h (i : ℕ) : Measurable fun α : Fin n → ℝ => ThmR.ext α i := by
    unfold ThmR.ext
    split_ifs <;> fun_prop
  have hM (m : List ℕ) : ∀ x : ℕ → (Fin n → ℝ) → ℂ, (∀ i, Measurable (x i)) →
      Measurable fun α => ThmR.evM m fun i => x i α := by
    induction m with
    | nil => intro x _; simp [ThmR.evM]
    | cons e m ih =>
      intro x hx
      simp only [ThmR.evM]
      exact ((hx 0).pow_const _).mul (ih (fun i => x (i + 1)) fun i => hx _)
  induction P with
  | nil => simp [ThmR.ev]
  | cons t P ih =>
    simp only [ThmR.ev, List.map_cons, List.sum_cons] at ih ⊢
    exact ((hM t.1 (fun i α => ThmR.ext α i) h).const_mul _).add ih

/-- The density of Theorem R is measurable. -/
theorem measurable_dens (S : ThmR.Data) {n : ℕ} (d : ℂ) :
    Measurable (S.dens d : (Fin n → ℝ) → ℂ) := by
  have hl {ι : Type} (L : List ι) (f : ι → (Fin n → ℝ) → ℂ) (h : ∀ i, Measurable (f i)) :
      Measurable fun α => (L.map fun i => f i α).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (h i).add ih
  have hA (m : List (ℕ × ℕ)) : Measurable fun α : Fin n → ℝ => S.evA m (ThmR.ext α) := by
    induction m with
    | nil => simp [ThmR.Data.evA]
    | cons t m ih =>
      simp only [ThmR.Data.evA, List.map_cons, List.prod_cons] at ih ⊢
      exact (((measurable_ev _).div (measurable_ev _)).pow_const _).mul ih
  unfold ThmR.Data.dens
  refine Measurable.mul (by fun_prop) (hl _ _ fun X => ?_)
  unfold ThmR.Data.tval
  refine ((hl _ _ fun m : List ℤ × List (ℕ × ℕ) => (hA m.2).const_mul _).mul
    ((measurable_ev _).pow_const _)).mul ?_
  exact Complex.measurable_exp.comp
    (hl _ _ fun e : ℕ × ℕ => (measurable_ev _).div (measurable_ev _)).neg

/-- **The bound of Theorem R gives the convergence** of the electron integral of the data. -/
theorem PhAll.of_pMaj {S : ThmR.Data} {q : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ρ → ∀ α : Fin (3 + q) → ℝ, (∀ i, 0 < α i) →
      ‖S.dens d α‖ ≤ K * SetEPC.pMaj δ α) :
    PhAll (p := 3) fun d a => IntegrableOn (fun y => S.dens d (Fin.append a y)) (orth (Fin q)) :=
  PhAll.of_sepDom (Metric.closedBall_mem_nhds _ hρ) (sepDom_of_pMaj hδ h) (measurable_dens S)

/-- **One family from the terms of its data.** The term `0` is the unsubtracted density up to a
factor. The other terms are divided into groups `G`, each with its values; a group with one term is
a letter. The factor `c d / w` is part of the letter. -/
theorem FamEq.of_data {S : ThmR.Data} {q : ℕ} {c : ℂ → ℂ} {B : ℂ → (Fin (3 + q) → ℝ) → ℂ} {w : ℂ}
    (hw : w ≠ 0) (G : List (List ℕ × List LVal))
    (hf : PhAll (p := 3) fun d a => IntegrableOn (fun y => S.dens d (Fin.append a y))
      (orth (Fin q)))
    (h0 : ∀ (d : ℂ) (α : Fin (3 + q) → ℝ), (∀ i, 0 < α i) → c d * dterm S 0 d α = w * B d α)
    (hG : (0 :: G.flatMap Prod.fst).Perm (List.range S.terms.length))
    (hL : ∀ l ∈ G, LetterEq (q := q)
      (fun d α => c d / w * (l.1.map fun k => dterm S k d α).sum) l.2) :
    FamEq ⟨q, c, S.dens⟩ w B (G.flatMap Prod.snd) := by
  have h := FamEq.of_letters (c := c) (f := S.dens) (B := B) hw (G.map fun l =>
    ((fun d (α : Fin (3 + q) → ℝ) => c d / w * (l.1.map fun k => dterm S k d α).sum), l.2)) hf
    (fun l hl => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl; exact hL m hm) fun d α hα => ?_
  · simpa only [List.flatMap_map] using h
  rw [dens_eq_sum, ← (hG.map _).sum_eq, List.map_cons, List.sum_cons, mul_add, h0 d α hα, mul_add]
  congr 1
  simp only [List.map_map, Function.comp_def, List.sum_map_mul_left, List.flatMap_def,
    List.map_flatten, List.sum_flatten]
  field_simp

/-- **f3h from the terms of its data**: nothing but the values of the letters is left. -/
theorem famH_of_letters {W : LetterVals} (G : List (List ℕ × List LVal))
    (hW : W.h = G.flatMap Prod.snd)
    (hG : (0 :: G.flatMap Prod.fst).Perm (List.range SetEF3h.R.data.terms.length))
    (hL : ∀ l ∈ G, LetterEq (q := 3) (fun d α => (d - 2) / 12 / (1 / 6) *
      (l.1.map fun k => dterm SetEF3h.R.data k d α).sum) l.2) : FamH W := by
  rw [FamH, hW]
  refine FamEq.of_data (by norm_num) G
    (PhAll.of_pMaj (by norm_num) (by norm_num) SetEF3h.R.data_le) (fun d α h => ?_) hG hL
  have := SetEF3h.R.bare_eq d h
  rw [dterm]
  linear_combination 1 / 12 * this

end QED.ChainProof.SetECrossMaj
