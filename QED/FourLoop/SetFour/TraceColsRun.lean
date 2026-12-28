/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceColsRests

/-!
# A list of steps on the states of all words

* `rests`: what follows a list of steps, as four functions; `tot_runC`: **the value of the four
  families at the end is the value of these functions at the start**; `tot_runC_plain`: the same
  for a list without lines with insertions, where only the last family is used;
* `toSteps`: the list of steps on matrices; `rests_exec`: the functions are the trace of these
  steps, for one word; `rests_exec_plain`: the same for a list without lines with insertions.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect Cols Quad compC cutC Data dg dg_pass dg_ext pass pass_comm
  Fine fine_pass StepsOk isOpen)
open QED.FourLoop.TraceKernel (Steps)

/-! ### Lists of steps -/

/-- The sites of the letters in a list of steps. -/
def sites : Steps → Finset ℕ
  | .done => ∅
  | .line _ t => sites t
  | .prop _ t => sites t
  | .site q t => insert q (sites t)
  | .photon t => sites t
  | .flip t => sites t
  | .square _ t => sites t

/-- Each site occurs at most once. -/
def Once : Steps → Prop
  | .done => True
  | .line _ t => Once t
  | .prop _ t => Once t
  | .site q t => q ∉ sites t ∧ Once t
  | .photon t => Once t
  | .flip t => Once t
  | .square _ t => Once t

/-- There is no line with insertions. -/
def Plain : Steps → Prop
  | .done => True
  | .line _ _ => False
  | .prop _ t => Plain t
  | .site _ t => Plain t
  | .photon t => Plain t
  | .flip t => Plain t
  | .square _ t => Plain t

/-- The numbers of the lines have the property `p`. -/
def AllLines (p : ℕ → Prop) : Steps → Prop
  | .done => True
  | .line i t => p i ∧ AllLines p t
  | .prop i t => p i ∧ AllLines p t
  | .site _ t => AllLines p t
  | .photon t => AllLines p t
  | .flip t => AllLines p t
  | .square i t => p i ∧ AllLines p t

theorem sites_lt : ∀ {l : Steps}, StepsOk l → ∀ s ∈ sites l, s < 5
  | .done, _, _, h => absurd h (notMem_empty _)
  | .line _ _, h, s, hs => sites_lt h.2 s hs
  | .prop _ _, h, s, hs => sites_lt h.2 s hs
  | .site q t, h, s, hs => (mem_insert.1 hs).elim (fun e => e ▸ h.1) (sites_lt h.2 s)
  | .photon _, h, s, hs => sites_lt (l := by assumption) h s hs
  | .flip _, h, s, hs => sites_lt (l := by assumption) h s hs
  | .square _ _, h, s, hs => sites_lt h.2 s hs

/-! ### What follows a list of steps -/

section Rests

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  [Invertible (2 : R)] {τ : A →ₗ[R] R} {V : ℕ → Fin D → R} {i₀ : Fin D} {P : Finset ℕ}

/-- The sum over an index around a matrix. -/
noncomputable def aroundA (G : Gammas R A D) : A →ₗ[R] A :=
  ∑ a, LinearMap.mulRight R (G.g a) ∘ₗ LinearMap.mulLeft R (G.g a)

omit [Invertible (2 : R)] in
theorem aroundA_apply (x : A) : aroundA G x = ∑ a, G.g a * x * G.g a := by
  rw [aroundA, LinearMap.sum_apply]
  rfl

/-- The end: the trace, if no letter is left. -/
noncomputable def endR (τ : A →ₗ[R] R) : Rest R A D := fun r _ => if r = 0 then τ else 0

/-- **What follows a list of steps.** -/
noncomputable def rests (G : Gammas R A D) (τ : A →ₗ[R] R) (W Q : ℕ → Fin D → R) (m : R)
    (x : ℕ → R) : Steps → Rests R A D
  | .done => ⟨0, 0, 0, endR τ⟩
  | .line i t => lineRests G W Q m (x i) i (rests G τ W Q m x t)
  | .prop i t => (rests G τ W Q m x t).map (prR G Q m i)
  | .site q t => (rests G τ W Q m x t).map (ltR G W q)
  | .photon t => (rests G τ W Q m x t).map fun F r β => F r β ∘ₗ aroundA G
  | .flip t => ⟨(rests G τ W Q m x t).f0, (-1 : R) • (rests G τ W Q m x t).f1,
      (-1 : R) • (rests G τ W Q m x t).f2, (rests G τ W Q m x t).f3⟩
  | .square i t => (rests G τ W Q m x t).map fun F => x i ^ 2 • F

theorem Fits.succ {g : ℕ} {F : Rests R A D} {f : Rest R A D → Rest R A D} (hF : Fits G τ g F)
    (hk : ∀ {n F}, Kills G τ n F → Kills G τ (n + 1) (f F)) (hl : ∀ {F}, Local F → Local (f F)) :
    Fits G τ (g + 1) (F.map f) :=
  ⟨hk hF.k0, hk hF.k1, hk hF.k2, hk hF.k3, hl hF.l0, hl hF.l1, hl hF.l2, hl hF.l3,
    fun h => absurd h (Nat.succ_ne_zero g)⟩

theorem fits_zero {n : ℕ} : Kills G τ n (0 : Rest R A D) ∧ Local (0 : Rest R A D) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

variable (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x)) {W Q : ℕ → Fin D → R}

include hτ in
theorem fits_rests (m : R) (x : ℕ → R) :
    ∀ {l : Steps}, StepsOk l → Fits G τ l.factors (rests G τ W Q m x l)
  | .done, _ => ⟨fits_zero.1, fits_zero.1, fits_zero.1, fun r β y hy => by
      change (if r = 0 then τ else 0) y = 0
      split_ifs
      · exact trace_null hy
      · rfl, fits_zero (G := G) (τ := τ) (n := 0) |>.2,
      fits_zero (G := G) (τ := τ) (n := 0) |>.2, fits_zero (G := G) (τ := τ) (n := 0) |>.2,
      fun _ _ _ _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | .line i t, h => fits_line (fits_rests m x h.2) W Q m (x i)
  | .prop i t, h => (fits_rests m x h.2).succ (fun hF => kills_pr hF Q m) fun hF => local_pr hF Q m
  | .site q t, h => (fits_rests m x h.2).succ (fun hF => kills_lt hF W) fun hF => local_lt h.1 hF W
  | .photon t, h => by
    have hF := fits_rests m x (l := t) h
    have hk {n : ℕ} {F : Rest R A D} (hF : Kills G τ n F) :
        Kills G τ n fun r β => F r β ∘ₗ aroundA G := fun r β y hy => by
      rw [LinearMap.comp_apply, aroundA_apply]
      exact hF r β _ (null_around hτ hy)
    have hl {F : Rest R A D} (hF : Local F) : Local fun r β => F r β ∘ₗ aroundA G :=
      local_prop hF _
    refine ⟨hk hF.k0, hk hF.k1, hk hF.k2, hk hF.k3, hl hF.l0, hl hF.l1, hl hF.l2, hl hF.l3,
      fun h0 => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hF.none h0
    simp only [rests, Rests.map, h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩
  | .flip t, h => by
    have hF := fits_rests m x (l := t) h
    refine ⟨hF.k0, hF.k1.smul _, hF.k2.smul _, hF.k3, hF.l0, hF.l1.smul _, hF.l2.smul _, hF.l3,
      fun h0 => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hF.none h0
    simp only [rests, h1, h2, h3, smul_zero, and_self]
  | .square i t, h => by
    have hF := fits_rests m x h.2
    refine ⟨hF.k0.smul _, hF.k1.smul _, hF.k2.smul _, hF.k3.smul _, hF.l0.smul _, hF.l1.smul _,
      hF.l2.smul _, hF.l3.smul _, fun h0 => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hF.none h0
    simp only [rests, Rests.map, h1, h2, h3, smul_zero, and_self]

omit [Invertible (2 : R)] in
theorem smul_id_apply (c : R) (X : Cols R) :
    (c • (LinearMap.id : Cols R →ₗ[R] Cols R)) X = c • X := rfl

omit [Invertible (2 : R)] in
theorem Good.smul_id {X : Cols R} (c : R) (hX : Good P X) :
    Good P ((c • (LinearMap.id : Cols R →ₗ[R] Cols R)) X) := by
  rw [smul_id_apply]
  exact hX.smul c

variable [IsDomain R] [CharZero R] {e : ℕ → ℕ → R} {E : Data R} (hE : IsData V W Q e E)

omit [IsDomain R] [CharZero R] in
include hE in
/-- The value of one family after the inner photon. -/
theorem tot_aroundC {g : ℕ} {F : Rest R A D} (hF : Kills G τ g F) {X : Cols R} (hX : Good P X) :
    tot G V i₀ F (TraceModel.all (TraceModel.around E.dim) X) =
      tot G V i₀ (fun r β => F r β ∘ₗ aroundA G) X := by
  refine tot_all (fun o S hS β => ?_) hF hX
  rw [hE.dim, val_around β hS, aroundA_apply, sub_self]
  exact Submodule.zero_mem _

omit [Invertible (2 : R)] [IsDomain R] [CharZero R] in
theorem good_aroundC (d : R) {X : Cols R} (hX : Good P X) :
    Good P (TraceModel.all (TraceModel.around d) X) :=
  good_all (fun _ _ hS => leg_around d hS) hX

include hD hτ hE in
/-- **The value at the end is the value of what follows at the start.** -/
theorem tot_runC : ∀ {l : Steps}, StepsOk l → Once l → 3 ∉ sites l → 4 ∉ sites l →
    ∀ {X : Quad R}, GoodQ (sites l) X → tot G V i₀ (endR τ) (E.runC e l X).s3 =
      totQ G V i₀ (rests G τ W Q E.mass E.x l) X ∧ Good ∅ (E.runC e l X).s3
  | .done, _, _, _, _, X, hX => by
    refine ⟨?_, hX.g3⟩
    simp only [Data.runC, totQ, rests, tot_zero, zero_add]
  | .line i t, h, h1, h3, h4, X, hX => by
    obtain ⟨h5, h6⟩ := tot_runC h.2 h1 h3 h4 (good_lineC hD hτ hE G h.1 t.factors h3 h4 hX)
    exact ⟨h5.trans (tot_lineC hD hτ hE h.1 (fits_rests hτ _ _ h.2) hX), h6⟩
  | .prop i t, h, h1, h3, h4, X, hX => by
    have hF := fits_rests (G := G) (W := W) (Q := Q) hτ E.mass E.x h.2
    obtain ⟨h5, h6⟩ := tot_runC h.2 h1 h3 h4 (X := X.map fun n => E.propC (t.factors + n) i)
      ⟨good_propC _ i hX.g0, good_propC _ i hX.g1, good_propC _ i hX.g2, good_propC _ i hX.g3⟩
    refine ⟨h5.trans ?_, h6⟩
    simp only [totQ, Quad.map, add_zero]
    rw [tot_propC hD hτ hE h.1 le_rfl hF.k0 hX.g0, tot_propC hD hτ hE h.1 le_rfl hF.k1 hX.g1,
      tot_propC hD hτ hE h.1 le_rfl hF.k2 hX.g2, tot_propC hD hτ hE h.1 le_rfl hF.k3 hX.g3]
    rfl
  | .site q t, h, h1, h3, h4, X, hX => by
    have hF := fits_rests (G := G) (W := W) (Q := Q) hτ E.mass E.x h.2
    have n3 : q ≠ 3 := fun e => h3 (e ▸ mem_insert_self q _)
    have n4 : q ≠ 4 := fun e => h4 (e ▸ mem_insert_self q _)
    have m : q ∈ sites (.site q t) := mem_insert_self q _
    have m0 : q ∈ insert 3 (insert 4 (sites (.site q t))) :=
      mem_insert_of_mem (mem_insert_of_mem m)
    have m1 : q ∈ insert 4 (sites (.site q t)) := mem_insert_of_mem m
    have m2 : q ∈ insert 3 (sites (.site q t)) := mem_insert_of_mem m
    have s0 : sites t ⊆ (sites (.site q t)).erase q := by
      rw [sites, erase_insert h1.1]
    have s1 : insert 4 (sites t) ⊆ (insert 4 (sites (.site q t))).erase q := by
      rw [erase_insert_of_ne n4.symm]
      exact insert_subset_insert 4 s0
    have s2 : insert 3 (sites t) ⊆ (insert 3 (sites (.site q t))).erase q := by
      rw [erase_insert_of_ne n3.symm]
      exact insert_subset_insert 3 s0
    have s3 : insert 3 (insert 4 (sites t)) ⊆
        (insert 3 (insert 4 (sites (.site q t)))).erase q := by
      rw [erase_insert_of_ne n3.symm]
      exact insert_subset_insert 3 s1
    obtain ⟨h5, h6⟩ := tot_runC h.2 h1.2 (fun a => h3 (mem_insert_of_mem a))
      (fun a => h4 (mem_insert_of_mem a)) (X := X.map fun n => E.letterC (t.factors + n) q)
      ⟨(good_letterC G hD hτ hE _ h.1 m0 hX.g0).anti s3,
        (good_letterC G hD hτ hE _ h.1 m1 hX.g1).anti s1,
        (good_letterC G hD hτ hE _ h.1 m2 hX.g2).anti s2,
        (good_letterC G hD hτ hE _ h.1 m hX.g3).anti s0⟩
    refine ⟨h5.trans ?_, h6⟩
    simp only [totQ, Quad.map, add_zero]
    rw [tot_letterC hD hτ hE h.1 m0 le_rfl hF.k0 hF.l0 hX.g0,
      tot_letterC hD hτ hE h.1 m1 le_rfl hF.k1 hF.l1 hX.g1,
      tot_letterC hD hτ hE h.1 m2 le_rfl hF.k2 hF.l2 hX.g2,
      tot_letterC hD hτ hE h.1 m le_rfl hF.k3 hF.l3 hX.g3]
    rfl
  | .photon t, h, h1, h3, h4, X, hX => by
    have hF := fits_rests (G := G) (W := W) (Q := Q) hτ E.mass E.x (l := t) h
    obtain ⟨h5, h6⟩ := tot_runC (l := t) h h1 h3 h4
      (X := X.map fun _ => TraceModel.all (TraceModel.around E.dim))
      ⟨good_aroundC _ hX.g0, good_aroundC _ hX.g1, good_aroundC _ hX.g2, good_aroundC _ hX.g3⟩
    refine ⟨h5.trans ?_, h6⟩
    simp only [totQ, Quad.map]
    rw [tot_aroundC hE hF.k0 hX.g0, tot_aroundC hE hF.k1 hX.g1,
      tot_aroundC hE hF.k2 hX.g2, tot_aroundC hE hF.k3 hX.g3]
    rfl
  | .flip t, h, h1, h3, h4, X, hX => by
    obtain ⟨h5, h6⟩ := tot_runC (l := t) h h1 h3 h4
      (X := X.map fun n => (if n = 1 then (-1 : R) else 1) • LinearMap.id)
      ⟨hX.g0.smul_id _, hX.g1.smul_id _, hX.g2.smul_id _, hX.g3.smul_id _⟩
    refine ⟨h5.trans ?_, h6⟩
    simp only [totQ, Quad.map, rests, tot_smul, smul_id_apply, map_smul, smul_eq_mul]
    norm_num
  | .square i t, h, h1, h3, h4, X, hX => by
    obtain ⟨h5, h6⟩ := tot_runC h.2 h1 h3 h4
      (X := X.map fun _ => E.x i ^ 2 • LinearMap.id)
      ⟨hX.g0.smul_id _, hX.g1.smul_id _, hX.g2.smul_id _, hX.g3.smul_id _⟩
    refine ⟨h5.trans ?_, h6⟩
    simp only [totQ, Quad.map, rests, Rests.map, tot_smul, smul_id_apply, map_smul, smul_eq_mul]

include hD hτ hE in
/-- **The same for a list without lines with insertions**: only the last family is used, and its
letters may be at all five sites. -/
theorem tot_runC_plain : ∀ {l : Steps}, StepsOk l → Once l → Plain l →
    ∀ {X : Quad R}, Good (sites l) X.s3 → tot G V i₀ (endR τ) (E.runC e l X).s3 =
      tot G V i₀ (rests G τ W Q E.mass E.x l).f3 X.s3 ∧ Good ∅ (E.runC e l X).s3
  | .done, _, _, _, X, hX => ⟨rfl, hX⟩
  | .line i t, _, _, hp, _, _ => absurd hp id
  | .prop i t, h, h1, hp, X, hX => by
    have hF := fits_rests (G := G) (W := W) (Q := Q) hτ E.mass E.x h.2
    obtain ⟨h5, h6⟩ := tot_runC_plain h.2 h1 hp
      (X := X.map fun n => E.propC (t.factors + n) i) (good_propC _ i hX)
    exact ⟨h5.trans (tot_propC hD hτ hE h.1 le_rfl hF.k3 hX), h6⟩
  | .site q t, h, h1, hp, X, hX => by
    have hF := fits_rests (G := G) (W := W) (Q := Q) hτ E.mass E.x h.2
    have m : q ∈ sites (.site q t) := mem_insert_self q _
    have s0 : sites t ⊆ (sites (.site q t)).erase q := by
      rw [sites, erase_insert h1.1]
    obtain ⟨h5, h6⟩ := tot_runC_plain h.2 h1.2 hp
      (X := X.map fun n => E.letterC (t.factors + n) q)
      ((good_letterC G hD hτ hE _ h.1 m hX).anti s0)
    exact ⟨h5.trans (tot_letterC hD hτ hE h.1 m le_rfl hF.k3 hF.l3 hX), h6⟩
  | .photon t, h, h1, hp, X, hX => by
    have hF := fits_rests (G := G) (W := W) (Q := Q) hτ E.mass E.x (l := t) h
    obtain ⟨h5, h6⟩ := tot_runC_plain (l := t) h h1 hp
      (X := X.map fun _ => TraceModel.all (TraceModel.around E.dim)) (good_aroundC _ hX)
    exact ⟨h5.trans (tot_aroundC hE hF.k3 hX), h6⟩
  | .flip t, h, h1, hp, X, hX => by
    obtain ⟨h5, h6⟩ := tot_runC_plain (l := t) h h1 hp
      (X := X.map fun n => (if n = 1 then (-1 : R) else 1) • LinearMap.id) (hX.smul_id _)
    refine ⟨h5.trans ?_, h6⟩
    simp only [Quad.map, rests, smul_id_apply, map_smul, smul_eq_mul]
    norm_num
  | .square i t, h, h1, hp, X, hX => by
    obtain ⟨h5, h6⟩ := tot_runC_plain h.2 h1 hp
      (X := X.map fun _ => E.x i ^ 2 • LinearMap.id) (hX.smul_id _)
    refine ⟨h5.trans ?_, h6⟩
    simp only [Quad.map, rests, Rests.map, tot_smul, smul_id_apply, map_smul, smul_eq_mul]

include hD hτ in
/-- **The value at the end** is `4` times the coefficient of the unit. -/
theorem tot_end (h1 : τ 1 = 4) {X : Cols R} (hX : Good P X) :
    tot G V i₀ (endR τ) X = 4 * X 0 0 := by
  refine hX.induct (f := tot G V i₀ (endR τ))
    (g := (4 : R) • (Finsupp.lapply 0 ∘ₗ Finsupp.lapply 0)) fun r S _ hS => ?_
  rw [tot_single]
  change _ = 4 * (Finsupp.single r S 0) 0
  by_cases hr : r = 0
  · subst hr
    have h2 (i : nms 0 → Fin D) : endR τ 0 (names (nms 0) i₀ i)
        (val G V (names (nms 0) i₀ i) S) = 4 * S 0 :=
      trace_val _ hD hτ h1 (by decide) (by decide) hS
    have h3 : (nms 0).card = 0 := by decide
    rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fun, Fintype.card_coe,
      h3, pow_zero, one_smul, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hr)]
    simp [endR, hr]

end Rests

/-! ### The steps on matrices -/

section Exec

open QED.DimReg.FormalTrace

variable {V' : Type*} {D : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {G : Gammas ℂ A D}
  {τ : A →ₗ[ℂ] ℂ} {V : ℕ → Fin D → ℂ} {i₀ : Fin D}

/-- The list of steps on matrices, for the momenta `q` of the lines and the letters `z`. -/
def toSteps (q : ℕ → V') (z : ℕ → Letter V') : Steps → List (Step V')
  | .done => []
  | .line i t => .line (q i) :: toSteps q z t
  | .prop i t => .factor (.prop (q i)) :: toSteps q z t
  | .site s t => .factor (.site (z s)) :: toSteps q z t
  | .photon t => .photon :: toSteps q z t
  | .flip t => .flip :: toSteps q z t
  | .square i t => .square (q i) :: toSteps q z t

/-- A letter is the same vector or index after a site has been passed. -/
theorem letterAt_pass {W : ℕ → Fin D → ℂ} {r s t : ℕ} (hr : Fine r) (hs : s < 5) (ht : t < 5)
    (h : t ≠ s) (β : ℕ → Fin D) :
    letterAt W (dg (pass r s) t) β = letterAt W (dg r t) β := by
  rw [dg_pass hr hs ht, ite_eq_right h]
  have h1 := hr.le s hs
  split_ifs with h2
  · obtain ⟨h3, h4⟩ := h2
    rw [h4, show dg r s = 8 + (dg r s - 8) by omega, letterAt_first,
      show 8 + (dg r s - 8) - 2 = 6 + (dg r s - 8) by omega, letterAt_second W (by omega)]
  · rfl

/-- The letters `z` are those of the number `r`. -/
def Reads (v : V' → Fin D → ℂ) (W : ℕ → Fin D → ℂ) (i β : ℕ → Fin D) (r : ℕ)
    (z : ℕ → Letter V') (P : Finset ℕ) : Prop :=
  ∀ s ∈ P, s < 5 ∧ letterVec v i (z s) = letterAt W (dg r s) β

theorem Reads.pass {v : V' → Fin D → ℂ} {W : ℕ → Fin D → ℂ} {i β : ℕ → Fin D} {r s : ℕ}
    {z : ℕ → Letter V'} {P : Finset ℕ} (h : Reads v W i β r z P) (hr : Fine r) (hs : s < 5) :
    Reads v W i β (pass r s) z (P.erase s) := fun t ht => by
  obtain ⟨h1, h2⟩ := mem_erase.1 ht
  obtain ⟨h3, h4⟩ := h t h2
  exact ⟨h3, by rw [h4, letterAt_pass hr hs h3 h1]⟩

theorem Reads.anti {v : V' → Fin D → ℂ} {W : ℕ → Fin D → ℂ} {i β : ℕ → Fin D} {r : ℕ}
    {z : ℕ → Letter V'} {P P' : Finset ℕ} (h : Reads v W i β r z P) (hP : P' ⊆ P) :
    Reads v W i β r z P' := fun t ht => h t (hP ht)

/-- The letters at the sites outside of `P` have been passed. -/
def Passed (r : ℕ) (P : Finset ℕ) : Prop := ∀ s < 5, s ∉ P → dg r s = 0

theorem Passed.pass {r s : ℕ} {P P' : Finset ℕ} (h : Passed r P) (hr : Fine r) (hs : s < 5)
    (hP : P.erase s ⊆ P') : Passed (pass r s) P' := fun t ht hn => by
  rw [dg_pass hr hs ht]
  by_cases h1 : t = s
  · rw [ite_eq_left h1]
  · have h2 := h t ht fun h3 => hn (hP (mem_erase.2 ⟨h1, h3⟩))
    rw [ite_eq_right h1, ite_eq_right (by omega), h2]

theorem eq_zero_of_passed {r : ℕ} (hr : Fine r) (h : Passed r ∅) : r = 0 :=
  dg_ext hr.lt (by norm_num) fun s hs => by
    rw [h s hs (notMem_empty s), dg, Nat.zero_div]

variable (G τ) in
/-- The value of four matrices for the letters `r`. -/
noncomputable def valQ (F : Rests ℂ A D) (r : ℕ) (β : ℕ → Fin D) (s : Four A) : ℂ :=
  F.f0 r β s.none + F.f1 (pass r 3) β s.fst + F.f2 (pass r 4) β s.snd +
    F.f3 (pass (pass r 3) 4) β s.both

theorem prR_apply (Q : ℕ → Fin D → ℂ) (m : ℂ) (i : ℕ) (F : Rest ℂ A D) (r : ℕ) (β : ℕ → Fin D)
    (a : A) : prR G Q m i F r β a = F r β (a * (m • 1 - G.slash (Q i))) := rfl

theorem ltR_apply (W : ℕ → Fin D → ℂ) (s : ℕ) (F : Rest ℂ A D) (r : ℕ) (β : ℕ → Fin D) (a : A) :
    ltR G W s F r β a = F (pass r s) β (a * G.slash (letterAt W (dg r s) β)) := rfl

theorem cpR_apply (W Q : ℕ → Fin D → ℂ) (i s : ℕ) (F : Rest ℂ A D) (r : ℕ) (β : ℕ → Fin D)
    (a : A) : cpR W Q i s F r β a =
      dotLetter W (Q i) (dg r s) β * F (pass r s) β a := by
  change F (pass r s) β (dotLetter W (Q i) (dg r s) β • a) = _
  rw [map_smul, smul_eq_mul]

theorem add_rest (F F' : Rest ℂ A D) (r : ℕ) (β : ℕ → Fin D) (a : A) :
    (F + F') r β a = F r β a + F' r β a := rfl

theorem smul_rest (c : ℂ) (F : Rest ℂ A D) (r : ℕ) (β : ℕ → Fin D) (a : A) :
    (c • F) r β a = c * F r β a := rfl

/-- **A line with all insertions** on four matrices. -/
theorem valQ_line {W Q : ℕ → Fin D → ℂ} {v : V' → Fin D → ℂ} {i β : ℕ → Fin D} {r : ℕ}
    {z : ℕ → Letter V'} {q : V'} {M x : ℂ} {k : ℕ} (hr : Fine r)
    (h3 : letterVec v i (z 3) = letterAt W (dg r 3) β)
    (h4 : letterVec v i (z 4) = letterAt W (dg r 4) β) (hq : v q = Q k) (hx : x = norm M v q)
    (F : Rests ℂ A D) (s : Four A) :
    valQ (lineRests G W Q M x k F) r β s =
      valQ F r β (s * lineFour G M v i (z 3) (z 4) q) := by
  have n3 : 3 < 5 := by norm_num
  have n4 : 4 < 5 := by norm_num
  have e1 := letterAt_pass (W := W) hr n3 n4 (by norm_num) β
  have e2 := letterAt_pass (W := W) hr n4 n3 (by norm_num) β
  have e3 := pass_comm hr n4 n3
  simp only [valQ, lineRests, lineFour, add_rest, smul_rest, prR_apply, ltR_apply, cpR_apply,
    Four.none_mul, Four.fst_mul, Four.snd_mul, Four.both_mul, dotLetter, e1, e2, e3,
    ← slash_letterVec, h3, h4, hq, ← hx]
  generalize G.slash (letterAt W (dg r 3) β) = a
  generalize G.slash (letterAt W (dg r 4) β) = b
  generalize M • (1 : A) - G.slash (Q k) = N
  simp only [mul_add, mul_sub, sub_mul, mul_smul_comm, map_add, map_sub, map_smul, smul_eq_mul,
    ← mul_assoc]
  ring

/-- **What follows a list of steps is the trace of these steps.** -/
theorem rests_exec {W Q : ℕ → Fin D → ℂ} {v : V' → Fin D → ℂ} {i β : ℕ → Fin D}
    {z : ℕ → Letter V'} {q : ℕ → V'} {M : ℂ} {x : ℕ → ℂ} : ∀ {l : Steps}, StepsOk l → Once l →
    3 ∉ sites l → 4 ∉ sites l → AllLines (fun k => v (q k) = Q k ∧ x k = norm M v (q k)) l →
    ∀ {r : ℕ}, Fine r → Reads v W i β r z (insert 3 (insert 4 (sites l))) →
      Passed r (insert 3 (insert 4 (sites l))) → ∀ s : Four A,
        valQ (rests G τ W Q M x l) r β s =
          τ (exec G M v i (z 3) (z 4) (toSteps q z l) s).both
  | .done, _, _, _, _, _, r, hr, _, hp, s => by
    have h : pass (pass r 3) 4 = 0 := by
      refine eq_zero_of_passed (fine_pass (fine_pass hr (by norm_num)) (by norm_num)) ?_
      refine (hp.pass (P' := {4}) hr (by norm_num) ?_).pass (fine_pass hr (by norm_num))
        (by norm_num) ?_ <;> decide
    change 0 + 0 + 0 + endR τ (pass (pass r 3) 4) β s.both = τ s.both
    rw [h, endR, ite_eq_left rfl, zero_add, zero_add, zero_add]
  | .line k t, h, h1, h3, h4, hl, r, hr, hz, hp, s => by
    have m3 : 3 ∈ insert 3 (insert 4 (sites t)) := by simp
    have m4 : 4 ∈ insert 3 (insert 4 (sites t)) := by simp
    rw [toSteps, exec_cons, ← rests_exec h.2 h1 h3 h4 hl.2 hr hz hp]
    exact valQ_line hr (hz 3 m3).2 (hz 4 m4).2 hl.1.1 hl.1.2 _ s
  | .prop k t, h, h1, h3, h4, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec h.2 h1 h3 h4 hl.2 hr hz hp]
    simp only [valQ, rests, Rests.map, prR_apply, act, factorEnd, hl.1.1, Four.none_mul,
      Four.fst_mul, Four.snd_mul, Four.both_mul, Four.of, mul_zero, add_zero, sub_zero]
  | .site k t, h, h1, h3, h4, hl, r, hr, hz, hp, s => by
    have n3 : k ≠ 3 := fun e => h3 (e ▸ mem_insert_self k _)
    have n4 : k ≠ 4 := fun e => h4 (e ▸ mem_insert_self k _)
    have m : k ∈ insert 3 (insert 4 (sites (.site k t))) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self k _))
    have hs : insert 3 (insert 4 (sites t)) =
        (insert 3 (insert 4 (sites (.site k t)))).erase k := by
      rw [erase_insert_of_ne n3.symm, erase_insert_of_ne n4.symm, sites, erase_insert h1.1]
    have t3 : 3 < 5 := by norm_num
    have t4 : 4 < 5 := by norm_num
    have e1 := letterAt_pass (W := W) hr t3 h.1 n3 β
    have e2 := letterAt_pass (W := W) hr t4 h.1 n4 β
    have e3 := letterAt_pass (W := W) (fine_pass hr t3) t4 h.1 n4 β
    have p3 := pass_comm hr t3 h.1
    have p4 := pass_comm hr t4 h.1
    have p5 := pass_comm (fine_pass hr t3) t4 h.1
    rw [toSteps, exec_cons, ← rests_exec h.2 h1.2 (fun a => h3 (mem_insert_of_mem a))
      (fun a => h4 (mem_insert_of_mem a)) hl (fine_pass hr h.1)
      (hs ▸ hz.pass hr h.1) (hp.pass hr h.1 hs.ge)]
    simp only [valQ, rests, Rests.map, ltR_apply, act, factorEnd, ← slash_letterVec, (hz k m).2,
      Four.none_mul, Four.fst_mul, Four.snd_mul, Four.both_mul, Four.of, mul_zero, add_zero,
      sub_zero, e1, e2, e3, p3, p4, p5]
  | .photon t, h, h1, h3, h4, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec (l := t) h h1 h3 h4 hl hr hz hp]
    simp only [valQ, rests, Rests.map, act, photon, LinearMap.comp_apply, aroundA_apply]
  | .flip t, h, h1, h3, h4, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec (l := t) h h1 h3 h4 hl hr hz hp]
    simp only [valQ, rests, smul_rest, act, Four.flip, map_neg, neg_mul, one_mul]
  | .square k t, h, h1, h3, h4, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec h.2 h1 h3 h4 hl.2 hr hz hp]
    simp only [valQ, rests, Rests.map, smul_rest, act, scale, map_smul, smul_eq_mul, hl.1.2]

/-- **The same for a list without lines with insertions**, on the last family. -/
theorem rests_exec_plain {W Q : ℕ → Fin D → ℂ} {v : V' → Fin D → ℂ} {i β : ℕ → Fin D}
    {z : ℕ → Letter V'} {q : ℕ → V'} {M : ℂ} {x : ℕ → ℂ} (y y' : Letter V') : ∀ {l : Steps},
    StepsOk l → Once l → Plain l →
    AllLines (fun k => v (q k) = Q k ∧ x k = norm M v (q k)) l →
    ∀ {r : ℕ}, Fine r → Reads v W i β r z (sites l) → Passed r (sites l) → ∀ s : Four A,
      (rests G τ W Q M x l).f3 r β s.both =
        τ (exec G M v i y y' (toSteps q z l) s).both
  | .done, _, _, _, _, r, hr, _, hp, s => by
    have h : r = 0 := eq_zero_of_passed hr hp
    change endR τ r β s.both = τ s.both
    rw [h, endR, ite_eq_left rfl]
  | .line k t, _, _, hp, _, _, _, _, _, _ => absurd hp id
  | .prop k t, h, h1, hn, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec_plain y y' h.2 h1 hn hl.2 hr hz hp]
    simp only [rests, Rests.map, prR_apply, act, factorEnd, hl.1.1,
      Four.both_mul, Four.of, mul_zero, add_zero, sub_zero]
  | .site k t, h, h1, hn, hl, r, hr, hz, hp, s => by
    have m : k ∈ sites (.site k t) := mem_insert_self k _
    have hs : sites t = (sites (.site k t)).erase k := by rw [sites, erase_insert h1.1]
    rw [toSteps, exec_cons, ← rests_exec_plain y y' h.2 h1.2 hn hl (fine_pass hr h.1)
      (hs ▸ hz.pass hr h.1) (hp.pass hr h.1 hs.ge)]
    simp only [rests, Rests.map, ltR_apply, act, factorEnd, ← slash_letterVec, (hz k m).2,
      Four.both_mul, Four.of, mul_zero, add_zero, sub_zero]
  | .photon t, h, h1, hn, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec_plain y y' (l := t) h h1 hn hl hr hz hp]
    simp only [rests, Rests.map, act, photon, LinearMap.comp_apply, aroundA_apply]
  | .flip t, h, h1, hn, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec_plain y y' (l := t) h h1 hn hl hr hz hp]
    simp only [rests, act, Four.flip]
  | .square k t, h, h1, hn, hl, r, hr, hz, hp, s => by
    rw [toSteps, exec_cons, ← rests_exec_plain y y' h.2 h1 hn hl.2 hr hz hp]
    simp only [rests, Rests.map, smul_rest, act, scale, map_smul, smul_eq_mul, hl.1.2]

end Exec

end QED.FourLoop.TraceBlade.Code

end
