/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Target

/-!
# Kernel checks of reductions with common factors

In the certificate of a reduction many multipliers have a common factor, which comes from the
denominators. Here the steps are given in groups. A group has one polynomial `f`, and all
multipliers of its steps are multiplied by `f`. So the multipliers can be stored without `f`.

* `Grp`: a group of steps with its factor.
* `checkF`: the check, as `checkT` with groups of steps.
* `checkF_sound`: what it proves. The conclusion is that of `checkT_sound`.
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

/-- **A group of steps**: a bound `e` for the degree of the factor in the first variable, the
factor, and the steps. -/
abbrev Grp (P : Prob) := ℕ × List (ℕ × ℕ × ℤ) × List (Stp P)

/-- Continues with the value of the multiplier times the factor, which has the value `F`, the bound
`N` and degree at most `e`. -/
noncomputable def Mul.runF (m : Mul) (X Y D e : ℕ) (F : ℤ) (N : ℕ) (c : ℤ → ℕ → Bool) : Bool :=
  Bool.and (Nat.blt (Nat.succ (Nat.add m.a e)) D) (m.run X Y D fun v n =>
    forceZ (Int.mul v F) fun v => force (Nat.mul n N) fun n => c v n)

/-- Adds a multiple of the relation of a move, with the factor. -/
noncomputable def movF (X Y D e : ℕ) (F : ℤ) (N : ℕ) (P : Prob) (m : Mov) (p : ℕ × Mul) : Act :=
  fun T c => Bool.and (Nat.beq (secOf p.1) m.k)
    (Bool.and (numLe p.1 (P.sec m.k).N (P.sec m.k).M)
      (Bool.and (Nat.blt (nat_lit 0) p.2.H) (p.2.runF X Y D e F N fun v n =>
        rowK Y P m.ls (nat_lit 0) v n p.1 T fun T =>
          cif Nat.beq m.i m.j then T.add p.1 (Int.neg (Int.mul v (Int.ofNat X))) n c else c T)))

/-- Adds a multiple of a change of routing, with the factor. -/
noncomputable def symF (X Y D e : ℕ) (F : ℤ) (N : ℕ) (P : Prob) (r : Route) (p : ℕ × ℕ × Mul) :
    Act := fun T c =>
  Bool.and (goes P r p.1 p.2.1) (Bool.and (Nat.blt (nat_lit 0) p.2.2.H)
    (p.2.2.runF X Y D e F N fun v n => T.add p.1 (Int.neg v) n fun T =>
      expand Y P (powers p.1 r.es (nat_lit 0)) v n p.2.1 T c))

/-- A step whose multipliers are multiplied by the factor. -/
noncomputable def Stp.runF (X Y D e : ℕ) (F : ℤ) (N : ℕ) {P : Prob} : Stp P → Act
  | .mov m l => acts (movF X Y D e F N P m.1) l
  | .sym r l => acts (symF X Y D e F N P r.1) l
  | .sub r l => acts (subK Y P r.1) l
  | .zer z l => acts (zerK z.1) l

/-- The steps of a group. The factor is evaluated once. -/
noncomputable def Grp.run (X Y W D : ℕ) {P : Prob} (g : Grp P) : Act := fun T c =>
  Bool.and (polyD (Nat.succ g.1) g.2.1) (forceZ (polyZ W D g.2.1) fun F =>
    force (polyN g.2.1) fun N => acts (Stp.runF X Y D g.1 F N) g.2.2 T c)

/-- **The check** that `q` times the terms `l₀`, applied to the label `κ`, is the combination `E`,
with groups of steps. The other data are those of `checkT`. -/
noncomputable def checkF {P : Prob} (W D A : ℕ) (T : T) (κ : ℕ) (q : List (ℕ × ℕ × ℤ))
    (l₀ : List Tgt) (E : List (ℕ × List (ℕ × ℕ × ℤ))) (l : List (Grp P)) : Bool :=
  Bool.and (Bool.and (Nat.blt (nat_lit 0) A) (Nat.ble A D)) (Bool.and T.empty (Bool.and (polyD A q)
    (Bool.and (l₀.all fun p => Bool.and (formsIn P (secOf κ) p.2)
        (polyD (Nat.sub (Nat.succ D) A) p.1))
      (force (Nat.add (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1000003)) fun X =>
        force (Nat.pow X D) fun Y =>
          force (Nat.shiftLeft (nat_lit 1) (Nat.pred W)) fun B =>
            forceZ (polyZ W D q) fun v => force (polyN q) fun n =>
              acts (tgtK P Y W D κ v n) l₀ T fun T => acts (subT W D) E T fun T =>
                acts (Grp.run X Y W D) l T fun T =>
                  Bool.and (Nat.blt (nat_lit 0) W) (T.zeros B)))))

section Sound

variable {P : Prob} {W D A e N : ℕ} {d t : ℝ} {F : ℤ} {f : ℂ}

theorem Mul.soundF {m : Mul} (hH : 0 < m.H) {c : ℤ → ℕ → Bool}
    (hF : Good W D e (d : ℂ) (t : ℂ) F N f) (h : m.runF (bs W) (bs W ^ D) D e F N c = true) :
    ∃ v n u, c v n = true ∧ m.a + e + 1 < D ∧ Good W D (m.a + e) (d : ℂ) (t : ℂ) v n u := by
  have h' : (Nat.blt (m.a + e + 1) D && m.run (bs W) (bs W ^ D) D fun v n =>
    forceZ (v * F) fun v => force (n * N) fun n => c v n) = true := h
  simp only [forceZ_eq, force_eq, Bool.and_eq_true] at h'
  obtain ⟨v, n, u, h1, -, h2⟩ := Mul.sound (x := (d : ℂ)) (y := (t : ℂ)) hH h'.2
  exact ⟨_, _, _, h1, by simpa using h'.1, h2.mul hF⟩

variable (hP : P.Good d t)
include hP

theorem movF_ok (hF : Good W D e (d : ℂ) (t : ℂ) F N f) (m : P.Mov) (p : ℕ × Mul) :
    ActOk W D (D - 1) (d : ℂ) t (P.value d t) (movF (bs W) (bs W ^ D) D e F N P m.1 p) := by
  intro T c a h hT
  simp only [movF, Bool.and_eq_true, Nat.beq_eq, secOf_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, n, u, h5, h6, h7⟩ := Mul.soundF (by simpa using h3) hF h4
  obtain ⟨h8, T₁, h9, h10⟩ := rowK_ok _ _ _ _ _ _ _ _ _ h5 (h7.mono (by omega)) hT
  have hm := m.2
  simp only [Mov.ok, Bool.and_eq_true, decide_eq_true_eq] at hm
  have h11 := m.1.relation m.2 (hP.fine _ hm.1) ⟨h1, numLe_iff h2⟩ h8
  rcases cond_true h9 with ⟨h12, h13⟩ | ⟨h12, h13⟩
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h12)] at h11
    have h14 : GaussCert.Good W D (D - 1) (d : ℂ) (t : ℂ) (-(v * ((bs W : ℕ) : ℤ))) n
        (-(u * d)) := by
      have h15 := (h7.mulX.mul (Good.int (W := W) (D := D) (e := 0) (x := (d : ℂ))
        (y := (t : ℂ)) (-1))).mono (e' := D - 1) (by omega)
      simpa using h15
    obtain ⟨T', h16, h17⟩ := T₁.add_sound h14 h13 h10
    refine ⟨T', h16, ?_⟩
    rw [← h11] at h17
    convert h17 using 1
    ring
  · rw [ite_eq_right fun h => by
      rw [h] at h12; exact absurd (Nat.beq_refl _) (by rw [h12]; exact Bool.false_ne_true)] at h11
    refine ⟨T₁, h13, ?_⟩
    rw [← h11] at h10
    simpa using h10

theorem symF_ok (hF : Good W D e (d : ℂ) (t : ℂ) F N f) (r : P.Route) (p : ℕ × ℕ × Mul) :
    ActOk W D (D - 1) (d : ℂ) t (P.value d t) (symF (bs W) (bs W ^ D) D e F N P r.1 p) := by
  intro T c a h hT
  simp only [symF, Bool.and_eq_true] at h
  obtain ⟨h1, h3, h4⟩ := h
  obtain ⟨v, n, u, h5, h6, h7⟩ := Mul.soundF (by simpa using h3) hF h4
  replace h7 := h7.mono (e' := D - 1) (by omega)
  have h8 : GaussCert.Good W D (D - 1) (d : ℂ) (t : ℂ) (-v) n (-u) := by
    simpa using h7.mul (Good.int (W := W) (D := D) (e := 0) (x := (d : ℂ)) (y := (t : ℂ)) (-1))
  obtain ⟨T₁, h9, h10⟩ := T.add_sound h8 h5 hT
  obtain ⟨T', h11, h12⟩ := route_ok hP r.2 h1 h9 h7 h10
  refine ⟨T', h11, ?_⟩
  convert h12 using 1
  ring

theorem Grp.run_ok (g : Grp P) :
    ActOk W D (D - 1) (d : ℂ) t (P.value d t) (g.run (bs W) (bs W ^ D) W D) := by
  intro T c a h hT
  have h' : (polyD (g.1 + 1) g.2.1 && forceZ (polyZ W D g.2.1) fun F =>
    force (polyN g.2.1) fun N => acts (Stp.runF (bs W) (bs W ^ D) D g.1 F N) g.2.2 T c) = true := h
  rw [Bool.and_eq_true, forceZ_eq, force_eq, polyZ_eq, polyN_eq] at h'
  have hF := Good.of_list (W := W) (D := D) (e := g.1) (x := (d : ℂ)) (y := (t : ℂ)) g.2.1
    (polyD_iff h'.1)
  refine acts_ok (fun s => ?_) g.2.2 _ _ _ h'.2 hT
  cases s with
  | mov m l => exact acts_ok (movF_ok hP hF m) l
  | sym r l => exact acts_ok (symF_ok hP hF r) l
  | sub r l => exact acts_ok (subK_ok hP r) l
  | zer z l => exact acts_ok (zerK_ok hP z) l

/-- **A checked reduction with groups of steps.** The conclusion is that of `checkT_sound`. -/
theorem checkF_sound {T : T} {κ : ℕ} {q : List (ℕ × ℕ × ℤ)} {l₀ : List Tgt}
    {E : List (ℕ × List (ℕ × ℕ × ℤ))} {l : List (Grp P)}
    (h : checkF W D A T κ q l₀ E l = true) :
    evL q (d : ℂ) (t : ℂ) *
        (l₀.map fun p => evL p.1 (d : ℂ) (t : ℂ) * prodVal P d t p.2 κ).sum =
      (E.map fun p => evL p.2 (d : ℂ) (t : ℂ) * P.value d t p.1).sum := by
  have h' : ((Nat.blt 0 A && Nat.ble A D) && (T.empty && (polyD A q &&
      ((l₀.all fun p => formsIn P (secOf κ) p.2 && polyD (D + 1 - A) p.1) &&
      force (1 <<< W + 1000003) fun X => force (X ^ D) fun Y => force (1 <<< (W - 1)) fun B =>
        forceZ (polyZ W D q) fun v => force (polyN q) fun n =>
          acts (tgtK P Y W D κ v n) l₀ T fun T => acts (subT W D) E T fun T =>
            acts (Grp.run X Y W D) l T fun T => (Nat.blt 0 W && T.zeros B))))) = true := h
  simp only [force_eq, forceZ_eq, Nat.one_shiftLeft, bs_eq, Bool.and_eq_true] at h'
  obtain ⟨⟨hA', hD'⟩, h1, hq, hl, h2⟩ := h'
  have hA : 0 < A := by simpa using hA'
  have hAD : A ≤ D := by simpa using hD'
  rw [polyZ_eq, polyN_eq] at h2
  obtain ⟨T₀, h3, h4⟩ := tgtK_ok (A := A) hP.le (by omega)
    (Good.of_list (x := (d : ℂ)) (y := (t : ℂ)) q (polyD_iff hq))
    l₀ (by simpa using hl) _ _ _ h2 (T.start_sound (T.start_of_empty h1))
  obtain ⟨T₁, h5, h6⟩ := subT_ok E _ _ _ h3 h4
  obtain ⟨T₂, h7, h8⟩ := acts_ok (Grp.run_ok hP) l _ _ _ h5 h6
  rw [Bool.and_eq_true] at h7
  have hW : 0 < W := by simpa using h7.1
  have h9 := T₂.zeros_sound (b := 2 ^ (W - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hW])
    (by omega) h7.2 h8
  rw [zero_add] at h9
  exact sub_eq_zero.1 h9

end Sound

end QED.DimReg.GaussCert
