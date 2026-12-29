/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveCoefficients
public import QED.FourLoop.GroupV.Relations.MoveSegments
public import QED.FourLoop.GroupV.Relations.MovePowerSeeds

/-!
# Fast Moves

Combines the checks on templates, exponents, and coefficients to validate packed momentum moves.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations

/-- In addition to the packed checks, every active numerator has a form in the older list. -/
noncomputable def movTWithForms (M : Mv) (st f1 n : ℕ) (is : List ℕ) (u : ℕ) : Bool :=
  movT M st f1 n is u && is.all fun a => decide (a < M.m.fs.length)

namespace MoveTestProof

private theorem move_sources {M : Mv} {f0 : ℕ} (hM : M.ok f0 = true) {w : ℕ} :
    ((List.range 14).all fun b => match srcs M.grp b with
      | [] => decide (M.gb / 2 ^ (16 + 8 * b) % 256 = 6) && !(M.m.ls.map Prod.snd).contains b
      | [a] => decide (M.gb / 2 ^ (16 + 8 * b) % 256 = 0) &&
          (M.m.ls.contains (a, b) ||
            (!(M.m.ls.map Prod.fst).contains a && !(M.m.ls.map Prod.snd).contains b && dgt w a ==
            0))
      | _ => false) = true := by
  have hsrc : ((List.range 14).all fun b => match srcs M.grp b with
      | [] => decide (M.gb / 2 ^ (16 + 8 * b) % 256 = 6) && !(M.m.ls.map Prod.snd).contains b
      | [a] => decide (M.gb / 2 ^ (16 + 8 * b) % 256 = 0) && M.m.ls.contains (a, b)
      | _ => false) = true := by
    simp only [Mv.ok, Bool.and_eq_true, and_assoc] at hM
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsrc, _⟩ := hM
    exact hsrc
  apply List.all_eq_true.mpr
  intro b hb
  have h := List.all_eq_true.mp hsrc b hb
  cases hh : srcs M.grp b with
  | nil => simpa only [hh] using h
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [hh, Bool.and_eq_true] at h ⊢
      rw [Bool.or_eq_true]
      exact ⟨h.1, Or.inl h.2⟩
    | cons d rest =>
      simpa only [hh] using h

private theorem lane_checks {r : ℕ} {E : List ℕ} (hr : r ≤ 6)
    (hk : GoodKeys (SmallKey r) E) (hm : lorL E &&& 0xffff0000ffff0000 = 0)
    (x : LnM) (hx : x ∈ ownLane :: E.map imageLane) :
    (decide (x.sh.length = 14) && decide (x.c < 2 ^ 16) &&
      (!x.own || decide (x.sh = List.replicate 14 0)) &&
      (x.sh.all fun a => decide (a ≤ 0)) && decide (-x.sh.sum ≤ (r : ℤ))) = true := by
  rcases List.mem_cons.mp hx with rfl | hx
  · simp [ownLane]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hl, hh, hs⟩ := keyShift_properties hr (hk u hu)
    have hc := imageLane_small u (word_mask hm u hu)
    simp only [imageLane_own, imageLane_sh, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
    exact ⟨hl, hc, hh, hs⟩

/-- Certifies a packed move using the prepared forms, bounds, and expansion checks. -/
theorem move_complete {S : StC} (hS : S.ok = true) {M : Mv} {f0 : ℕ} (hM : M.ok f0 = true)
    {f1 n u : ℕ} {is : List ℕ} (h : movT M S.st f1 n is u = true)
    (hforms : ∀ a ∈ is, a < M.m.fs.length) :
    ∃ gs, moveOk M.m (wOf is) 1 1 f0 M.gb M.grp S.st gs (movS S.o M.fs is 1) = true := by
  obtain ⟨_, _, hr, his, hlen, hst, hmask, _, _⟩ := checks h
  have hi (a : ℕ) (ha : a ∈ is) := (isT_spec his a ha).1
  have hdig := digSum_wOf hi hr
  have hgk := (expT_correct hM is hi hr).2.1
  let E := expT M.fs is
  let gs := arrange [ownLane] (E.map imageLane)
  refine ⟨gs, ?_⟩
  have hflat : gs.flatten = ownLane :: E.map imageLane := arrange_flatten _ _
  obtain ⟨henc, hready⟩ := movS_readable (spacing_checks hS).2.1 hr hgk
  obtain ⟨hg, hwidth⟩ := arrange_bounds [ownLane] (E.map imageLane) (by decide) (by decide)
  change 20 * gs.length ≤ 1 + (E.map imageLane).length + 19 at hg
  rw [List.length_map] at hg
  have hg' : gs.length ≤ 63 := by change E.length ≤ 1000 at hlen; omega
  have hlane : (gs.all fun l => decide (l.length ≤ S.st) && decide (l.length ≤ 32) &&
      l.all fun x => decide (x.sh.length = 14) && decide (x.c < 2 ^ 16) &&
        (!x.own || decide (x.sh = List.replicate 14 0)) &&
        (x.sh.all fun a => decide (a ≤ 0)) && decide (-x.sh.sum ≤ digSum 14 (wOf is))) = true := by
    rw [hdig, List.all_eq_true]
    intro l hl
    obtain ⟨hb, hb'⟩ := hwidth l hl
    simp only [List.length_singleton, List.length_map] at hb'
    change E.length + 1 ≤ S.st ∨ 20 ≤ S.st at hst
    have hsize : l.length ≤ S.st := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, hsize, hb.trans (by decide : 20 ≤ 32), true_and]
    apply List.all_eq_true.mpr
    intro x hx
    apply lane_checks hr hgk hmask
    rw [← hflat]
    exact List.mem_flatten.mpr ⟨l, hl, hx⟩
  have hsafe : (gs.zipIdx.all fun l => l.1.zipIdx.all fun x =>
      decide (0 ≤ ((digs (2 ^ 14 - 1) 2 + (32 * l.2 + x.2) * 2 ^ 133 : ℕ) : ℤ) +
        shB x.1.sh * 2 ^ 16)) = true := by
    apply List.all_eq_true.mpr
    intro l hl
    apply List.all_eq_true.mpr
    intro x hx
    exact decide_eq_true (hready l hl x hx)
  have hw : wOf is < 16 ^ 14 := by
    rw [wOf_pack hi]
    exact MoveRowProof.pack_lt 4 14 _ fun _ _ =>
      List.count_le_length.trans_lt (hr.trans_lt (by decide))
  have hline : ((List.range 14).all fun a => decide (dgt (wOf is) a = 0) ||
      !(M.m.ls.map Prod.fst).contains a) = true := by
    apply List.all_eq_true.mpr
    intro a _
    by_cases ha : a ∈ is
    · change (decide (dgt (wOf is) a = 0) || !line M.m a) = true
      rw [is_not_line (ok_l1 hM) his ha]
      simp
    · rw [wOf_digit hi hr, List.count_eq_zero_of_not_mem ha]
      simp
  have hn : digSum 14 (wOf is) ≤ 6 := by rw [hdig]; exact hr
  have hm := hM
  simp only [Mv.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hm
  obtain ⟨hD, _, _, hf, _, _, _, hgb, hg0, hgrp, hgrp0, _, _⟩ := hm
  have him := move_sources hM (w := wOf is)
  have hOwnTail : (E.map imageLane).filter (·.own) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    simp
  have hOwn : 1 * ((gs.flatten.filter (·.own)).map fun x => sgn x.neg * (x.c : ℤ)).sum =
      1 * (M.m.D : ℤ) ^ digSum 14 (wOf is) := by
    rw [hflat, hD]
    simp [ownLane, sgn, hOwnTail]
  have hImageTail : (E.map imageLane).filter (fun x => !x.own) = E.map imageLane := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    simp
  have hImages : gs.flatten.filter (fun x => !x.own) = E.map imageLane := by
    rw [hflat]
    simp [ownLane, hImageTail]
  have hcoeff : sameL (-1) 1
      ((gs.flatten.filter fun x => !x.own).map fun x => (x.sh, 14, false, sgn x.neg * x.c))
      ((expn M.m.fs (wOf is)).map fun x =>
        ((List.range 14).map fun b => -(dgt (x.1 / 16) b : ℤ), 14, false, x.2)) = true := by
    rw [hImages]
    exact move_sameL (expansions_equal hM hi hr hforms)
  have henc' : movS S.o M.fs is 1 = gs.zipIdx.map (fun u => encM S.st (32 * u.2) u.1) := henc
  unfold moveOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact ⟨henc', by decide, hw, hn, hf, hline, hg', hlane, hsafe, hgb, hg0, hgrp, hgrp0, him,
    hOwn, hcoeff⟩

end MoveTestProof

private theorem movT_ok_forms {S : StC} (hS : S.ok = true)
    {M : Mv} {f0 : ℕ} (hM : M.ok f0 = true) {f1 c n u : ℕ} {is : List ℕ} {v : VR}
    (hu : u < 2 ^ (128 * n)) (hc : c < NC) (h : movTWithForms M S.st f1 n is u = true) :
    (∃ gs, moveOk M.m (wOf is) 1 1 f0 M.gb M.grp S.st gs (movS S.o M.fs is 1) = true) ∧
      seedM M.m (wOf is) f1 c (movD S M is c n u v) = true := by
  simp only [movTWithForms, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, _⟩ := MoveTestProof.checks h.1
  have hbits : 128 * n ≤ 4096 := Nat.mul_le_mul_left 128 hn
  have hu' := hu.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) hbits)
  have hb : MoveTestProof.movTBounded M S.st f1 n is u = true := by
    exact Bool.and_eq_true_iff.mpr ⟨h.1, decide_eq_true hu⟩
  exact ⟨MoveTestProof.move_complete hS hM h.1 h.2, MoveTestProof.seedM_bounded hS hM hu' hc hb⟩

/-- Certifies the rows and labels produced by a checked packed momentum move. -/
theorem movT_ok {S : StC} (hS : S.ok = true) {M : Mv} {f0 : ℕ} (hM : M.ok f0 = true)
  {f1 c n u : ℕ} {is : List ℕ} {v : VR} (hu : u < 2 ^ (128 * n)) (hc : c < NC)
  (h : movT M S.st f1 n is u = true) :
    (∃ gs, moveOk M.m (wOf is) 1 1 f0 M.gb M.grp S.st gs (movS S.o M.fs is 1) = true) ∧ seedM M.m
      (wOf is) f1 c (movD S M is c n u v) = true := by
  refine movT_ok_forms hS hM hu hc ?_
  have hl : M.m.fs.length = 14 := by
    simp only [Mv.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hM
    rw [Chg.fs, List.length_map]
    exact hM.2.1
  have hi := MoveTestProof.isT_spec (MoveTestProof.checks h).2.2.2.1
  simp only [movTWithForms, h, Bool.true_and, List.all_eq_true, decide_eq_true_eq, hl]
  exact fun a ha => (hi a ha).1

end QED.FourLoop.GroupV.Relations
