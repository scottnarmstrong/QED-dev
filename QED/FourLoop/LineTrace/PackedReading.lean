/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedWords
public import QED.FourLoop.LineTrace.PackedSoundness
public import QED.FourLoop.LineTrace.TransferSum

/-! # The traces from the packed test

* `wd_trace`, `wd_open`: the numbers of a state with words are the traces of the words, in every
  commutative ring;
* `part_spec`: **the stored registers at the end of a part of a program have the values of its
  words**;
* `packed_reading`: **the Pauli projection of a line from two stored registers.** -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace renaming Reg → WReg, Holds → LHolds
open QED.FourLoop.LineTrace (Data Geometry Term mapS mapS_single mapS_apply atVec general
    general_one map_general map_trace
  map_atVec map_traceAt exists_geometry closed_holds open_holds holds_start closed openAt ReadsOpen
      reading_states Var
  transferDot reading lineAt)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (NL Blk)
theorem good_start : PackedTest.good 1 1 0 (.cons 0 1 1 .nil) = true := by decide +kernel
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### Every commutative ring -/

section Map
variable {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (Δ : Data C)

theorem map_ev (f : ℤ[X]) : φ (ev Δ f) = ev (Δ.map φ) f := by
  rw [ev, ev, coe_eval₂RingHom, coe_eval₂RingHom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · simp only [Data.map, map_sub, map_ofNat]
theorem map_mon (e : ℕ) : φ (mon Δ e) = mon (Δ.map φ) e := by
  rw [mon, mon, map_prod]
  exact prod_congr rfl fun p _ => by rw [map_pow]; rfl
theorem map_Phi (S : St) : mapS φ (Phi Δ S) = Phi (Δ.map φ) S := by
  induction S using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add S T hS hT => rw [map_add, map_add, map_add, hS, hT]
  | single k f =>
    rw [Phi_single, Phi_single, kval, kval, Finsupp.smul_single, Finsupp.smul_single, mapS_single,
        smul_eq_mul, smul_eq_mul,
      map_mul, map_ev, map_mon]
end Map

variable {C : Type*} [CommRing C] {Δ : Data C}

/-- **The coefficient of the unit matrix** in a state without open indices is the sum of the traces
of its words. -/
theorem wd_trace {a : WS} {S : St} (h : Wd a S) (ho : a.1.o = []) (hc : ∀ t ∈ a.1.ws,
    closed t.q t.w = true)
    (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1) : 4 * Phi Δ S 0 = (a.1.ws.map (Term.trace Δ)).sum := by
  let ψ := (MvPolynomial.aeval (R := ℤ) fun x : Option Var => x.elim Δ.dim fun y =>
      Sum.elim (fun e => Δ.gram e.1 e.2) Δ.inv y).toRingHom
  have hψ : general.map ψ = Δ := map_general hs
  have key : ψ (4 * Phi general S 0) = ψ (a.1.ws.map (Term.trace general)).sum :=
    general_one (fun φ n hn k1 k2 k3 => by
      have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
      obtain ⟨A, _, _, G, P, τ, hg, ht⟩ := exists_geometry k1 hn k3
      have h2 := closed_holds hn hg ht (h.2 A _ G P τ _ hg k1 k2) ho hc
      rw [map_mul, map_ofNat, ← mapS_apply, map_Phi, h2, map_list_sum, List.map_map]
      exact congrArg _ (List.map_congr_left fun t _ => (map_trace φ _ t).symm)) ψ
          (by rw [hψ]; exact h1)
  rw [map_mul, map_ofNat, ← mapS_apply, map_Phi, hψ, map_list_sum, List.map_map] at key
  rw [key]
  exact congrArg _ (List.map_congr_left fun t _ => by rw [Function.comp_apply, map_trace, hψ])

/-- **A state with one open index**: its numbers at the five digits, contracted with a vector, are
the traces of the words with the vector in the place of the index. -/
theorem wd_open {a : WS} {S : St} (h : Wd a S) {q : ℕ} (hq : q < 6) (ho : a.1.o = [q])
    (hc : ∀ t ∈ a.1.ws, openAt q t.q t.w = true) (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
        (x : List (ℕ × ℤ)) :
    4 * atVec Δ q x (Phi Δ S) = -(a.1.ws.map (Term.traceAt Δ q x)).sum := by
  let ψ := (MvPolynomial.aeval (R := ℤ) fun x : Option Var => x.elim Δ.dim fun y =>
      Sum.elim (fun e => Δ.gram e.1 e.2) Δ.inv y).toRingHom
  have hψ : general.map ψ = Δ := map_general hs
  have key : ψ (4 * atVec general q x (Phi general S)) =
      ψ (-(a.1.ws.map (Term.traceAt general q x)).sum) :=
    general_one (fun φ n hn k1 k2 k3 => by
      have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
      obtain ⟨A, _, _, G, P, τ, hg, ht⟩ := exists_geometry k1 hn k3
      have h2 := open_holds hn hg ht (h.2 A _ G P τ _ hg k1 k2) hq ho hc x
      rw [map_mul, map_ofNat, map_atVec, map_Phi, h2, map_neg, map_list_sum, List.map_map]
      exact congrArg _ (congrArg _ (List.map_congr_left fun t _ => (map_traceAt φ _ q x t).symm))) ψ
          (by rw [hψ]; exact h1)
  rw [map_mul, map_ofNat, map_atVec, map_Phi, hψ, map_neg, map_list_sum, List.map_map] at key
  rw [key]
  exact congrArg _ (congrArg _ (List.map_congr_left fun t _ =>
      by rw [Function.comp_apply, map_traceAt, hψ]))

/-! ### The start and the parts -/

theorem wd_start : Wd (.start, 0) (.single 0 1) := by
  refine ⟨sup_single ⟨0, fun _ => 0, 0,
      ⟨by norm_num, fun q _ => .inl ⟨by simp [QED.FourLoop.LineTrace.Reg.start],
    Nat.zero_testBit _, rfl⟩⟩, by norm_num, by simp [ds, gens, gb,
        gd], by simp [QED.FourLoop.LineTrace.enc]⟩ _,
    fun A _ _ D G P τ Δ _ _ _ _ => ?_⟩
  have h : Phi Δ (.single 0 1) = .single 0 1 := by
    have h1 : kval Δ (0 * 2 ^ PackedTest.E + 0) = .single 0 (mon Δ 0) := kval_key Δ (by positivity)
    have h2 : mon Δ 0 = 1 := by simp [mon]
    rw [Phi_single, map_one, one_smul, ← h2, ← h1, Nat.zero_mul, Nat.zero_add]
  rw [h]
  exact holds_start

/-- **A part of a program.** If its first registers have the values of the words `R`, then the
registers that are stored at its end have the values of the words after the run. -/
theorem part_spec {N : ℕ} (hN : N ≤ 2 ^ PackedTest.K) {l : PackedTest.Prog} (hl : PackedTest.okP l =
    true) {e : PackedTest.Env} {R R' : List WS}
    (he : EnvWd R e) (hw : wprog l R = some R') {z : PackedTest.End} (H : PackedTest.test N l e z =
        true) {i b D : ℕ} {t : Blk}
    (h : EndAt z i b D t) : Stored (R'.getD i (.zero, 0)) b D t := by
  have hl := okP_spec hl
  have h1 := (test_exact block_insS hN hl he.from H).at h
  refine ⟨h1.1, ?_⟩
  rw [h1.2]
  exact wprog_spec hl he.all hw i

/-- The words of the first steps of a program with changes of the layout, up to the first change. -/
def wpre : PackedTest.LP → List WS → Option (List WS × PackedTest.LP)
  | .st g _ _ _ s _ tl, L => (wsum L g s).bind fun a => wpre tl (a :: L)
  | .rel i l tl, L => some (L, .rel i l tl)
  | .nil, L => some (L, .nil)

theorem wpre_spec {l l' : PackedTest.LP} (hi : LPAll InsOk l) {R R' : List WS} {L : List St}
    (h : AllWd R L)
    (hR : wpre l R = some (R', l')) : ∃ L', AllWd R' L' ∧ valsL insS l L = valsL insS l' L' := by
  induction l generalizing R L with
  | nil => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hR); exact ⟨L, h, rfl⟩
  | rel i m tl ih => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hR); exact ⟨L, h, rfl⟩
  | st g b D n s hn tl ih =>
    obtain ⟨a, ha, hR⟩ := Option.bind_eq_some_iff.mp hR
    refine ih hi.2 (fun i => ?_) hR
    cases i with
    | zero => exact wsum_spec h hi.1 ha
    | succ i => exact h i

/-- **A part of a program that ends with other steps**, after a change of the layout: up to there
the registers have the values of the words. -/
theorem part_layouts {N : ℕ} (hN : N ≤ 2 ^ PackedTest.K) {l l' : PackedTest.LP}
    (hl : PackedTest.okL l = true) {e : PackedTest.Env} {R R' : List WS}
    (he : EnvWd R e) (hw : wpre l R = some (R', l')) {z : PackedTest.End}
        (H : PackedTest.testT N l e z = true) :
    ∃ L', AllWd R' L' ∧ Holds N (valsL insS l' L') z := by
  obtain ⟨L', h1, h2⟩ := wpre_spec (okL_spec hl) he.all hw
  exact ⟨L', h1, h2 ▸ packed_layouts hN hl he.from H⟩

/-- The first register of the first part: the unit matrix. -/
theorem stored_start : Stored (.start, 0) 1 0 (.cons 0 1 1 .nil) := by
  refine ⟨good_from good_start, ?_⟩
  have hV : 1 < 2 ^ PackedTest.V := Nat.one_lt_two_pow (by have := bd_pos; rw [V_eq]; omega)
  have h2 : st (.cons 0 1 1 .nil) = .single 0 1 := by
    have h3 : lane 1 0 = 1 := by
      have : 1 < 2 ^ PackedTest.w := Nat.one_lt_two_pow (by have := bd_pos; rw [w_eq, V_eq]; omega)
      change 1 / 2 ^ (PackedTest.w * 0) % 2 ^ PackedTest.w = 1
      rw [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt this]
    have h4 : pv 1 = 1 := by
      rw [pv, value, Nat.mod_eq_of_lt hV]
      refine Is.dec_eq (B := 1) bd_pos (by simp [Is]) ⟨fun i hi =>
          by rw [coeff_one, ite_eq_right (by omega)], fun j => by
        rw [coeff_one]; split_ifs <;> simp⟩ (by rw [bd_eq]; norm_num)
    rw [st, st, add_zero, arr, laneSum, sum_range_one, h3, rec1, h4, key, Nat.div_eq_of_lt hV,
        Nat.zero_mul]
  rw [h2]
  exact wd_start

/-! ### The reading of a line -/

/-- **The Pauli projection of a line from two stored registers**: one without open indices, and one
with the open index `q`. The numbers of both are read from their blocks. -/
theorem packed_reading (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1) {num : List (ℕ × ℤ) → ℕ} {base : List ℕ}
    {m : ℤ}
    {v : List QED.FourLoop.LineTrace.Point} {a a' : WS} {b D b' D' q : ℕ} {t t' : Blk}
        (h : Stored a b D t) (h' : Stored a' b' D' t')
    (hr : ReadsOpen num base m v [a.1, a'.1] 0 1 q)
    (hi : ∀ g, g + 1 < v.length → (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g))
        = 2) :
    m * reading Δ num v = 4 * (base.map Δ.inv).prod *
      (Phi Δ (st t) 0 - ∑ k ∈ range 5, Phi Δ (st t') ((k + 1) * 2 ^ (11 + 4 * q)) *
          transferDot Δ num v k) :=
  reading_states hs h1 hr hi (wd_trace h.2 hr.noOpen hr.closed hs h1)
      (wd_open h'.2 hr.lt hr.oneOpen hr.opened hs h1)

end QED.FourLoop.LineTrace.PackedSound
