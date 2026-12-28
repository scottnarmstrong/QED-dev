/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.ExplicitBound
public import QED.DimReg.GaussCert.FastSum
import QED.DimReg.LineEntropy
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A faster check of the bound over one region

A region has one part that does not depend on the weights of the bases, and several lists of
weights. Numbers that are used often stand in the certificate and are compared once: the
coefficients of the routes, and how often each line is in the bases. The bases are tested in a table
that belongs to the label.

* `RegF`, `WtF`: the data of a region and of a list of weights;
* `tabOk`, `RegF.ok`, `WtF.ok`: the checks, and `tabFast`, a faster form of `tabOk`;
* `valF`: **the number for one region**, for all dimensions between two numbers;
* `region_le_valF`: **the bound for the integral over the region**.
-/

@[expose] public section

open Matrix Finset MeasureTheory QED.DimReg.LineBound QED.DimReg.LineCone QED.DimReg.DilVal
open QED.Algebra.CompactCert (dgt)
open scoped ENNReal

namespace QED.DimReg.GaussCert

/-! ### The certificate -/

/-- The part of a region that does not depend on the weights. -/
structure RegF where
  /-- The kinds of the lines in the region. -/
  kd : List ℕ
  /-- The smallest parameter among those of `up`. -/
  j0 : ℕ
  /-- Photons whose parameters are at least that of `j0`. -/
  up : List ℕ
  /-- The routes. -/
  rt : List (List ℤ)
  /-- The number of the route of an electron. -/
  ri : List ℕ
  /-- The photon that takes the coefficients of the smaller ones, for each electron. -/
  rc : List ℕ
  /-- For each electron its number, the sum of the coefficients of its route, and the lines of the
  route. -/
  el : List (ℕ × ℕ × List ℕ)

/-- Weights for the bases. -/
structure WtF where
  /-- The powers that go from `j0` to the lines of `up`. -/
  kap : List ℕ
  /-- The bases with weights, packed. -/
  uv : List (ℕ × ℕ)
  /-- The sum of the weights. -/
  W : ℕ
  /-- The factor of the weighted means. -/
  u : ℕ
  /-- For each line the sum of the weights of the bases that contain it. -/
  cl : List ℕ

/-- The region with weights in the other form. -/
def RegF.reg (f : RegF) (w : WtF) : RegCert := ⟨f.kd, f.j0, f.up, w.kap, w.uv, f.rt, f.ri, f.rc⟩

/-- The region without weights. -/
def RegF.reg₀ (f : RegF) : RegCert := ⟨f.kd, f.j0, f.up, [], [], f.rt, f.ri, f.rc⟩

/-- The base for packing the numbers of the lines. -/
def pkB : ℕ := 65536

/-- The number of a base with one digit for each line. -/
def basM (L b : ℕ) : ℕ := ((List.range L).map fun j => pkB ^ dgt b j).sum

/-- **The check of the table of the bases.** -/
def tabOk (L m : ℕ) (V : List (List ℤ)) (tb : List (ℕ × ℕ)) : Bool :=
  keysIncr tb && tb.all fun | (M, b) => RegCert.basOk L m V b && (baseIncr L b &&
    Nat.beq M (basM L b))

/-- An integer as a natural number modulo `pkB`. -/
def resN : ℤ → ℕ
  | .ofNat n => n % pkB
  | .negSucc n => (pkB - 1) * (n + 1) % pkB

/-- The first `L` entries of the vectors in one number. -/
def packM (L : ℕ) (V : List (List ℤ)) : ℕ :=
  V.foldr (fun v n => (List.range L).foldr (fun a k => resN (v.getD a 0) + pkB * k) n) 0

/-- The entry `a` of the vector `i`. -/
def entM (M i a : ℕ) : ℕ := M / 2 ^ (16 * (4 * i + a)) % pkB

/-- A determinant with two rows, modulo `pkB`. -/
def minF (a b c d : ℕ) : ℕ := a * d + (pkB - 1) * (b * c)

/-- The determinant of the vectors `i`, `j`, `k`, `l` is not a multiple of `pkB`. -/
def detF (M i j k l : ℕ) : Bool :=
  !(Nat.beq ((minF (entM M i 0) (entM M i 1) (entM M j 0) (entM M j 1) *
        minF (entM M k 2) (entM M k 3) (entM M l 2) (entM M l 3) +
      (pkB - 1) * (minF (entM M i 0) (entM M i 2) (entM M j 0) (entM M j 2) *
        minF (entM M k 1) (entM M k 3) (entM M l 1) (entM M l 3)) +
      minF (entM M i 0) (entM M i 3) (entM M j 0) (entM M j 3) *
        minF (entM M k 1) (entM M k 2) (entM M l 1) (entM M l 2) +
      minF (entM M i 1) (entM M i 2) (entM M j 1) (entM M j 2) *
        minF (entM M k 0) (entM M k 3) (entM M l 0) (entM M l 3) +
      (pkB - 1) * (minF (entM M i 1) (entM M i 3) (entM M j 1) (entM M j 3) *
        minF (entM M k 0) (entM M k 2) (entM M l 0) (entM M l 2)) +
      minF (entM M i 2) (entM M i 3) (entM M j 2) (entM M j 3) *
        minF (entM M k 0) (entM M k 1) (entM M l 0) (entM M l 1)) % pkB) 0)

/-- **The check of the table**, faster for four loop momenta. -/
def tabFast (L m : ℕ) (V : List (List ℤ)) (tb : List (ℕ × ℕ)) : Bool :=
  bif Nat.beq L 4 then
    ((List.range m).all fun i => (List.range 4).all fun a =>
      Nat.beq (entM (packM 4 V) i a) (resN ((V.getD i []).getD a 0))) &&
    (keysIncr tb && tb.all fun | (M, b) => (Nat.blt (dgt b 0) m && (Nat.blt (dgt b 1) m &&
      (Nat.blt (dgt b 2) m && Nat.blt (dgt b 3) m))) &&
        (detF (packM 4 V) (dgt b 0) (dgt b 1) (dgt b 2) (dgt b 3) && (baseIncr 4 b &&
          Nat.beq M (basM 4 b))))
  else tabOk L m V tb

/-- The bases of the list `uv` are in the table, in the same order, and the sum of their numbers
with the weights and `s` is `c`. -/
def walk : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], [], s, c => Nat.beq s c
  | [], _ :: _, _, _ => false
  | _ :: _, [], s, c => Nat.beq s c
  | t :: tb, e :: uv, s, c => bif Nat.beq t.2 e.2 then walk tb uv (s + e.1 * t.1) c else
      walk tb (e :: uv) s c

/-- The number with the given digits. -/
def horn : List ℕ → ℕ
  | [] => 0
  | a :: l => a + pkB * horn l

/-- **The check of the weights.** -/
def WtF.ok (L m : ℕ) (tb : List (ℕ × ℕ)) (up : List ℕ) (w : WtF) : Bool :=
  Nat.beq w.W (wSum w.uv) && (Nat.blt 0 w.W && (Nat.blt (L * w.W) pkB &&
    (Nat.beq w.cl.length m && (w.cl.all (Nat.blt · pkB) && (walk tb w.uv 0 (horn w.cl) &&
      ((Nat.ble w.kap.length m && (List.range w.kap.length).all fun i =>
        Nat.beq (w.kap.getD i 0) 0 ||
        up.any (Nat.beq i)) &&
        (Nat.blt 0 w.u && (Nat.ble w.u unit &&
          Nat.ble (selfPow w.uv * unit ^ w.W) (w.u ^ w.W * w.W ^ w.W)))))))))

/-- The check of the data of the electrons. -/
def elsOk (c : RegCert) (L m : ℕ) (V : List (List ℤ)) (el : List (ℕ × ℕ × List ℕ)) : Bool :=
  eqL (el.map (·.1)) (c.els m) && el.all fun x => Nat.beq x.2.1 (c.coefSum L m V x.1) &&
    eqL x.2.2 (c.lst L m V x.1)

/-- **The check of the region**, which does not depend on the powers and the weights. -/
def RegF.ok (L m : ℕ) (V : List (List ℤ)) (bk : List ℕ) (f : RegF) : Bool :=
  let c := f.reg₀
  Nat.blt f.j0 m && (Nat.blt 0 f.rt.length &&
  (((List.range m).all fun i => Nat.ble (c.kind i) 3 && Nat.beq (bif Nat.beq (c.kind i) 0 then 0
      else bif Nat.beq (c.kind i) 3 then 3 else 1) (bk.getD i 0)) &&
  ((f.up.all fun i => Nat.blt i m && (Nat.beq (c.kind i) 2 && !(Nat.beq i f.j0))) &&
  (((List.range m).all fun e => !(Nat.beq (c.kind e) 3) ||
    (Nat.blt (f.ri.getD e 0) f.rt.length && (decide (c.rval L V e e = 1) &&
      (List.range m).all fun i => !(Nat.beq (c.kind i) 3) ||
        (isZ (c.rval L V e i) || decide (c.rval L V e i = 1))))) &&
  elsOk c L m V f.el))))

/-! ### The number -/

/-- The numbers of one line: `a h + κ` is the positive part of the exponent, `b c + z` and
`b' c + z` are the bounds of the negative part. -/
def rowF (k P Q Q' : ℕ) : Row :=
  bif Nat.beq k 2 then (k, 2 * (Q - P), 0) else (k, 2 * (P - Q'), 2 * (P - Q))

/-- The numbers of the lines. -/
def rowsF (a b b' ks j0 : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → ℕ → List Row
  | [], _, _, _, _ => []
  | c :: cl, kd, h, kap, i =>
    let z := bif Nat.beq i j0 then ks else 0
    rowF (kd.headD 0) (a * h.headD 0 + kap.headD 0) (b * c + z) (b' * c + z) ::
      rowsF a b b' ks j0 cl kd.tail h.tail kap.tail (i + 1)

/-- The numbers of an electron with the row `r`. -/
def eltF (den q : ℕ) (r : Row) (cs : ℕ) (K : List ℕ) : ElF :=
  let n := r.2.1 / 2
  let n' := r.2.2 / 2
  (mulUp (powUp den q r.2.2) (maxN (gam den r.2.1) (gam den r.2.2)),
    mulUp (powUp den (q * cs) n') (maxN (gam den n) (gam den n') / 2 + 1), n, n', K)

/-- The check of the exponents. -/
def rowsOk (els : List ElF) : List Row → ℕ → Bool
  | [], _ => true
  | r :: l, i => (bif Nat.beq r.1 2 then Nat.blt (slk i els) r.2.1 else Nat.blt 0 r.2.1) &&
      rowsOk els l (i + 1)

/-- The sum of the exponents of the lines with the constant `t`. -/
def powF : List Row → ℕ
  | [] => 0
  | r :: l => (bif Nat.beq r.1 0 then r.2.1 else 0) + powF l

/-- The number, if the exponents are allowed; `pw / pd` is the power of `1 / t`. -/
def endF (den pw pd Dn Dd u n : ℕ) (r : List Row) (els : List ElF) : Option ℕ :=
  bif rowsOk els r 0 && Nat.ble (pw * den) (pd * powF r) then
    some (facUp Dn Dd u (totF den els r / unit ^ n + 1)) else none

/-- **The number of the region** for the powers `h`, for the dimensions between `2 Dn / Dd` and
`2 Dn' / Dd` and the power `pw / pd` of `1 / t`. -/
def valF (f : RegF) (w : WtF) (h : List ℕ) (Dn Dn' Dd pw pd : ℕ) : Option ℕ :=
  let den := 4 * Dd * w.W
  let r := rowsF (Dd * w.W) (2 * Dn) (2 * Dn') w.kap.sum f.j0 w.cl f.kd h w.kap 0
  endF den pw pd Dn Dd w.u (w.cl.length + f.el.length - 1) r
    (f.el.map fun x => eltF den (2 * f.rt.length) (r.getD x.1 (0, 0, 0)) x.2.1 x.2.2)

/-! ### The meaning of the checks -/

theorem cast_resN (z : ℤ) : ((resN z : ℕ) : ZMod pkB) = z := by
  have h : ((pkB - 1 : ℕ) : ZMod pkB) = -1 := by
    rw [Nat.cast_sub (by norm_num [pkB]), ZMod.natCast_self]
    simp
  cases z with
  | ofNat n => simp [resN]
  | negSucc n =>
    rw [resN, ZMod.natCast_mod, Nat.cast_mul, h, Int.cast_negSucc]
    push_cast
    ring

theorem detL_four (a b c d : ℕ → ℤ) : detL 4 [[a 0, a 1, a 2, a 3], [b 0, b 1, b 2, b 3],
    [c 0, c 1, c 2, c 3], [d 0, d 1, d 2, d 3]] =
      (a 0 * b 1 - a 1 * b 0) * (c 2 * d 3 - c 3 * d 2) -
      (a 0 * b 2 - a 2 * b 0) * (c 1 * d 3 - c 3 * d 1) +
      (a 0 * b 3 - a 3 * b 0) * (c 1 * d 2 - c 2 * d 1) +
      (a 1 * b 2 - a 2 * b 1) * (c 0 * d 3 - c 3 * d 0) -
      (a 1 * b 3 - a 3 * b 1) * (c 0 * d 2 - c 2 * d 0) +
      (a 2 * b 3 - a 3 * b 2) * (c 0 * d 1 - c 1 * d 0) := by
  have h := detL_eq 4 (of ![fun j => a j, fun j => b j, fun j => c j, fun j => d j])
  have h1 : (List.ofFn fun i : Fin 4 => List.ofFn
      ((of ![fun j : Fin 4 => a j, fun j => b j, fun j => c j, fun j => d j]) i)) =
        [[a 0, a 1, a 2, a 3], [b 0, b 1, b 2, b 3], [c 0, c 1, c 2, c 3],
          [d 0, d 1, d 2, d 3]] := rfl
  rw [h1] at h
  rw [h, det_succ_row_zero]
  simp only [det_fin_three, Fin.sum_univ_succ, submatrix_apply, of_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem isZ_detL_of_detF {M i j k l : ℕ} {f : ℕ → ℕ → ℤ}
    (hi : ∀ n ∈ [i, j, k, l], ∀ a < 4, entM M n a = resN (f n a)) (h : detF M i j k l = true) :
    isZ (detL 4 ([i, j, k, l].map fun n => [f n 0, f n 1, f n 2, f n 3])) = false := by
  rw [isZ_eq, decide_eq_false_iff_not]
  intro h0
  have hq : ((pkB - 1 : ℕ) : ZMod pkB) = -1 := by
    rw [Nat.cast_sub (by norm_num [pkB]), ZMod.natCast_self]
    simp
  have hm (n n' : ℕ) (hn : n ∈ [i, j, k, l]) (hn' : n' ∈ [i, j, k, l]) (a b : ℕ) (ha : a < 4)
      (hb : b < 4) : ((minF (entM M n a) (entM M n b) (entM M n' a) (entM M n' b) : ℕ) :
        ZMod pkB) = ((f n a * f n' b - f n b * f n' a : ℤ) : ZMod pkB) := by
    rw [minF, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hq, hi n hn a ha,
      hi n hn b hb, hi n' hn' a ha, hi n' hn' b hb, cast_resN, cast_resN, cast_resN, cast_resN,
      Int.cast_sub, Int.cast_mul, Int.cast_mul, neg_one_mul, sub_eq_add_neg]
  simp only [detF, Bool.not_eq_true'] at h
  refine Nat.ne_of_beq_eq_false h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 ?_))
  have h1 : detL 4 ([i, j, k, l].map fun n => [f n 0, f n 1, f n 2, f n 3]) = _ :=
    detL_four (f i) (f j) (f k) (f l)
  rw [h0] at h1
  have h2 := congrArg (Int.cast : ℤ → ZMod pkB) h1
  rw [Int.cast_zero] at h2
  have ij (a b : ℕ) := hm i j (by simp) (by simp) a b
  have kl (a b : ℕ) := hm k l (by simp) (by simp) a b
  rw [h2]
  simp only [Nat.cast_add, Nat.cast_mul, hq, neg_one_mul, Int.cast_add, Int.cast_sub (_ + _),
    ← sub_eq_add_neg]
  rw [ij 0 1 (by norm_num) (by norm_num), ij 0 2 (by norm_num) (by norm_num),
    ij 0 3 (by norm_num) (by norm_num), ij 1 2 (by norm_num) (by norm_num),
    ij 1 3 (by norm_num) (by norm_num), ij 2 3 (by norm_num) (by norm_num),
    kl 0 1 (by norm_num) (by norm_num), kl 0 2 (by norm_num) (by norm_num),
    kl 0 3 (by norm_num) (by norm_num), kl 1 2 (by norm_num) (by norm_num),
    kl 1 3 (by norm_num) (by norm_num), kl 2 3 (by norm_num) (by norm_num)]
  push_cast
  ring

theorem tabOk_of_tabFast {L m : ℕ} {V : List (List ℤ)} {tb : List (ℕ × ℕ)}
    (h : tabFast L m V tb = true) : tabOk L m V tb = true := by
  rw [tabFast] at h
  by_cases hL : L = 4
  · subst hL
    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [tabOk, Bool.and_eq_true, List.all_eq_true]
    refine ⟨h2, fun e he => ?_⟩
    obtain ⟨⟨b0, b1, b2, b3⟩, hd, h4, h5⟩ := h3 e he
    refine ⟨?_, h4, h5⟩
    have hb (n : ℕ) (hn : n ∈ [dgt e.2 0, dgt e.2 1, dgt e.2 2, dgt e.2 3]) : n < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact Nat.le_of_ble_eq_true b0
      · exact Nat.le_of_ble_eq_true b1
      · exact Nat.le_of_ble_eq_true b2
      · exact Nat.le_of_ble_eq_true b3
    have h6 := isZ_detL_of_detF (f := fun i a => (V.getD i []).getD a 0) (fun n hn a ha =>
      Nat.eq_of_beq_eq_true (h1 n (hb n hn) a ha)) hd
    have h7 : (List.range 4).all (fun j => Nat.blt (dgt e.2 j) m) = true := by
      simp [List.range_succ, b0, b1, b2, b3]
    rw [RegCert.basOk, h7, Bool.true_and, Bool.not_eq_true']
    exact h6
  · rwa [beq_eq_false hL, Bool.cond_false] at h

section Lists

theorem walk_sound : ∀ {tb uv : List (ℕ × ℕ)} {s c : ℕ}, walk tb uv s c = true →
    (uv.map Prod.snd).Sublist (tb.map Prod.snd) ∧
      ∀ f : ℕ → ℕ, (∀ t ∈ tb, t.1 = f t.2) → c = s + (uv.map fun e => e.1 * f e.2).sum
  | [], [], s, c, h => by simp [(Nat.eq_of_beq_eq_true h).symm]
  | [], _ :: _, _, _, h => by simp [walk] at h
  | _ :: _, [], s, c, h => by simp [(Nat.eq_of_beq_eq_true h).symm]
  | t :: tb, e :: uv, s, c, h => by
    by_cases h1 : t.2 = e.2
    · rw [walk, h1, Nat.beq_refl, Bool.cond_true] at h
      obtain ⟨h2, h3⟩ := walk_sound h
      refine ⟨by simpa [h1] using h2, fun f hf => ?_⟩
      rw [h3 f fun t ht => hf t (List.mem_cons_of_mem _ ht), hf t List.mem_cons_self, h1]
      simp [add_assoc]
    · rw [walk, beq_eq_false h1, Bool.cond_false] at h
      obtain ⟨h2, h3⟩ := walk_sound h
      exact ⟨by simpa using h2.cons t.2, fun f hf => h3 f fun t ht =>
        hf t (List.mem_cons_of_mem _ ht)⟩

theorem horn_inj : ∀ {l l' : List ℕ}, l.length = l'.length → (∀ a ∈ l, a < pkB) →
    (∀ a ∈ l', a < pkB) → horn l = horn l' → l = l'
  | [], [], _, _, _, _ => rfl
  | a :: l, b :: l', h, h1, h2, h3 => by
    have ha := h1 a List.mem_cons_self
    have hb := h2 b List.mem_cons_self
    simp only [horn, pkB] at h3 ha hb
    have h4 : a = b := by omega
    have h5 : horn l = horn l' := by omega
    rw [h4, horn_inj (by simpa using h) (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
      (fun a ha => h2 a (List.mem_cons_of_mem _ ha)) h5]
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h

theorem horn_map_range (m : ℕ) (f : ℕ → ℕ) :
    horn ((List.range m).map f) = ∑ i ∈ range m, f i * pkB ^ i := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, horn, ih, sum_range_succ', mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem basM_eq {m b : ℕ} : ∀ {L : ℕ}, (∀ j < L, dgt b j < m) →
    basM L b = ∑ i ∈ range m, digCnt b i L * pkB ^ i
  | 0, _ => by simp [basM, digCnt]
  | L + 1, h => by
    have h1 := basM_eq (L := L) fun j hj => h j (by omega)
    rw [basM] at h1
    rw [basM, List.range_succ, List.map_append, List.sum_append, h1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, digCnt, add_mul,
      sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [sum_eq_single_of_mem _ (mem_range.2 (h L (by omega))) fun i _ hi => ?_]
    · simp
    · simp [beq_eq_false hi.symm]

theorem digCnt_le (b i : ℕ) : ∀ L, digCnt b i L ≤ L
  | 0 => le_rfl
  | L + 1 => by
    have h := digCnt_le b i L
    rw [digCnt]
    cases Nat.beq (dgt b L) i <;> simp <;> omega

theorem digCover_le (L i : ℕ) : ∀ uv, digCover L i uv ≤ L * wSum uv
  | [] => le_rfl
  | e :: uv => by
    rw [digCover, wSum, mul_add, mul_comm L e.1]
    exact add_le_add (Nat.mul_le_mul_left _ (digCnt_le _ _ _)) (digCover_le L i uv)

theorem sum_basM_eq {L m : ℕ} : ∀ {uv : List (ℕ × ℕ)}, (∀ e ∈ uv, ∀ j < L, dgt e.2 j < m) →
    (uv.map fun e => e.1 * basM L e.2).sum = ∑ i ∈ range m, digCover L i uv * pkB ^ i
  | [], _ => by simp [digCover]
  | e :: uv, h => by
    rw [List.map_cons, List.sum_cons, basM_eq (h e List.mem_cons_self),
      sum_basM_eq fun e he => h e (List.mem_cons_of_mem _ he), mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [digCover]; ring

theorem sum_getD {l : List ℕ} : ∀ {m : ℕ}, l.length ≤ m →
    ((List.range m).map fun i => l.getD i 0).sum = l.sum := by
  induction l with
  | nil => intro m _; simp
  | cons a l ih =>
    intro m h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.sum_cons,
      ← ih (m := m) (by simpa using h)]
    rfl

theorem getD_rowsF (a b b' ks j0 : ℕ) : ∀ (cl kd h kap : List ℕ) (i j : ℕ), j < cl.length →
    (rowsF a b b' ks j0 cl kd h kap i).getD j (0, 0, 0) =
      rowF (kd.getD j 0) (a * h.getD j 0 + kap.getD j 0)
        (b * cl.getD j 0 + bif Nat.beq (i + j) j0 then ks else 0)
        (b' * cl.getD j 0 + bif Nat.beq (i + j) j0 then ks else 0)
  | c :: cl, kd, h, kap, i, 0, _ => by
    cases kd <;> cases h <;> cases kap <;> simp [rowsF]
  | c :: cl, kd, h, kap, i, j + 1, hj => by
    have h1 := getD_rowsF a b b' ks j0 cl kd.tail h.tail kap.tail (i + 1) j (by simpa using hj)
    rw [rowsF, List.getD_cons_succ, h1, List.getD_cons_succ, add_right_comm i 1 j, add_assoc i j 1]
    cases kd <;> cases h <;> cases kap <;> simp

theorem length_rowsF (a b b' ks j0 : ℕ) : ∀ (cl kd h kap : List ℕ) (i : ℕ),
    (rowsF a b b' ks j0 cl kd h kap i).length = cl.length
  | [], _, _, _, _ => rfl
  | _ :: cl, kd, h, kap, i => by simp [rowsF, length_rowsF a b b' ks j0 cl]

theorem rowsOk_sound {els : List ElF} : ∀ {l : List Row} {i : ℕ}, rowsOk els l i = true →
    ∀ j < l.length, ((l.getD j (0, 0, 0)).1 = 2 → slk (i + j) els < (l.getD j (0, 0, 0)).2.1) ∧
      0 < (l.getD j (0, 0, 0)).2.1
  | r :: l, i, h, j, hj => by
    rw [rowsOk, Bool.and_eq_true] at h
    rcases j with _ | j
    · simp only [List.getD_cons_zero, add_zero]
      by_cases h1 : r.1 = 2
      · rw [h1, Nat.beq_refl, Bool.cond_true] at h
        have h2 := Nat.le_of_ble_eq_true h.1
        exact ⟨fun _ => h2, (Nat.zero_le _).trans_lt h2⟩
      · rw [beq_eq_false h1, Bool.cond_false] at h
        exact ⟨fun h2 => absurd h2 h1, Nat.le_of_ble_eq_true h.1⟩
    · have h1 := rowsOk_sound h.2 j (by simpa using hj)
      rw [List.getD_cons_succ, ← add_assoc, add_right_comm]
      exact h1

theorem powF_eq : ∀ l : List Row, powF l = ((List.range l.length).map fun i =>
    bif Nat.beq (l.getD i (0, 0, 0)).1 0 then (l.getD i (0, 0, 0)).2.1 else 0).sum
  | [] => rfl
  | r :: l => by
    rw [powF, powF_eq l, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map]
    rfl

end Lists

variable {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ} {f : RegF} {w : WtF} {tb : List (ℕ × ℕ)}

/-- What the check of the weights says. -/
structure WtF.Sound (L m : ℕ) (V : List (List ℤ)) (up : List ℕ) (w : WtF) : Prop where
  W : w.W = wSum w.uv
  W0 : 0 < w.W
  len : w.cl.length = m
  cl : ∀ i < m, w.cl.getD i 0 = digCover L i w.uv
  bas : ∀ e ∈ w.uv, RegCert.basOk L m V e.2 = true ∧ baseIncr L e.2 = true
  incr : w.uv.Pairwise fun e e' => e.2 < e'.2
  kapl : w.kap.length ≤ m
  kap : ∀ i, w.kap.getD i 0 ≠ 0 → i ∈ up
  u0 : 0 < w.u
  u1 : w.u ≤ unit
  root : selfPow w.uv * unit ^ w.W ≤ w.u ^ w.W * w.W ^ w.W

theorem WtF.sound (ht : tabOk L m V tb = true) {up : List ℕ} (h : w.ok L m tb up = true) :
    w.Sound L m V up := by
  simp only [tabOk, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨t1, t2⟩ := ht
  simp only [WtF.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, h9, h10, h11⟩ := h
  replace h1 := Nat.eq_of_beq_eq_true h1
  replace h4 := Nat.eq_of_beq_eq_true h4
  obtain ⟨h12, h13⟩ := walk_sound h6
  have hb : ∀ e ∈ w.uv, RegCert.basOk L m V e.2 = true ∧ baseIncr L e.2 = true := fun e he => by
    obtain ⟨t, ht, h14⟩ := List.mem_map.1 (h12.subset (List.mem_map_of_mem he))
    have h15 := t2 t ht
    rw [← h14]
    exact ⟨h15.1, h15.2.1⟩
  have hdg : ∀ e ∈ w.uv, ∀ j < L, dgt e.2 j < m := fun e he j hj => by
    have h14 := (hb e he).1
    simp only [RegCert.basOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h14
    exact Nat.le_of_ble_eq_true (h14.1 j hj)
  have h16 : w.cl = (List.range m).map fun i => digCover L i w.uv := by
    refine horn_inj (by simp [h4]) (fun a ha => Nat.le_of_ble_eq_true (h5 a ha)) (fun a ha => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact (digCover_le L i w.uv).trans_lt (h1 ▸ Nat.le_of_ble_eq_true h3)
    · rw [horn_map_range, ← sum_basM_eq hdg, h13 (basM L) fun t ht =>
        Nat.eq_of_beq_eq_true (t2 t ht).2.2, zero_add]
  refine ⟨h1, Nat.le_of_ble_eq_true h2, h4, fun i hi => ?_, hb, ?_, Nat.le_of_ble_eq_true h7,
    fun i hi => ?_, Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10,
    Nat.le_of_ble_eq_true h11⟩
  · rw [h16, List.getD_eq_getElem?_getD]
    simp [hi]
  · have h17 : (tb.map Prod.snd).Pairwise (· < ·) :=
      List.pairwise_map.2 (RegCert.keysIncr_pairwise t1)
    exact List.pairwise_map.1 (h17.sublist h12)
  · have h18 : i < w.kap.length := by
      by_contra h
      exact hi (List.getD_eq_default _ _ (not_lt.1 h))
    exact RegCert.any_beq ((h8 i h18).resolve_left fun h => hi (Nat.eq_of_beq_eq_true h))

theorem RegF.geo (hf : f.ok L m V bk = true) (hw : w.Sound L m V f.up) :
    (f.reg w).Geo L m V bk := by
  simp only [RegF.ok, Bool.and_eq_true] at hf
  obtain ⟨h1, h3, h4, h5, h8, -⟩ := hf
  refine RegCert.Geo.of_check ?_
  simp only [RegCert.geoOk, Bool.and_eq_true]
  refine ⟨h1, ?_, h3, h4, h5, ?_, ?_, h8⟩
  · have := hw.W0
    rw [hw.W] at this
    exact Nat.ble_eq_true_of_le this
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true]
    intro i hi
    by_cases h : w.kap.getD i 0 = 0
    · exact .inl (by rw [RegF.reg, h]; rfl)
    · exact .inr (List.any_eq_true.2 ⟨i, hw.kap i h, Nat.beq_refl i⟩)
  · exact List.all_eq_true.2 fun e he => (hw.bas e he).1

theorem elsOk_sound {c : RegCert} {el : List (ℕ × ℕ × List ℕ)} (h : elsOk c L m V el = true) :
    el = (c.els m).map fun e => (e, c.coefSum L m V e, c.lst L m V e) := by
  simp only [elsOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [← eq_of_eqL h1, List.map_map]
  conv_lhs => rw [← List.map_id el]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨h3, h4⟩ := h2 x hx
  exact Prod.ext rfl (Prod.ext (Nat.eq_of_beq_eq_true h3) (eq_of_eqL h4))

/-! ### The bound -/

/-- The numbers of an electron are bounds. -/
theorem eltF_spec {den q cs P Q Q' : ℕ} {K : List ℕ} (hd : 0 < den) (hq : 0 < q) (hcs : 0 < cs)
    (hQ : Q' < P) {a : ℝ} (h1 : ((2 * (P - Q') : ℕ) : ℝ) ≤ a * den)
    (h2 : a * den ≤ ((2 * (P - Q) : ℕ) : ℝ)) :
    let d := eltF den q (3, 2 * (P - Q'), 2 * (P - Q)) cs K
    (q : ℝ) ^ a * Real.Gamma a ≤ ofUnit d.1 ∧
      ((q * cs : ℕ) : ℝ) ^ (a / 2) * (Real.Gamma (a / 2) / 2) ≤ ofUnit d.2.1 ∧
        (d.2.2.1 : ℝ) ≤ a / 2 * den ∧ a / 2 * den ≤ d.2.2.2.1 := by
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have h3 : 0 < P - Q' := by omega
  have h4 : (0 : ℝ) < a * den := lt_of_lt_of_le (by exact_mod_cast (by omega)) h1
  have ha : 0 < a := pos_of_mul_pos_left h4 hd'.le
  have h5 : 2 * (P - Q') / 2 = P - Q' := by omega
  have h6 : 2 * (P - Q) / 2 = P - Q := by omega
  have h7 : ((P - Q' : ℕ) : ℝ) ≤ a / 2 * den := by push_cast at h1 ⊢; linarith
  have h8 : a / 2 * den ≤ ((P - Q : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
  have key {c n : ℕ} (hc : 0 < c) {b : ℝ} (hb : b * den ≤ n) :
      (c : ℝ) ^ b ≤ ofUnit (powUp den c n) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc) ((le_div_iff₀ hd').2 hb)).trans
      (rpow_le_powUp hd hc n)
  simp only [eltF, h5, h6]
  refine ⟨mul_le_mulUp (Real.Gamma_pos_of_pos ha).le (key hq h2)
    (Gamma_le_max hd (by omega) h1 h2), mul_le_mulUp
      (div_pos (Real.Gamma_pos_of_pos (half_pos ha)) two_pos).le (key (Nat.mul_pos hq hcs) h8) ?_,
        h7, h8⟩
  refine (div_le_div_of_nonneg_right (Gamma_le_max hd h3 h7 h8) two_pos.le).trans ?_
  rw [ofUnit, ofUnit, div_right_comm]
  refine div_le_div_of_nonneg_right ?_ unit_pos.le
  exact_mod_cast lt_div_add_one _ (b := 2) two_pos

/-- **The bound for the integral over the region**, for all dimensions between the two numbers. -/
theorem region_le_valF (ht : tabOk L m V tb = true) (hf : f.ok L m V bk = true)
    (hw : w.ok L m tb f.up = true) (hext : extOk L m V bk = true) {hl : List ℕ}
    {Dn Dn' Dd pw pd v D : ℕ} (hpd : 0 < pd) (hDd : 0 < Dd) (hD : Dn ≤ D) (hD' : D ≤ Dn')
    (hv : valF f w hl Dn Dn' Dd pw pd = some v) {t : ℝ} (h1t : 1 ≤ t) :
    ∫⁻ x, (f.reg₀.region m).indicator (fun x => ENNReal.ofReal
      (dens L m V bk (fun i => hl.getD i 0) 1 ((D : ℝ) / Dd) t x)) x ≤
        ENNReal.ofReal (t ^ (-((pw : ℝ) / pd))) * ENNReal.ofReal (ofUnit v) := by
  have s := WtF.sound ht hw
  have g := RegF.geo hf s
  set c := f.reg w with hc
  have hm := Nat.zero_lt_of_lt g.j0
  set h : ℕ → ℕ := fun i => hl.getD i 0 with hh
  set den := 4 * Dd * w.W with hden
  have hden' : c.dn Dd = den := by rw [RegCert.dn, hden, s.W]; rfl
  have hd : 0 < den := by have := s.W0; positivity
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  set r := rowsF (Dd * w.W) (2 * Dn) (2 * Dn') w.kap.sum f.j0 w.cl f.kd hl w.kap 0 with hr
  have hrl : r.length = m := by rw [hr, length_rowsF, s.len]
  let P (i : ℕ) : ℕ := c.nP h Dd i
  let Q (D i : ℕ) : ℕ := c.nQ L m D i
  have hri (i : ℕ) (hi : i < m) :
      r.getD i (0, 0, 0) = rowF (c.kind i) (P i) (Q Dn i) (Q Dn' i) := by
    have hks : c.kapSum m = w.kap.sum := sum_getD s.kapl
    rw [hr, getD_rowsF _ _ _ _ _ _ _ _ _ _ _ (by rw [s.len]; exact hi), s.cl i hi, zero_add]
    simp only [P, Q, RegCert.nP, RegCert.nQ, hks, s.W]
    rfl
  have hQm {D D' : ℕ} (h : D ≤ D') (i : ℕ) : Q D i ≤ Q D' i :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _
  have hel : f.el = (c.els m).map fun e => (e, c.coefSum L m V e, c.lst L m V e) := by
    simp only [RegF.ok, Bool.and_eq_true] at hf
    exact elsOk_sound hf.2.2.2.2.2
  let dd : Fin m → ElF := fun e => eltF den (2 * f.rt.length) (r.getD e (0, 0, 0))
    (c.coefSum L m V e) (c.lst L m V e)
  have hels : f.el.map (fun x => eltF den (2 * f.rt.length) (r.getD x.1 (0, 0, 0)) x.2.1 x.2.2) =
      (c.elsF m).map dd := by
    rw [hel, List.map_map, RegCert.els, ← RegCert.map_filter_finRange, List.map_map]
    rfl
  have hell : f.el.length = (c.elsF m).length := by
    have := congrArg List.length hels
    simpa using this
  simp only [valF, ← hden, ← hr, hels, s.len, hell] at hv
  rw [endF] at hv
  cases hck : rowsOk ((c.elsF m).map dd) r 0 && Nat.ble (pw * den) (pd * powF r)
  · rw [hck] at hv
    simp at hv
  rw [hck, Bool.cond_true, Option.some.injEq] at hv
  rw [Bool.and_eq_true] at hck
  obtain ⟨hk1, hk2⟩ := hck
  have hk (i : Fin m) := rowsOk_sound hk1 i (by rw [hrl]; exact i.2)
  -- the exponents
  have hex (i : ℕ) : c.ex L m h D Dd i * den = 2 * (P i : ℝ) - 2 * Q D i := by
    rw [RegCert.ex, hden', div_mul_cancel₀ _ hd'.ne']
    push_cast
    rfl
  have h2 (i : Fin m) (hi : c.kind i = 2) : r.getD i (0, 0, 0) = (2, 2 * (Q Dn i - P i), 0) := by
    rw [hri i i.2, rowF, hi, Nat.beq_refl, Bool.cond_true]
  have h3 (i : Fin m) (hi : c.kind i ≠ 2) : r.getD i (0, 0, 0) =
      (c.kind i, 2 * (P i - Q Dn' i), 2 * (P i - Q Dn i)) ∧ Q Dn' i < P i := by
    have h4 : r.getD i (0, 0, 0) = (c.kind i, 2 * (P i - Q Dn' i), 2 * (P i - Q Dn i)) := by
      rw [hri i i.2, rowF, beq_eq_false hi, Bool.cond_false]
    refine ⟨h4, ?_⟩
    have h5 := (hk i).2
    rw [h4] at h5
    simp only at h5
    omega
  have h3' (i : Fin m) (hi : c.kind i ≠ 2) :
      ((2 * (P i - Q Dn' i) : ℕ) : ℝ) ≤ c.ex L m h D Dd i * den ∧
        c.ex L m h D Dd i * den ≤ ((2 * (P i - Q Dn i) : ℕ) : ℝ) := by
    have h4 := (h3 i hi).2
    have h5 := hQm hD i
    have h6 := hQm hD' i
    have h5' : (Q Dn i : ℝ) ≤ Q D i := by exact_mod_cast h5
    have h6' : (Q D i : ℝ) ≤ Q Dn' i := by exact_mod_cast h6
    rw [hex]
    push_cast [Nat.cast_sub h4.le, Nat.cast_sub (show Q Dn i ≤ P i by omega)]
    exact ⟨by linarith, by linarith⟩
  have hrow (i : Fin m) : (r.getD i (0, 0, 0)).1 = c.kind i ∧ RowIn den (r.getD i (0, 0, 0))
      (c.ex L m h D Dd i) (slk i ((c.elsF m).map dd)) := by
    by_cases hi : c.kind i = 2
    · have h4 := (hk i).1 (by rw [h2 i hi])
      rw [zero_add] at h4
      rw [h2 i hi] at h4 ⊢
      refine ⟨hi.symm, by norm_num, fun _ => ⟨h4, ?_⟩, fun h => absurd rfl h⟩
      simp only at h4 ⊢
      have h5 : (Q Dn i : ℝ) ≤ Q D i := by exact_mod_cast hQm hD i
      rw [hex]
      push_cast [Nat.cast_sub (show P i ≤ Q Dn i by omega)]
      linarith
    · obtain ⟨h4, h5⟩ := h3 i hi
      rw [h4]
      exact ⟨rfl, g.kd i i.2, fun h => absurd h hi, fun _ => ⟨by simp only; omega, h3' i hi⟩⟩
  have hk32 {i : Fin m} (hi : c.kind i = 3) : c.kind i ≠ 2 := by rw [hi]; norm_num
  have hpos (e : Fin m) (he : c.kind e = 3) : 0 < c.ex L m h D Dd e := by
    have h4 := (h3 e (hk32 he)).2
    have h5 := (h3' e (hk32 he)).1
    refine pos_of_mul_pos_left (lt_of_lt_of_le ?_ h5) hd'.le
    exact_mod_cast (by omega : 0 < 2 * (P e - Q Dn' e))
  have hp : c.PowLe L m h D Dd ((pw : ℝ) / pd) := by
    have h4 : ((pw * den : ℕ) : ℝ) ≤ ((pd * powF r : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hk2
    have hpd' : (0 : ℝ) < pd := by exact_mod_cast hpd
    have h4' : (pw : ℝ) / pd * den ≤ (powF r : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpd']
      push_cast at h4
      linarith
    rw [RegCert.PowLe, hden']
    refine (add_le_add_left h4' _).trans ?_
    norm_cast
    rw [powF_eq, hrl, sum_map_range_fin, sum_map_range_fin, sum_map_range_fin, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases h0 : c.kind i = 0
    · obtain ⟨h5, h6⟩ := h3 i (by rw [h0]; norm_num)
      have h7 := hQm hD' i
      rw [h5, h0]
      simp only [Nat.beq_refl, Bool.cond_true]
      change 2 * (P i - Q Dn' i) + 2 * Q D i ≤ 2 * P i
      omega
    · rw [(hrow i).1, beq_eq_false h0]
      simp
  -- the sum
  have hq : 0 < 2 * f.rt.length := by have := g.rt; exact Nat.mul_pos two_pos this
  have hc₀ : (2 : ℝ) / (1 / (1 : ℕ) / (c.rt.length : ℕ)) = ((2 * f.rt.length : ℕ) : ℝ) := by
    have : (0 : ℝ) < f.rt.length := by exact_mod_cast g.rt
    change (2 : ℝ) / (1 / (1 : ℕ) / (f.rt.length : ℕ)) = _
    push_cast
    field_simp
  have hE (j : Fin m) : j ∈ elec m bk ↔ c.kind j = 3 := by
    rw [elec, mem_filter, g.kd3 j j.2]
    simp
  have hsp (e : Fin m) (he : c.kind e = 3) := eltF_spec (K := c.lst L m V e) hd hq
    (Nat.succ_pos ((c.lst L m V e).map (c.coef L m V e)).sum) (h3 e (hk32 he)).2
      (h3' e (hk32 he)).1 (h3' e (hk32 he)).2
  have hdd (e : Fin m) (he : c.kind e = 3) : dd e = eltF den (2 * f.rt.length)
      (3, 2 * (P e - Q Dn' e), 2 * (P e - Q Dn e)) (c.coefSum L m V e) (c.lst L m V e) := by
    simp only [dd]
    rw [(h3 e (hk32 he)).1, he]
  have hu0 : 0 < ofUnit w.u := div_pos (by exact_mod_cast s.u0) unit_pos
  have hu1 : ofUnit w.u ≤ 1 := (div_le_one unit_pos).2 (by exact_mod_cast s.u1)
  have hmain := RegCert.region_le_total g hext hDd one_pos hp hm hu0
    (fun x hx => g.prod_rpow_le_of hm (fun e he => (s.bas e he).2) s.incr
      (by have := s.root; rwa [s.W] at this) hx) hpos h1t
  rw [show (1 : ℝ) / (1 : ℕ) = 1 by norm_num] at hmain
  refine hmain.trans ?_
  have htot := total_le_totF hd (O := (elec m bk)ᶜ) (k := fun i : Fin m => c.kind i)
    (fun i hi => (hE i).1 (by simpa using hi)) (d := dd)
    (A := elA (1 / (c.rt.length : ℕ)) fun i : Fin m => c.ex L m h D Dd i)
    (B := elB (1 / (c.rt.length : ℕ)) (fun i : Fin m => c.ex L m h D Dd i) fun e : Fin m =>
      ((c.lstF L m V e).map fun j : Fin m => (c.coef L m V e j : ℝ)).sum)
    (α := fun e : Fin m => c.ex L m h D Dd e / 2) (K := fun e : Fin m => c.lstF L m V e)
    (fun e he => ?_) (fun e he => ?_) (fun e he => ?_) (fun e he => ?_) (c.elsF m)
    (fun i : Fin m => c.ex L m h D Dd i) r (fun e he => ?_) hrl hrow
  rotate_left
  · rw [elA, hdd e he]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := (hsp e he).1
    rw [← hc₀, show (1 : ℝ) / (1 : ℕ) = 1 by norm_num] at h4
    exact h4
  · have h1 := hpos e he
    have h2 : (0 : ℝ) ≤ ((c.lstF L m V e).map fun j : Fin m => (c.coef L m V e j : ℝ)).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
        exact Nat.cast_nonneg _
    have h3 : ((c.lstF L m V e).map fun j : Fin m => (c.coef L m V e j : ℝ)).sum ≤
        c.coefSum L m V e := by
      rw [RegCert.coefSum, RegCert.lst, ← RegCert.map_filter_finRange, List.map_map]
      rw [Nat.cast_add, Nat.cast_list_sum, List.map_map, Nat.cast_one]
      exact le_add_of_nonneg_right zero_le_one
    have h4 := (hsp e he).2.1
    rw [show (1 : ℝ) / (1 : ℕ) = 1 by norm_num] at hc₀
    rw [elB, hc₀, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (div_pos (Real.Gamma_pos_of_pos (half_pos h1)) two_pos).le), hdd e he]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h4)
    rw [mul_right_comm, ← Real.mul_rpow (Nat.cast_nonneg _) h2]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (mul_nonneg (Nat.cast_nonneg _) h2) ?_ (half_pos h1).le)
      (div_pos (Real.Gamma_pos_of_pos (half_pos h1)) two_pos).le
    rw [Nat.cast_mul (2 * f.rt.length)]
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  · rw [hdd e he]
    exact (hsp e he).2.2
  · exact RegCert.map_filter_finRange fun k =>
      !(Nat.beq (c.kind k) 3) && !(Nat.beq (c.coef L m V e k) 0)
  · exact Nat.eq_of_beq_eq_true (List.mem_filter.1 he).2
  -- the factor and the rounding
  set X := totF den ((c.elsF m).map dd) r with hX
  have hU := unit_pos
  have hfin : (X : ℝ) / (unit : ℝ) ^ (m + (c.elsF m).length) ≤
      ofUnit (X / unit ^ (m + (c.elsF m).length - 1) + 1) := by
    obtain ⟨n, hn⟩ : ∃ n, m + (c.elsF m).length = n + 1 :=
      ⟨m + (c.elsF m).length - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ, ← div_div, ofUnit]
    refine div_le_div_of_nonneg_right ?_ hU.le
    have := lt_div_add_one X (b := unit ^ n) (Nat.pow_pos (by norm_num [unit]))
    exact_mod_cast this
  have hDD : ofUnit w.u ^ ((D : ℝ) / Dd) ≤ ofUnit w.u ^ ((Dn : ℝ) / Dd) := by
    refine Real.rpow_le_rpow_of_exponent_ge hu0 hu1 ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hD) (Nat.cast_nonneg _)
  have h4 := RegCert.rpow_mul_le_facUp hDd s.u0 s.u1 (ofUnit_nonneg _)
    (le_refl (ofUnit (X / unit ^ (m + (c.elsF m).length - 1) + 1))) (Dn := Dn)
  rw [hv] at h4
  rw [mul_left_comm]
  refine mul_le_mul_right ((mul_le_mul_right htot _).trans ?_) _
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h4)
  exact mul_le_mul hDD hfin (by positivity) (Real.rpow_nonneg hu0.le _)

end QED.DimReg.GaussCert

end
