/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPoly
public import QED.ThreeLoopE.SetEF3jBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of the numerators

The value of a label at the interpolation parameters, the value of a split combination, and the
bridge from the table of f3j to the numerator in the electron fractions.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-! ### Labels -/

/-- The value of the label `[i, j, k, a, c, b]` at the interpolation parameters `s, t`. -/
@[expose] noncomputable def jpJ (s t : ℝ) (α : Fin 6 → ℝ) : List ℤ → ℂ
  | [i, j, k, a, c, b] => ((jdMon ⟨i, j, k, a, 0, b, 0, c, 0⟩ s t α : ℝ) : ℂ)
  | _ => 0

/-- The value of a numerator. -/
@[expose] noncomputable def jpEv (d : ℂ) (s t : ℝ) (α : Fin 6 → ℝ) (l : LinComb) : ℂ :=
  LinComb.eval (jpJ s t α) d l

/-- The kernel times a numerator. -/
@[expose] noncomputable def jpF (d : ℂ) (s t : ℝ) (α : Fin 6 → ℝ) (l : LinComb) : ℂ :=
  jpEv d s t α l * jdKer d s t α

variable {d : ℂ} {s t : ℝ} {α : Fin 6 → ℝ}

theorem jpF_sum (ls : List (Poly × LinComb)) : jpF d s t α (jpSum ls) =
    (ls.map fun p => Poly.eval d p.1 * jpF d s t α p.2).sum := by
  unfold jpF jpEv jpSum
  rw [LinComb.eval_sumTree, List.map_map]
  induction ls with
  | nil => simp
  | cons p ls ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, LinComb.eval_smul] at ih ⊢
    rw [add_mul, ih]; ring

/-! ### Split combinations -/

private theorem jpPow_eval (J : List ℤ → ℂ) (f : ℤ → List ℤ) (q : Poly) (z c : ℂ) (hz : z ≠ 0)
    (hf : ∀ e, J (f e) = c * z ^ e) : ∀ (p : Poly) (e : ℤ),
    LinComb.eval J d (jpPow f q e p) = Poly.eval d q * c * z ^ e * Poly.eval z p
  | [], e => by simp [jpPow]
  | a :: p, e => by
    rw [jpPow, LinComb.eval_cons, jpPow_eval J f q z c hz hf p, hf, Poly.eval_smul,
      Poly.eval_cons, Poly.int_add_eq, zpow_add₀ hz]
    simp only [zpow_one]; ring

theorem jpBin_eval {K : Type*} [CommRing K] (z : K) : ∀ n, Poly.eval z (jpBin n) = (1 - z) ^ n
  | 0 => by simp [jpBin]
  | n + 1 => by rw [jpBin, Poly.eval_mul, jpBin_eval z n]; simp; ring

/-- The value of a split combination, times the kernel. -/
@[expose] noncomputable def jpG (d : ℂ) (s t : ℝ) (α : Fin 6 → ℝ) (L : List (Poly × JMon)) : ℂ :=
  (L.map fun p => Poly.eval d p.1 * jdK d p.2 s t α).sum

private theorem jpBack_eval (h : ∀ i, 0 < α i) (hs : 0 ≤ s) (p : Poly × JMon)
    (h0 : p.2.n = 0) (ha : p.2.a' = 0) (hb : 0 ≤ p.2.b') :
    LinComb.eval (jpJ s t α) d (jpBack p) * jdKer d s t α =
      Poly.eval d p.1 * jdK d p.2 s t α := by
  have pB := jdB_pos h hs; have pW := jdW_pos h hs
  have hy : 0 < jdB s α / jdW s α := div_pos pB pW
  have hz : ((jdB s α / jdW s α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hb
  have e1 : 1 - jdB s α / jdW s α = α 1 / jdW s α := by
    rw [eq_div_iff pW.ne', sub_mul, div_mul_cancel₀ _ pW.ne', jdW]; ring
  have key := jpPow_eval (d := d) (jpJ s t α)
    (fun e => [p.2.i, p.2.j, p.2.k, p.2.a, p.2.c, Int.add p.2.b e]) p.1
    ((jdB s α / jdW s α : ℝ) : ℂ)
    ((jdMon ⟨p.2.i, p.2.j, p.2.k, p.2.a, 0, p.2.b, 0, p.2.c, 0⟩ s t α : ℝ) : ℂ) hz
    (fun e => by
      rw [jpJ, ← Complex.ofReal_zpow, ← Complex.ofReal_mul]
      congr 1
      simp only [jdMon, Poly.int_add_eq, zpow_add₀ hy.ne']; ring) (jpBin p.2.b'.toNat) 0
  rw [jpBack, key, jpBin_eval, jdK, h0, hn, Int.toNat_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, e1]
  simp only [jdMon, ha, hn, zpow_zero, zpow_natCast, pow_zero]
  push_cast
  ring

private theorem isEmpty_eval {J : List ℤ → ℂ} {l m : LinComb}
    (h : (LinComb.add (LinComb.smul [-1] l) m).isEmpty = true) :
    LinComb.eval J d l = LinComb.eval J d m := by
  have e := LinComb.eval_add J d (LinComb.smul [-1] l) m
  rw [List.isEmpty_iff.1 h, LinComb.eval_smul] at e
  simp only [LinComb.eval_nil, Poly.eval_cons, Poly.eval_nil] at e
  push_cast at e
  linear_combination e

private theorem jpOut_mem (q : List ℤ) (m : ℕ) : ∀ (cs : List Poly) (b : ℤ),
    ∀ p ∈ jpOut q m b cs, p.2.a' = 0 ∧ 0 ≤ p.2.b'
  | [], b, p, hp => by simp [jpOut] at hp
  | c :: cs, b, p, hp => by
    unfold jpOut at hp
    split at hp
    · cases hc : Poly.isZero c <;> rw [hc] at hp
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨rfl, Int.natCast_nonneg m⟩
        · exact jpOut_mem _ m cs _ p hp
      · exact jpOut_mem _ m cs _ p hp
    · simp at hp

/-- **Soundness of the check.** -/
theorem jpChk_sound {f : JMon → Bool} {l : LinComb} (hc : jpChk f l = true)
    (h : ∀ i, 0 < α i) (hs : 0 ≤ s) :
    jpF d s t α l = jpG d s t α (jpSplit l) ∧ ∀ p ∈ jpSplit l, p.2.n = 0 ∧ f p.2 = true := by
  rw [jpChk, jpId, jpAll, Bool.and_eq_true, List.all_eq_true] at hc
  have hp : ∀ p ∈ jpSplit l, p.2.n = 0 ∧ f p.2 = true := fun p hp => by
    have := hc.2 p hp
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, this.2⟩
  have hq : ∀ p ∈ jpSplit l, p.2.a' = 0 ∧ 0 ≤ p.2.b' := fun p hp => by
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hp
    exact jpOut_mem _ _ _ _ p hr
  refine ⟨?_, hp⟩
  rw [jpF, jpEv, isEmpty_eval hc.1, LinComb.eval_sumTree, List.map_map, jpG]
  generalize jpSplit l = L at hp hq
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    rw [add_mul, ih (fun p' h' => hp p' (List.mem_cons_of_mem _ h'))
      (fun p' h' => hq p' (List.mem_cons_of_mem _ h')),
      jpBack_eval h hs p (hp p List.mem_cons_self).1 (hq p List.mem_cons_self).1
        (hq p List.mem_cons_self).2]

/-! ### From the table to the numerator -/

/-- Every label has three nonnegative entries. -/
private def Good (l : LinComb) : Prop :=
  ∀ t ∈ l, ∃ a b c : ℕ, t.1 = [(a : ℤ), (b : ℤ), (c : ℤ)]

private theorem good_addCons (t : List ℤ × Poly) (ts : LinComb) (rec : LinComb → LinComb)
    (ht : Good (t :: ts)) (hrec : ∀ m, Good m → Good (rec m)) :
    ∀ m, Good m → Good (LinComb.addCons t ts rec m)
  | [], _ => ht
  | u :: us, hm => by
    have h1 := hm u List.mem_cons_self
    have h2 : Good us := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    have h3 := ht t List.mem_cons_self
    unfold LinComb.addCons
    split
    · exact List.forall_mem_cons.2 ⟨h3, hrec _ hm⟩
    · exact List.forall_mem_cons.2 ⟨h1, good_addCons t ts rec ht hrec us h2⟩
    · dsimp only
      cases Poly.isZero (Poly.add t.2 u.2)
      · exact List.forall_mem_cons.2 ⟨h3, hrec _ h2⟩
      · exact hrec _ h2

private theorem good_add : ∀ l m : LinComb, Good l → Good m → Good (LinComb.add l m)
  | [], _, _, hm => hm
  | t :: ts, m, hl, hm => good_addCons t ts _ hl
      (fun m' hm' => good_add ts m' (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hm') m hm

private theorem good_pairs : ∀ ls : List LinComb, (∀ l ∈ ls, Good l) →
    ∀ l ∈ LinComb.pairs ls, Good l
  | [], h => h
  | [_], h => h
  | l :: m :: rest, h => by
    unfold LinComb.pairs
    exact List.forall_mem_cons.2 ⟨good_add l m (h l (by simp)) (h m (by simp)),
      good_pairs rest fun x hx => h x (by simp [hx])⟩

private theorem good_sumTree : ∀ (k : ℕ) (ls : List LinComb), (∀ l ∈ ls, Good l) →
    Good (LinComb.sumTree k ls)
  | 0, ls, h => by
    unfold LinComb.sumTree
    induction ls with
    | nil => intro x hx; simp at hx
    | cons l ls ih =>
      exact good_add _ _ (h l (by simp)) (ih fun x hx => h x (by simp [hx]))
  | k + 1, [], _ => by intro x hx; simp [LinComb.sumTree] at hx
  | k + 1, [l], h => by simpa [LinComb.sumTree] using h l (by simp)
  | k + 1, l :: m :: rest, h => by
    unfold LinComb.sumTree
    exact good_sumTree k _ (good_pairs _ h)

private theorem jpPow_eval_nat (J : List ℤ → ℂ) (f : ℤ → List ℤ) (q : Poly) (z c : ℂ)
    (hf : ∀ e : ℕ, J (f e) = c * z ^ e) : ∀ (p : Poly) (e : ℕ),
    LinComb.eval J d (jpPow f q e p) = Poly.eval d q * c * z ^ e * Poly.eval z p
  | [], e => by simp [jpPow]
  | a :: p, e => by
    have := jpPow_eval_nat J f q z c hf p (e + 1)
    rw [jpPow, LinComb.eval_cons, Poly.int_add_eq]
    rw [Nat.cast_add, Nat.cast_one] at this
    rw [this, hf, Poly.eval_smul, Poly.eval_cons]
    ring

private theorem good_jpPow (a c : ℕ) (q : Poly) : ∀ (p : Poly) (e : ℕ),
    Good (jpPow (fun e => [e, a, c]) q e p)
  | [], _ => by intro x hx; simp [jpPow] at hx
  | r :: p, e => by
    have := good_jpPow a c q p (e + 1)
    rw [Nat.cast_add, Nat.cast_one] at this
    exact List.forall_mem_cons.2 ⟨⟨e, a, c, rfl⟩, this⟩

/-- The value of a label with three natural exponents. -/
private noncomputable def jp3 (p q r : ℂ) : List ℤ → ℂ
  | [a, b, c] => p ^ a.toNat * q ^ b.toNat * r ^ c.toNat
  | _ => 0

private theorem jpFlip_spec (p q r : ℂ) {l : LinComb} (hl : Good l) :
    Good (jpFlip l) ∧ LinComb.eval (jp3 (1 - r) p q) d (jpFlip l) =
      LinComb.eval (jp3 p q r) d l := by
  constructor
  · refine good_sumTree _ _ fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, c, e⟩ := hl t ht
    simp only [e]
    exact good_jpPow a b t.2 _ 0
  · rw [jpFlip, LinComb.eval_sumTree, List.map_map]
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx),
        LinComb.eval_cons]
      congr 1
      obtain ⟨a, b, c, e⟩ := hl t List.mem_cons_self
      simp only [Function.comp_apply, e, Int.toNat_natCast]
      have := jpPow_eval_nat (d := d) (jp3 (1 - r) p q) (fun e => [e, (a : ℤ), (b : ℤ)]) t.2
        (1 - r) (p ^ a * q ^ b) (fun e => by simp [jp3]; ring) (jpBin c) 0
      rw [Nat.cast_zero] at this
      rw [this, jpBin_eval]
      simp [jp3]; ring

private theorem jpBlk_good (l : List JRow) : Good (jpBlk l) := fun t ht => by
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
  exact ⟨r.1, r.2.2.1, r.2.1, rfl⟩

private theorem jpBlk_eval (X Y Z : ℝ) (l : List JRow) :
    LinComb.eval (jp3 X Z Y) d (jpBlk l) = jRows d X Y Z l := by
  induction l with
  | nil => simp [jpBlk, jRows]
  | cons r l ih =>
    simp only [jpBlk, jRows, List.map_cons, List.sum_cons, LinComb.eval_cons] at ih ⊢
    rw [ih]
    simp only [jp3, Int.toNat_natCast, Int.ofNat_eq_natCast]
    ring

/-- The blocks at the end of both interpolations are those of the closed form. -/
theorem jd_one (α : Fin 6 → ℝ) : jdW 1 α = jW α ∧ jdT 1 1 α = jT α := by
  have e : jdW 1 α = jW α := by unfold jdW jdB jW jdDel; ring
  refine ⟨e, ?_⟩
  unfold jdT jdC jT
  rw [e]; unfold jdB jdDel; ring

/-- **The computed numerator is the mean of f3j.** -/
theorem jpEv_jpN (h : ∀ i, 0 < α i) :
    jMean d α = -(d - 1) * (d - 2) * jpEv d 1 1 α jpN := by
  obtain ⟨eW, eT⟩ := jd_one α
  have pV := jV_pos h; have pW := jW_pos h; have pT := jT_pos h
  have x1 : 1 - jX α = α 5 / jV α := by
    rw [eq_div_iff pV.ne', jX, sub_mul, div_mul_cancel₀ _ pV.ne', jV]; ring
  have y1 : 1 - jY α = jdB 1 α / jW α := by
    rw [eq_div_iff pW.ne', jY, sub_mul, div_mul_cancel₀ _ pW.ne', ← eW, jdW]; ring
  have z1 : 1 - jZ α = jdC 1 1 α / jT α := by
    rw [eq_div_iff pT.ne', jZ, sub_mul, div_mul_cancel₀ _ pT.ne', ← eT, jdT]; ring
  rw [jMean]
  congr 1
  unfold jpEv jpN
  induction jTable with
  | nil => simp
  | cons b L ih =>
    have app (l m : LinComb) : LinComb.eval (jpJ 1 1 α) d (l ++ m) =
        LinComb.eval (jpJ 1 1 α) d l + LinComb.eval (jpJ 1 1 α) d m := by
      induction l with
      | nil => simp
      | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih]; ring
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, app, ih]
    congr 1
    obtain ⟨g1, e1⟩ := jpFlip_spec (d := d) (jX α) (jZ α) (jY α) (jpBlk_good b.2)
    obtain ⟨g2, e2⟩ := jpFlip_spec (d := d) (1 - jY α) (jX α) (jZ α) g1
    obtain ⟨g3, e3⟩ := jpFlip_spec (d := d) (1 - jZ α) (1 - jY α) (jX α) g2
    rw [← jpBlk_eval, ← e1, ← e2, ← e3]
    generalize jpFlip (jpFlip (jpFlip (jpBlk b.2))) = l at g3
    induction l with
    | nil => simp
    | cons t l ih' =>
      rw [LinComb.eval_cons, List.map_cons, LinComb.eval_cons, add_div,
        ih' fun x hx => g3 x (List.mem_cons_of_mem _ hx)]
      congr 1
      obtain ⟨a, c, k, e⟩ := g3 t List.mem_cons_self
      rw [e]
      simp only [jp3, jpJ, jdMon, Int.toNat_natCast, Int.ofNat_eq_natCast, zpow_natCast,
        zpow_zero, eW, eT, ← x1, ← y1, ← z1]
      have q1 : (jV α : ℂ) ≠ 0 := by exact_mod_cast pV.ne'
      have q2 : (jW α : ℂ) ≠ 0 := by exact_mod_cast pW.ne'
      have q3 : (jT α : ℂ) ≠ 0 := by exact_mod_cast pT.ne'
      push_cast
      simp only [inv_pow]
      field_simp

end QED.ThreeLoopE.SetEF3j
