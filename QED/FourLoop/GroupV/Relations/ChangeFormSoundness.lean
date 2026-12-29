/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeSpan
public import QED.FourLoop.GroupV.Relations.ChangeFormTerms

/-!
# Change Form Soundness

Recovery of polynomial coefficient identities from packed form equalities.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- A coefficient vector supported in a single lane. -/
def oneLane (n : Fin 25) (z : ℤ) (l : Fin 25) : ℤ := if l = n then z else 0

private theorem encode_lane (n : Fin 25) (z : ℤ) :
    encode LBase (oneLane n z) = z * LBase ^ n.val := encode_single _ _ _

/-- The signed polynomial coefficient of a host word in a given lane. -/
def qCoeff (k : ℕ) (i : ℕ) (l : Fin 25) : ℤ :=
  pre (oneLane 23 1 l) (oneLane 24 1 l) (fun b => varCoeff ((prob.sec k).var b) l) i

private theorem qCoeff_bound {k i : ℕ} (hk : k < 17) (hi : i < 16) (l : Fin 25) :
    |qCoeff k i l| ≤ 8 := by
  rcases i with _ | _ | i
  · change |oneLane 23 1 l| ≤ 8
    unfold oneLane
    split <;> decide
  · change |oneLane 24 1 l| ≤ 8
    unfold oneLane
    split <;> decide
  · exact host_coeff_bound hk (by omega) l

private theorem qDigit_mod (k i : ℕ) :
    (qDigit k i : ℤ) ≡ encode LBase (qCoeff k i) [ZMOD 2 ^ 800] := by
  rcases i with _ | _ | i
  · change (↑(2 ^ 736 : ℕ) : ℤ) ≡ encode LBase (oneLane 23 1) [ZMOD _]
    rw [encode_lane, one_mul]
    rw [show LBase ^ (23 : Fin 25).val = (↑(2 ^ 736 : ℕ) : ℤ) by decide +kernel]
  · change (↑(2 ^ 768 : ℕ) : ℤ) ≡ encode LBase (oneLane 24 1) [ZMOD _]
    rw [encode_lane, one_mul]
    rw [show LBase ^ (24 : Fin 25).val = (↑(2 ^ 768 : ℕ) : ℤ) by decide +kernel]
  · exact qOf_mod _

private theorem termNat_mod (t : Ft) (h : t.kc.2.natAbs ≤ 40) :
    (termNat t : ℤ) ≡ t.gs.2 [ZMOD 2 ^ 800] := by
  cases t with
  | p k m =>
    change (↑(m + 1 : ℕ) : ℤ) ≡ (m : ℤ) + 1 [ZMOD _]
    rw [Nat.cast_add, Nat.cast_one]
  | n k m =>
    have hm : m + 1 ≤ 40 := by
      simpa only [Ft.kc, Int.natAbs_neg, show ((m : ℤ) + 1).natAbs = m + 1 from
        Int.natAbs_natCast _] using h
    have hle : m + 1 ≤ (2 : ℕ) ^ 800 := hm.trans (by decide +kernel)
    change (↑(2 ^ 800 - (m + 1) : ℕ) : ℤ) ≡ -((m : ℤ) + 1) [ZMOD _]
    rw [Int.natCast_sub hle, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact Int.modulus_modEq_zero.sub (Int.ModEq.refl _) |>.trans (by rw [zero_sub])

private theorem encode_lsum (k : ℕ) (f : List (ℕ × ℤ)) :
    encode LBase (fun l => lsum f (fun i => qCoeff k i l)) =
      lsum f (fun i => encode LBase (qCoeff k i)) := by
  induction f with
  | nil => simp [lsum, encode]
  | cons u f ih =>
    change encode LBase (fun l => u.2 * qCoeff k u.1 l + lsum f (fun i => qCoeff k i l)) = _
    rw [encode_add, encode_smul, ih]
    rfl

private theorem formNat_mod (k : ℕ) (f : List Ft)
    (hkeys : ∀ t ∈ f, t.gs.1 < 16)
    (hb : ∀ t ∈ f, t.kc.2.natAbs ≤ 40) :
    (formNat (hdOf k).q f : ℤ) ≡
      lsum (f.map Ft.gs) (fun i => encode LBase (qCoeff k i)) [ZMOD 2 ^ 800] := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    change (↑(termNat t * at8 (hdOf k).q t.gs.1 + formNat (hdOf k).q f) : ℤ) ≡
      t.gs.2 * encode LBase (qCoeff k t.gs.1) +
      lsum (f.map Ft.gs) (fun i => encode LBase (qCoeff k i)) [ZMOD _]
    rw [Nat.cast_add, Nat.cast_mul, at8_q k _ (hkeys t List.mem_cons_self)]
    exact ((termNat_mod t (hb t List.mem_cons_self)).mul (qDigit_mod k t.gs.1)).add
      (ih (fun t ht => hkeys t (List.mem_cons_of_mem _ ht))
        fun t ht => hb t (List.mem_cons_of_mem _ ht))

/-- The coefficient correction from the external square and parameter. -/
def externalLanes (e : ℤ) (l : Fin 25) : ℤ := oneLane 22 (-e) l + oneLane 24 (-e) l

private theorem pullForm_mod {x : List ℕ} (hx : rowsOk x = true) (w : Var) (c : ℕ × ℕ) :
    (pullForm (hvOf w) x c : ℤ) ≡
      encode LBase (fun l => pullCoeff x w l + externalLanes ((c.1 : ℤ) - 128) l)
        [ZMOD 2 ^ 800] := by
  have he : (lineSquare : ℤ) ≡ -(2 ^ 704 + 2 ^ 768) [ZMOD 2 ^ 800] := by
    rw [show (lineSquare : ℤ) = 2 * 2 ^ 800 - (2 ^ 704 + 2 ^ 768) by decide +kernel]
    simpa only [zero_sub, mul_zero] using
      (Int.modulus_modEq_zero.mul_left 2).sub (Int.ModEq.refl ((2 : ℤ) ^ 704 + 2 ^ 768))
  have hs (e : ℤ) : encode LBase (externalLanes e) = e * -(2 ^ 704 + 2 ^ 768) := by
    unfold externalLanes
    rw [encode_add, encode_lane, encode_lane]
    rw [show LBase ^ (22 : Fin 25).val = (2 : ℤ) ^ 704 by decide +kernel,
      show LBase ^ (24 : Fin 25).val = (2 : ℤ) ^ 768 by decide +kernel]
    generalize (2 : ℤ) ^ 704 = A
    generalize (2 : ℤ) ^ 768 = B
    ring
  rw [pullForm, Nat.cast_add, Nat.cast_mul, encode_add, hs]
  exact (pull_mod hx w).add ((N1_mod c.1).mul he)

private theorem formTotal_mod (k : ℕ) (c : ℕ × ℕ) {f : List Ft} (hv : ValidForm 0 40 f) :
    (↑(startForm c + formNat (hdOf k).q f) : ℤ) ≡
      encode LBase (fun l => lsum (formTerms c f) (fun i => qCoeff k i l)) [ZMOD 2 ^ 800] := by
  have hcb : ∀ t ∈ f, t.kc.2.natAbs ≤ 40 := fun t ht =>
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun t => t.kc.2.natAbs) ht)).trans hv.bound
  have hstart : (startForm c : ℤ) ≡
      (128 - (c.2 : ℤ)) * 2 ^ 736 + ((c.2 : ℤ) - 128) * 2 ^ 768 [ZMOD 2 ^ 800] := by
    rw [startForm, Nat.cast_mul, Int.natCast_sub (by decide +kernel)]
    have he : ((c.2 : ℤ) - 128) * ((↑(2 ^ 768 : ℕ) : ℤ) - (↑(2 ^ 736 : ℕ) : ℤ)) =
        (128 - (c.2 : ℤ)) * 2 ^ 736 + ((c.2 : ℤ) - 128) * 2 ^ 768 := by
      rw [show (↑(2 ^ 768 : ℕ) : ℤ) = 2 ^ 768 by decide +kernel,
        show (↑(2 ^ 736 : ℕ) : ℤ) = 2 ^ 736 by decide +kernel]
      generalize (2 : ℤ) ^ 768 = A
      generalize (2 : ℤ) ^ 736 = B
      ring
    rw [← he]
    exact (N1_mod c.2).mul_right _
  have hform := formNat_mod k f (fun t ht => valid_gs hv ht) hcb
  rw [Nat.cast_add, encode_lsum]
  have he0 : encode LBase (qCoeff k 0) = 2 ^ 736 := by
    change encode LBase (oneLane 23 1) = _
    rw [encode_lane, one_mul]
    decide +kernel
  have he1 : encode LBase (qCoeff k 1) = 2 ^ 768 := by
    change encode LBase (oneLane 24 1) = _
    rw [encode_lane, one_mul]
    decide +kernel
  change _ ≡ (128 - (c.2 : ℤ)) * encode LBase (qCoeff k 0) +
    (((c.2 : ℤ) - 128) * encode LBase (qCoeff k 1) +
    lsum (f.map Ft.gs) (fun i => encode LBase (qCoeff k i))) [ZMOD _]
  rw [he0, he1, ← add_assoc]
  exact hstart.add hform

private theorem lsum_bound {f : List (ℕ × ℤ)} {B : ℤ} {v : ℕ → ℤ}
    (hv : ∀ u ∈ f, |v u.1| ≤ B) :
    |lsum f v| ≤ ((f.map fun u => |u.2|).sum) * B := by
  induction f with
  | nil => simp [lsum]
  | cons u f ih =>
    change |u.2 * v u.1 + lsum f v| ≤ (|u.2| + (f.map fun u => |u.2|).sum) * B
    rw [add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (ih fun u hu => hv u (List.mem_cons_of_mem _ hu))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv u List.mem_cons_self) (abs_nonneg _)

private theorem abs_sum_cast (f : List Ft) :
    (f.map fun t => |t.kc.2|).sum = Int.ofNat ((f.map fun t => t.kc.2.natAbs).sum) := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    simp only [List.map_cons, List.sum_cons]
    change _ = (↑(t.kc.2.natAbs + (f.map fun t => t.kc.2.natAbs).sum) : ℤ)
    rw [Int.natCast_add, Int.natCast_natAbs]
    exact congrArg (|t.kc.2| + ·) ih

/-- A checked packed form equality implies equality of the signed coefficients. -/
theorem form_recover {x : List ℕ} (hx : rowsOk x = true) {k a k' : ℕ}
    (hk : k < 17) (hk' : k' < 17) (ha : a < 14) {c : ℕ × ℕ} {f : List Ft}
    (hc₁ : c.1 ≤ 255) (hc₂ : c.2 ≤ 255) (hv : ValidForm 0 40 f)
    (h : Nat.land (startForm c + formNat (hdOf k').q f) lineMask =
      Nat.land (pullForm (hvOf ((prob.sec k).var a)) x c) lineMask) :
    (fun l => lsum (formTerms c f) (fun i => qCoeff k' i l)) =
      (fun l => pullCoeff x ((prob.sec k).var a) l + externalLanes ((c.1 : ℤ) - 128) l) := by
  have hp := pullForm_mod hx ((prob.sec k).var a) c
  have hf := formTotal_mod k' c hv
  have hn₁ := low_eq (startForm c + formNat (hdOf k').q f) 800
  have hn₂ := low_eq (pullForm (hvOf ((prob.sec k).var a)) x c) 800
  have hmask : lineMask = 2 ^ 800 - 1 := by
    unfold lineMask
    generalize (800 : ℕ) = n
    rfl
  rw [← hmask] at hn₁ hn₂
  rw [h] at hn₁
  have he := (hn₁.trans hf).symm.trans (hn₂.trans hp)
  refine encode_inj (B := LBase) (by positivity) _ _ (fun l => ?_)
    (by simpa only [LBase, ← pow_mul] using he)
  have hdz : |(c.2 : ℤ) - 128| ≤ 128 := by rw [abs_le]; omega
  have hez : |(c.1 : ℤ) - 128| ≤ 128 := by rw [abs_le]; omega
  have ht (t : Ft) : t.gs.2 = t.kc.2 := by cases t <;> rfl
  have hsum : ((f.map fun t => |t.kc.2|).sum) ≤ 40 :=
    (abs_sum_cast f).le.trans (Int.ofNat_le.2 hv.bound)
  have hb := lsum_bound (f := formTerms c f) (B := 8) (v := fun i => qCoeff k' i l)
    (fun u hu => qCoeff_bound hk' (formTerm_index hv c u hu) l)
  have hb' : |lsum (formTerms c f) (fun i => qCoeff k' i l)| ≤ 2368 := by
    unfold formTerms at hb ⊢
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, ht,
      show (128 : ℤ) - c.2 = -((c.2 : ℤ) - 128) by ring, abs_neg] at hb ⊢
    omega
  have ha' := host_pull_bound hx hk ha l
  have hext : |externalLanes ((c.1 : ℤ) - 128) l| ≤ 256 := by
    refine (abs_add_le _ _).trans ?_
    unfold oneLane
    split <;> split <;> simp only [abs_neg, abs_zero] <;> omega
  have htri := abs_add_le (pullCoeff x ((prob.sec k).var a) l) (externalLanes ((c.1 : ℤ) - 128) l)
  have hsub := abs_sub_triangle (lsum (formTerms c f) (fun i => qCoeff k' i l))
    (pullCoeff x ((prob.sec k).var a) l + externalLanes ((c.1 : ℤ) - 128) l)
  change |_| < (4294967296 : ℤ)
  omega

end QED.FourLoop.GroupV.Relations.ChangeProof
