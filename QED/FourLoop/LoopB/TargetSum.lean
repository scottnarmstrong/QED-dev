/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumberFrame
public import QED.FourLoop.LoopB.SolvedSums

/-!
# A sum of labels in the certificate of the target

The row has one function that is a sum of labels. The certificate of the target does not use this
function; it uses its labels singly, among the further functions, with coefficients that are
proportional to those of the sum at `d = 4`.

* `listCoef`: the coefficients of the further functions in the sum. The labels of the sum are the
  first ones of the further functions;
* `sum_listCoef`: the further functions with these coefficients together are the sum;
* `tendsto_row_one_sum`: **the target as a row of the functions**, where the sum has the common
  factor of the coefficients of its labels.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.NumberB

open Filter Topology Matrix
open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families (OpOne)
open QED.FourLoop.LoopB.Families (sideVal_cons)
open QED.FourLoop.Passage.Packed (scaleL evp_scaleL)
open QED.FourLoop.SetThree.Num (Dims toFour)

variable {N M : ℕ}

/-- The coefficient of the further function `j` in the sum with the list `l`. -/
def listCoef (l : List (ℕ × ℤ)) (j : ℕ) : ℤ := (l.map Prod.snd).getD j 0

/-- The further functions with these coefficients together are the sum. -/
theorem sum_listCoef (f : ℕ → ℝ) : ∀ (l : List (ℕ × ℤ)) (L : List ℕ),
    L.take l.length = l.map Prod.fst →
    ∑ j : Fin L.length, (listCoef l j : ℝ) * f (L.get j) =
      (l.map fun q => (q.2 : ℝ) * f q.1).sum
  | [], L, _ => by simp [listCoef]
  | q :: l, [], h => by simp at h
  | q :: l, κ :: L, h => by
    rw [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at h
    have h1 := sum_listCoef f l L h.2
    rw [List.map_cons, List.sum_cons, ← h1, ← h.1]
    exact Fin.sum_univ_succ _

/-- The value of a sum of labels. -/
theorem re_sumSide (I : ℕ → ℂ) (x y : ℂ) : ∀ l : List (ℕ × ℤ),
    (sideVal I x y (sumSide l)).re = (l.map fun q => (q.2 : ℝ) * (I q.1).re).sum
  | [] => by simp [sumSide, sideVal]
  | q :: l => by
    have h1 : sumSide (q :: l) = (q.1, [(0, 0, q.2)]) :: sumSide l := rfl
    rw [h1, sideVal_cons, Complex.add_re, re_sumSide I x y l, List.map_cons, List.sum_cons,
      ← Complex.re_ofReal_mul]
    simp [Poly.eval]

variable {S : Fin N → Side} {R : Fin (N + M) → Side} {C : Pieces (N + M)} {h : ℝ → ℝ} {h₀ : ℝ}

/-- **The target as a row of the functions `S`**, from a certificate over the functions `R`. The
first functions of `R` are those of `S`; the others converge at the loop mass `1`. At `d = 4` the
coefficient of each further function `j` is `c j` times the number `a / e * h₀`, and with the
coefficients `c j` they together are the function `i₀`. This function gets the additional
coefficient `a / e * h₀`. -/
theorem tendsto_row_one_sum (hR : ∀ i, R (i.castAdd M) = S i) (good : C.Good R)
    (tab : C.tab.All (OpOne C.P)) (lead : evp (coefL C.P C.g₀ C.ρ) 1 ≠ 0) {b : Side}
    (hb : ((List.range C.m).flatMap C.bp).Perm b) {T : ℝ → ℝ}
    (hT : ∀ d ∈ Dims, T d = h d * (sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re)
    (factor : Tendsto h toFour (𝓝 h₀)) (conv : ∀ j : Fin M, ∀ u ∈ R (j.natAdd N), Conv u.1)
    {c : Fin M → ℤ} {a e : List ℤ} (he : evp e 1 ≠ 0)
    (coef : ∀ j : Fin M, (C.cert R).entTest (j.natAdd N) 0 0 0 e [scaleL (c j) a] = true)
    {i₀ : Fin N} (sum : ∀ d, ∑ j : Fin M, (c j : ℝ) * fam R (fun _ => 0) d 1 (j.natAdd N) =
      fam S (fun _ => 0) d 1 i₀) :
    Tendsto (fun d => T d - ((fun i : Fin N => (C.cert R).tarRow (fun _ => 0) h d (i.castAdd M)) +
      Pi.single i₀ (evp a 1 / evp e 1 * h₀)) ⬝ᵥ fam S (fun _ => 0) d 1) toFour (𝓝 0) := by
  have h1 : (((C.cert R).P.pol (C.cert R).g₀).coeff (C.cert R).ρ).eval₂ (Int.castRingHom ℂ) 1 ≠
      0 := by exact_mod_cast lead_ne lead
  have h2 := (good.ok hb).tendsto_target tab h1 hT factor fun _ => 0
  have h3 (j : Fin M) : Tendsto (fun d => (C.cert R).tarRow (fun _ => 0) h d (j.natAdd N) -
      c j * (evp a 1 / evp e 1 * h₀)) toFour (𝓝 0) := by
    have h4 := tendsto_row_coef good lead factor (coef j) he
    refine tendsto_sub_nhds_zero_iff.2 (h4.trans (le_of_eq (congrArg 𝓝 ?_)))
    simp only [QED.FourLoop.Passage.conv, Finset.sum_range_one, List.getD_cons_zero, evp_scaleL,
      zero_add, Nat.sub_self, ite_true]
    ring
  have h5 : Tendsto (fun d => ∑ j : Fin M, ((C.cert R).tarRow (fun _ => 0) h d (j.natAdd N) -
      c j * (evp a 1 / evp e 1 * h₀)) * fam R (fun _ => 0) d 1 (j.natAdd N)) toFour
      (𝓝 (∑ _j : Fin M, (0 : ℝ))) :=
    tendsto_finsetSum _ fun j _ => (h3 j).zero_mul_isBoundedUnder_le
      (isBigO_at (f := fun d x => fam R (fun _ => 0) d x (j.natAdd N))
        (isBigO_conv rfl (conv j) one_pos)).isBoundedUnder_le
  have h6 := h2.add h5
  rw [Finset.sum_const_zero, add_zero] at h6
  refine h6.congr fun d => ?_
  have e1 : (fun i : Fin N => fam R (fun _ => 0) d 1 (i.castAdd M)) = fam S (fun _ => 0) d 1 :=
    funext fun i => congrArg (fun S => fam (N := 1) (fun _ => S) (fun _ => 0) d 1 0) (hR i)
  have e2 : ∑ j : Fin M, (c j * (evp a 1 / evp e 1 * h₀)) * fam R (fun _ => 0) d 1 (j.natAdd N) =
      evp a 1 / evp e 1 * h₀ * fam S (fun _ => 0) d 1 i₀ := by
    rw [← sum d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_dotProduct, single_dotProduct, ← e2, ← e1]
  simp only [dotProduct, Fin.sum_univ_add, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **The coefficient of the function `i₀` at `d = 4`**, if the certificate does not use it. -/
theorem tendsto_row_coef_sum (good : C.Good R) (lead : evp (coefL C.P C.g₀ C.ρ) 1 ≠ 0)
    (factor : Tendsto h toFour (𝓝 h₀)) {num den : Fin N → List ℤ} (he : ∀ i, evp (den i) 1 ≠ 0)
    {i₀ : Fin N} (ht : ∀ i, (C.cert R).entTest (i.castAdd M) 0 0 0 (den i)
      [if i = i₀ then [] else num i] = true) (i : Fin N) :
    Tendsto (fun d => (C.cert R).tarRow (fun _ => 0) h d (i.castAdd M) +
      (Pi.single i₀ (evp (num i₀) 1 / evp (den i₀) 1 * h₀) : Fin N → ℝ) i) toFour
      (𝓝 (QED.FourLoop.Passage.conv (fun l => evp ([num i].getD l []) 1 / evp (den i) 1)
        (fun l => if l = 0 then h₀ else 0) 0)) := by
  have h1 := (tendsto_row_coef good lead factor (ht i) (he i)).add_const
    ((Pi.single i₀ (evp (num i₀) 1 / evp (den i₀) 1 * h₀) : Fin N → ℝ) i)
  refine h1.trans (le_of_eq (congrArg 𝓝 ?_))
  by_cases hi : i = i₀
  · subst hi
    simp [QED.FourLoop.Passage.conv, evp]
  · simp [QED.FourLoop.Passage.conv, hi]

end QED.FourLoop.LoopB.NumberB

end

end
