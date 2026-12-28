/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracChange

/-!
# Values for two sets of lines

* `value_move`: a function whose denominator is a product of lines `f` has the same value for each
  set of lines that contains the lines `f` after a change of the momenta;
* `value_common`: the same without a change of the momenta, for a set of common lines.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.LineCone QED.DimReg.GaussForm QED.DimReg.Frac
open QED.DimReg.TwoLoopSESector (Irr)
open MvPolynomial (X C aeval monomial rename)

namespace QED.FourLoop.LoopD

variable {L N N' N₂ : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d : ℝ}
  {u₂ : Fin N₂ → Fin (L + 1) → ℝ} {m₂ : Fin N₂ → ℝ} {R A : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
  {hi : Function.Injective (substP R)}

/-- A line after a change of the momenta is a line of the other set. -/
theorem subst_line_to (hR : FixExt R) {i : Fin N} {j : Fin N₂}
    (h : vecMulVec (u i ᵥ* R) (u i ᵥ* R) = vecMulVec (u₂ j) (u₂ j)) (hm : m i = m₂ j) :
    subst R hi (line u m i) = line u₂ m₂ j := by
  have hC (r : ℝ) : substP R (C r) = C r := (substP R).commutes r
  rw [line, subst_toFld, lineP, map_add, hC, substP_quadP hR, vecMulVec_change, h, hm, ← lineP,
    ← line]

/-- **The value for two sets of lines**, with a change of the momenta that takes the lines `f` of
the first set to the lines `f'` of the second set. -/
theorem value_move (h : Shell u m) (h' : Shell u₂ m₂) (hd : Irr d) (hd0 : 0 < d) (hR : FixExt R)
    (hA : FixExt A) (hRA : R * A = 1) (hdet : |(loopBlock A).det| = 1) {f : Fin N' ↪ Fin N}
    {f' : Fin N' ↪ Fin N₂}
    (hf : ∀ i, vecMulVec (u (f i) ᵥ* R) (u (f i) ᵥ* R) = vecMulVec (u₂ (f' i)) (u₂ (f' i)))
    (hm : ∀ i, m (f i) = m₂ (f' i)) (hb : ∃ b, IsBase (loopPart (u ∘ f)) b)
    (hb' : ∃ b, IsBase (loopPart (u₂ ∘ f')) b) {x : Fld L} (hx : x ∈ reg u m (range f)) :
    value u₂ m₂ d (subst R hi x) = value u m d x := by

  classical
  obtain ⟨n, q, h1, rfl⟩ := exists_eq_of_mem h.on hx
  let g : Fin N' ↪ Fin (N + Fintype.card (Pair L)) := f.trans (uniLines L N)
  let ν : Fin (N + Fintype.card (Pair L)) → ℤ := lineLab fun i => (n i : ℤ)
  have hν : ∀ b ∉ range g, ν b = 0 := fun b hb => by
    rcases eq_line_or_pair b with ⟨j, rfl⟩ | ⟨p, rfl⟩
    · simp only [ν, lineLab_line]
      exact_mod_cast h1 j fun ⟨i, hi⟩ => hb ⟨i, by rw [← hi]; rfl⟩
    · exact lineLab_pair _ _
  have hν' (i : Fin N') : ν (g i) = n (f i) := lineLab_line _ _
  have hAR : A * R = 1 := mul_eq_one_comm.1 hRA
  have hfix1 : FixExt (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :=
    ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by simp⟩
  have hdet1 : |(loopBlock (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)).det| = 1 := by
    rw [show loopBlock (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) = 1 from
      submatrix_one _ (Fin.castSucc_injective L)]
    simp
  have e1 := polyVal_eq_value (E := uni u m) (g := g) (f := f) (Q := (uni u m).B) h hd hd0 hfix1
    hdet1 uni_symm (by simp) (fun i => uni_line (f i)) (fun i => uni_mass (f i)) hb hν
      (rename pairVar q)
  have e2 := polyVal_eq_value (E := uni u m) (g := g) (f := f') (A := A)
    (Q := fun b => Rᵀ * (uni u m).B b * R) h' hd hd0 hA hdet
      (fun b => by simp [IsSymm, transpose_mul, (uni_symm b).eq, Matrix.mul_assoc])
      (fun b => by
        rw [show Aᵀ * (Rᵀ * (uni u m).B b * R) * A = (R * A)ᵀ * (uni u m).B b * (R * A) by
          rw [transpose_mul]; simp only [Matrix.mul_assoc], hRA]
        simp)
      (fun i => by
        change Rᵀ * (uni u m).B (uniLines L N (f i)) * R = _
        rw [uni_line, vecMulVec_change, hf])
      (fun i => (uni_mass (f i)).trans (hm i)) hb' hν (rename pairVar q)
  have h2 (F : Pair L → Pol L) (q : Pol L) :
      aeval (fun p => toFld L (F p)) q = toFld L (aeval F q) :=
    (MvPolynomial.comp_aeval_apply _ _ _).symm
  have h3 : aeval (fun p : Pair L => (X p : Pol L)) q = q := MvPolynomial.aeval_X_left_apply q
  have h4 : aeval (fun p : Pair L => quadP (Rᵀ * symUnit p * R)) q = substP R q := by
    rw [substP]
    congr 2
    funext p
    rw [← substP_quadP hR, quadP_symUnit, substP, MvPolynomial.aeval_X]
  rw [MvPolynomial.aeval_rename] at e1 e2
  simp only [Function.comp_def, uni_pair, uni_pair_mass, C.map_zero, add_zero, h2, quadP_symUnit,
    h3, h4, hν'] at e1 e2
  have h5 (k : Fin N → ℕ) (hk : ∀ i ∉ range f, k i = 0) (F : Fin N → ℕ → Fld L)
      (hF : ∀ i, F i 0 = 1) : ∏ i, F i (k i) = ∏ i, F (f i) (k (f i)) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map f)) (fun i _ hi => ?_),
      Finset.prod_map]
    rw [hk i (by simpa using hi)]
    exact hF i
  rw [h5 n h1 (fun i k => line u m i ^ (-(k : ℤ))) (by simp), ← e1, e2, map_mul, subst_toFld,
    map_prod]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, subst_line_to hR (hf i) (hm i)]

/-- The unit matrix does not change a function. -/
theorem subst_one {hi : Function.Injective (substP (L := L) 1)} (x : Fld L) :
    subst 1 hi x = x := by
  have h : substP (L := L) 1 = AlgHom.id ℝ (Pol L) := by
    refine MvPolynomial.algHom_ext fun p => ?_
    have h1 : FixExt (L := L) 1 := ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by simp⟩
    have h2 : (X p : Pol L) = quadP (single p.1.1 p.1.2 1) := by rw [quadP_single, dotP_pair]
    rw [h2, substP_quadP h1, AlgHom.id_apply]
    simp
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Pol L) x
  rw [map_div₀]
  exact congrArg₂ _ ((subst_toFld a).trans (by rw [h]; rfl))
    ((subst_toFld b).trans (by rw [h]; rfl))

/-- **The value for two sets of lines** of a function whose lines `S` belong to both sets. -/
theorem value_common (h : Shell u m) (h' : Shell u₂ m₂) (hd : Irr d) (hd0 : 0 < d)
    (S : Finset (Fin N)) (g : Fin N → Fin N₂) (hg : ∀ i ∈ S, ∀ j ∈ S, g i = g j → i = j)
    (hu : ∀ i ∈ S, u₂ (g i) = u i) (hm : ∀ i ∈ S, m₂ (g i) = m i)
    (hb : ∃ b : Fin L → Fin N, (∀ i, b i ∈ S) ∧ IsBase (loopPart u) b) {x : Fld L}
    (hx : x ∈ reg u m S) : value u₂ m₂ d x = value u m d x := by
  let f : Fin S.card ↪ Fin N := (S.orderEmbOfFin rfl).toEmbedding
  have hS (i) : f i ∈ S := S.orderEmbOfFin_mem rfl i
  let f' : Fin S.card ↪ Fin N₂ := ⟨fun i => g (f i), fun i j e => f.injective
    (hg _ (hS i) _ (hS j) e)⟩
  have hr : range f = (S : Set (Fin N)) := S.range_orderEmbOfFin rfl
  have h1 : FixExt (L := L) 1 := ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by simp⟩
  obtain ⟨b, hbS, hb⟩ := hb
  have hc (i) : ∃ j, f j = b i := by
    have : b i ∈ range f := hr ▸ hbS i
    exact this
  choose c hc using hc
  have b1 : IsBase (loopPart (u ∘ f)) c := by
    have e : (of fun k => loopPart (u ∘ f) (c k)) = of fun k => loopPart u (b k) := by
      ext k a
      change u (f (c k)) _ = u (b k) _
      rw [hc]
    rw [IsBase, e]; exact hb
  have e2 : u₂ ∘ f' = u ∘ f := funext fun i => hu _ (hS i)
  have h2 := value_move (hi := substP_injective h1 h1 (one_mul 1)) h h' hd hd0 h1 h1 (one_mul 1)
    (by rw [show loopBlock (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) = 1 from
      submatrix_one _ (Fin.castSucc_injective L)]; simp) (f := f) (f' := f')
    (fun i => by rw [vecMul_one, ← hu _ (hS i)]; rfl) (fun i => (hm _ (hS i)).symm) ⟨c, b1⟩
    ⟨c, by rw [e2]; exact b1⟩ (x := x) (by rw [hr]; exact hx)
  rwa [subst_one] at h2

end QED.FourLoop.LoopD

end
