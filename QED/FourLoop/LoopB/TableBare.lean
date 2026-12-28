/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkDouble
public import QED.FourLoop.LoopB.TableMass

/-!
# The combination of values of the group IV(b) as one list of labels

* `sum_massValue`: **the sum over the words of the mass term is the derivative of the list** of the
  words without inner photon;
* `bareAt_eq`: **the combination `bareAt d 1` is the value of merged lists**, one for each group of
  labels. The hypotheses are the equalities of polynomials for the words with and without inner
  photon, and for each group one equality between lists;
* `bareAt_re`: the real part, with the target in this form.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB.Link
open QED.FourLoop.TraceModel (loopWord onePlaces powerOne)
open MvPolynomial (C X)

namespace QED.FourLoop.LoopB.Table

/-! ### The scalar products -/

theorem gramOf_comm {R : Type*} [CommRing R] [Algebra ℝ R] (E : Fin 3) (M : ℝ) (x : Fin 14 → R)
    (a b : Fin 5) : gramOf E M x a b = gramOf E M x b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem dotOf_comm {R : Type*} [CommRing R] {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (v w : Mom) : dotOf G v w = dotOf G w v := by
  rw [dotOf, dotOf, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hG b a]; ring

/-- The scalar products as polynomials in the mass and the line variables. -/
noncomputable def gramMass (a b : Fin 5) : WithMass :=
  gramOf 0 0 (fun h => X (some h)) a b - if a = 3 ∧ b = 3 then X none ^ 2 else 0

theorem atMass_gramMass (M : ℝ) (a b : Fin 5) :
    atMass M (gramMass a b) = gramOf 0 M X a b := by
  rw [gramMass, map_sub, map_gramOf]
  simp only [atMass_some]
  fin_cases a <;> fin_cases b <;> simp [gramOf]

theorem massDer_gramMass (a b : Fin 5) : massDer (gramMass a b) = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [gramMass, gramOf, massDer_some, Derivation.leibniz, Derivation.leibniz_pow]

theorem massDer_dot (v w : Mom) : massDer (dotOf gramMass v w) = 0 := by
  rw [dotOf, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Int.cast_mul, ← zsmul_eq_mul, map_zsmul, massDer_gramMass, smul_zero]

theorem massDer_wordCoef (w : Fin 27) : massDer (wordCoef 0 w gramMass) = 0 := by
  rw [wordCoef, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  simp only [Function.comp_apply]
  rw [← zsmul_eq_mul, map_zsmul]
  simp [Derivation.leibniz, Derivation.leibniz_pow, massDer_dot]

section Words

variable (d : ℝ)

/-- The numerator of a word without inner photon, as a polynomial in the mass and the lines. -/
noncomputable def numerMass (w : Fin 27) (s : List (Factor Mom)) : WithMass :=
  numer 0 w (C d) (X none) gramMass s

theorem atMass_numerMass (M : ℝ) (w : Fin 27) (s : List (Factor Mom)) :
    atMass M (numerMass d w s) = numer 0 w (C d) (C M) (gramOf 0 M X) s := by
  have h := map_numer (atMass M).toRingHom 0 w (C d) (X none) gramMass s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, atMass_C, atMass_none,
    atMass_gramMass] at h
  exact h

theorem massDer_numerMass (w : Fin 27) (s : List (Factor Mom)) : massDer (numerMass d w s) =
    ∑ c ∈ Finset.range (propCount (fun _ => true) s), numerMass d w (cutProp c s) := by
  have h := derivative_wordTrace (massDer.restrictScalars ℤ) (C d) (X none) (B := dotOf gramMass)
    (fun v w => massDer_dot v w) (massDer_C d) s
  have h1 : massDer (wordTrace (C d) (dotOf gramMass) (X none) s) = massDer (X none) * _ := h
  rw [numerMass, numer, massDer_mul, massDer_wordCoef, h1, massDer_none, one_mul, mul_zero,
    add_zero, Finset.mul_sum]
  rfl

/-- The square of the momentum of a line of the loop and the mass are the variable of the line. -/
theorem dot_line {i : Fin 5} (hi : i = 0 ∨ i = 3 ∨ i = 4) :
    dotOf (gramOf 0 1 X) (line 0 i) (line 0 i) + C 1 ^ 2 =
      (X (Fin.ofNat 14 (lineNo 0 i)) : MvPolynomial (Fin 14) ℝ) := by
  have h : (C (1 / 2) : MvPolynomial (Fin 14) ℝ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 14) ℝ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  rcases hi with rfl | rfl | rfl
  · simp [dotOf, Fin.sum_univ_five, line, gramOf, lineNo]
  · simp only [dotOf, Fin.sum_univ_five, line, gramOf, lineNo, MvPolynomial.algebraMap_eq]
    simp only [one_div] at h
    simp
    linear_combination (-(X 0 + X 6 - X 9) : MvPolynomial (Fin 14) ℝ) * h
  · simp only [dotOf, Fin.sum_univ_five, line, gramOf, lineNo, MvPolynomial.algebraMap_eq]
    simp only [one_div] at h
    simp
    linear_combination (-(X 2 + X 6 - X 10) : MvPolynomial (Fin 14) ℝ) * h

/-! ### The words without inner photon -/

/-- The number of the line of the propagator `c`. -/
def lineAtProp (s : List (Factor Mom)) (c : ℕ) : Fin 5 :=
  if propMom c s = line 0 0 then 0 else if propMom c s = line 0 3 then 3 else 4

/-- The number of propagators on the line `i`. -/
def onLine (s : List (Factor Mom)) (i : Fin 5) : ℕ := propCount (fun v => decide (v = line 0 i)) s

theorem lineAtProp_mem (s : List (Factor Mom)) (c : ℕ) :
    lineAtProp s c = 0 ∨ lineAtProp s c = 3 ∨ lineAtProp s c = 4 := by
  rw [lineAtProp]; split_ifs <;> simp

theorem word_count : ∀ (w : Fin 27) (p : MassPlace), p ∈ onePlaces →
    propCount (fun _ => true) (loopWord w p) = 5 := by decide +kernel

theorem word_mom : ∀ (w : Fin 27) (p : MassPlace), p ∈ onePlaces → ∀ c : Fin 5,
    propMom c (loopWord w p) = line 0 (lineAtProp (loopWord w p) c) := by decide +kernel

theorem word_double : ∀ (w : Fin 27) (p : MassPlace), p ∈ onePlaces → ∀ c i : Fin 5,
    onLine (double c (loopWord w p)) i =
      onLine (loopWord w p) i + if i = lineAtProp (loopWord w p) c then 1 else 0 := by
  decide +kernel

theorem word_card : ∀ (w : Fin 27) (p : MassPlace), p ∈ onePlaces → ∀ i : Fin 5,
    (Finset.univ.filter fun c : Fin 5 => lineAtProp (loopWord w p) c = i).card =
      onLine (loopWord w p) i := by decide +kernel

theorem word_le : ∀ (w : Fin 27) (p : MassPlace), p ∈ onePlaces → ∀ i : Fin 5,
    onLine (loopWord w p) i ≤ if i = 1 ∨ i = 2 then 0 else 3 := by decide +kernel

/-- The number of an index is less than `3`. -/
def smallIdx : Factor Mom → Bool
  | .site (.idx r) => decide (r < 3)
  | _ => true

theorem word_small : ∀ (w : Fin 27) (p : MassPlace), p ∈ onePlaces →
    ((loopWord w p).all smallIdx = true ∧
      ∀ q < 3, countF q (loopWord w p) = 0 ∨ countF q (loopWord w p) = 2) := by decide +kernel

theorem word_paired {w : Fin 27} {p : MassPlace} (hp : p ∈ onePlaces) (q : ℕ) :
    countF q (loopWord w p) = 0 ∨ countF q (loopWord w p) = 2 := by
  obtain ⟨h1, h2⟩ := word_small w p hp
  rcases lt_or_ge q 3 with hq | hq
  · exact h2 q hq
  · refine Or.inl (List.countP_eq_zero.2 fun z hz => ?_)
    have h3 := List.all_eq_true.1 h1 z hz
    rcases z with (v | r) | v
    · simp
    · simp only [smallIdx, decide_eq_true_eq] at h3 ⊢
      omega
    · simp

/-- The powers for a word with the insertion on the line `j`. -/
theorem powersMass_add {s t : List (Factor Mom)} {j : Fin 5} (hj : j = 0 ∨ j = 3 ∨ j = 4)
    (h : ∀ i, onLine t i = onLine s i + if i = j then 1 else 0) :
    (fun h => (powersMass t h : ℤ)) =
      (fun h => (powersMass s h : ℤ)) + Pi.single (Fin.ofNat 14 (lineNo 0 j)) 1 := by
  have e (t : List (Factor Mom)) (h : ℕ) : loopPower 0 t h =
      ∑ i, if lineNo 0 i = h then onLine t i else 0 := rfl
  funext a
  rw [Pi.add_apply, powersMass, powersMass, e, e]
  simp only [h]
  generalize onLine s = c
  rcases hj with rfl | rfl | rfl <;> fin_cases a <;>
    simp [Fin.sum_univ_five, lineNo]

/-- The powers of a word are the largest ones without the missing powers. -/
theorem powersMass_eq {s : List (Factor Mom)}
    (h : ∀ i, onLine s i ≤ if i = 1 ∨ i = 2 then 0 else 3) :
    (fun h => (powersMass s h : ℤ)) = (fun h => (topOne h : ℤ)) -
      Pi.single 6 ((3 - onLine s 0 : ℕ) : ℤ) - Pi.single 9 ((3 - onLine s 3 : ℕ) : ℤ) -
        Pi.single 10 ((3 - onLine s 4 : ℕ) : ℤ) := by
  have e (h : ℕ) : loopPower 0 s h = ∑ i, if lineNo 0 i = h then onLine s i else 0 := rfl
  funext a
  rw [powersMass, e]
  have h0 : onLine s 0 ≤ 3 := h 0
  have h1 : onLine s 1 ≤ 0 := h 1
  have h2 : onLine s 2 ≤ 0 := h 2
  have h3 : onLine s 3 ≤ 3 := h 3
  have h4 : onLine s 4 ≤ 3 := h 4
  clear h
  generalize onLine s = c at *
  fin_cases a <;> simp [Fin.sum_univ_five, lineNo, topOne] <;> omega

/-- **The mass insertion on a word**: the sum over the propagator that is doubled. -/
theorem insertion_word (w : Fin 27) {p : MassPlace} (hp : p ∈ onePlaces) :
    insertion d (X (some 6) ^ (3 - onLine (loopWord w p) 0) *
      (X (some 9) ^ (3 - onLine (loopWord w p) 3) * (X (some 10) ^ (3 - onLine (loopWord w p) 4) *
        numerMass d w (loopWord w p)))) =
      ∑ c : Fin 5, wordValue 0 w d 1 (powersMass (double c (loopWord w p)))
        (double c (loopWord w p)) := by
  have hle := word_le w p hp
  have hpair := word_paired (w := w) hp
  have hct := word_count w p hp
  have hmom := word_mom w p hp
  have hdbl := word_double w p hp
  have hcard := word_card w p hp
  generalize loopWord w p = l at *
  set n : Fin 14 → ℤ := fun h => (powersMass l h : ℤ) with hn
  rw [insertion_mul d _ _ _ _ (powersMass_eq hle), ← hn, massDer_numerMass, hct]
  simp only [map_sum, atMass_numerMass]
  set q0 := numer 0 w (C d) (C 1) (gramOf 0 1 X) l with hq0
  set G : Fin 5 → ℂ := fun i => app 0 d (n + Pi.single (Fin.ofNat 14 (lineNo 0 i)) 1) q0 with hG
  have h1 (c : Fin 5) : wordValue 0 w d 1 (powersMass (double c l)) (double c l) =
      2 * G (lineAtProp l c) - app 0 d n (numer 0 w (C d) (C 1) (gramOf 0 1 X) (cutProp c l)) := by
    have hm := lineAtProp_mem l c
    have h2 : numer 0 w (C d) (C 1) (gramOf 0 1 X) (double c l) = C 2 * q0 -
        X (Fin.ofNat 14 (lineNo 0 (lineAtProp l c))) *
          numer 0 w (C d) (C 1) (gramOf 0 1 X) (cutProp c l) := by
      rw [numer, wordTrace_double (C d) (C 1) (dotOf_comm (gramOf_comm 0 1 X)) hpair
        (by rw [hct]; exact c.2), hmom c, dot_line hm, hq0, numer, numer, map_one,
        show (C 2 : MvPolynomial (Fin 14) ℝ) = 2 from map_ofNat C 2]
      ring
    have h3 : wordValue 0 w d 1 (powersMass (double c l)) (double c l) =
        app 0 d (fun h => (powersMass (double c l) h : ℤ))
          (numer 0 w (C d) (C 1) (gramOf 0 1 X) (double c l)) := (app_eq _ _ _ _).symm
    rw [h3, powersMass_add hm (hdbl c), h2, map_sub, app_C, app_X, add_sub_cancel_right]
    norm_num [hG, hn]
  have h4 : ∑ c : Fin 5, G (lineAtProp l c) = ∑ i : Fin 5, (onLine l i : ℂ) * G i := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun c : Fin 5 => lineAtProp l c)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const,
      hcard i, nsmul_eq_mul]
  have o0 : onLine l 0 ≤ 3 := hle 0
  have o1 : onLine l 1 = 0 := Nat.le_zero.1 (hle 1)
  have o2 : onLine l 2 = 0 := Nat.le_zero.1 (hle 2)
  have o3 : onLine l 3 ≤ 3 := hle 3
  have o4 : onLine l 4 ≤ 3 := hle 4
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib, ← Finset.mul_sum, h4,
    Fin.sum_univ_five, o1, o2, Finset.sum_range, Nat.cast_sub o0, Nat.cast_sub o3,
    Nat.cast_sub o4]
  have g0 : app 0 d (n + Pi.single 6 1) q0 = G 0 := rfl
  have g3 : app 0 d (n + Pi.single 9 1) q0 = G 3 := by simp only [hG]; congr 3
  have g4 : app 0 d (n + Pi.single 10 1) q0 = G 4 := by simp only [hG]; congr 3
  rw [g0, g3, g4]
  push_cast
  ring

/-- **A list of labels for the words without inner photon**, for each mass. The digit at `15` of a
label is `15 - e` for the power `M ^ e`. -/
def IsOne (L : ℕ →₀ Polynomial ℤ) : Prop :=
  ∀ M : ℝ, ∑ w : Fin 27, ∑ p ∈ onePlaces, (p.sign : MvPolynomial (Fin 14) ℝ) *
      powerOne (fun i => X (Fin.ofNat 14 (lineNo 0 (Fin.ofNat 5 (i - 1))))) (loopWord w p) *
      numer 0 w (C d) (C M) (gramOf 0 M X) (loopWord w p) =
    L.sum fun κ P => C (P.aeval d * M ^ (15 - dgt κ 15)) * mono topOne κ

/-- The places of the mass term: a place without insertion, and the number of the propagator. -/
theorem sum_massPlaces (f : MassPlace → ℂ) :
    ∑ p ∈ massPlaces, f p = ∑ p ∈ onePlaces, ∑ c : Fin 5, f { p with ins := c } := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => ({ p with ins := 0 }, p.ins))
    (fun q => { q.1 with ins := q.2 }) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **The words of the mass term are the derivative of the list** of the words without inner
photon. -/
theorem sum_massValue {L : ℕ →₀ Polynomial ℤ} (h : IsOne d L) (hL : ∀ κ ∈ L.support, OneLabel κ) :
    ∑ w : Fin 27, ∑ p ∈ massPlaces,
        (p.sign : ℂ) * wordValue 0 w d 1 (powersMass (massWord w p)) (massWord w p) =
      total (labVal d 4) d (slope 6 9 10 L) := by
  have h1 : ∑ w : Fin 27, ∑ p ∈ onePlaces, C (p.sign : ℝ) *
      (X (some 6) ^ (3 - onLine (loopWord w p) 0) *
      (X (some 9) ^ (3 - onLine (loopWord w p) 3) * (X (some 10) ^ (3 - onLine (loopWord w p) 4) *
        numerMass d w (loopWord w p)))) = L.sum fun κ P => monoMass d P κ := by
    refine ext_mass fun M => ?_
    rw [Finsupp.sum, map_sum, map_sum]
    simp only [atMass_monoMass]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (h M)
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_mul, map_pow, atMass_some, atMass_C, atMass_numerMass]
    have h2 : powerOne (fun i => X (Fin.ofNat 14 (lineNo 0 (Fin.ofNat 5 (i - 1))))) (loopWord w p) =
        (X 6 ^ (3 - onLine (loopWord w p) 0) * (X 9 ^ (3 - onLine (loopWord w p) 3) *
          X 10 ^ (3 - onLine (loopWord w p) 4)) : MvPolynomial (Fin 14) ℝ) := by
      rw [powerOne, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      rfl
    rw [h2, map_intCast]
    ring
  have h2 := congrArg (insertion d) h1
  rw [Finsupp.sum, map_sum, map_sum, Finset.sum_congr rfl fun κ hκ =>
    insertion_monoMass d (L κ) (hL κ hκ)] at h2
  have h3 : ∑ κ ∈ L.support, slope 6 9 10 (.single κ (L κ)) = slope 6 9 10 L := by
    rw [slope, Finsupp.sum]
    exact Finset.sum_congr rfl fun κ _ => slope_single 6 9 10 κ (L κ)
  rw [← total_sum, h3] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sum_massPlaces, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, insertion_word d w hp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.real_smul, Complex.ofReal_intCast]
  rfl

end Words

/-! ### The merged lists -/

section Merge

variable {ι : Type*} {s : Finset ι} {fam : ι → ℕ} {two : Fin 3 → ι → ℕ →₀ Polynomial ℤ}
  {one goal : ι → ℕ →₀ Polynomial ℤ} {d : ℝ}

/-- **Lists of labels that are merged in groups.** The groups `g` have the families `fam g`. The
lists `two E` belong to the words with inner photon of the arrangement `E`, the lists `one` to the
words without inner photon, and `goal g` is the merged list, whose variable is `d - 4`. -/
structure Merged (s : Finset ι) (fam : ι → ℕ) (two : Fin 3 → ι → ℕ →₀ Polynomial ℤ)
    (one goal : ι → ℕ →₀ Polynomial ℤ) : Prop where
  two_fam : ∀ g ∈ s, ∀ E, two E g = 0 ∨ fam g = famOf E
  one_fam : ∀ g ∈ s, one g = 0 ∨ fam g = 4
  two_label : ∀ g ∈ s, ∀ E, ∀ κ ∈ (two E g).support, κ < 16 ^ 14 ∧ Under (top E) κ
  one_label : ∀ g ∈ s, ∀ κ ∈ (one g).support, OneLabel κ
  eq : ∀ g ∈ s, Finsupp.mapRange (fun P => (Polynomial.X - 3) * P) (mul_zero _) (∑ E, two E g) +
    Finsupp.mapRange (fun P => (Polynomial.X - 1) * P) (mul_zero _) (slope 6 9 10 (one g)) =
      Finsupp.mapRange (fun P => P.comp (Polynomial.X - 4)) Polynomial.zero_comp (goal g)

/-- A derivative of a list as an additive map. -/
noncomputable def slopeHom (a b c : ℕ) : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ) where
  toFun := slope a b c
  map_zero' := Finsupp.sum_zero_index
  map_add' := slope_add a b c

/-- **The combination of values is the value of the merged lists.** -/
theorem bareAt_eq (hd : d ≠ 3) (H : Merged s fam two one goal)
    (h2 : ∀ E, IsTwo E d (∑ g ∈ s, two E g)) (h1 : IsOne d (∑ g ∈ s, one g)) :
    bareAt d 1 = (factor / (d - 3) : ℝ) *
      ∑ g ∈ s, total (labVal d (fam g)) ((d : ℂ) - 4) (goal g) := by
  have h3 : (d : ℂ) - 3 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hd
  have ht (E : Fin 3) := sum_wordValue (h2 E) fun κ hκ => by
    obtain ⟨g, hg, hκ⟩ := mem_support_sum hκ
    exact H.two_label g hg E κ hκ
  have ho := sum_massValue d h1 fun κ hκ => by
    obtain ⟨g, hg, hκ⟩ := mem_support_sum hκ
    exact H.one_label g hg κ hκ
  have hs : slope 6 9 10 (∑ g ∈ s, one g) = ∑ g ∈ s, slope 6 9 10 (one g) :=
    map_sum (slopeHom 6 9 10) one s
  have hz (V : ℕ → ℂ) : total V d (slope 6 9 10 0) = 0 := by
    rw [show slope 6 9 10 0 = 0 from (slopeHom 6 9 10).map_zero, total_zero]
  have h5 : ∑ g ∈ s, total (labVal d (fam g)) ((d : ℂ) - 4) (goal g) =
      ((d : ℂ) - 3) * ∑ E, total (labVal d (famOf E)) d (∑ g ∈ s, two E g) +
        ((d : ℂ) - 1) * total (labVal d 4) d (slope 6 9 10 (∑ g ∈ s, one g)) := by
    simp only [hs, total_sum]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have h6 := congrArg (total (labVal d (fam g)) d) (H.eq g hg)
    rw [total_add, total_mul, total_mul, total_comp, total_sum] at h6
    simp only [map_sub, Polynomial.aeval_X, map_ofNat, map_one] at h6
    rw [← h6]
    refine congrArg₂ (· + ·) (congrArg (((d : ℂ) - 3) * ·) ?_)
      (congrArg (((d : ℂ) - 1) * ·) ?_)
    · refine Finset.sum_congr rfl fun E _ => ?_
      rcases H.two_fam g hg E with h7 | h7
      · rw [h7, total_zero, total_zero]
      · rw [h7]
    · rcases H.one_fam g hg with h7 | h7
      · rw [h7, hz, hz]
      · rw [h7]
  rw [bareAt, h5, Finset.sum_congr rfl fun E _ => ht E, ho]
  push_cast
  field_simp

end Merge

open QED.Algebra.RowCert

/-- **The real part of the combination of values** is the value of the target, in the form that the
certificate of the reduction reads. -/
theorem bareAt_re {l : List (ℕ × Side)} {two : Fin 3 → Fin l.length → ℕ →₀ Polynomial ℤ}
    {one : Fin l.length → ℕ →₀ Polynomial ℤ} {d : ℝ} (hd : d ≠ 3)
    (H : Merged Finset.univ (fun g => (l.get g).1) two one fun g => labelsOf (l.get g).2)
    (h2 : ∀ E, IsTwo E d (∑ g, two E g)) (h1 : IsOne d (∑ g, one g)) :
    (bareAt d 1).re = factor / (d - 3) *
      (sideVal (Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (target l)).re := by
  rw [bareAt_eq hd H h2 h1, Complex.re_ofReal_mul]
  rw [sideVal_target]

/-- The factor of the target has the limit `factor` in four dimensions. -/
theorem tendsto_factor : Filter.Tendsto (fun d : ℝ => factor / (d - 3)) (nhds 4) (nhds factor) := by
  have h : ContinuousAt (fun d : ℝ => factor / (d - 3)) 4 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  have h1 := h.tendsto
  norm_num at h1
  exact h1

end QED.FourLoop.LoopB.Table

end
