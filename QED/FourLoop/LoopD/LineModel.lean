/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopModel
public import QED.FourLoop.LoopD.LineTable
public import QED.FourLoop.SetFour.TraceOpenStart
public import QED.FourLoop.SetFour.TraceStart

/-!
# Group IV(d): the model of the trace program gives the sum over the words

The table of the open line is put into the closed loop. So there is one trace for each order of the
photons, a sum over 252 words with four letters. The letters `1`, `3`, `5`, `7` are vectors. The
program has three vectors; the external momentum `7` is an index that is open at the start.

* `gramI`, `gramP`: the scalar products with integer coefficients, in the halves of the lines;
* `genD`, `coordD`, `vectD`, `dataD`: the generators, the vectors and the data of a family;
* `placesD`, `stepsD`: the steps, from the best place of the loop on;
* `codeD`, `twoPD`, `nameD`: the number of a word. Six words have the external momentum twice and an
  index. For them the third vector is the external momentum;
* `startD`: the start; `linePoly`: the sum over words;
* `run_eq`: **the model gives the sum over the words**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.TraceModel
open QED.FourLoop.TraceBlade QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceKernel (Steps)
open QED.FourLoop.LoopC (Mom siteLetter ix xz xv Bare namesOf countF_sub dotOf)

namespace QED.FourLoop.LoopD

/-! ### The scalar products -/

/-- The coefficients of the scalar products of `k₀, k₁, k₂, l` and the external momentum, in the
halves of the lines, in the numerators and in the number one. -/
def gramI (F : Fin 3) (a b : Fin 5) : Fin 15 → ℤ :=
  let u := unitC
  let h11 := u 5 - u 11
  let k01 := u 0 + h11 - u 1
  let k12 := h11 + u 3 - u 2
  let k0l := u 7 + u 0 - u 8
  let k1l' := u 7 + h11 - u 9
  let k2l := if F = 1 then u 10 - u 7 - h11 - u 3 + k1l' + k12 else u 7 + u 3 - u 10
  let k1l := if F = 2 then u 9 - u 7 - u 0 - h11 - u 3 + k0l + k2l + k01 - u 13 + k12 else k1l'
  (![![2 • u 0, k01, u 13, k0l, u 4 - u 0], ![k01, 2 • h11, k12, k1l, u 11],
    ![u 13, k12, 2 • u 3, k2l, u 6 - u 3], ![k0l, k1l, k2l, 2 • u 7 - u 14, u 12],
    ![u 4 - u 0, u 11, u 6 - u 3, u 12, -u 14]] : Fin 5 → Fin 5 → Fin 15 → ℤ) a b

/-- The scalar products. -/
noncomputable def gramP (F : Fin 3) (a b : Fin 5) : PolyZ := form15 (gramI F a b)

theorem gramP_comm (F : Fin 3) (a b : Fin 5) : gramP F a b = gramP F b a := by
  have h : ∀ F a b, gramI F a b = gramI F b a := by decide +kernel
  exact congrArg form15 (h F a b)

/-- The value of a linear form at a real dimension. -/
noncomputable def realForm (d : ℝ) : (Fin 15 → ℤ) →+ MvPolynomial (Fin 14) ℝ :=
  (realHom d).toAddMonoidHom.comp form15.toAddMonoidHom

theorem realForm_unit (d : ℝ) (i : Fin 15) : realForm d (unitC i) = xv i :=
  (congrArg (realHom d) (form15_unit i)).trans (LoopC.realHom_xz d i)

theorem half_two (y : MvPolynomial (Fin 14) ℝ) :
    algebraMap ℝ (MvPolynomial (Fin 14) ℝ) (1 / 2) * (2 * y) = y := by
  rw [← mul_assoc, ← map_ofNat (algebraMap ℝ (MvPolynomial (Fin 14) ℝ)) 2, ← map_mul]
  norm_num

/-- The variables in the halves of the lines. -/
theorem X_eq : ∀ h : Fin 14, (X h : MvPolynomial (Fin 14) ℝ) =
    if h.val < 11 then 2 * xv h.val else xv h.val := by
  intro h
  rw [xv, dite_eq_left h.is_lt]
  split_ifs
  · rw [mul_left_comm]
    exact (half_two _).symm
  · rfl

/-- The variables, as twice the halves of the lines and the numerators. -/
noncomputable def halfX (h : Fin 14) : MvPolynomial (Fin 14) ℝ :=
  if h.val < 11 then 2 * xv h.val else xv h.val

theorem realForm_two (d : ℝ) (c : Fin 15 → ℤ) : realForm d (2 • c) = 2 * realForm d c := by
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

theorem xv_one : xv 14 = 1 := rfl

private theorem realForm_gram0 (d : ℝ) (a b : Fin 5) :
    realForm d (gramI 0 a b) = gramF 0 halfX a b := by
  have hh := half_two
  unfold gramF
  generalize algebraMap ℝ (MvPolynomial (Fin 14) ℝ) (1 / 2) = h at hh
  fin_cases a <;> fin_cases b <;>
    simp [gramI, halfX, realForm_two, realForm_unit, xv_one, mul_add, mul_sub, hh,
      -nsmul_eq_mul]

private theorem realForm_gram1 (d : ℝ) (a b : Fin 5) :
    realForm d (gramI 1 a b) = gramF 1 halfX a b := by
  have hh := half_two
  unfold gramF
  generalize algebraMap ℝ (MvPolynomial (Fin 14) ℝ) (1 / 2) = h at hh
  fin_cases a <;> fin_cases b <;>
    simp [gramI, halfX, realForm_two, realForm_unit, xv_one, mul_add, mul_sub, hh,
      -nsmul_eq_mul]

private theorem realForm_gram2 (d : ℝ) (a b : Fin 5) :
    realForm d (gramI 2 a b) = gramF 2 halfX a b := by
  have hh := half_two
  unfold gramF
  generalize algebraMap ℝ (MvPolynomial (Fin 14) ℝ) (1 / 2) = h at hh
  fin_cases a <;> fin_cases b <;>
    simp [gramI, halfX, realForm_two, realForm_unit, xv_one, mul_add, mul_sub, hh,
      -nsmul_eq_mul]

theorem realForm_gram (d : ℝ) : ∀ (F : Fin 3) (a b : Fin 5),
    realForm d (gramI F a b) = gramF F halfX a b
  | 0 => realForm_gram0 d
  | 1 => realForm_gram1 d
  | 2 => realForm_gram2 d

/-- At a real dimension the scalar products are those of the family. -/
theorem realHom_gramP (d : ℝ) (F : Fin 3) (a b : Fin 5) :
    realHom d (gramP F a b) = gramF F X a b := by
  rw [show (X : Fin 14 → MvPolynomial (Fin 14) ℝ) = _ from funext X_eq]
  exact realForm_gram d F a b

theorem realHom_dot (d : ℝ) (F : Fin 3) (v w : Mom) :
    realHom d (dotOf (gramP F) v w) = dotOf (gramF F X) v w := by
  simp only [dotOf, map_sum, map_mul, map_intCast, realHom_gramP]

/-! ### The data -/

/-- The generators. -/
def genD : Fin 5 → Mom := ![k 0, k 1, k 2, l, LoopC.ext]

/-- The components of a momentum in the generators. -/
def coordD (v : Mom) : List ℤ := [v 0, v 1, v 2, v 3, v 4]

theorem sum_coordD (v : Mom) : ∑ i : Fin 5, (coordD v).getD i 0 • genD i = v := by
  funext j
  fin_cases j <;> simp [Fin.sum_univ_five, coordD, genD, k, l, LoopC.ext]

/-- The vectors of the letters `1`, `3`, `5` in the program. The third one is the external momentum
for the words with `b`. -/
def letterV (b : Bool) (c : ℕ) : Mom := if c = 5 ∧ b = true then LoopC.ext else lineVec c

section Data

variable {C : Type*} [CommRing C]

/-- The vector of the momentum `v`, for the scalar products `G`. -/
def vectD (G : Fin 5 → Fin 5 → C) (v : Mom) : Vect C where
  w j := (coordD v).getD j 0
  d j := if h : j < 5 then dotOf G v (genD ⟨j, h⟩) else 0

/-- **The data of the family `F`**: the dimension `d` and the scalar products `G`. The mass is `1`.
The lines are those of the closed loop. -/
def dataD (F : Fin 3) (b : Bool) (d : C) (G : Fin 5 → Fin 5 → C) : Data C where
  dim := d
  mass := 1
  basis i := if h : i < 5 then vectD G (genD ⟨i, h⟩) else ⟨0, 0⟩
  line i := vectD G (ring F (Fin.ofNat 4 i))
  k1 := vectD G (letterV b 1)
  k3 := vectD G (letterV b 3)
  pv := vectD G (letterV b 5)
  st _ := 0
  x _ := 0

end Data

/-! ### The steps -/

/-- The places of the loop in the order of the steps. -/
def placesD : Fin 3 → List (Fin 4) := ![[2, 3, 0, 1], [3, 0, 1, 2], [2, 3, 0, 1]]

/-- **The steps of the family `F`.** -/
def stepsD (F : Fin 3) : Steps :=
  (placesD F).foldr (fun j t => .site (ord F j) (.prop j.val t)) .done

/-- The loop from the first place of the steps on. -/
def loopFrom (F : Fin 3) : List (Factor Mom) :=
  (placesD F).flatMap fun j => [ix (ord F j), .prop (ring F j)]

/-- The number of the factors before this place. -/
def cutD : Fin 3 → ℕ := ![4, 6, 4]

theorem loopFrom_eq : ∀ F, loopFrom F =
    (loopWord F).drop (cutD F) ++ (loopWord F).take (cutD F) := by decide +kernel

theorem bare_stepsD (F : Fin 3) : Bare (stepsD F) := by
  fin_cases F <;> simp [stepsD, placesD, Bare]

theorem ok_stepsD (F : Fin 3) : StepsOk (stepsD F) := by
  fin_cases F <;> simp [stepsD, placesD, StepsOk, ord]

theorem once_stepsD (F : Fin 3) : Once (stepsD F) := by
  fin_cases F <;> simp [stepsD, placesD, Once, Code.sites, ord]

theorem sites_stepsD : ∀ F, Code.sites (stepsD F) = range 4 := by decide +kernel

/-- The meaning of the steps. -/
theorem toSteps_stepsD (F : Fin 3) (z : ℕ → Letter Mom) :
    toSteps (fun i => ring F (Fin.ofNat 4 i)) z (stepsD F) =
      ((loopFrom F).map (Factor.sub z)).map .factor := by
  fin_cases F <;> rfl

/-! ### The words -/

/-- The sites in the order of the steps. -/
def sitesD (F : Fin 3) : List ℕ := (placesD F).map (ord F)

/-- The words with the external momentum twice and an index. -/
def twoPD (w : List ℕ) : Bool := decide (w.count 7 = 2 ∧ w.count 8 = 2)

/-- The digit of the word `w` at the site `s`. The external momentum is an open index: `6`, or `7`
if it comes first of two. A single index has the digit `9`. Of two indices the last one has the
digit `9`. -/
def digitD (F : Fin 3) (w : List ℕ) (s : ℕ) : ℕ :=
  let c := w.getD s 0
  if c < 7 then c else if c = 7 then
    if twoPD w then 5 else
      if w.count 7 = 2 ∧ (sitesD F).find? (fun t => w.getD t 0 == 7) = some s then 7 else 6
  else if w.count 9 = 0 ∨ c = w.getD ((sitesD F).getD 3 0) 0 then 9 else 8

/-- The number of a word. -/
def codeD (F : Fin 3) (w : List ℕ) : ℕ :=
  (List.range 4).foldr (fun s n => digitD F w s + 16 * n) 0

/-- The name in the word of the index with the digit `8 + j`. -/
def nameD (F : Fin 3) (w : List ℕ) (j : ℕ) : ℕ :=
  w.getD (((List.range 4).find? fun s => digitD F w s == 8 + j).getD 0) 0

/-- The check of a word. -/
def wordOkD (F : Fin 3) (w : List ℕ) : Bool :=
  let r := codeD F w
  let b := twoPD w
  fineOk r && decide (dg r 4 = 0) && ((List.range 4).all fun s =>
    let g := dg r s
    let c := w.getD s 0
    decide (w[s]? = some c ∧ g ≠ 0 ∧ if g ≤ 5 then c < 8 ∧ (c = g ∧ (g = 5 → b = false) ∨
      c = 7 ∧ g = 5 ∧ b = true) else if g ≤ 7 then c = 7 else 8 ≤ c ∧ c = nameD F w (g - 8))) &&
  decide (∀ i ∈ two r, ∀ j ∈ two r, nameD F w i = nameD F w j → i = j)

theorem word_checkD : ∀ F, ∀ w ∈ lineWords, wordOkD F w.1 = true := by decide +kernel

/-- **The number of a word has the letters of the word.** -/
theorem openAtD (F : Fin 3) {w : LineWord} (hw : w ∈ lineWords) :
    OpenAt (Code.sites (stepsD F)) (letterV (twoPD w.1)) LoopC.ext (codeD F w.1) (nameD F w.1)
      (siteLetter lineVec w.1) := by
  have h := word_checkD F w hw
  simp only [wordOkD, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [sites_stepsD]
  refine ⟨fine_of_check h1, fun s hs => (h3 s (mem_range.1 hs)).2.1, fun s hs h => ?_,
    fun s hs => ?_, fun i hi j hj h => h4 i hi j hj h⟩
  · have : s = 4 := by rw [mem_range] at h; omega
    rw [this, h2]
  · obtain ⟨e1, -, e2⟩ := h3 s (mem_range.1 hs)
    rw [siteLetter, e1]
    simp only
    split_ifs at e2 with h5 h6
    · obtain ⟨h7, ⟨h8, h9⟩ | ⟨h8, h9, h10⟩⟩ := e2
      · rw [ite_eq_left h7, ite_eq_left h5, letterV, ite_eq_right, ← h8]
        rintro ⟨h10, h11⟩
        rw [h9 h10] at h11
        exact absurd h11 (by simp)
      · rw [ite_eq_left h7, ite_eq_left h5, letterV, ite_eq_left ⟨h9, h10⟩, h8]
        rfl
    · rw [e2, ite_eq_left (by norm_num), ite_eq_right h5, ite_eq_left h6]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right h5, ite_eq_right h6, ← e2.2]

/-- The names of the indices of a word. -/
def namesD (F : Fin 3) (w : List ℕ) : Finset ℕ := (two (codeD F w)).image (nameD F w)

theorem names_checkD : ∀ F, ∀ w ∈ lineWords,
    (∀ q ∈ namesD F w.1, (namesOf w.1 (loopFrom F)).count q = 2) ∧
      ∀ q ∈ namesOf w.1 (loopFrom F), q ∈ namesD F w.1 := by decide +kernel

theorem count_loopFrom (F : Fin 3) {w : LineWord} (hw : w ∈ lineWords) (q : ℕ) :
    countF q ((loopFrom F).map (Factor.sub (siteLetter lineVec w.1))) =
      if q ∈ namesD F w.1 then 2 else 0 := by
  obtain ⟨h1, h2⟩ := names_checkD F w hw
  rw [countF_sub]
  split_ifs with h
  · exact h1 q h
  · exact List.count_eq_zero.2 fun h3 => h (h2 q h3)

/-- The trace does not depend on the place where the loop begins. -/
theorem wordTrace_loopFrom {R : Type*} [CommRing R] (d m : R) {B : Mom → Mom → R}
    (hB : ∀ v w, B v w = B w v) (F : Fin 3) {w : LineWord} (hw : w ∈ lineWords) :
    wordTrace d B m ((loopFrom F).map (Factor.sub (siteLetter lineVec w.1))) =
      wordTrace d B m ((loopWord F).map (Factor.sub (siteLetter lineVec w.1))) := by
  have h : PairedF ((loopFrom F).map (Factor.sub (siteLetter lineVec w.1))) := fun q => by
    rw [count_loopFrom F hw]
    split_ifs
    exacts [.inr rfl, .inl rfl]
  rw [loopFrom_eq, List.map_append] at h ⊢
  rw [wordTrace_append_comm hB h, ← List.map_append, List.take_append_drop]

/-! ### The vectors -/

section Vectors

variable {R : Type*} [CommRing R] {D : ℕ} (u : Fin 5 → Fin D → R)

theorem isVect_vectD (v : Mom) :
    IsVect (fun i => if h : i < 5 then vecS u (genD ⟨i, h⟩) else 0)
      (vectD (fun a b => ∑ μ, u a μ * u b μ) v) (vecS u v) where
  comp := by
    have h := vecS_sum u univ (fun i : Fin 5 => (coordD v).getD i 0) genD
    rw [sum_coordD] at h
    refine h.trans (Eq.trans (sum_congr rfl fun i _ => ?_) (Fin.sum_univ_eq_sum_range
      (fun i => (((coordD v).getD i 0 : ℤ) : R) •
        if h : i < 5 then vecS u (genD ⟨i, h⟩) else 0) 5))
    rw [dite_eq_left i.is_lt]
  prod := by
    intro j hj
    simp only [vectD, dite_eq_left hj, sum_vecS]
    rfl

/-- **The data belong to the vectors.** -/
theorem isData_dataD (F : Fin 3) (b : Bool) (x : ℕ → R) :
    let G := fun a b => ∑ μ, u a μ * u b μ
    IsData (fun i => if h : i < 5 then vecS u (genD ⟨i, h⟩) else 0)
      (fun z => vecS u (letterV b z)) (fun i => vecS u (ring F (Fin.ofNat 4 i)))
      (fun i z => dotOf G (ring F (Fin.ofNat 4 i)) (letterV b z))
      { dataD F b (D : R) G with x := x } where
  dim := rfl
  basis := by
    intro i hi
    simp only [dataD, dite_eq_left hi]
    exact isVect_vectD u _
  k1 := isVect_vectD u _
  k3 := isVect_vectD u _
  pv := isVect_vectD u _
  line := fun _ _ => isVect_vectD u _
  prod := fun _ _ _ _ => (sum_vecS u _ _).symm

end Vectors

/-! ### The polynomial of a run -/

section Start

variable {C : Type*} [CommRing C]

/-- **The start**: each word of the list with four times its coefficient. -/
noncomputable def startD (F : Fin 3) (W : List LineWord) (c : LineWord → C) : Quad C :=
  ⟨0, 0, 0, (W.map fun w => .single (codeD F w.1)
    (.single (128 * openTag 4 (codeD F w.1)) (4 * c w))).sum⟩

variable {C' : Type*} [CommRing C'] (φ : C →+* C')

theorem map_vectD (G : Fin 5 → Fin 5 → C) (v : Mom) :
    (vectD G v).base φ = vectD (fun a b => φ (G a b)) v := by
  refine congrArg (Vect.mk _) (funext fun j => ?_)
  simp only [vectD]
  split_ifs
  · exact LoopC.map_dotOf φ G v _
  · exact map_zero φ

theorem map_dataD (F : Fin 3) (b : Bool) (d : C) (G : Fin 5 → Fin 5 → C) :
    (dataD F b d G).map φ = dataD F b (φ d) fun a b => φ (G a b) := by
  have h (i : ℕ) : (if h : i < 5 then vectD G (genD ⟨i, h⟩) else ⟨0, 0⟩ : Vect C).base φ =
      if h : i < 5 then vectD (fun a b => φ (G a b)) (genD ⟨i, h⟩) else ⟨0, 0⟩ := by
    split_ifs
    · exact map_vectD φ G _
    · exact congrArg (Vect.mk _) (funext fun _ => map_zero φ)
  have h1 := map_vectD φ G
  unfold Vect.base at h h1
  simp only [dataD, Data.map, h, h1, map_one, map_zero]

theorem base_startD (F : Fin 3) (W : List LineWord) (c : LineWord → C) :
    (startD F W c).base φ = startD F W fun s => φ (c s) := by
  have h : baseC φ (W.map fun w => .single (codeD F w.1)
      (.single (128 * openTag 4 (codeD F w.1)) (4 * c w))).sum =
      (W.map fun w => .single (codeD F w.1)
        (.single (128 * openTag 4 (codeD F w.1)) (4 * φ (c w)))).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun w _ => by
      rw [Function.comp_apply, baseC_single, baseS_single, map_mul, map_ofNat])
  have h0 (X : Cols C) : (⟨0, 0, 0, X⟩ : Quad C).base φ = ⟨0, 0, 0, baseC φ X⟩ :=
    congrArg (fun a => (⟨a, a, a, baseC φ X⟩ : Quad C')) (map_zero (baseC φ))
  rw [startD, h0, h, startD]

end Start

/-- **The sum over the words `W`** of the coefficients times the traces of the closed loop with the
letters of the word. -/
noncomputable def linePoly (F : Fin 3) (W : List LineWord) (c : LineWord → PolyZ) : PolyZ :=
  (W.map fun w => c w * wordTrace (X none) (dotOf (gramP F)) 1
    ((loopWord F).map (Factor.sub (siteLetter lineVec w.1)))).sum

theorem dotP_comm (F : Fin 3) (v w : Mom) : dotOf (gramP F) v w = dotOf (gramP F) w v :=
  LoopC.dotOf_comm (gramP_comm F) v w

/-- **The model gives the sum over the words**, if all words are of the kind `b`. -/
theorem run_eq (F : Fin 3) (b : Bool) {W : List LineWord}
    (hW : ∀ w ∈ W, w ∈ lineWords ∧ twoPD w.1 = b) (c : LineWord → PolyZ) :
    ((dataD F b (X none) (gramP F)).runC 0 (stepsD F) (startD F W c)).s3 0 0 =
      linePoly F W c := by
  refine sub_eq_zero.mp (eq_zero_of_even _ fun n y hn => ?_)
  obtain ⟨A, _, _, g, τ, hτ, h1⟩ := exists_gammas (2 * n)
  let φ : PolyZ →+* ℂ := (aeval fun i : Option (Fin 14) => i.elim ((2 * n : ℕ) : ℂ) y).toRingHom
  change φ _ = 0
  have hφ : φ (X none) = ((2 * n : ℕ) : ℂ) := aeval_X _ _
  obtain ⟨u, hu⟩ := exists_vectors (G := fun a b => φ (gramP F a b))
    (fun a b => congrArg φ (gramP_comm _ a b)) (D := 2 * n) (by omega)
  have i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have hG : (fun a b => ∑ μ, u a μ * u b μ) = fun a b => φ (gramP F a b) := by
    funext a b; exact hu a b
  have hp : pair (vecS u) = fun v w => φ (dotOf (gramP F) v w) := by
    funext v w
    rw [pair_vecS, hG, LoopC.map_dotOf]
    rfl
  let x (i : ℕ) : ℂ := TraceBlade.norm 1 (vecS u) (ring F (Fin.ofNat 4 i))
  have hd := isData_dataD u F b x
  simp only [hG] at hd
  have hT : φ (((dataD F b (X none) (gramP F)).runC 0 (stepsD F) (startD F W c)).s3 0 0) =
      (({ dataD F b ((2 * n : ℕ) : ℂ) (fun a b => φ (gramP F a b)) with x := x } :
        Data ℂ).runC (fun i z => dotOf (fun a b => φ (gramP F a b))
          (ring F (Fin.ofNat 4 i)) (letterV b z)) (stepsD F)
            (startD F W fun s => φ (c s))).s3 0 0 := by
    have h2 := map_runC φ (dataD F b (X none) (gramP F)) 0 (stepsD F) (startD F W c)
    rw [map_dataD, hφ, base_startD] at h2
    rw [Bare.runC_eq _ x _ (fun i z => φ ((0 : ℕ → ℕ → PolyZ) i z)) (bare_stepsD F), h2]
    rfl
  let V (j : Fin W.length) := W[j]
  have hV (j) : V j ∈ lineWords ∧ twoPD (V j).1 = b := hW _ (List.getElem_mem j.is_lt)
  have hs : startD F W (fun s => φ (c s)) = ⟨0, 0, 0, ∑ j, (4 * φ (c (V j))) •
      .single (codeD F (V j).1) (.single (128 * openTag 4 (codeD F (V j).1)) 1)⟩ := by
    simp only [startD, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg _ (Fin.sum_univ_fun_getElem W _).symm
  have h := runC_exec_open (G := g) (τ := τ) (even_two_mul n) hτ h1 hd (v := vecS u)
    (y := letterV b) (q := fun i => ring F (Fin.ofNat 4 i)) (p := LoopC.ext) (fun _ => rfl)
    (ok_stepsD F) (once_stepsD F) (bare_stepsD F).plain
    ((bare_stepsD F).allLines (fun _ _ => ⟨rfl, rfl⟩) (ok_stepsD F)) (j := 4) (by norm_num) rfl
    univ (r := fun j => codeD F (V j).1) (σ := fun j => nameD F (V j).1)
    (z := fun j => siteLetter lineVec (V j).1)
    (fun j _ => (hV j).2 ▸ openAtD F (hV j).1) (fun j => 4 * φ (c (V j))) i₀ (.idx 0) (.idx 0)
  rw [map_sub, sub_eq_zero, linePoly, map_list_sum, List.map_map, ← Fin.sum_univ_fun_getElem]
  refine mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num) ?_
  rw [hT, hs, h, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h3 := sum_exec_word g 1 (vecS u) hτ h1 (even_two_mul n) (.idx 0) (.idx 0) i₀
    (count_loopFrom F (hV j).1)
  rw [Function.comp_apply, map_mul, map_wordTrace, hφ, map_one, ← hp, mul_assoc, toSteps_stepsD]
  refine congrArg (fun t => 4 * (φ (c (V j)) * t)) (h3.trans ?_)
  exact wordTrace_loopFrom _ _ (fun v w => by
    rw [hp]; exact congrArg φ (dotP_comm F v w)) F (hV j).1

end QED.FourLoop.LoopD

end
