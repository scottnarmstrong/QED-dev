/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopBound
public import QED.FourLoop.SetFour.TraceShareSum

/-!
# Group IV(c): the model of the trace program gives the sum over the words

* `genP`, `compP`, `vectP`: the generators, the components of a momentum in them, and the vector of
  a momentum;
* `placeData`: the data of the trace `k`; `stepsP`: its steps, the factors of `lineN k`;
  `codeP`, `startL`: the numbers of the words, and the start with a coefficient for each word;
* `placePoly`: **the polynomial that the model of the program computes**;
* `placePoly_eq`: **it is the sum over the words** of the coefficients times the traces;
* `placePoly_mul`: hence, for coefficients that are twice those of `placeSum` without one factor for
  each of the three lines of the closed loop, it is twice `placeSum` without these factors.

No step uses the factors of the lines or the scalar products of the lines with the letters. They are
`0` in `placeData` and in `placePoly`.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel
open QED.FourLoop.TraceBlade QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceKernel (Steps)

namespace QED.FourLoop.LoopC

/-! ### The data -/

/-- The generators. -/
def genP (k : Fin 8) : Fin 5 → Mom :=
  if k = 3 then ![ext, lF + k₁, lF, lF + k₃, ext + rF] else ![k₁, k₃, lF, rF, ext]

/-- The components of a momentum in the generators. -/
def compP (k : Fin 8) (v : Mom) : List ℤ :=
  if k = 3 then [v 4 - v 2, v 0, v 3 - v 0 - v 1, v 1, v 2] else [v 0, v 1, v 3, v 2, v 4]

theorem sum_compP (k : Fin 8) (v : Mom) : ∑ i : Fin 5, (compP k v).getD i 0 • genP k i = v := by
  unfold compP genP
  split_ifs
  · funext j
    fin_cases j <;> simp [Fin.sum_univ_five, ext, lF, rF, k₁, k₃]
    ring
  · funext j
    fin_cases j <;> simp [Fin.sum_univ_five, ext, lF, rF, k₁, k₃]

section Data

variable {C : Type*} [CommRing C]

/-- The vector of the momentum `v`, for the scalar products `G`. -/
def vectP (k : Fin 8) (G : Fin 5 → Fin 5 → C) (v : Mom) : Vect C where
  w j := (compP k v).getD j 0
  d j := if h : j < 5 then dotOf G v (genP k ⟨j, h⟩) else 0

/-- **The data of the trace `k`**: the dimension `d` and the scalar products `G`. The mass is `1`.
The lines are the first six momenta of `mom9`. -/
def placeData (k : Fin 8) (d : C) (G : Fin 5 → Fin 5 → C) : Data C where
  dim := d
  mass := 1
  basis i := if h : i < 5 then vectP k G (genP k ⟨i, h⟩) else ⟨0, 0⟩
  line i := vectP k G (mom9 (Fin.ofNat 9 i))
  k1 := vectP k G (loopVec lF 1)
  k3 := vectP k G (loopVec lF 3)
  pv := vectP k G (loopVec lF 5)
  st _ := 0
  x _ := 0

end Data

/-! ### The steps -/

/-- The factors of a word as steps. -/
def ofW : List (Factor (Fin 9)) → Steps → Steps
  | [], t => t
  | .prop v :: l, t => .prop v.val (ofW l t)
  | .site (.idx q) :: l, t => .site q (ofW l t)
  | .site (.vec _) :: l, t => ofW l t

/-- The number of the factors inside the inner photon. -/
def lenC : Fin 8 → ℕ := ![5, 3, 3, 4, 1, 0, 0, 0]

/-- The factors between the two sites of the inner photon. -/
def partC (k : Fin 8) : List (Factor (Fin 9)) := ((lineN k).drop 1).take (lenC k)

/-- The factors after the second site of the inner photon. -/
def partA (k : Fin 8) : List (Factor (Fin 9)) := (lineN k).drop (lenC k + 2)

/-- **The steps of the trace `k`**: with inner photon the factors after it, the photon, and the
factors inside; without inner photon all factors. -/
def stepsP (k : Fin 8) : Steps :=
  if k.val < 5 then ofW (partA k) (.photon (ofW (partC k) .done)) else ofW (lineN k) .done

/-- The factors without the two sites of the inner photon. -/
def bareP (k : Fin 8) : List (Factor (Fin 9)) :=
  if k.val < 5 then partC k ++ partA k else lineN k

theorem lineN_photon : ∀ k : Fin 8, k.val < 5 →
    lineN k = .site (.idx 5) :: (partC k ++ .site (.idx 5) :: partA k) := by decide +kernel

/-- Only propagators, sites and photons. -/
def Bare : Steps → Prop
  | .done => True
  | .prop _ t => Bare t
  | .site _ t => Bare t
  | .photon t => Bare t
  | _ => False

theorem bare_ofW (l : List (Factor (Fin 9))) {t : Steps} (ht : Bare t) : Bare (ofW l t) := by
  induction l with
  | nil => exact ht
  | cons x l ih => rcases x with (v | q) | v <;> exact ih

theorem bare_stepsP (k : Fin 8) : Bare (stepsP k) := by
  unfold stepsP
  split_ifs
  · exact bare_ofW _ (bare_ofW (t := .done) _ trivial)
  · exact bare_ofW _ trivial

theorem Bare.plain : ∀ {l : Steps}, Bare l → Plain l
  | .done, _ => trivial
  | .prop _ t, h => Bare.plain (l := t) h
  | .site _ t, h => Bare.plain (l := t) h
  | .photon t, h => Bare.plain (l := t) h

theorem Bare.allLines {p : ℕ → Prop} (hp : ∀ i < 6, p i) :
    ∀ {l : Steps}, Bare l → StepsOk l → AllLines p l
  | .done, _, _ => trivial
  | .prop i t, h, h' => ⟨hp i h'.1, Bare.allLines hp (l := t) h h'.2⟩
  | .site _ t, h, h' => Bare.allLines hp (l := t) h h'.2
  | .photon t, h, h' => Bare.allLines hp (l := t) h h'

/-- Without lines with insertions, the factors of the lines and the scalar products of the lines
with the letters are not used. -/
theorem Bare.runC_eq {C : Type*} [CommRing C] (E : Data C) (x : ℕ → C) (e e' : ℕ → ℕ → C) :
    ∀ {l : Steps}, Bare l → ∀ s : Quad C, ({ E with x := x } : Data C).runC e l s = E.runC e' l s
  | .done, _, _ => rfl
  | .prop _ t, h, _ => Bare.runC_eq E x e e' (l := t) h _
  | .site _ t, h, _ => Bare.runC_eq E x e e' (l := t) h _
  | .photon t, h, _ => Bare.runC_eq E x e e' (l := t) h _

theorem ok_stepsP (k : Fin 8) : StepsOk (stepsP k) := by
  fin_cases k <;> simp [stepsP, partA, partC, lenC, lineN, ofW, StepsOk]

theorem once_stepsP (k : Fin 8) : Once (stepsP k) := by
  fin_cases k <;> simp [stepsP, partA, partC, lenC, lineN, ofW, Once, Code.sites]

theorem sites_stepsP : ∀ k, Code.sites (stepsP k) = range 5 := by decide +kernel

/-- No factor is a vector. -/
def noVec (l : List (Factor (Fin 9))) : Bool := l.all fun
  | .site (.vec _) => false
  | _ => true

theorem noVec_line : ∀ k, noVec (lineN k) = true ∧ noVec (partA k) = true ∧
    noVec (partC k) = true := by decide +kernel

/-- The meaning of the steps of a word. -/
theorem toSteps_ofW (z : ℕ → Letter Mom) (t : Steps) {l : List (Factor (Fin 9))}
    (hl : noVec l = true) : toSteps (fun i => mom9 (Fin.ofNat 9 i)) z (ofW l t) =
      ((l.map (Factor.on mom9)).map (Factor.sub z)).map .factor ++
        toSteps (fun i => mom9 (Fin.ofNat 9 i)) z t := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [noVec, List.all_cons, Bool.and_eq_true] at hl
    rcases x with (v | q) | v
    · exact absurd hl.1 (by simp)
    · exact congrArg _ (ih hl.2)
    · have h : Fin.ofNat 9 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.is_lt)
      refine (congrArg (_ :: ·) (ih hl.2)).trans ?_
      simp only [h, List.map_cons, List.cons_append]
      rfl

/-! ### The words -/

/-- A word with its coefficient, as in `loopWords`. -/
abbrev CoefWord := List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))

/-- The number of a word: its letters are the digits. -/
def codeP (w : List ℕ) : ℕ := w.foldr (fun z n => z + 16 * n) 0

/-- The names of the indices of a word. -/
def nameP (w : List ℕ) : Finset ℕ := (nms (codeP w)).image (8 + ·)

theorem word_check : ∀ w ∈ loopWords, (codeP w.1 < 16 ^ 5 ∧ ∀ i < 2,
    Paired (kinds (codeP w.1) i) = true) ∧ w.1[5]? = none ∧ ∀ s < 5,
      w.1[s]? = some (dg (codeP w.1) s) ∧ dg (codeP w.1) s ∈ [1, 3, 5, 8, 9] := by
  decide +kernel

theorem wordAt {w : CoefWord} (hw : w ∈ loopWords) :
    WordAt (loopVec lF) (codeP w.1) (8 + ·) (siteLetter (loopVec lF) w.1) := by
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := word_check w hw
  have h4 (s) (hs : s < 5) : dg (codeP w.1) s = 1 ∨ dg (codeP w.1) s = 3 ∨ dg (codeP w.1) s = 5 ∨
      dg (codeP w.1) s = 8 ∨ dg (codeP w.1) s = 9 := by simpa using (h3 s hs).2
  refine ⟨⟨h1, fun s hs => ?_, fun s hs => ?_, h2⟩, fun s hs => ?_, fun s hs => ?_,
    fun a _ b _ h => Nat.add_left_cancel h⟩
  · have := h4 s hs; omega
  · have := h4 s hs; omega
  · have := h4 s hs; omega
  · rw [siteLetter, (h3 s hs).1]
    rcases h4 s hs with h | h | h | h | h <;> rw [h] <;> rfl

theorem names_check : ∀ k, ∀ w ∈ loopWords, 5 ∉ nameP w.1 ∧
    (∀ q ∈ nameP w.1, (namesOf w.1 ((bareP k).map (Factor.on mom9))).count q = 2) ∧
      ∀ q ∈ namesOf w.1 ((bareP k).map (Factor.on mom9)), q ∈ nameP w.1 := by decide +kernel

theorem count_bare (k : Fin 8) {w : CoefWord}
    (hw : w ∈ loopWords) (q : ℕ) :
    countF q (((bareP k).map (Factor.on mom9)).map (Factor.sub (siteLetter (loopVec lF) w.1))) =
      if q ∈ nameP w.1 then 2 else 0 := by
  obtain ⟨-, h1, h2⟩ := names_check k w hw
  rw [countF_sub]
  split_ifs with h
  · exact h1 q h
  · exact List.count_eq_zero.2 fun h3 => h (h2 q h3)

/-! ### The value for matrices -/

/-- **The steps give the trace of the word.** -/
theorem sum_stepsP {A : Type} [Ring A] [Algebra ℂ A] {D : ℕ} (g : Gammas ℂ A D) {τ : A →ₗ[ℂ] ℂ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (h1 : τ 1 = 4) (hD : Even D) (v : Mom → Fin D → ℂ)
    (k : Fin 8) {w : CoefWord} (hw : w ∈ loopWords) (i₀ : Fin D)
    (x x' : Letter Mom) :
    ∑ i : nameP w.1 → Fin D, τ (exec g 1 v (TraceBlade.names (nameP w.1) i₀ i) x x'
      (toSteps (fun i => mom9 (Fin.ofNat 9 i)) (siteLetter (loopVec lF) w.1) (stepsP k))
        ⟨0, 0, 0, 1⟩).both =
      wordTrace (D : ℂ) (pair v) 1
        ((placeWord k).map (Factor.sub (siteLetter (loopVec lF) w.1))) := by
  have hQ := count_bare k hw
  have h5 := (names_check k w hw).1
  obtain ⟨n1, n2, n3⟩ := noVec_line k
  rw [lineN_eq]
  by_cases hk : k.val < 5
  · rw [bareP, ite_eq_left hk, List.map_append, List.map_append] at hQ
    have h6 : siteLetter (loopVec lF) w.1 5 = .idx 5 := by
      rw [siteLetter, (word_check w hw).2.1]
    have h := sum_exec_plain g 1 v hτ h1 hD x x' i₀ h5 (b := []) hQ
    rw [List.append_nil] at h
    rw [stepsP, ite_eq_left hk, toSteps_ofW _ _ n2, toSteps, toSteps_ofW _ _ n3, toSteps,
      List.append_nil, h, lineN_photon k hk]
    simp only [loop, List.nil_append, List.map_cons, List.map_append, Factor.on, Letter.on,
      Factor.sub, Letter.sub, h6]
  · rw [bareP, ite_eq_right hk] at hQ
    rw [stepsP, ite_eq_right hk, toSteps_ofW _ _ n1, toSteps, List.append_nil]
    exact sum_exec_word g 1 v hτ h1 hD x x' i₀ hQ

section Vectors

variable {R : Type*} [CommRing R] {D : ℕ} (u : Fin 5 → Fin D → R)

theorem isVect_vectP (k : Fin 8) (v : Mom) :
    IsVect (fun i => if h : i < 5 then vecS u (genP k ⟨i, h⟩) else 0)
      (vectP k (fun a b => ∑ μ, u a μ * u b μ) v) (vecS u v) where
  comp := by
    have h := vecS_sum u univ (fun i : Fin 5 => (compP k v).getD i 0) (genP k)
    rw [sum_compP] at h
    refine h.trans (Eq.trans (sum_congr rfl fun i _ => ?_) (Fin.sum_univ_eq_sum_range
      (fun i => (((compP k v).getD i 0 : ℤ) : R) •
        if h : i < 5 then vecS u (genP k ⟨i, h⟩) else 0) 5))
    rw [dite_eq_left i.is_lt]
  prod := by
    intro j hj
    simp only [vectP, dite_eq_left hj, sum_vecS]
    rfl

/-- **The data belong to the vectors.** -/
theorem isData_place (k : Fin 8) (x : ℕ → R) :
    let G := fun a b => ∑ μ, u a μ * u b μ
    IsData (fun i => if h : i < 5 then vecS u (genP k ⟨i, h⟩) else 0)
      (fun z => vecS u (loopVec lF z)) (fun i => vecS u (mom9 (Fin.ofNat 9 i)))
      (fun i z => dotOf G (mom9 (Fin.ofNat 9 i)) (loopVec lF z))
      { placeData k (D : R) G with x := x } where
  dim := rfl
  basis := by
    intro i hi
    simp only [placeData, dite_eq_left hi]
    exact isVect_vectP u k _
  k1 := isVect_vectP u k _
  k3 := isVect_vectP u k _
  pv := isVect_vectP u k _
  line := fun _ _ => isVect_vectP u k _
  prod := fun _ _ _ _ => (sum_vecS u _ _).symm

end Vectors

/-! ### The polynomial of the run -/

section Start

variable {C : Type*} [CommRing C]

/-- **The start**: each word with four times its coefficient. -/
noncomputable def startL (c : CoefWord → C) : Quad C :=
  ⟨0, 0, 0, (loopWords.map fun w => .single (codeP w.1) (.single 0 (4 * c w))).sum⟩

variable {C' : Type*} [CommRing C'] (φ : C →+* C')

theorem map_dotOf (G : Fin 5 → Fin 5 → C) (v w : Mom) :
    φ (dotOf G v w) = dotOf (fun a b => φ (G a b)) v w := map_dotMom φ G v w

theorem map_vectP (k : Fin 8) (G : Fin 5 → Fin 5 → C) (v : Mom) :
    (vectP k G v).base φ = vectP k (fun a b => φ (G a b)) v := by
  refine congrArg (Vect.mk _) (funext fun j => ?_)
  simp only [vectP]
  split_ifs
  · exact map_dotOf φ G v _
  · exact map_zero φ

theorem map_placeData (k : Fin 8) (d : C) (G : Fin 5 → Fin 5 → C) :
    (placeData k d G).map φ = placeData k (φ d) fun a b => φ (G a b) := by
  have h (i : ℕ) : (if h : i < 5 then vectP k G (genP k ⟨i, h⟩) else ⟨0, 0⟩ : Vect C).base φ =
      if h : i < 5 then vectP k (fun a b => φ (G a b)) (genP k ⟨i, h⟩) else ⟨0, 0⟩ := by
    split_ifs
    · exact map_vectP φ k G _
    · exact congrArg (Vect.mk _) (funext fun _ => map_zero φ)
  have h1 := map_vectP φ k G
  unfold Vect.base at h h1
  simp only [placeData, Data.map, h, h1, map_one, map_zero]

theorem base_startL (c : CoefWord → C) :
    (startL c).base φ = startL fun s => φ (c s) := by
  have h : baseC φ (loopWords.map fun w => .single (codeP w.1) (.single 0 (4 * c w))).sum =
      (loopWords.map fun w => .single (codeP w.1) (.single 0 (4 * φ (c w)))).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun w _ => by
      rw [Function.comp_apply, baseC_single, baseS_single, map_mul, map_ofNat])
  have h0 (X : Cols C) : (⟨0, 0, 0, X⟩ : Quad C).base φ = ⟨0, 0, 0, baseC φ X⟩ :=
    congrArg (fun a => (⟨a, a, a, baseC φ X⟩ : Quad C')) (map_zero (baseC φ))
  rw [startL, h0, h, startL]

end Start

/-- **The polynomial of the run for the trace `k`**, from the model of the program, with the
coefficient `c` for each word. -/
noncomputable def placePoly (k : Fin 8) (c : CoefWord → PolyZ) : PolyZ :=
  ((placeData k (X none) (gramP (placeFam k))).runC 0 (stepsP k) (startL c)).s3 0 0

theorem gramP_comm (F : Fin 3) (a b : Fin 5) : gramP F a b = gramP F b a := by
  have h : ∀ F a b, gramI F a b = gramI F b a := by decide +kernel
  exact congrArg form15 (h F a b)

/-- **The model gives the sum over the words** of the coefficients times the traces of the open line
with the letters of the word. -/
theorem placePoly_eq (k : Fin 8) (c : CoefWord → PolyZ) :
    placePoly k c = (loopWords.map fun w => c w *
      wordTrace (X none) (dotOf (gramP (placeFam k))) 1
        ((placeWord k).map (Factor.sub (siteLetter (loopVec lF) w.1)))).sum := by
  refine sub_eq_zero.mp (eq_zero_of_even _ fun n y hn => ?_)
  obtain ⟨A, _, _, g, τ, hτ, h1⟩ := exists_gammas (2 * n)
  let φ : PolyZ →+* ℂ := (aeval fun i : Option (Fin 14) => i.elim ((2 * n : ℕ) : ℂ) y).toRingHom
  change φ _ = 0
  have hφ : φ (X none) = ((2 * n : ℕ) : ℂ) := aeval_X _ _
  obtain ⟨u, hu⟩ := exists_vectors (G := fun a b => φ (gramP (placeFam k) a b))
    (fun a b => congrArg φ (gramP_comm _ a b)) (D := 2 * n) (by omega)
  have i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have hG : (fun a b => ∑ μ, u a μ * u b μ) = fun a b => φ (gramP (placeFam k) a b) := by
    funext a b; exact hu a b
  have hp : pair (vecS u) = fun v w => φ (dotOf (gramP (placeFam k)) v w) := by
    funext v w
    rw [pair_vecS, hG, map_dotOf]
    rfl
  let x (i : ℕ) : ℂ := TraceBlade.norm 1 (vecS u) (mom9 (Fin.ofNat 9 i))
  have hd := isData_place u k x
  simp only [hG] at hd
  have hT : φ (placePoly k c) =
      (({ placeData k ((2 * n : ℕ) : ℂ) (fun a b => φ (gramP (placeFam k) a b)) with x := x } :
        Data ℂ).runC (fun i z => dotOf (fun a b => φ (gramP (placeFam k) a b))
          (mom9 (Fin.ofNat 9 i)) (loopVec lF z)) (stepsP k) (startL fun s => φ (c s))).s3 0 0 := by
    have h2 := map_runC φ (placeData k (X none) (gramP (placeFam k))) 0 (stepsP k) (startL c)
    rw [map_placeData, hφ, base_startL] at h2
    rw [Bare.runC_eq _ x _ (fun i z => φ ((0 : ℕ → ℕ → PolyZ) i z)) (bare_stepsP k), h2]
    rfl
  let W (j : Fin loopWords.length) := loopWords[j]
  have hW (j) : W j ∈ loopWords := List.getElem_mem j.is_lt
  have hs : startL (fun s => φ (c s)) = ⟨0, 0, 0, ∑ j, (4 * φ (c (W j))) •
      .single (codeP (W j).1) (.single 0 1)⟩ := by
    simp only [startL, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg _ (Fin.sum_univ_fun_getElem loopWords _).symm
  have h := runC_exec_plain (G := g) (τ := τ) (even_two_mul n) hτ h1 hd (v := vecS u)
    (y := loopVec lF) (q := fun i => mom9 (Fin.ofNat 9 i)) (fun _ => rfl) (ok_stepsP k)
    (once_stepsP k) ((bare_stepsP k).allLines (fun _ _ => ⟨rfl, rfl⟩) (ok_stepsP k)) univ
    (fun j _ => wordAt (hW j)) (fun j => 4 * φ (c (W j))) i₀ (bare_stepsP k).plain
    (sites_stepsP k) (.idx 0) (.idx 0)
  rw [map_sub, sub_eq_zero, map_list_sum, List.map_map, ← Fin.sum_univ_fun_getElem]
  refine mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num) ?_
  rw [hT, hs, h, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h3 := sum_stepsP g hτ h1 (even_two_mul n) (vecS u) k (hW j) i₀ (.idx 0) (.idx 0)
  rw [Function.comp_apply, map_mul, map_wordTrace, hφ, map_one, ← hp, mul_assoc]
  exact congrArg (fun t => 4 * (φ (c (W j)) * t)) h3

/-- **The first hypothesis of `isPlace_of_eq` and of `computed_bounds`**, from the equality for the
coefficients of the words. -/
theorem placePoly_mul (k : Fin 8) {c : CoefWord → PolyZ}
    (hc : ∀ w ∈ loopWords, c w * (xz 8 * xz 9 * xz 10) = 2 * coefP (placeFam k) w.2) :
    placePoly k c * (xz 8 * xz 9 * xz 10) = 2 * placeSum k := by
  rw [placePoly_eq, placeSum, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun w hw => ?_)
  rw [mul_right_comm, hc w hw, mul_assoc]

end QED.FourLoop.LoopC

end
