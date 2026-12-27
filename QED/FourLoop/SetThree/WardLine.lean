/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardOrder
public import QED.ChainProof.RepsIntBBComplex
import QED.FourLoop.PowerCounting.PolarResolvent

/-!
# The letters of an electron line at complex momenta

At `ε = 0` and at complex momenta where no denominator vanishes, the propagator `epC` is the inverse
of `slashC q + m` (`inverse_epC`), so the Ward identities of `WardWord` hold for the electron line
(`Factor.hasWard`). A `Factor` is a line, a vertex or a counterterm step
`-(d₂ slashC q + d_m m)`. The end of a longitudinal photon on the counterterm step is the
counterterm vertex with `d₁ = d₂`, contracted with the photon momentum.

* `pairs_word`: the identity for a word of any length;
* `shares_word`: the sum of the insertions of the shares;
* `zeroSum_neg`: the insertions at momentum zero are odd in the photon momentum;
* `setC`: one other photon, that is, the graphs of the two-loop vertex with a dressed photon;
  `setC_shares` gives the insertions of the shares, `setC_shell` the value between spinors.

**Convention.** All sums are written for the photon function `1`. For the longitudinal part of the
renormalized photon they are to be multiplied by `h = -photC ^ 2 * transC` and by the constant
`e ^ 2 / (i (2 π) ^ 4)` of a photon. So the shares `-1` of this file stand for `ζ (1, 1, 1)` with
`ζ = e ^ 2 / (16 π ^ 2) ∫ s * photC ^ 2 * transC ds`.
-/

@[expose] public section

open Complex QED.ChainProof.RepsIntBB QED.Dirac

namespace QED.FourLoop.SetThree.Ward

/-- The matrices of the electron line. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- The inverse propagator. -/
noncomputable def inv (m : ℝ) (q : Fin 4 → ℂ) : Mat := slashC q + (m : ℂ) • 1

theorem slashC_add (p q : Fin 4 → ℂ) : slashC (p + q) = slashC p + slashC q := by
  simp only [slashC, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]

/-- The contracted vertex is the difference of the inverse propagators. -/
theorem slashC_eq (m : ℝ) (q k : Fin 4 → ℂ) : slashC k = inv m (q + k) - inv m q := by
  rw [inv, inv, slashC_add]; abel

theorem inverse_epC {m : ℝ} {q : Fin 4 → ℂ} (h : denC m 0 q ≠ 0) :
    Inverse (epC m 0 q) (inv m q) := by
  have e : denC m 0 q = dotC q q + (m : ℂ) ^ 2 := by simp [denC]
  have h1 : epC m 0 q * inv m q = 1 := by
    have e1 : numC m q * inv m q = denC m 0 q • (1 : Mat) := by
      have hc := QED.PowerCounting.Polarization.clifford q
      simp only [numC, inv, sub_mul, mul_add, hc, e, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one]
      module
    rw [epC, smul_mul_assoc, e1, smul_smul, inv_mul_cancel₀ h, one_smul]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- A factor of the electron line. -/
inductive Factor
  /-- The propagator at the momentum `q`. -/
  | line (q : Fin 4 → ℂ)
  /-- A vertex. -/
  | vertex (v : Mat)
  /-- The electron counterterm with the coefficients `d₂` and `d_m` at the momentum `q`. -/
  | step (d₂ dm : ℂ) (q : Fin 4 → ℂ)

/-- The counterterm step `-(d₂ slashC q + d_m m)`. -/
noncomputable def stepValue (m : ℝ) (d₂ dm : ℂ) (q : Fin 4 → ℂ) : Mat :=
  -(d₂ • slashC q + (dm * m) • 1)

namespace Factor

/-- The letter of a factor, for a longitudinal photon with the momentum `k`. -/
noncomputable def letter (m : ℝ) (k : Fin 4 → ℂ) : Factor → Letter Mat
  | line q => .line (epC m 0 q) (epC m 0 (q + k)) (slashC k)
  | vertex v => .vertex v
  | step d₂ dm q => .step (stepValue m d₂ dm q) (stepValue m d₂ dm (q + k)) (d₂ • slashC k)

/-- No denominator of the factor vanishes, with and without the photon momentum. -/
def Regular (m : ℝ) (k : Fin 4 → ℂ) : Factor → Prop
  | line q => denC m 0 q ≠ 0 ∧ denC m 0 (q + k) ≠ 0
  | _ => True

/-- **The Ward identity for every factor of the electron line.** -/
theorem hasWard {m : ℝ} {k : Fin 4 → ℂ} {f : Factor} (h : f.Regular m k) :
    (f.letter m k).HasWard := by
  cases f with
  | line q => exact Letter.ward_line (inverse_epC h.1) (inverse_epC h.2) (slashC_eq m q k)
  | vertex v => exact Letter.ward_vertex v
  | step d₂ dm q =>
    refine Letter.ward_step ?_
    rw [stepValue, stepValue, slashC_add, smul_add]
    abel

end Factor

/-- The word of a list of factors. -/
noncomputable def word (m : ℝ) (k : Fin 4 → ℂ) (L : List Factor) : List (Letter Mat) :=
  L.map (Factor.letter m k)

theorem word_hasWard {m : ℝ} {k : Fin 4 → ℂ} {L : List Factor} (h : ∀ f ∈ L, f.Regular m k) :
    ∀ l ∈ word m k L, l.HasWard := by
  intro l hl
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
  exact Factor.hasWard (h f hf)

/-- **The Ward identity for a word of the electron line of any length**, between amputated external
lines with the momenta `p'` on the left and `p` on the right. The denominators at `p'` and `p`
themselves do not occur, so the two momenta may be on the shell. -/
theorem pairs_word {m : ℝ} {k p' p : Fin 4 → ℂ} {L : List Factor}
    (h : ∀ f ∈ L, f.Regular m k) (hl : denC m 0 (p' + k) ≠ 0) (hr : denC m 0 (p + k) ≠ 0) :
    pairSum (Letter.left (inv m p') (epC m 0 (p' + k)) (slashC k) ::
        (word m k L ++ [Letter.right (inv m p) (epC m 0 (p + k)) (slashC k)])) =
      inv m p' * epC m 0 (p' + k) * moved (word m k L) * (epC m 0 (p + k) * inv m p) -
        inv m p' * epC m 0 (p' + k) * value (word m k L) -
        value (word m k L) * (epC m 0 (p + k) * inv m p) + value (word m k L) +
        restSum (word m k L) :=
  pairSum_legs (word_hasWard h) (inverse_epC hl) (slashC_eq m p' k) (inverse_epC hr)
    (slashC_eq m p k)

/-! ### The insertions at momentum zero -/

namespace Factor

/-- The insertion of the photon momentum at momentum zero into a factor. -/
noncomputable def zeroInsertion (m : ℝ) (k : Fin 4 → ℂ) : Factor → Mat
  | line q => epC m 0 q * slashC k * epC m 0 q
  | vertex _ => 0
  | step d₂ _ _ => d₂ • slashC k

theorem rest_letter {m : ℝ} {k : Fin 4 → ℂ} {f : Factor} (h : f.Regular m k) :
    (f.letter m k).rest = f.zeroInsertion m k := by
  cases f with
  | line q => exact Letter.rest_line (inverse_epC h.1) (inverse_epC h.2) (slashC_eq m q k)
  | vertex v => exact Letter.rest_vertex v
  | step d₂ dm q =>
    refine Letter.rest_step ?_
    rw [stepValue, stepValue, slashC_add, smul_add]
    abel

end Factor

/-- The sum of the insertions at momentum zero. The momentum `k` occurs in the inserted matrix
only. -/
noncomputable def zeroSum (m : ℝ) (k : Fin 4 → ℂ) : List Factor → Mat
  | [] => 0
  | f :: L => f.zeroInsertion m k * (L.map fun x => (x.letter m 0).value).prod +
      (f.letter m 0).value * zeroSum m k L

theorem value_word (m : ℝ) (k : Fin 4 → ℂ) (L : List Factor) :
    value (word m k L) = (L.map fun x => (x.letter m 0).value).prod := by
  rw [value, word, List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => by cases f <;> rfl

theorem restSum_word {m : ℝ} {k : Fin 4 → ℂ} {L : List Factor} (h : ∀ f ∈ L, f.Regular m k) :
    restSum (word m k L) = zeroSum m k L := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    have e := ih fun x hx => h x (.tail _ hx)
    rw [restSum] at e ⊢
    rw [word, List.map_cons, insertSum_cons, ← word, e, Factor.rest_letter (h f (.head _)),
      value_word, zeroSum]
    congr 2
    cases f <;> rfl

theorem slashC_neg (q : Fin 4 → ℂ) : slashC (-q) = -slashC q := by
  simp only [slashC, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_smul]

/-- **The insertions at momentum zero are odd in the photon momentum.** -/
theorem zeroSum_neg (m : ℝ) (k : Fin 4 → ℂ) (L : List Factor) :
    zeroSum m (-k) L = -zeroSum m k L := by
  induction L with
  | nil => simp [zeroSum]
  | cons f L ih =>
    have e : f.zeroInsertion m (-k) = -f.zeroInsertion m k := by
      cases f <;> simp [Factor.zeroInsertion, slashC_neg]
    rw [zeroSum, zeroSum, ih, e, neg_mul, mul_neg, neg_add]

/-! ### The shares in a word -/

namespace Factor

/-- The insertion of the shares `z • (1, 1, 1)` into a factor. A line gets the counterterm step
`-(z slashC q + z m)` between two lines; a vertex and a counterterm get `z` times themselves. -/
noncomputable def share (m : ℝ) (z : ℂ) : Factor → Mat
  | line q => epC m 0 q * stepValue m z z q * epC m 0 q
  | vertex v => z • v
  | step d₂ dm q => stepValue m (z * d₂) (z * dm) q

/-- The sign of the share: `-1` for a line, `1` for a vertex or a counterterm. -/
def sign : Factor → ℤ
  | line _ => -1
  | _ => 1

theorem share_eq {m : ℝ} {k : Fin 4 → ℂ} (z : ℂ) {f : Factor} (h : f.Regular m k) :
    f.share m z = (z * f.sign) • (f.letter m k).value := by
  cases f with
  | line q =>
    have e : stepValue m z z q = -(z • inv m q) := by
      rw [stepValue, inv, smul_add, smul_smul]
    change epC m 0 q * stepValue m z z q * epC m 0 q = (z * ((-1 : ℤ) : ℂ)) • epC m 0 q
    rw [e, line_share z (inverse_epC h.1)]
    simp
  | vertex v => simp [share, sign, letter, Letter.vertex]
  | step d₂ dm q =>
    simp only [share, sign, letter, Letter.step, stepValue, Int.cast_one, mul_one, smul_neg,
      smul_add, smul_smul, mul_assoc]

end Factor

/-- **The insertions of the shares of the longitudinal photon into a word** add up to `z` times the
word, if the word has one factor more than lines. An irreducible word begins and ends with a vertex
or is a single factor, so this is the case. -/
theorem shares_word {m : ℝ} {k : Fin 4 → ℂ} (z : ℂ) {L : List Factor}
    (h : ∀ f ∈ L, f.Regular m k) (hs : (L.map Factor.sign).sum = 1) :
    placeSum (fun A f B => value (word m k A) * f.share m z * value (word m k B)) L =
      z • value (word m k L) := by
  have key : ∀ L : List Factor, (∀ f ∈ L, f.Regular m k) →
      placeSum (fun A f B => value (word m k A) * f.share m z * value (word m k B)) L =
        (z * ((L.map Factor.sign).sum : ℤ)) • value (word m k L) := by
    intro L hL
    induction L with
    | nil => simp
    | cons f L ih =>
      have e := ih fun x hx => hL x (.tail _ hx)
      simp only [placeSum_cons, word, List.map_cons, List.map_nil, value_nil, one_mul, value_cons,
        mul_assoc, placeSum_mul_left, List.sum_cons] at e ⊢
      rw [e, Factor.share_eq z (hL f (.head _))]
      simp only [smul_mul_assoc, mul_smul_comm, Int.cast_add, ← add_smul]
      congr 1
      ring
  rw [key L h, hs, Int.cast_one, mul_one]

/-! ### The instance with one other photon -/

/-- The vertex with one photon of the momentum `l` around it. -/
def vertexWord (p' p l : Fin 4 → ℂ) (V A B : Mat) : List Factor :=
  [.vertex A, .line (p' + l), .vertex V, .line (p + l), .vertex B]

/-- The self-energy with one photon of the momentum `l`. -/
def selfWord (p l : Fin 4 → ℂ) (A B : Mat) : List Factor :=
  [.vertex A, .line (p + l), .vertex B]

/-- The data of the two-loop graphs: the other photon is a sum over `ι` of a coefficient and two
vertex matrices, and `d₁`, `d_m` are its counterterms, with `d₂ = d₁`. -/
structure Loop (ι : Type*) where
  c : ι → ℂ
  A : ι → Mat
  B : ι → Mat
  l : Fin 4 → ℂ
  d₁ : ℂ
  dm : ℂ

variable {ι : Type*} [Fintype ι]

namespace Loop

/-- The words of the irreducible self-energy with their coefficients: `none` is the counterterm. -/
def self (X : Loop ι) (p : Fin 4 → ℂ) : Option ι → ℂ × List Factor
  | none => (1, [.step X.d₁ X.dm p])
  | some i => (X.c i, selfWord p X.l (X.A i) (X.B i))

/-- The words of the irreducible vertex. -/
def vertex (X : Loop ι) (V : Mat) (p' p : Fin 4 → ℂ) : Option ι → ℂ × List Factor
  | none => (X.d₁, [.vertex V])
  | some i => (X.c i, vertexWord p' p X.l V (X.A i) (X.B i))

end Loop

/-- A sum over a family of words. -/
noncomputable def total (F : List (Letter Mat) → Mat) (m : ℝ) (k : Fin 4 → ℂ)
    (f : Option ι → ℂ × List Factor) : Mat := ∑ i, (f i).1 • F (word m k (f i).2)

/-- One electron line with its irreducible self-energy in lowest order. -/
noncomputable def Loop.orders (X : Loop ι) (m : ℝ) (k p : Fin 4 → ℂ) : Orders Mat where
  a := inv m p
  s := epC m 0 (p + k)
  σ n := if n = 1 then total value m k (X.self p) else 0
  σ' n := if n = 1 then total moved m k (X.self p) else 0

/-- **The irreducible two-loop vertex graphs with a longitudinal photon**: on the one-loop vertex
and its counterterm with the two external lines, and on two words, with the bare vertex on the left
or on the right of a self-energy. -/
noncomputable def setC (X : Loop ι) (m : ℝ) (k : Fin 4 → ℂ) (V : Mat) (p' p : Fin 4 → ℂ) : Mat :=
  let L := Letter.left (inv m p') (epC m 0 (p' + k)) (slashC k)
  let E := Letter.right (inv m p) (epC m 0 (p + k)) (slashC k)
  total (fun W => pairSum (L :: (W ++ [E]))) m k (X.vertex V p' p) +
    leaveSum [L, .vertex V] * epC m 0 (p + k) *
      total (fun W => enterSum (W ++ [E])) m k (X.self p) +
    total (fun W => leaveSum (L :: W)) m k (X.self p') * epC m 0 (p' + k) *
      enterSum [.vertex V, E]

/-- **The insertions of the shares `-(1, 1, 1)` into the one-loop vertex**, together with the share
`-d₁` of its counterterm (the summand `none`, which is left out here), add up to minus the vertex.
So without that counterterm the sum is minus the vertex plus `d₁ V`. -/
theorem setC_shares (X : Loop ι) {m : ℝ} {k p' p : Fin 4 → ℂ} (V : Mat)
    (h1 : denC m 0 (p' + X.l) ≠ 0) (h2 : denC m 0 (p' + X.l + k) ≠ 0)
    (h3 : denC m 0 (p + X.l) ≠ 0) (h4 : denC m 0 (p + X.l + k) ≠ 0) :
    ∑ i, X.c i • placeSum (fun A f B =>
        value (word m k A) * f.share m (-1) * value (word m k B))
          (vertexWord p' p X.l V (X.A i) (X.B i)) =
      -total value m k (X.vertex V p' p) + X.d₁ • V := by
  have e (i : ι) := shares_word (m := m) (k := k) (-1)
    (L := vertexWord p' p X.l V (X.A i) (X.B i))
    (by simp [vertexWord, Factor.Regular, h1, h2, h3, h4]) (by simp [vertexWord, Factor.sign])
  simp only [e, total, Fintype.sum_option, Loop.vertex, neg_smul, one_smul, smul_neg,
    Finset.sum_neg_distrib, neg_add]
  have hv : value (word m k [Factor.vertex V]) = V := by
    simp [word, Factor.letter, Letter.vertex]
  rw [hv]
  abel

/-- **The two-loop case.** Let the inverse propagator and the one-loop self-energy with its
counterterm annihilate the spinors `w` and `u`. Then the graphs of `setC`, with the insertions of
the shares except the graph with a single counterterm vertex, give between the spinors `d₁ V` plus
the insertions at momentum zero, for any momentum transfer. -/
theorem setC_shell (X : Loop ι) {m : ℝ} {k p' p : Fin 4 → ℂ} (V : Mat)
    (hl : denC m 0 (p' + k) ≠ 0) (hr : denC m 0 (p + k) ≠ 0)
    (h1 : denC m 0 (p' + X.l) ≠ 0) (h2 : denC m 0 (p' + X.l + k) ≠ 0)
    (h3 : denC m 0 (p + X.l) ≠ 0) (h4 : denC m 0 (p + X.l + k) ≠ 0) {w u : Mat}
    (hw : w * inv m p' = 0) (hw' : w * total value m k (X.self p') = 0)
    (hu : inv m p * u = 0) (hu' : total value m k (X.self p) * u = 0) :
    w * (setC X m k V p' p + (-total value m k (X.vertex V p' p) + X.d₁ • V)) * u =
      w * (total restSum m k (X.vertex V p' p) + X.d₁ • V) * u := by
  have rs (q : Fin 4 → ℂ) (a : denC m 0 (q + X.l) ≠ 0) (b : denC m 0 (q + X.l + k) ≠ 0) :
      ∀ i ∈ (Finset.univ : Finset (Option ι)), ∀ x ∈ word m k (X.self q i).2, x.HasWard := by
    rintro (_ | i) -
    · exact word_hasWard (by simp [Loop.self, Factor.Regular])
    · exact word_hasWard (by simp [Loop.self, selfWord, Factor.Regular, a, b])
  have rv : ∀ i ∈ (Finset.univ : Finset (Option ι)),
      ∀ x ∈ word m k (X.vertex V p' p i).2, x.HasWard := by
    rintro (_ | i) -
    · exact word_hasWard (by simp [Loop.vertex, Factor.Regular])
    · exact word_hasWard (by simp [Loop.vertex, vertexWord, Factor.Regular, h1, h2, h3, h4])
  have hv (x : Letter Mat) (hx : x ∈ [Letter.vertex V]) : x.HasWard := by
    rw [List.mem_singleton.mp hx]; exact Letter.ward_vertex V
  set l := X.orders m k p'
  set r := X.orders m k p
  have il : Inverse l.s (inv m (p' + k)) := inverse_epC hl
  have ir : Inverse r.s (inv m (p + k)) := inverse_epC hr
  have kl : slashC k = inv m (p' + k) - l.a := slashC_eq m p' k
  have kr : slashC k = inv m (p + k) - r.a := slashC_eq m p k
  let Γ : ℕ → Mat := fun n => if n = 0 then V else total value m k (X.vertex V p' p)
  let Γ' : ℕ → Mat := fun n => if n = 0 then V else total moved m k (X.vertex V p' p)
  let δ : ℕ → Mat := fun n => if n = 0 then 0 else total restSum m k (X.vertex V p' p)
  have e : setC X m k V p' p = rows l r Γ Γ' δ 1 := by
    rw [rows_one l r Γ Γ' δ rfl rfl rfl rfl]
    have a1 := family_pair Finset.univ (fun i => (X.vertex V p' p i).1)
      (fun i => word m k (X.vertex V p' p i).2) l r il kl ir kr rv
    have a2 := family_enter Finset.univ (fun i => (X.self p i).1)
      (fun i => word m k (X.self p i).2) r ir kr (rs p h3 h4)
    have a3 := family_leave Finset.univ (fun i => (X.self p' i).1)
      (fun i => word m k (X.self p' i).2) l il kl (rs p' h1 h2)
    have a4 := family_leave (𝕜 := ℂ) {()} (fun _ => 1) (fun _ => [Letter.vertex V]) l il kl
      fun _ _ => hv
    have a5 := family_enter (𝕜 := ℂ) {()} (fun _ => 1) (fun _ => [Letter.vertex V]) r ir kr
      fun _ _ => hv
    simp only [Finset.sum_singleton, one_smul, value_cons, moved_cons, value_nil, moved_nil,
      mul_one] at a4 a5
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) a1 (congrArg₂ (· * ·) (congrArg (· * _) a4) a2))
      (congrArg₂ (· * ·) (congrArg (· * _) a3) a5)
  rw [e]
  refine rows_shell l r Γ Γ' δ rfl rfl hw ?_ hu ?_ (X.d₁ • V)
  · intro i hi
    interval_cases i
    · exact mul_zero w
    · exact hw'
  · intro i hi
    interval_cases i
    · exact zero_mul u
    · exact hu'

end QED.FourLoop.SetThree.Ward
end
