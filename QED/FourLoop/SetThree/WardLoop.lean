/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardLine
public import QED.FourLoop.SetThree.WardContour
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One other photon: the loop integral

The graphs with one longitudinal photon of the momentum `k` and one other photon are integrated over
the momentum `turn d y` of the other photon, on the rotated contour at `ε = 0` and for a fixed `k`.

`Loop₁` contains the photon function `D`, the vertex matrices, the energy offset `d` and the
counterterms. `selfOne` and `vertexOne` are the irreducible one-loop functions with their
counterterms. The sums over the graphs, `selfGraphs` and `vertexGraphs`, are sums over the places of
the two ends of the longitudinal photon in every word.

* `selfGraphs_eq`, `vertexGraphs_shell`: the identities of `WardOrder` after the integration;
* `selfOne_decay`: the one-loop self-energy between two propagators is bounded on the contour, and
  `selfOne_measurable`: it is a measurable function of the momentum `k`;
* `selfZero_linear`, `vertexZero_linear`: the insertions at momentum zero are linear in `k`.
-/

@[expose] public section

open Complex MeasureTheory QED.ChainProof.RepsIntBB

namespace QED.FourLoop.SetThree.Ward

/-- A photon on the rotated contour, with its counterterms `d₁ = d₂` and `d_m`. -/
structure Loop₁ (ι : Type*) where
  /-- The mass of the electron. -/
  m : ℝ
  /-- The bound of the energy offsets of the electron lines. -/
  b₀ : ℝ
  /-- The energy offset of the photon. -/
  d : ℝ
  D : Pt → ℂ
  c : ι → ℂ
  A : ι → Mat
  B : ι → Mat
  d₁ : ℂ
  dm : ℂ
  nonneg : 0 ≤ b₀
  lt : b₀ < m
  tame : Tame D

/-! ### Decaying matrix functions -/

/-- A continuous matrix function with the decay of a propagator at a shifted momentum. -/
structure Dec (v : Pt) (F : Pt → Mat) : Prop where
  cont : Continuous F
  bound : ∃ C, 0 ≤ C ∧ ∀ y i j, ‖F y i j‖ ≤ C * (1 + ‖y + v‖)⁻¹

theorem inv_le_one' (y v : Pt) : (1 + ‖y + v‖)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg (y + v)])

theorem Dec.mul {v v' : Pt} {F G : Pt → Mat} (hF : Dec v F) (hG : Dec v' G) :
    Dec v fun y => F y * G y := by
  obtain ⟨C, hC, h⟩ := hF.bound
  obtain ⟨C', hC', h'⟩ := hG.bound
  refine ⟨hF.cont.matrix_mul hG.cont, 4 * (C * C'), by positivity, fun y i j => ?_⟩
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have e (a : Fin 4) : ‖F y i a * G y a j‖ ≤ C * C' * (1 + ‖y + v‖)⁻¹ := by
    rw [norm_mul]
    calc _ ≤ C * (1 + ‖y + v‖)⁻¹ * (C' * 1) := mul_le_mul (h y i a) ((h' y a j).trans
            (mul_le_mul_of_nonneg_left (inv_le_one' y v') hC')) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun a _ => e a).trans (le_of_eq ?_)
  simp
  ring

theorem Dec.const_mul {v : Pt} {F : Pt → Mat} (hF : Dec v F) (A : Mat) :
    Dec v fun y => A * F y := by
  obtain ⟨C, hC, h⟩ := hF.bound
  refine ⟨continuous_const.matrix_mul hF.cont, ∑ i, ∑ a, ‖A i a‖ * C, by positivity,
    fun y i j => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (∑ a, ‖A i a‖ * C) * (1 + ‖y + v‖)⁻¹)
    (fun i' _ => by positivity) (Finset.mem_univ i))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y a j) (norm_nonneg _)

theorem Dec.mul_const {v : Pt} {F : Pt → Mat} (hF : Dec v F) (A : Mat) :
    Dec v fun y => F y * A := by
  obtain ⟨C, hC, h⟩ := hF.bound
  refine ⟨hF.cont.matrix_mul continuous_const, ∑ j, ∑ a, ‖A a j‖ * C, by positivity,
    fun y i j => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => (∑ a, ‖A a j‖ * C) * (1 + ‖y + v‖)⁻¹)
    (fun i' _ => by positivity) (Finset.mem_univ j))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, mul_comm ‖A a j‖, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h y i a) (norm_nonneg _)

/-- The product with a photon function is integrable. -/
theorem Dec.integrable {v : Pt} {F : Pt → Mat} (hF : Dec v F) {D : Pt → ℂ} (hD : Tame D) (z : ℂ) :
    MatIntegrable volume fun y => (D y * z) • F y := by
  obtain ⟨C, hC, h⟩ := hF.bound
  obtain ⟨K, hK⟩ := hD.shifted
  intro i j
  refine ((hK v).1.const_mul (‖z‖ * C)).mono' ((hD.meas.mul_const z).mul
    ((hF.cont.matrix_elem i j).aestronglyMeasurable)) (.of_forall fun y => ?_)
  change ‖D y * z * F y i j‖ ≤ _
  rw [norm_mul, norm_mul]
  calc _ ≤ ‖D y‖ * ‖z‖ * (C * (1 + ‖y + v‖)⁻¹) :=
        mul_le_mul_of_nonneg_left (h y i j) (by positivity)
    _ = _ := by ring

variable {ι : Type*} [Fintype ι]

namespace Loop₁

variable (X : Loop₁ ι)

/-- The sum over the vertex matrices and the integral over the other photon. -/
noncomputable def avg (F : ι → Pt → Mat) : Mat :=
  matInt volume fun y => ∑ i, (X.D y * X.c i) • F i y

theorem avg_integrable {F : ι → Pt → Mat} {v : Pt} (h : ∀ i, Dec v (F i)) :
    MatIntegrable volume fun y => ∑ i, (X.D y * X.c i) • F i y :=
  MatIntegrable.sum fun i _ => (h i).integrable X.tame _

omit [Fintype ι] in
theorem avg_line {b : ℝ} (hb : |b| ≤ X.b₀) (x : Pt) :
    Dec x fun y => epC X.m 0 (turn b (y + x)) := by
  obtain ⟨C, hC, h⟩ := epC_decay X.nonneg X.lt
  exact ⟨(continuous_epC_turn X.nonneg X.lt hb).comp (continuous_id.add continuous_const),
    C, hC, fun y i j => h b hb (y + x) i j⟩

/-- The momentum of the other photon. -/
noncomputable def l (y : Pt) : Fin 4 → ℂ := turn X.d y

omit [Fintype ι] in
/-- The electron line with the other photon. -/
theorem dec {b : ℝ} (hb : |b + X.d| ≤ X.b₀) (x : Pt) :
    Dec x fun y => epC X.m 0 (turn b x + X.l y) := by
  have e : (fun y => epC X.m 0 (turn b x + X.l y)) = fun y =>
      epC X.m 0 (turn (b + X.d) (y + x)) := by
    funext y; rw [l, turn_add, add_comm x y]
  rw [e]
  exact X.avg_line hb x

/-- The one-loop self-energy with its counterterm. -/
noncomputable def selfOne (q : Fin 4 → ℂ) : Mat :=
  X.avg (fun i y => X.A i * epC X.m 0 (q + X.l y) * X.B i) + stepValue X.m X.d₁ X.dm q

/-- The one-loop vertex with its counterterm. -/
noncomputable def vertexOne (V : Mat) (p' p : Fin 4 → ℂ) : Mat :=
  X.avg (fun i y => X.A i * epC X.m 0 (p' + X.l y) * V * epC X.m 0 (p + X.l y) * X.B i) +
    X.d₁ • V

/-- A sum over the words of the self-energy with momentum `q`. -/
noncomputable def selfTotal (F : List (Letter Mat) → Mat) (k q : Fin 4 → ℂ) : Mat :=
  X.avg (fun i y => F (word X.m k (selfWord q (X.l y) (X.A i) (X.B i)))) +
    F (word X.m k [.step X.d₁ X.dm q])

/-- A sum over the words of the vertex. -/
noncomputable def vertexTotal (F : List (Letter Mat) → Mat) (k : Fin 4 → ℂ) (V : Mat)
    (p' p : Fin 4 → ℂ) : Mat :=
  X.avg (fun i y => F (word X.m k (vertexWord p' p (X.l y) V (X.A i) (X.B i)))) +
    X.d₁ • F (word X.m k [.vertex V])

/-- The external line on the left. -/
noncomputable def legL (k p : Fin 4 → ℂ) : Letter Mat :=
  .left (inv X.m p) (epC X.m 0 (p + k)) (slashC k)

/-- The external line on the right. -/
noncomputable def legR (k p : Fin 4 → ℂ) : Letter Mat :=
  .right (inv X.m p) (epC X.m 0 (p + k)) (slashC k)

/-- **The irreducible two-loop self-energy graphs with the longitudinal photon `k`**, integrated
over the other photon: the longitudinal photon on the one-loop word and on the counterterm, with the
two external lines. -/
noncomputable def selfGraphs (k p : Fin 4 → ℂ) : Mat :=
  X.selfTotal (fun W => pairSum (X.legL k p :: (W ++ [X.legR k p]))) k p

/-- **The irreducible two-loop vertex graphs with the longitudinal photon `k`**, integrated over the
other photon. -/
noncomputable def vertexGraphs (k : Fin 4 → ℂ) (V : Mat) (p' p : Fin 4 → ℂ) : Mat :=
  X.vertexTotal (fun W => pairSum (X.legL k p' :: (W ++ [X.legR k p]))) k V p' p +
    leaveSum [X.legL k p', .vertex V] * epC X.m 0 (p + k) *
      X.selfTotal (fun W => enterSum (W ++ [X.legR k p])) k p +
    X.selfTotal (fun W => leaveSum (X.legL k p' :: W)) k p' * epC X.m 0 (p' + k) *
      enterSum [.vertex V, X.legR k p]

/-! ### The values of the words -/

theorem value_self (k q l : Fin 4 → ℂ) (A B : Mat) (m : ℝ) :
    value (word m k (selfWord q l A B)) = A * epC m 0 (q + l) * B := by
  simp [word, selfWord, Factor.letter, Letter.vertex, Letter.line, mul_assoc]

theorem moved_self (k q l : Fin 4 → ℂ) (A B : Mat) (m : ℝ) :
    moved (word m k (selfWord q l A B)) = A * epC m 0 (q + k + l) * B := by
  simp [word, selfWord, Factor.letter, Letter.vertex, Letter.line, mul_assoc, add_right_comm q l k]

theorem value_vertex (k p' p l : Fin 4 → ℂ) (V A B : Mat) (m : ℝ) :
    value (word m k (vertexWord p' p l V A B)) =
      A * epC m 0 (p' + l) * V * epC m 0 (p + l) * B := by
  simp [word, vertexWord, Factor.letter, Letter.vertex, Letter.line, mul_assoc]

theorem moved_vertex (k p' p l : Fin 4 → ℂ) (V A B : Mat) (m : ℝ) :
    moved (word m k (vertexWord p' p l V A B)) =
      A * epC m 0 (p' + k + l) * V * epC m 0 (p + k + l) * B := by
  simp [word, vertexWord, Factor.letter, Letter.vertex, Letter.line, mul_assoc,
    add_right_comm _ l k]

theorem selfTotal_value (k q : Fin 4 → ℂ) : X.selfTotal value k q = X.selfOne q := by
  simp only [selfTotal, value_self, selfOne]
  simp [word, Factor.letter, Letter.step]

theorem selfTotal_moved (k q : Fin 4 → ℂ) : X.selfTotal moved k q = X.selfOne (q + k) := by
  simp only [selfTotal, moved_self, selfOne]
  simp [word, Factor.letter, Letter.step]

theorem vertexTotal_value (k : Fin 4 → ℂ) (V : Mat) (p' p : Fin 4 → ℂ) :
    X.vertexTotal value k V p' p = X.vertexOne V p' p := by
  simp only [vertexTotal, value_vertex, vertexOne]
  simp [word, Factor.letter, Letter.vertex]

theorem vertexTotal_moved (k : Fin 4 → ℂ) (V : Mat) (p' p : Fin 4 → ℂ) :
    X.vertexTotal moved k V p' p = X.vertexOne V (p' + k) (p + k) := by
  simp only [vertexTotal, moved_vertex, vertexOne]
  simp [word, Factor.letter, Letter.vertex]

/-! ### Integrability -/

variable {X} {b b' : ℝ} {x x' : Pt}

omit [Fintype ι] in
theorem dec_self (hb : |b + X.d| ≤ X.b₀) (x : Pt) (i : ι) :
    Dec x fun y => X.A i * epC X.m 0 (turn b x + X.l y) * X.B i :=
  ((X.dec hb x).const_mul _).mul_const _

omit [Fintype ι] in
theorem dec_vertex (hb' : |b' + X.d| ≤ X.b₀) (hb : |b + X.d| ≤ X.b₀) (x' x : Pt) (V : Mat) (i : ι) :
    Dec x' fun y => X.A i * epC X.m 0 (turn b' x' + X.l y) * V * epC X.m 0 (turn b x + X.l y) *
      X.B i :=
  ((((X.dec hb' x').const_mul _).mul_const _).mul (X.dec hb x)).mul_const _

theorem Dec.add' {v : Pt} {F G : Pt → Mat} (hF : Dec v F) (hG : Dec v G) :
    Dec v fun y => F y + G y := by
  obtain ⟨C, hC, h⟩ := hF.bound
  obtain ⟨C', hC', h'⟩ := hG.bound
  refine ⟨hF.cont.add hG.cont, C + C', by positivity, fun y i j => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h y i j) (h' y i j))

theorem zero_self (m : ℝ) (k q l : Fin 4 → ℂ) (A B : Mat) :
    zeroSum m k (selfWord q l A B) = A * (epC m 0 (q + l) * slashC k * epC m 0 (q + l)) * B := by
  simp [zeroSum, selfWord, Factor.zeroInsertion, Factor.letter, Letter.vertex, Letter.line,
    mul_assoc]

theorem zero_vertex (m : ℝ) (k p' p l : Fin 4 → ℂ) (V A B : Mat) :
    zeroSum m k (vertexWord p' p l V A B) =
      A * (epC m 0 (p' + l) * slashC k * epC m 0 (p' + l)) * V * epC m 0 (p + l) * B +
        A * epC m 0 (p' + l) * V * (epC m 0 (p + l) * slashC k * epC m 0 (p + l)) * B := by
  simp [zeroSum, vertexWord, Factor.zeroInsertion, Factor.letter, Letter.vertex, Letter.line,
    mul_assoc, mul_add]

omit [Fintype ι] in
theorem dec_zero_self (hb : |b + X.d| ≤ X.b₀) (x : Pt) (k : Fin 4 → ℂ) (i : ι) :
    Dec x fun y => zeroSum X.m k (selfWord (turn b x) (X.l y) (X.A i) (X.B i)) := by
  simp only [zero_self]
  exact ((((X.dec hb x).mul_const _).mul (X.dec hb x)).const_mul _).mul_const _

omit [Fintype ι] in
theorem dec_zero_vertex (hb' : |b' + X.d| ≤ X.b₀) (hb : |b + X.d| ≤ X.b₀) (x' x : Pt)
    (k : Fin 4 → ℂ) (V : Mat) (i : ι) : Dec x' fun y =>
      zeroSum X.m k (vertexWord (turn b' x') (turn b x) (X.l y) V (X.A i) (X.B i)) := by
  simp only [zero_vertex]
  refine Dec.add' ?_ ?_
  · exact ((((((X.dec hb' x').mul_const _).mul (X.dec hb' x')).const_mul _).mul_const _).mul
      (X.dec hb x)).mul_const _
  · exact (((((X.dec hb' x').const_mul _).mul_const _).mul
      (((X.dec hb x).mul_const _).mul (X.dec hb x)))).mul_const _

/-! ### The identities after the integration -/

/-- The insertions at momentum zero, integrated over the other photon. -/
noncomputable def selfZero (X : Loop₁ ι) (k q : Fin 4 → ℂ) : Mat :=
  X.avg (fun i y => zeroSum X.m k (selfWord q (X.l y) (X.A i) (X.B i))) +
    zeroSum X.m k [.step X.d₁ X.dm q]

/-- The insertions at momentum zero into the vertex, integrated over the other photon. -/
noncomputable def vertexZero (X : Loop₁ ι) (k : Fin 4 → ℂ) (V : Mat) (p' p : Fin 4 → ℂ) : Mat :=
  X.avg (fun i y => zeroSum X.m k (vertexWord p' p (X.l y) V (X.A i) (X.B i)))

/-- One side of the external photon, with no and with one other photon. -/
noncomputable def side (X : Loop₁ ι) (k p : Fin 4 → ℂ) : Orders Mat where
  a := inv X.m p
  s := epC X.m 0 (p + k)
  σ n := if n = 1 then X.selfOne p else 0
  σ' n := if n = 1 then X.selfOne (p + k) else 0

/-- The conditions on the energy offsets: the external momentum has the offset `b`, the longitudinal
photon the offset `e`. -/
structure Offsets (X : Loop₁ ι) (b e : ℝ) : Prop where
  one : |b + e| ≤ X.b₀
  loop : |b + X.d| ≤ X.b₀
  both : |b + e + X.d| ≤ X.b₀

variable {e : ℝ} {z : Pt}

omit [Fintype ι] in
theorem Offsets.den (h : X.Offsets b e) (x z : Pt) : denC X.m 0 (turn b x + turn e z) ≠ 0 := by
  rw [turn_add]; exact den_turn_ne X.nonneg X.lt h.one _

omit [Fintype ι] in
theorem Offsets.regular (h : X.Offsets b e) (x z y : Pt) :
    denC X.m 0 (turn b x + X.l y) ≠ 0 ∧ denC X.m 0 (turn b x + X.l y + turn e z) ≠ 0 := by
  constructor
  · rw [l, turn_add]; exact den_turn_ne X.nonneg X.lt h.loop _
  · rw [l, turn_add, turn_add, add_right_comm]; exact den_turn_ne X.nonneg X.lt h.both _

omit [Fintype ι] in
theorem Offsets.self_regular (h : X.Offsets b e) (x z y : Pt) (i : ι) :
    ∀ f ∈ selfWord (turn b x) (X.l y) (X.A i) (X.B i), f.Regular X.m (turn e z) := by
  have := h.regular x z y
  simp [selfWord, Factor.Regular, this]

omit [Fintype ι] in
theorem Offsets.vertex_regular (h' : X.Offsets b' e) (h : X.Offsets b e) (x' x z y : Pt) (V : Mat)
    (i : ι) : ∀ f ∈ vertexWord (turn b' x') (turn b x) (X.l y) V (X.A i) (X.B i),
      f.Regular X.m (turn e z) := by
  have := h.regular x z y
  have := h'.regular x' z y
  simp [vertexWord, Factor.Regular, *]

/-- A linear expression in value, moved value and insertions goes through the loop integral. -/
theorem avg_linear {F G H K : ι → Pt → Mat} {v v' v'' : Pt} (hF : ∀ i, Dec v (F i))
    (hG : ∀ i, Dec v' (G i)) (hH : ∀ i, Dec v'' (H i)) (P Q : Mat)
    (hK : ∀ i y, K i y = P * G i y * Q - P * F i y - F i y * Q + F i y + H i y) :
    X.avg K = P * X.avg G * Q - P * X.avg F - X.avg F * Q + X.avg F + X.avg H := by
  have iF := X.avg_integrable hF
  have iG := X.avg_integrable hG
  have iH := X.avg_integrable hH
  have e : (fun y => ∑ i, (X.D y * X.c i) • K i y) = fun y =>
      P * (∑ i, (X.D y * X.c i) • G i y) * Q - P * (∑ i, (X.D y * X.c i) • F i y) -
        (∑ i, (X.D y * X.c i) • F i y) * Q + (∑ i, (X.D y * X.c i) • F i y) +
        ∑ i, (X.D y * X.c i) • H i y := by
    funext y
    simp only [hK, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have i1 := iG.mul P Q
  have i2 := iF.mul_left P
  have i3 := iF.mul_right Q
  rw [avg, e, matInt_add (((i1.sub i2).sub i3).add iF) iH, matInt_add ((i1.sub i2).sub i3) iF,
    matInt_sub (i1.sub i2) i3, matInt_sub i1 i2, matInt_mul iG, matInt_mul_left iF,
    matInt_mul_right iF]
  rfl

/-- **The self-energy graphs after the integration over the other photon.** -/
theorem selfGraphs_eq (h : X.Offsets b e) (x z : Pt) :
    X.selfGraphs (turn e z) (turn b x) =
      onWord (X.side (turn e z) (turn b x)) (X.side (turn e z) (turn b x)) (X.selfOne (turn b x))
        (X.selfOne (turn b x + turn e z)) (X.selfZero (turn e z) (turn b x)) := by
  have hd := h.den x z
  have key := avg_linear (X := X) (v'' := x)
    (K := fun i y => pairSum (X.legL (turn e z) (turn b x) :: (word X.m (turn e z)
      (selfWord (turn b x) (X.l y) (X.A i) (X.B i)) ++ [X.legR (turn e z) (turn b x)])))
    (fun i => dec_self h.loop x i)
    (G := fun i y => X.A i * epC X.m 0 (turn b x + turn e z + X.l y) * X.B i)
    (fun i => by simpa only [turn_add] using dec_self (X := X) (b := b + e) h.both (x + z) i)
    (fun i => dec_zero_self h.loop x (turn e z) i)
    (inv X.m (turn b x) * epC X.m 0 (turn b x + turn e z))
    (epC X.m 0 (turn b x + turn e z) * inv X.m (turn b x)) fun i y => by
      rw [legL, legR, pairs_word (h.self_regular x z y i) hd hd, value_self, moved_self,
        restSum_word (h.self_regular x z y i)]
  have ct := pairs_word (m := X.m) (k := turn e z) (p' := turn b x) (p := turn b x)
    (L := [.step X.d₁ X.dm (turn b x)]) (by simp [Factor.Regular]) hd hd
  rw [restSum_word (by simp [Factor.Regular])] at ct
  have v1 : value (word X.m (turn e z) [.step X.d₁ X.dm (turn b x)]) =
      stepValue X.m X.d₁ X.dm (turn b x) := by simp [word, Factor.letter, Letter.step]
  have v2 : moved (word X.m (turn e z) [.step X.d₁ X.dm (turn b x)]) =
      stepValue X.m X.d₁ X.dm (turn b x + turn e z) := by simp [word, Factor.letter, Letter.step]
  rw [v1, v2] at ct
  rw [selfGraphs, selfTotal, key, legL, legR, ct]
  simp only [onWord, side, selfOne, selfZero, mul_add, add_mul]
  abel

/-- The difference of a value and a moved value goes through the loop integral. -/
theorem avg_two {F G K : ι → Pt → Mat} {v v' : Pt} (hF : ∀ i, Dec v (F i))
    (hG : ∀ i, Dec v' (G i)) (P Q : Mat) (hK : ∀ i y, K i y = F i y - P * G i y * Q) :
    X.avg K = X.avg F - P * X.avg G * Q := by
  have iF := X.avg_integrable hF
  have iG := X.avg_integrable hG
  have e : (fun y => ∑ i, (X.D y * X.c i) • K i y) = fun y =>
      (∑ i, (X.D y * X.c i) • F i y) - P * (∑ i, (X.D y * X.c i) • G i y) * Q := by
    funext y
    simp only [hK, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
  rw [avg, e, matInt_sub iF (iG.mul P Q), matInt_mul iG]
  rfl

omit [Fintype ι] in
theorem dec_moved (h : |b + e + X.d| ≤ X.b₀) (x z : Pt) (i : ι) :
    Dec (x + z) fun y => X.A i * epC X.m 0 (turn b x + turn e z + X.l y) * X.B i := by
  simpa only [turn_add] using dec_self (X := X) (b := b + e) h (x + z) i

omit [Fintype ι] in
/-- The two values of the counterterm step. -/
theorem step_values (k q : Fin 4 → ℂ) :
    value (word X.m k [.step X.d₁ X.dm q]) = stepValue X.m X.d₁ X.dm q ∧
      moved (word X.m k [.step X.d₁ X.dm q]) = stepValue X.m X.d₁ X.dm (q + k) := by
  constructor <;> simp [word, Factor.letter, Letter.step]

/-- One end on the self-energy or on the external line on its left. -/
theorem leave_eq (h : X.Offsets b e) (x z : Pt) :
    X.selfTotal (fun W => leaveSum (X.legL (turn e z) (turn b x) :: W)) (turn e z) (turn b x) =
      onLast (X.side (turn e z) (turn b x)) (X.selfOne (turn b x))
        (X.selfOne (turn b x + turn e z)) := by
  have hd := h.den x z
  have hl := Letter.ward_left (a := inv X.m (turn b x)) (inverse_epC hd)
    (slashC_eq X.m (turn b x) (turn e z))
  have w (L : List Factor) (hL : ∀ f ∈ L, f.Regular X.m (turn e z)) :
      leaveSum (X.legL (turn e z) (turn b x) :: word X.m (turn e z) L) =
        value (word X.m (turn e z) L) - inv X.m (turn b x) * epC X.m 0 (turn b x + turn e z) *
          moved (word X.m (turn e z) L) := by
    rw [legL, leaveSum_eq (List.forall_mem_cons.mpr ⟨hl, word_hasWard hL⟩), value_cons, moved_cons]
    simp [Letter.left]
  rw [selfTotal, avg_two (fun i => dec_self h.loop x i) (fun i => dec_moved h.both x z i)
    (inv X.m (turn b x) * epC X.m 0 (turn b x + turn e z)) 1 fun i y => by
      rw [w _ (h.self_regular x z y i), value_self, moved_self, mul_one],
    w _ (by simp [Factor.Regular]), (step_values (X := X) _ _).1,
    (step_values (X := X) _ _).2]
  simp only [onLast, side, selfOne, mul_add, mul_one]
  abel

/-- One end on the self-energy or on the external line on its right. -/
theorem enter_eq (h : X.Offsets b e) (x z : Pt) :
    X.selfTotal (fun W => enterSum (W ++ [X.legR (turn e z) (turn b x)])) (turn e z) (turn b x) =
      onFirst (X.side (turn e z) (turn b x)) (X.selfOne (turn b x))
        (X.selfOne (turn b x + turn e z)) := by
  have hd := h.den x z
  have hr := Letter.ward_right (a := inv X.m (turn b x)) (inverse_epC hd)
    (slashC_eq X.m (turn b x) (turn e z))
  have w (L : List Factor) (hL : ∀ f ∈ L, f.Regular X.m (turn e z)) :
      enterSum (word X.m (turn e z) L ++ [X.legR (turn e z) (turn b x)]) =
        value (word X.m (turn e z) L) - moved (word X.m (turn e z) L) *
          (epC X.m 0 (turn b x + turn e z) * inv X.m (turn b x)) := by
    have hw : ∀ l ∈ word X.m (turn e z) L ++ [X.legR (turn e z) (turn b x)], l.HasWard := by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact word_hasWard hL l hl
      · rw [List.mem_singleton.mp hl]; exact hr
    rw [enterSum_eq hw, value_append, moved_append]
    simp [legR, Letter.right]
  rw [selfTotal, avg_two (fun i => dec_self h.loop x i) (fun i => dec_moved h.both x z i) 1
    (epC X.m 0 (turn b x + turn e z) * inv X.m (turn b x)) fun i y => by
      rw [w _ (h.self_regular x z y i), value_self, moved_self, one_mul],
    w _ (by simp [Factor.Regular]), (step_values (X := X) _ _).1,
    (step_values (X := X) _ _).2]
  simp only [onFirst, side, selfOne, add_mul, one_mul]
  abel

/-- The vertex by the number of the other photons. -/
def vertexBy (V Γ : Mat) (n : ℕ) : Mat := if n = 0 then V else Γ

/-- **The vertex graphs after the integration over the other photon** are the graphs of `rows` with
one other photon. -/
theorem vertexGraphs_eq (h' : X.Offsets b' e) (h : X.Offsets b e) (x' x z : Pt) (V : Mat) :
    X.vertexGraphs (turn e z) V (turn b' x') (turn b x) =
      rows (X.side (turn e z) (turn b' x')) (X.side (turn e z) (turn b x))
        (vertexBy V (X.vertexOne V (turn b' x') (turn b x)))
        (vertexBy V (X.vertexOne V (turn b' x' + turn e z) (turn b x + turn e z)))
        (vertexBy 0 (X.vertexZero (turn e z) V (turn b' x') (turn b x))) 1 := by
  have hd := h.den x z
  have hd' := h'.den x' z
  have hl := Letter.ward_left (a := inv X.m (turn b' x')) (inverse_epC hd')
    (slashC_eq X.m (turn b' x') (turn e z))
  have hr := Letter.ward_right (a := inv X.m (turn b x)) (inverse_epC hd)
    (slashC_eq X.m (turn b x) (turn e z))
  have hv := Letter.ward_vertex V
  have key := avg_linear (X := X) (v'' := x')
    (K := fun i y => pairSum (X.legL (turn e z) (turn b' x') :: (word X.m (turn e z)
      (vertexWord (turn b' x') (turn b x) (X.l y) V (X.A i) (X.B i)) ++
        [X.legR (turn e z) (turn b x)])))
    (fun i => dec_vertex h'.loop h.loop x' x V i)
    (G := fun i y => X.A i * epC X.m 0 (turn b' x' + turn e z + X.l y) * V *
      epC X.m 0 (turn b x + turn e z + X.l y) * X.B i)
    (fun i => by
      have t := dec_vertex h'.both h.both (x' + z) (x + z) V i
      simpa only [turn_add] using t)
    (fun i => dec_zero_vertex h'.loop h.loop x' x (turn e z) V i)
    (inv X.m (turn b' x') * epC X.m 0 (turn b' x' + turn e z))
    (epC X.m 0 (turn b x + turn e z) * inv X.m (turn b x)) fun i y => by
      rw [legL, legR, pairs_word (h'.vertex_regular h x' x z y V i) hd' hd, value_vertex,
        moved_vertex, restSum_word (h'.vertex_regular h x' x z y V i)]
  have ct := pairs_word (m := X.m) (k := turn e z) (p' := turn b' x') (p := turn b x)
    (L := [.vertex V]) (by simp [Factor.Regular]) hd' hd
  rw [restSum_word (by simp [Factor.Regular])] at ct
  have v1 : value (word X.m (turn e z) [.vertex V]) = V := by
    simp [word, Factor.letter, Letter.vertex]
  have v2 : moved (word X.m (turn e z) [.vertex V]) = V := by
    simp [word, Factor.letter, Letter.vertex]
  have v3 : zeroSum X.m (turn e z) [.vertex V] = 0 := by simp [zeroSum, Factor.zeroInsertion]
  rw [v1, v2, v3] at ct
  have e1 : leaveSum [X.legL (turn e z) (turn b' x'), .vertex V] =
      onLast (X.side (turn e z) (turn b' x')) V V := by
    rw [leaveSum_eq (by simpa using ⟨hl, hv⟩)]
    simp [legL, Letter.left, Letter.vertex, onLast, side]
  have e2 : enterSum [.vertex V, X.legR (turn e z) (turn b x)] =
      onFirst (X.side (turn e z) (turn b x)) V V := by
    rw [enterSum_eq (by simpa using ⟨hv, hr⟩)]
    simp [legR, Letter.right, Letter.vertex, onFirst, side]
  rw [rows_one _ _ _ _ _ rfl rfl rfl rfl, vertexGraphs, vertexTotal, key, leave_eq h', enter_eq h,
    e1, e2, legL, legR, ct]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
  change _ = onWord _ _ (X.vertexOne V _ _) (X.vertexOne V _ _) (X.vertexZero _ V _ _)
  simp only [onWord, side, vertexOne, vertexZero, mul_add, add_mul, smul_add, smul_sub,
    mul_smul_comm, smul_mul_assoc, smul_zero]
  abel

/-- **The vertex graphs between spinors on the shell**, for any momentum transfer: the vertex
itself, and the insertions at momentum zero. -/
theorem vertexGraphs_shell (h' : X.Offsets b' e) (h : X.Offsets b e) (x' x z : Pt) (V : Mat)
    {w u : Mat} (hw : w * inv X.m (turn b' x') = 0) (hw' : w * X.selfOne (turn b' x') = 0)
    (hu : inv X.m (turn b x) * u = 0) (hu' : X.selfOne (turn b x) * u = 0) :
    w * X.vertexGraphs (turn e z) V (turn b' x') (turn b x) * u =
      w * X.vertexOne V (turn b' x') (turn b x) * u +
        w * X.vertexZero (turn e z) V (turn b' x') (turn b x) * u := by
  have key := rows_shell (X.side (turn e z) (turn b' x')) (X.side (turn e z) (turn b x))
    (vertexBy V (X.vertexOne V (turn b' x') (turn b x)))
    (vertexBy V (X.vertexOne V (turn b' x' + turn e z) (turn b x + turn e z)))
    (vertexBy 0 (X.vertexZero (turn e z) V (turn b' x') (turn b x))) rfl rfl (n := 1) hw
    (fun i hi => by
      interval_cases i
      · exact mul_zero w
      · exact hw') hu (fun i hi => by
      interval_cases i
      · exact zero_mul u
      · exact hu') 0
  rw [← vertexGraphs_eq h' h x' x z V, add_zero, add_zero] at key
  change w * (_ + -X.vertexOne V _ _) * u = w * X.vertexZero _ V _ _ * u at key
  rw [mul_add, add_mul, mul_neg, neg_mul] at key
  rw [← key]
  abel

end Loop₁

/-! ### The insertions at momentum zero are linear -/

/-- The unit vectors. -/
def unit (μ : Fin 4) : Fin 4 → ℂ := Pi.single μ 1

theorem slashC_expand (k : Fin 4 → ℂ) : slashC k = ∑ μ, k μ • slashC (unit μ) := by
  simp only [slashC, unit, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp [Pi.single_apply, mul_comm]

theorem zeroSum_expand (m : ℝ) (k : Fin 4 → ℂ) (L : List Factor) :
    zeroSum m k L = ∑ μ, k μ • zeroSum m (unit μ) L := by
  induction L with
  | nil => simp [zeroSum]
  | cons f L ih =>
    have e : f.zeroInsertion m k = ∑ μ, k μ • f.zeroInsertion m (unit μ) := by
      cases f with
      | line q =>
        simp only [Factor.zeroInsertion]
        rw [slashC_expand k]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      | vertex v => simp [Factor.zeroInsertion]
      | step d₂ dm q =>
        simp only [Factor.zeroInsertion]
        rw [slashC_expand k, Finset.smul_sum]
        exact Finset.sum_congr rfl fun μ _ => smul_comm _ _ _
    simp only [zeroSum]
    rw [e, ih]
    simp only [Finset.mul_sum, Finset.sum_mul, smul_add, Finset.sum_add_distrib, mul_smul_comm,
      smul_mul_assoc]

namespace Loop₁
variable {X : Loop₁ ι} {b b' : ℝ}

theorem avg_sum {κ : Type*} [Fintype κ] {F : κ → ι → Pt → Mat} {v : Pt} (k : κ → ℂ)
    (h : ∀ μ i, Dec v (F μ i)) :
    X.avg (fun i y => ∑ μ, k μ • F μ i y) = ∑ μ, k μ • X.avg (F μ) := by
  refine Matrix.ext fun a c => ?_
  have hi (μ : κ) := X.avg_integrable (h μ) a c
  simp only [avg, matInt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    at hi ⊢
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun μ _ => (hi μ).const_mul (k μ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ => by ring

theorem selfZero_linear (hb : |b + X.d| ≤ X.b₀) (x : Pt) (k : Fin 4 → ℂ) :
    X.selfZero k (turn b x) = ∑ μ, k μ • X.selfZero (unit μ) (turn b x) := by
  simp only [selfZero, zeroSum_expand X.m k]
  rw [avg_sum k fun μ i => dec_zero_self hb x (unit μ) i]
  simp only [smul_add, Finset.sum_add_distrib]

theorem vertexZero_linear (hb' : |b' + X.d| ≤ X.b₀) (hb : |b + X.d| ≤ X.b₀) (x' x : Pt)
    (k : Fin 4 → ℂ) (V : Mat) : X.vertexZero k V (turn b' x') (turn b x) =
      ∑ μ, k μ • X.vertexZero (unit μ) V (turn b' x') (turn b x) := by
  simp only [vertexZero, zeroSum_expand X.m k]
  exact avg_sum k fun μ i => dec_zero_vertex hb' hb x' x (unit μ) V i

/-! ### The one-loop self-energy as a function of the momentum -/

/-- The loop integral of the self-energy is bounded, uniformly in the momentum and in the
offset. -/
theorem avg_self_bound (X : Loop₁ ι) : ∃ C, 0 ≤ C ∧ ∀ b, |b + X.d| ≤ X.b₀ →
    ∀ (x : Pt) (i j : Fin 4),
      ‖X.avg (fun a y => X.A a * epC X.m 0 (turn b x + X.l y) * X.B a) i j‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := epC_decay X.nonneg X.lt
  obtain ⟨K, hK⟩ := X.tame.shifted
  have hK0 : 0 ≤ K := (integral_nonneg fun x => by positivity).trans (hK 0).2
  let G := ∑ a, ‖X.c a‖ * ∑ i, ∑ j, ∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖
  refine ⟨G * C * K, by positivity, fun b hb x i j => ?_⟩
  have pt (y : Pt) :
      ‖(∑ a, (X.D y * X.c a) • (X.A a * epC X.m 0 (turn b x + X.l y) * X.B a)) i j‖ ≤
      G * C * (‖X.D y‖ * (1 + ‖y + x‖)⁻¹) := by
    rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have e (a : ι) : ‖((X.D y * X.c a) • (X.A a * epC X.m 0 (turn b x + X.l y) * X.B a)) i j‖ ≤
        (‖X.c a‖ * ∑ i, ∑ j, ∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖) *
          (C * (‖X.D y‖ * (1 + ‖y + x‖)⁻¹)) := by
      have h1 : ‖(X.A a * epC X.m 0 (turn b x + X.l y) * X.B a) i j‖ ≤
          (∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖) * (C * (1 + ‖y + x‖)⁻¹) := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [norm_mul, norm_mul, l, turn_add, add_comm x y]
        calc _ ≤ ‖X.A a i s‖ * (C * (1 + ‖y + x‖)⁻¹) * ‖X.B a t j‖ := by
              have := h (b + X.d) hb (y + x) s t
              gcongr
          _ = _ := by ring
      have h2 : ∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖ ≤
          ∑ i, ∑ j, ∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖ :=
        (Finset.single_le_sum (f := fun j => ∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖)
          (fun _ _ => by positivity) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖)
            (fun _ _ => by positivity) (Finset.mem_univ i))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul]
      calc _ ≤ ‖X.D y‖ * ‖X.c a‖ * ((∑ i, ∑ j, ∑ s, ∑ t, ‖X.A a i s‖ * ‖X.B a t j‖) *
              (C * (1 + ‖y + x‖)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun a _ => e a).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, mul_assoc]
  refine (norm_integral_le_of_norm_le ((hK x).1.const_mul (G * C)) (.of_forall pt)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hK x).2 (by positivity)

/-- The self-energy grows at most linearly. -/
theorem selfOne_growth (X : Loop₁ ι) : ∃ C, 0 ≤ C ∧ ∀ b, |b| ≤ X.b₀ → |b + X.d| ≤ X.b₀ →
    ∀ (x : Pt) (i j : Fin 4), ‖X.selfOne (turn b x) i j‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨C, hC, h⟩ := X.avg_self_bound
  obtain ⟨C', hC', h'⟩ := numC_turn_le X.m X.b₀
  let G := ‖X.d₁‖ * C' + (‖X.d₁‖ * |X.m| + ‖X.dm * X.m‖)
  refine ⟨C + G, by positivity, fun b hb hb' x i j => ?_⟩
  have hx : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have e : stepValue X.m X.d₁ X.dm (turn b x) =
      X.d₁ • numC X.m (turn b x) - (X.d₁ * X.m + X.dm * X.m) • 1 := by
    rw [stepValue, numC, smul_sub, smul_smul, add_smul]; abel
  have h1 : ‖(1 : Mat) i j‖ ≤ 1 := by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Matrix.one_apply_ne hij]
  have h2 : ‖stepValue X.m X.d₁ X.dm (turn b x) i j‖ ≤ G * (1 + ‖x‖) := by
    rw [e, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 : ‖X.d₁ * X.m + X.dm * X.m‖ ≤ ‖X.d₁‖ * |X.m| + ‖X.dm * X.m‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_real, Real.norm_eq_abs]
    have h4 : 0 ≤ ‖X.d₁‖ * |X.m| + ‖X.dm * X.m‖ := by positivity
    calc _ ≤ ‖X.d₁‖ * (C' * (1 + ‖x‖)) + (‖X.d₁‖ * |X.m| + ‖X.dm * X.m‖) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (h' b hb x i j) (norm_nonneg _))
            (mul_le_mul h3 h1 (norm_nonneg _) h4)
      _ ≤ _ := by simp only [G]; nlinarith [mul_nonneg h4 hx]
  rw [selfOne, Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  nlinarith [h b hb' x i j, mul_nonneg hC hx]

/-- The self-energy is measurable in the longitudinal momentum. -/
theorem selfOne_measurable (hb : |b + X.d| ≤ X.b₀) (i j : Fin 4) :
    AEStronglyMeasurable fun x : Pt => X.selfOne (turn b x) i j := by
  have hs : Continuous fun x : Pt => stepValue X.m X.d₁ X.dm (turn b x) i j := by
    have := fun μ => (continuous_apply μ).comp (continuous_turn b)
    simp only [Function.comp_def] at this
    simp only [stepValue, slashC, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply]
    fun_prop
  refine AEStronglyMeasurable.add ?_ hs.aestronglyMeasurable
  have hc : Continuous fun p : Pt × Pt => epC X.m 0 (turn b p.1 + X.l p.2) := by
    simp only [l, turn_add]
    exact (continuous_epC_turn X.nonneg X.lt hb).comp (continuous_fst.add continuous_snd)
  have hm : AEStronglyMeasurable (fun p : Pt × Pt => (∑ a, (X.D p.2 * X.c a) •
      (X.A a * epC X.m 0 (turn b p.1 + X.l p.2) * X.B a)) i j) (volume.prod volume) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_
    refine ((X.tame.meas.comp_snd).mul_const _).mul ?_
    exact (((continuous_const.matrix_mul hc).matrix_mul
      continuous_const).matrix_elem i j).aestronglyMeasurable
  exact hm.integral_prod_right'

end Loop₁

end QED.FourLoop.SetThree.Ward
end
