/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphInsert

/-!
# The counterterms of IV(b) and IV(c) at fixed regulators

For the integrands, at every `ε ≠ 0`, at all momenta and for each place `v`:

* `raw_currentB`, `raw_currentC`: a vertex counterterm gives `e² d₁` times the graph `plain`;
* `raw_massB`, `raw_massC`: a self-energy counterterm gives `-e² d₂` times `plain`, plus the
  relative mass shift times the graph with a mass insertion, minus `i ε e² d₂` times `scalarB`,
  `scalarC`, which have one scalar denominator more than `plain`;
* `raw_countertermsB`: in IV(b) the graphs `currentB i v` and `massB i v` cancel up to the mass
  insertion and the term with `ε`;
* `raw_countertermsC`: in IV(c) there are three vertices but only two lines, and `e² d₂` times
  `plain` remains.
-/

@[expose] public section

open QED.WickModel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id light realize Ends)
open QED.ChainPilot.Marked (Rule openNode)
open QED.OrderNine QED.TwoLoop
open QED.FourLoop.QuenchedLoop.Rows (unitMass massShift Even)
open Complex

namespace QED.FourLoop.Ring

variable {P : Params} {D : Ct}

/-! ### Sites and momenta -/

theorem siteMat_loopFour (D' : Ct) (f : Fields) {n : ℕ} (e : Fin 3 → Fin n) (i : Fin 6)
    (μ : Id) (d : Fin (n + n) → Id) (k : Momentum) (j : Fin 4) :
    siteMat P D f μ d k (loopFour e i j) = siteMat P D' f μ d k (loopFour e i j) := by
  fin_cases j <;> rfl

theorem siteMat_lineThree (D' : Ct) (f : Fields) {n : ℕ} (e : Fin 3 → Fin n)
    (μ : Id) (d : Fin (n + n) → Id) (k : Momentum) (j : Fin 3) :
    siteMat P D f μ d k (lineThree e j) = siteMat P D' f μ d k (lineThree e j) := by
  fin_cases j <;> rfl

theorem siteMat_current (f : Fields) {b : ℕ} (a : Option (Fin b)) (μ : Id) (d : Fin b → Id)
    (k : Momentum) : siteMat P D f μ d k (.current a) =
      ((P.e ^ 2 * D.d₁ f 0 : ℝ) : ℂ) • siteMat P D f μ d k (.gauge a) := by
  ext i j
  simp only [siteMat, openNode, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem siteMat_withCurrent_loop (f : Fields) (i : Fin 6) (μ : Id) (d : Fin 6 → Id)
    (k : Fin 4 → Momentum) (v : Fin 4) :
    (fun j => siteMat P D f μ d (k j) (withCurrent (loopFour id i) v j)) =
      Function.update (fun j => siteMat P D f μ d (k j) (loopFour id i j)) v
        (((P.e ^ 2 * D.d₁ f 0 : ℝ) : ℂ) • siteMat P D f μ d (k v) (loopFour id i v)) := by
  funext j
  by_cases h : j = v
  · subst h
    rw [Function.update_self, withCurrent, ite_eq_left rfl]
    fin_cases j <;> exact siteMat_current ..
  · rw [Function.update_of_ne h, withCurrent, ite_eq_right h]

theorem siteMat_withCurrent_line (f : Fields) (μ : Id) (d : Fin 6 → Id)
    (k : Fin 3 → Momentum) (v : Fin 3) :
    (fun j => siteMat P D f μ d (k j) (withCurrent (lineThree id) v j)) =
      Function.update (fun j => siteMat P D f μ d (k j) (lineThree id j)) v
        (((P.e ^ 2 * D.d₁ f 0 : ℝ) : ℂ) • siteMat P D f μ d (k v) (lineThree id v)) := by
  funext j
  by_cases h : j = v
  · subst h
    rw [Function.update_self, withCurrent, ite_eq_left rfl]
    fin_cases j <;> exact siteMat_current ..
  · rw [Function.update_of_ne h, withCurrent, ite_eq_right h]

theorem ring_currentB : ∀ i v, (currentB i v).ring = (plain i).ring := by decide +kernel

theorem ring_massB : ∀ i v, (massB i v).ring =
    Fin.insertNth (α := fun _ => Mixed.Linear 3) v.succ ((plain i).ring v) (plain i).ring := by
  decide +kernel

theorem electron_currentC : ∀ i v, (currentC i v).electron = (plain i).electron := by
  decide +kernel

theorem electron_massC : ∀ i v, (massC i v).electron =
    Fin.insertNth (α := fun _ => Mixed.Linear 3) v.succ ((plain i).electron v)
      (plain i).electron := by decide +kernel

theorem insertNth_map {n : ℕ} {α β : Type} (F : α → β) (v : Fin (n + 1)) (a : α)
    (x : Fin n → α) :
    (fun j => F ((Fin.insertNth (α := fun _ => α) v a x : Fin (n + 1) → α) j)) =
      Fin.insertNth (α := fun _ => β) v (F a) fun j => F (x j) := by
  funext j
  refine Fin.succAboveCases v ?_ (fun j => ?_) j
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem insertNth_map₂ {n : ℕ} {α β γ : Type} (F : α → β → γ) (v : Fin (n + 1)) (a : α) (b : β)
    (x : Fin n → α) (y : Fin n → β) :
    (fun j => F ((Fin.insertNth (α := fun _ => α) v a x : Fin (n + 1) → α) j)
        ((Fin.insertNth (α := fun _ => β) v b y : Fin (n + 1) → β) j)) =
      Fin.insertNth (α := fun _ => γ) v (F a b) fun j => F (x j) (y j) := by
  funext j
  refine Fin.succAboveCases v ?_ (fun j => ?_) j
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]

theorem cons_insertNth {α : Type} (v : Fin 2) (a : α) (x : Fin 2 → α) :
    (Fin.cons a (Fin.insertNth (α := fun _ => α) v.succ (x v) x : Fin 3 → α) : Fin 4 → α) =
      Fin.insertNth (α := fun _ => α) v.castSucc.succ (x v) (Fin.cons a x : Fin 3 → α) := by
  fin_cases v <;> funext j <;> fin_cases j <;> rfl

/-! ### The integrand of a graph as a sum over the indices of the photons -/

/-- The propagators of the loop of four lines, for the flavour `f`. -/
noncomputable def ringProps (P : Params) (i : Fin 6) (p' p : Momentum) (ℓ : Fin 3 → Momentum)
    (f : Fields) (j : Fin 4) : Mat :=
  propMat ((flavors P).mass f) P.ε (realize p' p ℓ ((plain i).ring j))

/-- The vertices of the loop of four lines. -/
noncomputable def ringSites (P : Params) (D : Ct) (i : Fin 6) (p' p : Momentum)
    (ℓ : Fin 3 → Momentum) (μ : Id) (d : Fin 6 → Id) (f : Fields) (j : Fin 4) : Mat :=
  siteMat P D f μ d (realize p' p ℓ ((plain i).ring j)) (loopFour id i j)

/-- The propagators of the open line of `plain`. -/
noncomputable def openProps (P : Params) (i : Fin 6) (p' p : Momentum) (ℓ : Fin 3 → Momentum)
    (j : Fin 2) : Mat := propMat P.m P.ε (realize p' p ℓ ((plain i).electron j))

/-- The vertices of the open line of `plain`. -/
noncomputable def openSites (P : Params) (D : Ct) (i : Fin 6) (p' p : Momentum)
    (ℓ : Fin 3 → Momentum) (μ : Id) (d : Fin 6 → Id) (j : Fin 3) : Mat :=
  siteMat P D (.inl 0) μ d (incoming (plain i) p' p ℓ j) (lineThree id j)

/-- The sum over the indices of the photons, for an open line `X` and a loop `Y f` of each
flavour. -/
noncomputable def threePhotons (P : Params) (p' p : Momentum) (ℓ : Fin 3 → Momentum)
    (X : (Fin 6 → Id) → ℂ) (Y : (Fin 6 → Id) → Fields → ℂ) : ℂ :=
  Mixed.norm 3 * ∑ d : Fin 6 → Id, X d * (-∑ f, ((flavors P).coeff f : ℂ) * Y d f) *
    ∏ j : Fin 3, light P (realize p' p ℓ (threeMomenta j)) (d (j.castAdd 3)) (d (j.natAdd 3))

theorem threePhotons_loop {p' p : Momentum} {ℓ : Fin 3 → Momentum} {X : (Fin 6 → Id) → ℂ}
    {Y Y₁ Y₂ Y₃ : (Fin 6 → Id) → Fields → ℂ} {x y z : ℂ}
    (h : ∀ d f, Y d f = x * Y₁ d f + y * Y₂ d f + z * Y₃ d f) :
    threePhotons P p' p ℓ X Y = x * threePhotons P p' p ℓ X Y₁ + y * threePhotons P p' p ℓ X Y₂ +
      z * threePhotons P p' p ℓ X Y₃ := by
  simp only [threePhotons, h, mul_add, Finset.sum_add_distrib, neg_add, add_mul, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  congr 1
  · congr 1
    all_goals
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
      ring
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
    ring

theorem threePhotons_open {p' p : Momentum} {ℓ : Fin 3 → Momentum}
    {X X₁ X₂ X₃ : (Fin 6 → Id) → ℂ} {Y : (Fin 6 → Id) → Fields → ℂ} {x y z : ℂ}
    (h : ∀ d, X d = x * X₁ d + y * X₂ d + z * X₃ d) :
    threePhotons P p' p ℓ X Y = x * threePhotons P p' p ℓ X₁ Y + y * threePhotons P p' p ℓ X₂ Y +
      z * threePhotons P p' p ℓ X₃ Y := by
  simp only [threePhotons, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem threePhotons_congr {p' p : Momentum} {ℓ : Fin 3 → Momentum} {X X' : (Fin 6 → Id) → ℂ}
    {Y Y' : (Fin 6 → Id) → Fields → ℂ} (h : ∀ d, X d = X' d) (h' : ∀ d f, Y d f = Y' d f) :
    threePhotons P p' p ℓ X Y = threePhotons P p' p ℓ X' Y' := by
  simp only [threePhotons, h, h']

theorem threePhotons_smul_loop {p' p : Momentum} {ℓ : Fin 3 → Momentum} {X : (Fin 6 → Id) → ℂ}
    {Y Y₁ : (Fin 6 → Id) → Fields → ℂ} {x : ℂ} (h : ∀ d f, Y d f = x * Y₁ d f) :
    threePhotons P p' p ℓ X Y = x * threePhotons P p' p ℓ X Y₁ := by
  rw [threePhotons_loop (Y₁ := Y₁) (Y₂ := Y₁) (Y₃ := Y₁) (x := x) (y := 0) (z := 0)
    fun d f => by rw [h]; ring]
  ring

theorem threePhotons_smul_open {p' p : Momentum} {ℓ : Fin 3 → Momentum}
    {X X₁ : (Fin 6 → Id) → ℂ} {Y : (Fin 6 → Id) → Fields → ℂ} {x : ℂ} (h : ∀ d, X d = x * X₁ d) :
    threePhotons P p' p ℓ X Y = x * threePhotons P p' p ℓ X₁ Y := by
  rw [threePhotons_open (X₁ := X₁) (X₂ := X₁) (X₃ := X₁) (x := x) (y := 0) (z := 0)
    fun d => by rw [h]; ring]
  ring

/-- A graph with the open line of `plain` and any loop, whose lines have the rows `r`. -/
theorem raw_loop {c : ℕ} (loop : Fin (c + 1) → Rule (3 + 3)) (r : Fin (c + 1) → Mixed.Linear 3)
    (hr : (wordHost (lineThree id) loop (.inr 0) threeMomenta 2).ring = r) (i : Fin 6)
    (p' p : Momentum) (α β μ : Id) (ℓ : Fin 3 → Momentum) :
    raw P D (wordHost (lineThree id) loop (.inr 0) threeMomenta 2) p' p (α, β, μ) ℓ =
      threePhotons P p' p ℓ
        (fun d => lineProd 2 (openSites P D i p' p ℓ μ d) (openProps P i p' p ℓ) α β)
        fun d f => (ringProd (fun j => siteMat P D f μ d (realize p' p ℓ (r j)) (loop j))
          fun j => propMat ((flavors P).mass f) P.ε (realize p' p ℓ (r j))).trace := by
  subst hr
  exact raw_wordHost ..

/-- A graph with the loop of `plain i` and any open line, whose lines have the rows `r`. -/
theorem raw_line {m : ℕ} (line : Fin (m + 1) → Rule (3 + 3)) (r : Fin m → Mixed.Linear 3)
    (i : Fin 6) (hr : (wordHost line (loopFour id i) (.inr 0) threeMomenta 2).electron = r)
    (p' p : Momentum) (α β μ : Id) (ℓ : Fin 3 → Momentum) :
    raw P D (wordHost line (loopFour id i) (.inr 0) threeMomenta 2) p' p (α, β, μ) ℓ =
      threePhotons P p' p ℓ
        (fun d => lineProd m (fun j => siteMat P D (.inl 0) μ d
          ((Fin.cons p fun j => realize p' p ℓ (r j) : Fin (m + 1) → Momentum) j) (line j))
          (fun j => propMat P.m P.ε (realize p' p ℓ (r j))) α β)
        fun d f => (ringProd (ringSites P D i p' p ℓ μ d f) (ringProps P i p' p ℓ f)).trace := by
  subst hr
  exact raw_wordHost ..

theorem raw_plain_photons (i : Fin 6) (p' p : Momentum) (α β μ : Id) (ℓ : Fin 3 → Momentum) :
    raw P D (plain i) p' p (α, β, μ) ℓ = threePhotons P p' p ℓ
      (fun d => lineProd 2 (openSites P D i p' p ℓ μ d) (openProps P i p' p ℓ) α β)
      fun d f => (ringProd (ringSites P D i p' p ℓ μ d f) (ringProps P i p' p ℓ f)).trace :=
  raw_loop _ _ rfl i ..

theorem openSites_eq (D' : Ct) (i : Fin 6) (p' p : Momentum) (ℓ : Fin 3 → Momentum) (μ : Id) :
    openSites P D' i p' p ℓ μ = openSites P D i p' p ℓ μ := by
  funext d j
  exact siteMat_lineThree (P := P) (D := D') (n := 3) D (.inl 0) id μ d _ j

theorem ringSites_eq (D' : Ct) (i : Fin 6) (p' p : Momentum) (ℓ : Fin 3 → Momentum) (μ : Id)
    (d : Fin 6 → Id) (f : Fields) :
    ringSites P D' i p' p ℓ μ d f = ringSites P D i p' p ℓ μ d f := by
  funext j
  exact siteMat_loopFour (P := P) (D := D') (n := 3) D f id i μ d _ j

/-- The graph `plain i` with one scalar denominator more, that of the line `v` of the loop. The
factor `(k² + M_f² - i ε)⁻¹`, with the momentum `k` of the line `v` and the mass `M_f` of the
flavour, is inside the sum over the flavours. -/
noncomputable def scalarB (P : Params) (D : Ct) (i : Fin 6) (v : Fin 4) (p' p : Momentum)
    (t : Ends) (ℓ : Fin 3 → Momentum) : ℂ :=
  threePhotons P p' p ℓ
    (fun d => lineProd 2 (openSites P D i p' p ℓ t.2.2 d) (openProps P i p' p ℓ) t.1 t.2.1)
    fun d f => (feyn ((flavors P).mass f) P.ε (realize p' p ℓ ((plain i).ring v)))⁻¹ *
      (ringProd (ringSites P D i p' p ℓ t.2.2 d f) (ringProps P i p' p ℓ f)).trace

/-- The graph `plain i` with one scalar denominator more, that of the line `v` of the open
electron. -/
noncomputable def scalarC (P : Params) (D : Ct) (i : Fin 6) (v : Fin 2) (p' p : Momentum)
    (t : Ends) (ℓ : Fin 3 → Momentum) : ℂ :=
  (feyn P.m P.ε (realize p' p ℓ ((plain i).electron v)))⁻¹ * raw P D (plain i) p' p t ℓ

/-! ### IV(b) -/

/-- **A vertex counterterm on the loop.** -/
theorem raw_currentB (h₁ : ∀ f, D.d₁ f 0 = D.d₁ (.inl 0) 0) (i : Fin 6) (v : Fin 4)
    (p' p : Momentum) (t : Ends) (ℓ : Fin 3 → Momentum) :
    raw P D (currentB i v) p' p t ℓ =
      ((P.e ^ 2 * D.d₁ (.inl 0) 0 : ℝ) : ℂ) * raw P D (plain i) p' p t ℓ := by
  obtain ⟨α, β, μ⟩ := t
  rw [raw_plain_photons]
  refine (raw_loop (withCurrent (loopFour id i) v) (plain i).ring (ring_currentB i v) i ..).trans
    (threePhotons_smul_loop fun d f => ?_)
  rw [siteMat_withCurrent_loop, ring_scale, Matrix.trace_smul, h₁ f, smul_eq_mul]
  rfl

/-- **A self-energy counterterm on the loop.** -/
theorem raw_massB (hε : P.ε ≠ 0) (hD : Even D) (i : Fin 6) (v : Fin 4) (p' p : Momentum)
    (t : Ends) (ℓ : Fin 3 → Momentum) :
    raw P D (massB i v) p' p t ℓ =
      -((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * raw P D (plain i) p' p t ℓ +
        massShift D * raw P unitMass (massB i v) p' p t ℓ +
        -(I * P.ε * ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ)) * scalarB P D i v p' p t ℓ := by
  obtain ⟨α, β, μ⟩ := t
  have hw (D : Ct) : raw P D (massB i v) p' p (α, β, μ) ℓ = threePhotons P p' p ℓ
      (fun d => lineProd 2 (openSites P D i p' p ℓ μ d) (openProps P i p' p ℓ) α β)
      fun d f => (ringProd
        (Fin.insertNth (α := fun _ => Mat) v.succ
          (siteMat P D f μ d (realize p' p ℓ ((plain i).ring v)) .kinetic)
          (ringSites P D i p' p ℓ μ d f))
        (Fin.insertNth (α := fun _ => Mat) v.succ (ringProps P i p' p ℓ f v)
          (ringProps P i p' p ℓ f))).trace := by
    refine (raw_loop (withMass (loopFour id i) v) _ (ring_massB i v) i ..).trans
      (threePhotons_congr (fun _ => rfl) fun d f => ?_)
    refine congrArg Matrix.trace (congrArg₂ ringProd ?_ ?_)
    · exact insertNth_map₂ (fun k x => siteMat P D f μ d (realize p' p ℓ k) x) v.succ ..
    · exact insertNth_map (fun k => propMat ((flavors P).mass f) P.ε (realize p' p ℓ k)) v.succ ..
  rw [hw D, hw unitMass, raw_plain_photons, scalarB]
  simp only [openSites_eq (D := D) unitMass, ringSites_eq (D := D) unitMass]
  refine threePhotons_loop fun d f => ?_
  rw [ring_insert _ _ _ _ v (kinetic_mul_prop P D f μ d hε _), Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, (hD f).1, (hD f).2, smul_eq_mul, smul_eq_mul]
  change _ * _ + massShift D * _ = _
  ring

/-- **The counterterms of IV(b) at each place of the loop.** With `d₁ = d₂` the vertex counterterm
at the site `v` cancels the first part of the self-energy counterterm on the line `v`. Both
hypotheses on `D` follow from `lower P D`, see `countertermsB` in `GraphLaw`. -/
theorem raw_countertermsB (hε : P.ε ≠ 0) (h₁ : ∀ f, D.d₁ f 0 = D.d₂ f 0) (hD : Even D) (i : Fin 6)
    (v : Fin 4) (p' p : Momentum) (t : Ends) (ℓ : Fin 3 → Momentum) :
    raw P D (currentB i v) p' p t ℓ + raw P D (massB i v) p' p t ℓ =
      massShift D * raw P unitMass (massB i v) p' p t ℓ -
        I * P.ε * ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * scalarB P D i v p' p t ℓ := by
  rw [raw_currentB (fun f => by rw [h₁, h₁, (hD f).1]), raw_massB hε hD, h₁]
  ring

/-! ### IV(c) -/

/-- **A vertex counterterm on the open line.** -/
theorem raw_currentC (i : Fin 6) (v : Fin 3) (p' p : Momentum) (t : Ends)
    (ℓ : Fin 3 → Momentum) : raw P D (currentC i v) p' p t ℓ =
      ((P.e ^ 2 * D.d₁ (.inl 0) 0 : ℝ) : ℂ) * raw P D (plain i) p' p t ℓ := by
  obtain ⟨α, β, μ⟩ := t
  rw [raw_plain_photons]
  refine (raw_line (withCurrent (lineThree id) v) (plain i).electron i
    (electron_currentC i v) ..).trans (threePhotons_smul_open fun d => ?_)
  rw [siteMat_withCurrent_line, line_scale, Matrix.smul_apply, smul_eq_mul]
  rfl

/-- **A self-energy counterterm on the open line.** -/
theorem raw_massC (hε : P.ε ≠ 0) (i : Fin 6) (v : Fin 2) (p' p : Momentum)
    (t : Ends) (ℓ : Fin 3 → Momentum) :
    raw P D (massC i v) p' p t ℓ =
      -((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * raw P D (plain i) p' p t ℓ +
        massShift D * raw P unitMass (massC i v) p' p t ℓ +
        -(I * P.ε * ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ)) * scalarC P D i v p' p t ℓ := by
  obtain ⟨α, β, μ⟩ := t
  have hw (D : Ct) : raw P D (massC i v) p' p (α, β, μ) ℓ = threePhotons P p' p ℓ
      (fun d => lineProd 3
        (Fin.insertNth (α := fun _ => Mat) v.castSucc.succ
          (siteMat P D (.inl 0) μ d (realize p' p ℓ ((plain i).electron v)) .kinetic)
          (openSites P D i p' p ℓ μ d))
        (Fin.insertNth (α := fun _ => Mat) v.succ (openProps P i p' p ℓ v)
          (openProps P i p' p ℓ)) α β)
      fun d f => (ringProd (ringSites P D i p' p ℓ μ d f) (ringProps P i p' p ℓ f)).trace := by
    have e : (Fin.cons p fun j => realize p' p ℓ ((Fin.insertNth (α := fun _ => Mixed.Linear 3)
        v.succ ((plain i).electron v) (plain i).electron : Fin 3 → Mixed.Linear 3) j) :
        Fin 4 → Momentum) = Fin.insertNth (α := fun _ => Momentum) v.castSucc.succ
          (realize p' p ℓ ((plain i).electron v)) (incoming (plain i) p' p ℓ) := by
      rw [insertNth_map (realize p' p ℓ)]
      exact cons_insertNth v p fun j => realize p' p ℓ ((plain i).electron j)
    refine (raw_line (withMass (lineThree id) v.castSucc) _ i (electron_massC i v) ..).trans
      (threePhotons_congr (fun d => ?_) fun _ _ => rfl)
    refine congrFun (congrFun (congrArg₂ (lineProd 3) ?_ ?_) α) β
    · refine (congrArg (fun k : Fin 4 → Momentum => fun j =>
        siteMat P D (.inl 0) μ d (k j) (withMass (lineThree id) v.castSucc j)) e).trans ?_
      exact insertNth_map₂ (fun k x => siteMat P D (.inl 0) μ d k x) v.castSucc.succ ..
    · exact insertNth_map (fun k => propMat P.m P.ε (realize p' p ℓ k)) v.succ ..
  have hc : scalarC P D i v p' p (α, β, μ) ℓ = threePhotons P p' p ℓ
      (fun d => (feyn P.m P.ε (realize p' p ℓ ((plain i).electron v)))⁻¹ *
        lineProd 2 (openSites P D i p' p ℓ μ d) (openProps P i p' p ℓ) α β)
      fun d f => (ringProd (ringSites P D i p' p ℓ μ d f) (ringProps P i p' p ℓ f)).trace := by
    rw [scalarC, raw_plain_photons]
    exact (threePhotons_smul_open fun _ => rfl).symm
  rw [hw D, hw unitMass, raw_plain_photons, hc]
  simp only [openSites_eq (D := D) unitMass, ringSites_eq (D := D) unitMass]
  refine threePhotons_open fun d => ?_
  have h := kinetic_mul_prop P D (.inl 0) μ d hε (realize p' p ℓ ((plain i).electron v))
  rw [line_insert _ _ _ _ v h, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  change _ * (1 + _ * (feyn P.m _ _)⁻¹) * _ + massShift D * _ = _
  ring

/-- **The counterterms of IV(c).** The open line has three vertices and two internal lines, so with
`d₁ = d₂` one term `e² d₂` times the graph without counterterm remains. -/
theorem raw_countertermsC (hε : P.ε ≠ 0) (h₁ : D.d₁ (.inl 0) 0 = D.d₂ (.inl 0) 0) (i : Fin 6)
    (p' p : Momentum) (t : Ends) (ℓ : Fin 3 → Momentum) :
    ∑ v, raw P D (currentC i v) p' p t ℓ + ∑ v, raw P D (massC i v) p' p t ℓ =
      ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * raw P D (plain i) p' p t ℓ +
        massShift D * ∑ v, raw P unitMass (massC i v) p' p t ℓ -
        I * P.ε * ((P.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ) * ∑ v, scalarC P D i v p' p t ℓ := by
  have h (v) := raw_massC (D := D) hε i v p' p t ℓ
  simp only [raw_currentC, h, h₁, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  generalize raw P D (plain i) p' p t ℓ = x
  generalize ∑ v, raw P unitMass (massC i v) p' p t ℓ = y
  generalize ∑ v, scalarC P D i v p' p t ℓ = z
  ring

end QED.FourLoop.Ring

end
