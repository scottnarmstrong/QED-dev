/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumPathEndTest
public import QED.FourLoop.SetOneC.NumPathSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The last panel: the two integrals up to `x = 1`

The system of `NumPathSystem` for the functions `secondFun` is written in the variable `t = 1 - x`
(`endSystem` is the finite test for the lists of coefficients). With `end_panel` this gives the
integrals `partInt polRow 1` and `partInt polPi 1`, with an explicit error, from approximate values
of the functions at `x = 1 - b`.
-/

@[expose] public section

open MeasureTheory Set Real Finset

namespace QED.FourLoop.DressedLoop.Num.PathEnd

open QED.Quadrature.Residual QED.Quadrature.ListPoly QED.TwoLoop.UnitVPLink
  QED.FourLoop.DressedLoop.Num.Path

noncomputable section

/-! ### The change of variable -/

/-- The coefficients of `(1 - t) l - p`, without the first one. -/
def flipTail (p : ℤ) : List ℤ → List ℤ
  | [] => [-p]
  | c :: l => (c - p) :: flipTail c l

/-- The coefficients of `c + (1 - t) l`. -/
def flipStep (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: l => (c + a) :: flipTail a l

/-- The coefficients of `l (1 - t)`. -/
def flip : List ℤ → List ℤ
  | [] => []
  | c :: l => flipStep c (flip l)

theorem lval_flipTail (t : ℝ) : ∀ (p : ℤ) (l : List ℤ),
    lval (flipTail p l) t = (1 - t) * lval l t - p
  | p, [] => by simp [flipTail]
  | p, c :: l => by
    rw [flipTail, lval_cons, lval_cons, lval_flipTail t c l]
    push_cast
    ring

theorem lval_flipStep (t : ℝ) (c : ℤ) : ∀ l : List ℤ,
    lval (flipStep c l) t = c + (1 - t) * lval l t
  | [] => by simp [flipStep]
  | a :: l => by
    rw [flipStep, lval_cons, lval_cons, lval_flipTail t a l]
    push_cast
    ring

theorem lval_flip (t : ℝ) : ∀ l : List ℤ, lval (flip l) t = ev l (1 - t)
  | [] => rfl
  | c :: l => by rw [flip, lval_flipStep, lval_flip t l, ev_cons]

/-- All coefficients are zero. -/
def allZero : List ℤ → Bool
  | [] => true
  | c :: l => decide (c = 0) && allZero l

theorem lval_allZero (t : ℝ) : ∀ {l : List ℤ}, allZero l = true → lval l t = 0
  | [], _ => rfl
  | c :: l, h => by
    rw [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [lval_cons, h.1, lval_allZero t h.2, Int.cast_zero, mul_zero, zero_add]

/-- The lists `0 :: d₁` and `G` are the system of the functions `secondFun` in `t = 1 - x`. -/
def endSystem (d₁ : List ℤ) (G : List (List (List ℤ))) : Bool :=
  allZero (lin 1 (-1) (flip secondDen) (0 :: d₁)) &&
    (List.range 20).all fun i => (List.range 20).all fun j =>
      allZero (lin 1 1 (flip (entry secondNum i j)) (entry G i j))

theorem endSystem_sound {d₁ : List ℤ} {G : List (List (List ℤ))} (h : endSystem d₁ G = true)
    (t : ℝ) {i j : ℕ} (hi : i < 20) (hj : j < 20) :
    lval (entry G i j) t / lval (0 :: d₁) t =
      -(ev ((secondNum.getD i []).getD j []) (1 - t) / ev secondDen (1 - t)) := by
  rw [endSystem, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := lval_allZero t h.1
  have h2 := lval_allZero t
    (List.all_eq_true.mp (h.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  rw [lval_lin, lval_flip] at h1 h2
  have e1 : lval (0 :: d₁) t = ev secondDen (1 - t) := by push_cast at h1; linarith
  have e2 : lval (entry G i j) t = -ev ((secondNum.getD i []).getD j []) (1 - t) := by
    simp only [entry] at h2 ⊢
    push_cast at h2
    linarith
  rw [e1, e2, neg_div]

/-- The functions of the second form in the variable `t = 1 - x`. -/
def endFun (n : ℕ) (t : ℝ) (i : Fin n) : ℝ :=
  (secondVals (1 - t) (outer (photonVar (1 - t))) (partInt polRow (1 - t))
    (partInt polPi (1 - t))).getD i 0

theorem hasDerivAt_endFun {n : ℕ} (hn : n = 20) (hS : SystemStatement) {d₁ : List ℤ}
    {G : List (List (List ℤ))} (h : endSystem d₁ G = true) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (endFun n) (fun i => ∑ j, gmat (0 :: d₁) G t i j * endFun n t j) t := by
  subst hn
  have hx : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := (hasDerivAt_secondFun hS hx).scomp t ((hasDerivAt_id t).const_sub 1)
  refine h1.congr_deriv ?_
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [neg_one_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := endSystem_sound h t i.2 j.2
  rw [entry] at this
  rw [gmat, this, neg_mul]
  rfl

/-! ### The integrals -/

/-- The value of an integral at `x = 1`, from the integral of the derivative in `t`. -/
theorem partInt_one (hS : SystemStatement) {i : ℕ} {G : ℝ → (Fin 15 → ℝ) → ℝ}
    (hG : ∀ {x k d : ℝ}, At secondDen x k d → ∀ y : Fin 15 → ℝ,
      (1 - x) * G k y = dot (secondNum.getD i []) (secondVals x y 0 0) x / ev secondDen x)
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {F : ℝ → ℝ}
    (hF : ∀ t ∈ Ioo (0 : ℝ) 1, F t = -(t * G (photonVar (1 - t)) (outer (photonVar (1 - t)))))
    (hi : IntegrableOn F (Set.Ioc 0 b)) :
    IntervalIntegrable (fun x => (1 - x) * G (photonVar x) (outer (photonVar x))) volume (1 / 2) 1 ∧
      partInt G 1 = partInt G (1 - b) - ∫ t in Set.Ioc 0 b, F t := by
  set f : ℝ → ℝ := fun x => (1 - x) * G (photonVar x) (outer (photonVar x)) with hf
  have hc : ContinuousOn f (Ioo 0 1) :=
    fun t ht => (continuousAt_integrand hS ht i G hG).continuousWithinAt
  have h1 : IntervalIntegrable f volume (1 / 2) (1 - b) :=
    (hc.mono (ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩)).intervalIntegrable
  have e : ∀ t ∈ Set.Ioc 0 b, F t = -f (1 - t) := fun t ht => by
    rw [hF t ⟨ht.1, ht.2.trans_lt hb1⟩, hf]
    simp only [sub_sub_cancel]
  have h2 : IntervalIntegrable (fun t => f (1 - t)) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact (hi.neg).congr_fun (fun t ht => by rw [Pi.neg_apply, e t ht, neg_neg])
      measurableSet_Ioc
  have h3 : IntervalIntegrable f volume (1 - b) 1 := by
    have := (h2.comp_sub_left 1).symm
    simpa only [sub_sub_cancel, sub_zero] using this
  have h4 : ∫ t in Set.Ioc 0 b, F t = -∫ x in (1 - b)..1, f x := by
    rw [setIntegral_congr_fun measurableSet_Ioc e, integral_neg,
      ← intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_comp_sub_left f 1,
      sub_zero]
  refine ⟨h1.trans h3, ?_⟩
  rw [h4, partInt, partInt, ← intervalIntegral.integral_add_adjacent_intervals h1 h3]
  ring

/-- **The two integrals up to `x = 1`.** The numbers and lists are the data of the last panel
`[1 - b, 1)`, `b = 2 H s / m`, all hypotheses except the first and the last are finite tests, and
`he` bounds the error of the approximate values of the functions at `x = 1 - b`. The results are the
constant coefficients of the levels `0` of the two integrals. The first hypothesis is
`SystemStatement`, proved as `Outer.systemStatement` in NumOuterSystem.lean. -/
theorem integrals_one {b a wd n p g δ δ' x y dn dd s : ℕ} {H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Row} {w : List ℕ} {d₁ : List ℤ} {G : List (List (List ℤ))} {e : ℝ}
    (hS : SystemStatement)
    (h : endSystem d₁ G = true) (hw : w.length = 20) (hb : 2 * H * s < m)
    (h0 : 0 < m ∧ 0 < y ∧ 0 < δ ∧ 0 < δ' ∧ 0 < s ∧ 0 < g ∧ 0 < dd ∧ 0 < H ∧ 0 < first d₁ ∧
      P.length = 4 * w.length ∧ noInh R = true)
    (h1 : rows b a wd 1 n D P P R = true)
    (h2 : matchAll b g 0 (2 * H * s) m D R (0 :: d₁) (levels 4 w.length d₁ G) = true)
    (h3 : rateAll 0 H m δ x y w (regDen d₁) (regNum w.length d₁ G) s = true)
    (h4 : lower b 1 δ' D = true)
    (h5 : errAll (n * m * dd) (dn * (2 ^ p * (2 * H.toNat * s * δ'))) R (levelWeights 4 w) = true)
    (h6 : ∀ i : Fin w.length, 2 * ∑ j : Fin w.length, |first (entry G i j)| * (w.getD j 0 : ℤ) ≤
      (first d₁ + 2 * first (entry G i i) + 2 * |first (entry G i i)|) * (w.getD i 0 : ℤ))
    (h7 : ∀ i : Fin w.length, (i : ℕ) = 15 ∨ (i : ℕ) = 16 →
      (∀ j : Fin w.length, first (entry G i j) = 0) ∧
        ∀ k ∈ Finset.range 4, k ≠ 0 → (P.getD (i + w.length * k) nil).len = 0 ∨
          coef a (P.getD (i + w.length * k) nil) 0 = 0)
    (he : ∀ i : Fin 20, |secondFun (1 - 2 * H * s / m) i - val a p (P.getD i nil) 1| ≤
      (w.getD i 0 : ℝ) * e) :
    let E : ℝ := e + (x / y * (exp (x / y * (2 * H * s / m)) *
      (e + 59 * (dn / dd) * (2 * H * s / m))) + 59 * (dn / dd)) * (2 * (2 * H * s / m))
    (IntervalIntegrable (fun x => (1 - x) * polRow (photonVar x) (outer (photonVar x)))
        volume (1 / 2) 1 ∧
      |partInt polRow 1 - val a p (P.getD 15 nil) 0| ≤ (w.getD 15 0 : ℝ) * E) ∧
    IntervalIntegrable (fun x => (1 - x) * polPi (photonVar x) (outer (photonVar x)))
        volume (1 / 2) 1 ∧
      |partInt polPi 1 - val a p (P.getD 16 nil) 0| ≤ (w.getD 16 0 : ℝ) * E := by
  intro E
  have hm' : (0 : ℝ) < m := by exact_mod_cast h0.1
  have hH' : (0 : ℝ) < H := by exact_mod_cast h0.2.2.2.2.2.2.2.1
  have hs' : (0 : ℝ) < s := by exact_mod_cast h0.2.2.2.2.1
  have hr0 : (0 : ℝ) < 2 * H * s / m := by positivity
  have hr1 : (2 * H * s / m : ℝ) < 1 := by
    rw [div_lt_one hm']
    exact_mod_cast hb
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (endFun w.length)
      (fun i => ∑ j, gmat (0 :: d₁) G t i j * endFun w.length t j) t :=
    fun t ht => hasDerivAt_endFun hw hS h ht
  have main := fun (i : Fin w.length) (hi : (i : ℕ) = 15 ∨ (i : ℕ) = 16) =>
    end_panel (p := p) (Y := endFun w.length) (e := e)
      (fun t ht => (hd t ⟨ht.1, ht.2.trans_lt hr1⟩).hasDerivWithinAt) h0 h1 h2 h3 h4 h5 h6
      (fun i => he ⟨i, hw ▸ i.2⟩) i (h7 i hi).1 (h7 i hi).2
  have h15 : 15 < w.length := by omega
  have h16 : 16 < w.length := by omega
  constructor
  · obtain ⟨hI, hB⟩ := main ⟨15, h15⟩ (Or.inl rfl)
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ j, gmat (0 :: d₁) G t (⟨15, h15⟩ : Fin w.length) j *
        endFun w.length t j =
          -(t * polRow (photonVar (1 - t)) (outer (photonVar (1 - t)))) := fun t ht => by
      have hx : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have f1 := hasDerivAt_pi.mp (hd t ht) ⟨15, h15⟩
      have f2 := (hasDerivAt_integral hS hx 15 polRow (fun A y => second_row_15 A y 0 0)).comp t
        ((hasDerivAt_id t).const_sub 1)
      rw [f1.unique f2]
      ring
    obtain ⟨g1, g2⟩ := partInt_one hS (fun A y => second_row_15 A y 0 0) hr0 hr1 key hI
    refine ⟨g1, ?_⟩
    rw [g2]
    exact hB
  · obtain ⟨hI, hB⟩ := main ⟨16, h16⟩ (Or.inr rfl)
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ j, gmat (0 :: d₁) G t (⟨16, h16⟩ : Fin w.length) j *
        endFun w.length t j =
          -(t * polPi (photonVar (1 - t)) (outer (photonVar (1 - t)))) := fun t ht => by
      have hx : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have f1 := hasDerivAt_pi.mp (hd t ht) ⟨16, h16⟩
      have f2 := (hasDerivAt_integral hS hx 16 polPi (fun A y => second_row_16 A y 0 0)).comp t
        ((hasDerivAt_id t).const_sub 1)
      rw [f1.unique f2]
      ring
    obtain ⟨g1, g2⟩ := partInt_one hS (fun A y => second_row_16 A y 0 0) hr0 hr1 key hI
    refine ⟨g1, ?_⟩
    rw [g2]
    exact hB

end

end QED.FourLoop.DressedLoop.Num.PathEnd

end
