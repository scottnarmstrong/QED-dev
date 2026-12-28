/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.FormTest
public import QED.FourLoop.LoopB.LabelConv
public import QED.FourLoop.LoopB.LabelRow
public import QED.FourLoop.LoopB.Finite

/-!
# The system from certificates that use further functions

The certificates of the derivatives of the first `N` functions may use `K ≥ N` functions. The other
functions are only bounded near `d = 4`; nothing is said about their derivatives or about infinity.
They are eliminated after the limit `d → 4`, where every certificate is a linear form in bounded
functions with polynomials in `x` as coefficients, which tends to zero.

* `Form.Vanishes`: a linear form that tends to zero for `d → 4`;
* `Certified`: the forms of certificates. There are two kinds: a relation between the functions, for
  example a function as a combination of others, and the derivative of one of the first `N`
  functions. The number of relations has nothing to do with the number of functions;
* `Certified.vanishes`: the forms of certificates tend to zero;
* `Form.Vanishes.of_cmb`, `Form.Vanishes.of_cmb_mul`, `Form.Vanishes.chain`: forms derived from
  earlier ones, each by one test `cmbOkAt`; in the second case up to a polynomial factor without
  zeros, for example one as in `evp_ne_of_pos`;
* `system_of_forms`: **the first `N` functions satisfy a system**, from one form for each of them
  that contains only its derivative and the first `N` functions; `system_of_chain`: the same from
  certificates and tests.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims irr_of_dims Near Small)
open QED.FourLoop.LoopB.Families (slopeSide seedsOk OpFree hasDerivAt_sideVal)

noncomputable section

variable {N K : ℕ} {bad : Finset ℝ}

/-- **A relation at `d = 4`**: the linear form in the values `V` tends to zero for `d → 4`, locally
uniformly in `x > 0` outside `bad`. -/
def Form.Vanishes (bad : Finset ℝ) (V : ℝ → ℝ → ℕ → ℝ) (f : Form) : Prop :=
  Small bad fun d x => f.sum (fun l => evp l x) (V d x)

theorem small_mul {u : ℝ → ℝ} (hu : Continuous u) {f : ℝ → ℝ → ℝ} (hf : Small bad f) :
    Small bad fun d x => u x * f d x := fun x₀ h0 h1 => by
  have h := ((hu.tendsto x₀).comp (tendsto_snd (f := toFour))).mul (hf x₀ h0 h1)
  rwa [mul_zero] at h

/-! ### Derived relations -/

/-- No coefficient is negative, and one is positive. -/
def posOk (l : List ℤ) : Bool := l.all (fun c => decide (0 ≤ c)) && l.any fun c => decide (0 < c)

/-- **A polynomial without negative coefficients** has no zeros for `x > 0`. -/
theorem evp_ne_of_pos {l : List ℤ} (h : posOk l = true) {x : ℝ} (hx : 0 < x) : evp l x ≠ 0 := by
  have nonneg : ∀ l : List ℤ, (l.all fun c => decide (0 ≤ c)) = true → 0 ≤ evp l x := by
    intro l
    induction l with
    | nil => exact fun _ => by simp [evp]
    | cons c l ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : (0 : ℝ) ≤ c := by exact_mod_cast h.1
      have h2 := mul_nonneg hx.le (ih h.2)
      simpa [evp] using add_nonneg h1 h2
  rw [posOk, Bool.and_eq_true] at h
  refine ne_of_gt ?_
  induction l with
  | nil => simp at h
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := h
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h2
    have h3 : (0 : ℝ) ≤ c := by exact_mod_cast h1.1
    have h4 : evp (c :: l) x = c + x * evp l x := by simp [evp]
    rw [h4]
    obtain h2 | h2 := h2
    · have h5 : (0 : ℝ) < c := by exact_mod_cast h2
      exact add_pos_of_pos_of_nonneg h5 (mul_nonneg hx.le (nonneg l h1.2))
    · exact add_pos_of_nonneg_of_pos h3 (mul_pos hx (ih ⟨h1.2, h2⟩))

/-- **A form derived from others.** The combination `c` minus the form `f` passes the test. -/
theorem Form.Vanishes.of_cmb {V : ℝ → ℝ → ℕ → ℝ} {B D M : ℕ} {l : List ℕ} {c : Cmb} {f : Form}
    (h : cmbOkAt B D M l (([-1], f) :: c) = true) (hc : ∀ q ∈ c, Form.Vanishes bad V q.2) :
    Form.Vanishes bad V f := by
  have h1 : Small bad fun d x =>
      (c.map fun q => evp q.1 x * Form.sum (fun l => evp l x) (V d x) q.2).sum :=
    QED.FourLoop.SetThree.Num.Small.list_sum fun q hq => small_mul (continuous_evp q.1) (hc q hq)
  refine h1.congr fun x₀ _ _ => Eventually.of_forall fun p => ?_
  have h2 := cmbOkAt_sound h p.2 (V p.1 p.2)
  have h3 : evp [-1] p.2 = -1 := by simp [evp]
  rw [Cmb.sum, List.map_cons, List.sum_cons, h3] at h2
  linarith

/-- **A form derived from others, up to a polynomial factor.** The polynomial `g` has no zeros
outside `bad`, and `g` times the form `f` plus the combination `c` passes the test. -/
theorem Form.Vanishes.of_cmb_mul {V : ℝ → ℝ → ℕ → ℝ} {B D M : ℕ} {l : List ℕ} {c : Cmb}
    {f : Form} {g : List ℤ} (h : cmbOkAt B D M l ((g, f) :: c) = true)
    (hg : ∀ x : ℝ, 0 < x → x ∉ bad → evp g x ≠ 0) (hc : ∀ q ∈ c, Form.Vanishes bad V q.2) :
    Form.Vanishes bad V f := by
  have h1 : Small bad fun d x =>
      (c.map fun q => evp q.1 x * Form.sum (fun l => evp l x) (V d x) q.2).sum :=
    QED.FourLoop.SetThree.Num.Small.list_sum fun q hq => small_mul (continuous_evp q.1) (hc q hq)
  intro x₀ h0 h2
  have h3 := (((continuous_evp g).tendsto x₀).inv₀ (hg x₀ h0 h2)).comp
    (tendsto_snd (f := toFour)) |>.mul (h1 x₀ h0 h2)
  rw [mul_zero] at h3
  have h4 : ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 x₀, evp g p.2 ≠ 0 :=
    (tendsto_snd (f := toFour)).eventually
      ((continuous_evp g).continuousAt.eventually_ne (hg x₀ h0 h2))
  rw [← neg_zero]
  refine h3.neg.congr' ?_
  filter_upwards [h4] with p hp
  have h5 := cmbOkAt_sound h p.2 (V p.1 p.2)
  rw [Cmb.sum, List.map_cons, List.sum_cons] at h5
  simp only [Function.comp_apply]
  rw [← mul_right_inj' hp, mul_neg, mul_inv_cancel_left₀ hp]
  linarith

/-- The combination of the step `k`: multipliers with the numbers of earlier forms. -/
def stepCmb (F : ℕ → Form) (k : ℕ) (U : List (List ℤ × ℕ)) : Cmb :=
  ([-1], F k) :: U.map fun q => (q.1, F q.2)

/-- **The test of the step `k`**: only earlier forms, and the identity. The columns from `M` on that
occur are in the list `l`. -/
def stepOk (B D M : ℕ) (l : List ℕ) (F : ℕ → Form) (k : ℕ) (U : List (List ℤ × ℕ)) : Bool :=
  and (U.all fun q => Nat.blt q.2 k) (cmbOkAt B D M l (stepCmb F k U))

/-- **A chain of derived forms.** The first `n₀` forms are known relations. -/
theorem Form.Vanishes.chain {V : ℝ → ℝ → ℕ → ℝ} {F : ℕ → Form} {n₀ n : ℕ}
    {U : ℕ → List (List ℤ × ℕ)} {B D : ℕ → ℕ} {M : ℕ} {l : ℕ → List ℕ}
    (base : ∀ k < n₀, Form.Vanishes bad V (F k))
    (step : ∀ k, n₀ ≤ k → k < n → stepOk (B k) (D k) M (l k) F k (U k) = true) :
    ∀ k < n, Form.Vanishes bad V (F k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h0 : k < n₀
    · exact base k h0
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (step k (not_lt.1 h0) hk)
      refine Form.Vanishes.of_cmb h2 fun q hq => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have h3 : r.2 < k := Nat.le_of_ble_eq_true (List.all_eq_true.1 h1 r hr)
      exact ih _ h3 (h3.trans hk)

/-! ### The forms of certificates -/

/-- The functions of a certificate with their coefficients at `d = 4`. -/
def Cert.form (C : Cert K) : Form :=
  (List.finRange C.l).map fun a => ((C.σ a : ℕ), coefL C.P (C.g a) 0)

/-- What is needed of a certificate besides `Cert.OkConv`: the denominator does not vanish at
`d = 4` outside `bad`, and the operators hold for every `x`. -/
structure Cert.Usable (C : Cert K) (bad : Finset ℝ) : Prop where
  zero : C.ρ = 0
  tab : C.tab.All (OpFree C.P)
  lead : ∀ x : ℝ, 0 < x → x ∉ bad → evp (coefL C.P C.g₀ 0) x ≠ 0

/-- The value of a polynomial of a certificate near `d = 4`. -/
theorem tendsto_ev_pol (P : QED.Algebra.RowCert.Box) (g : ℕ) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ev p.2 (p.1 - 4) (P.pol g)) (toFour ×ˢ 𝓝 x₀)
      (𝓝 (evp (coefL P g 0) x₀)) := by
  have h1 : Continuous fun q : ℝ × ℝ => ev q.2 (q.1 - 4) (P.pol g) := by
    simp only [ev_pol]
    exact continuous_finsetSum _ fun t _ => ((continuous_evp _).comp continuous_snd).mul
      ((continuous_fst.sub continuous_const).pow t)
  have h2 : ev x₀ ((4 : ℝ) - 4) (P.pol g) = evp (coefL P g 0) x₀ := by
    rw [ev_pol, sub_self]
    by_cases h : 0 < P.E
    · rw [Finset.sum_eq_single 0 (fun t _ ht => by rw [zero_pow ht, mul_zero])
        fun h0 => absurd (Finset.mem_range.2 h) h0, pow_zero, mul_one]
    · rw [coefL_of_le (not_lt.1 h), Nat.eq_zero_of_not_pos h]
      simp
  rw [← h2]
  refine (h1.tendsto (4, x₀)).mono_left ?_
  rw [nhds_prod_eq]
  exact prod_mono nhdsWithin_le_nhds le_rfl

/-- The row of a certificate, applied to values of the functions. -/
theorem Cert.coeff_dotProduct (C : Cert K) (d x : ℝ) (v : Fin K → ℝ) :
    C.coeff (fun _ => 0) 0 d x ⬝ᵥ v = -∑ a, ev x (d - 4) (C.P.pol (C.g a)) /
      ev x (d - 4) (C.P.pol C.g₀) * v (C.σ a) := by
  simp only [dotProduct, Cert.coeff, pow_zero, mul_one, div_one, neg_div, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_eq_single (C.σ a) (fun j _ hj => by rw [ite_eq_right hj.symm]; simp)
    fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl]

/-- **A certificate is a relation at `d = 4`** between its combination and its functions, which are
bounded near `d = 4`. -/
theorem Cert.OkConv.form_small {C : Cert K} {S : Fin K → Side} {b : Side} (h : C.OkConv S b 0)
    (hC : C.Usable bad) (hS : ∀ j, ∀ u ∈ S j, Families.convLab u.1 = true) :
    Small bad fun d x => evp (coefL C.P C.g₀ 0) x * (sideVal (lab d x) x ((d : ℂ) - 4) b).re +
      C.form.sum (fun l => evp l x)
        fun n => if h : n < K then fam S (fun _ => 0) d x ⟨n, h⟩ else 0 := by
  intro x₀ h0 h1
  have hl := hC.lead x₀ h0 h1
  have h2 := h.small hC.tab (fun x h0 h1 => lead_ne (by rw [hC.zero]; exact hC.lead x h0 h1))
    (fun _ => 0) x₀ h0 h1
  have h3 := (((continuous_evp (coefL C.P C.g₀ 0)).tendsto x₀).comp
    (tendsto_snd (f := toFour))).mul h2
  rw [mul_zero] at h3
  have h4 (a : Fin C.l) : Tendsto (fun p : ℝ × ℝ => (evp (coefL C.P (C.g a) 0) p.2 -
      evp (coefL C.P C.g₀ 0) p.2 * (ev p.2 (p.1 - 4) (C.P.pol (C.g a)) /
        ev p.2 (p.1 - 4) (C.P.pol C.g₀))) * fam S (fun _ => 0) p.1 p.2 (C.σ a))
      (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    have h5 := (((continuous_evp (coefL C.P (C.g a) 0)).tendsto x₀).comp
      (tendsto_snd (f := toFour))).sub ((((continuous_evp (coefL C.P C.g₀ 0)).tendsto x₀).comp
        (tendsto_snd (f := toFour))).mul
          ((tendsto_ev_pol C.P (C.g a) x₀).div (tendsto_ev_pol C.P C.g₀ x₀) hl))
    rw [mul_div_cancel₀ _ hl, sub_self] at h5
    have h6 := isBigO_conv (S := S) (k := fun _ => 0) (i := C.σ a) rfl
      (fun u hu => Families.convLab_spec (hS _ u hu)) h0
    have h7 := h6.mul_isLittleO ((isLittleO_one_iff ℝ).2 h5)
    simp only [mul_one] at h7
    exact ((isLittleO_one_iff ℝ).1 h7).congr fun p => mul_comm _ _
  have h5 := h3.add (tendsto_finsetSum Finset.univ fun a _ => h4 a)
  rw [Finset.sum_const_zero, add_zero] at h5
  refine h5.congr fun p => ?_
  have h6 : C.form.sum (fun l => evp l p.2) (fun n => if h : n < K then
      fam S (fun _ => 0) p.1 p.2 ⟨n, h⟩ else 0) =
        ∑ a, evp (coefL C.P (C.g a) 0) p.2 * fam S (fun _ => 0) p.1 p.2 (C.σ a) := by
    rw [Form.sum, Cert.form, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    exact Finset.sum_congr rfl fun a _ => by simp
  dsimp only [Function.comp_apply]
  rw [h6, Cert.coeff_dotProduct]
  simp only [pow_zero, div_one, sub_mul, Finset.sum_sub_distrib,
    sub_neg_eq_add, mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- **The values of the columns**: first the `K` functions, then the derivatives of the first `N` of
them. -/
def extVal (S : Fin K → Side) (N : ℕ) (d x : ℝ) (n : ℕ) : ℝ :=
  if h : n < K then fam S (fun _ => 0) d x ⟨n, h⟩ else
    if h : n - K < N ∧ n - K < K then
      (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (S ⟨n - K, h.2⟩))).re else 0

theorem extVal_fun (S : Fin K → Side) (d x : ℝ) (j : Fin K) :
    extVal S N d x j = fam S (fun _ => 0) d x j := dite_eq_left j.2

theorem extVal_slope (S : Fin K → Side) (hN : N ≤ K) (d x : ℝ) (i : Fin N) :
    extVal S N d x (K + i) =
      (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (S (Fin.castLE hN i)))).re := by
  rw [extVal, dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rfl

/-- **The forms of certificates** over the `K` functions `S`: a relation between functions (the
certificate of the empty combination), and the derivative of one of the first `N` functions, which
has the column `K + i`. A function as a combination of others is a relation too: it is one of the
functions of the certificate, and the common factor `g₀` can be 1. -/
inductive Certified (S : Fin K → Side) (hN : N ≤ K) (bad : Finset ℝ) : Form → Prop
  | relation (C : Cert K) (h : C.OkConv S [] 0) (hC : C.Usable bad) : Certified S hN bad C.form
  | slope (C : Cert K) (i : Fin N) (h : C.OkConv S (slopeSide (S (Fin.castLE hN i))) 0)
      (hC : C.Usable bad) : Certified S hN bad ((K + i, coefL C.P C.g₀ 0) :: C.form)

theorem Cert.form_sum_congr (C : Cert K) (x : ℝ) {V W : ℕ → ℝ} (h : ∀ j : Fin K, V j = W j) :
    C.form.sum (fun l => evp l x) V = C.form.sum (fun l => evp l x) W := by
  rw [Form.sum, Form.sum, Cert.form, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a _ => by simp [h])

/-- **The forms of certificates vanish at `d = 4`**, if all functions converge. -/
theorem Certified.vanishes {S : Fin K → Side} {hN : N ≤ K} {f : Form} (h : Certified S hN bad f)
    (hS : ∀ j, ∀ u ∈ S j, Families.convLab u.1 = true) : f.Vanishes bad (extVal S N) := by
  have key {C : Cert K} {b : Side} (h : C.OkConv S b 0) (hC : C.Usable bad) :
      Small bad fun d x => evp (coefL C.P C.g₀ 0) x *
        (sideVal (lab d x) x ((d : ℂ) - 4) b).re + C.form.sum (fun l => evp l x)
          (extVal S N d x) := by
    refine (h.form_small hC hS).congr fun x₀ _ _ => Eventually.of_forall fun p => ?_
    exact congrArg _ (C.form_sum_congr _ fun j => by rw [extVal_fun]; simp)
  cases h with
  | relation C h hC =>
    refine (key h hC).congr fun x₀ _ _ => Eventually.of_forall fun p => ?_
    simp [sideVal]
  | slope C i h hC =>
    refine (key h hC).congr fun x₀ _ _ => Eventually.of_forall fun p => ?_
    simp only [Form.sum, List.map_cons, List.sum_cons]
    rw [extVal_slope S hN]

/-! ### The system -/

/-- The equation `e * F' = ∑ j, m j * F j` as a form; the derivative has the column `c`. -/
def rowForm (c : ℕ) (e : List ℤ) (m : Fin N → List ℤ) : Form :=
  (c, e) :: List.ofFn fun j => ((j : ℕ), scaleL (-1) (m j))

/-- The matrix of the equations. -/
def quotMat (e : Fin N → List ℤ) (m : Fin N → Fin N → List ℤ) (x : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => evp (m i j) x / evp (e i) x

/-- **The first `N` of the `K` functions satisfy a system** near `d = 4`, if the form of each
equation is a relation. The further functions do not occur any more. -/
theorem system_of_forms {S : Fin K → Side} (hN : N ≤ K)
    (seeds : ∀ i : Fin N, seedsOk (S (Fin.castLE hN i)) = true) {e : Fin N → List ℤ}
    {m : Fin N → Fin N → List ℤ}
    (rows : ∀ i : Fin N, (rowForm (K + i) (e i) (m i)).Vanishes bad (extVal S N))
    (he : ∀ i, ∀ x : ℝ, 0 < x → x ∉ bad → evp (e i) x ≠ 0) :
    SystemTo (fam (fun i => S (Fin.castLE hN i)) fun _ => 0)
      (fun d x i => (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (S (Fin.castLE hN i)))).re -
        (quotMat e m x *ᵥ fam (fun i => S (Fin.castLE hN i)) (fun _ => 0) d x) i)
      (fun _ => quotMat e m) (fun _ => quotMat e m) (fun _ => 0) bad where
  deriv := Near.of_forall fun d hd x hx => by
    refine hasDerivAt_pi.2 fun i => ?_
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_sideVal (irr_of_dims hd) (zero_lt_four.trans hd.1) hx ((d : ℂ) - 4)
        (seeds i))).div_const ((d - 4) ^ 0)).congr_deriv ?_
    simp
  rest i := by
    intro x₀ h0 h1
    have h2 := (((continuous_evp (e i)).tendsto x₀).inv₀ (he i x₀ h0 h1)).comp
      (tendsto_snd (f := toFour)) |>.mul (rows i x₀ h0 h1)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    have h3 : ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 x₀, evp (e i) p.2 ≠ 0 :=
      (tendsto_snd (f := toFour)).eventually
        ((continuous_evp (e i)).continuousAt.eventually_ne (he i x₀ h0 h1))
    filter_upwards [h3] with p hp
    have h4 : (rowForm (K + i) (e i) (m i)).sum (fun l => evp l p.2) (extVal S N p.1 p.2) =
        evp (e i) p.2 * (sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4)
          (slopeSide (S (Fin.castLE hN i)))).re -
        ∑ j, evp (m i j) p.2 * fam (fun i => S (Fin.castLE hN i)) (fun _ => 0) p.1 p.2 j := by
      rw [Form.sum, rowForm, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
        extVal_slope S hN]
      refine (congrArg _ ?_).trans (sub_eq_add_neg _ _).symm
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h5 : extVal S N p.1 p.2 (j : ℕ) = fam S (fun _ => 0) p.1 p.2 (Fin.castLE hN j) :=
        extVal_fun S p.1 p.2 (Fin.castLE hN j)
      simp only [Function.comp_apply, evp_scaleL, h5, fam]
      push_cast
      ring
    simp only [Function.comp_apply, pow_zero, div_one]
    rw [h4, mul_sub, inv_mul_cancel_left₀ hp, mulVec, dotProduct, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [quotMat, of_apply]
    ring
  matrix i j n hn x₀ h0 h1 := by
    obtain rfl := Nat.le_zero.1 hn
    exact (((continuous_evp (m i j)).continuousAt.div (continuous_evp (e i)).continuousAt
      (he i x₀ h0 h1)).tendsto).comp (tendsto_snd (f := toFour))
  cont i j _ _ x₀ h0 h1 :=
    (continuous_evp (m i j)).continuousAt.div (continuous_evp (e i)).continuousAt (he i x₀ h0 h1)

/-- **The system from certificates and tests.** The first `n₀` forms belong to certificates, of
either kind; each later form is tested as a combination of earlier ones; the equation of the
function `i` is the form with the number `r i`. -/
theorem system_of_chain {S : Fin K → Side} (hN : N ≤ K)
    (conv : ∀ j, ∀ u ∈ S j, Families.convLab u.1 = true)
    (seeds : ∀ i : Fin N, seedsOk (S (Fin.castLE hN i)) = true) {F : ℕ → Form} {n₀ n : ℕ}
    (base : ∀ k < n₀, Certified S hN bad (F k)) {U : ℕ → List (List ℤ × ℕ)} {B D : ℕ → ℕ}
    {M : ℕ} {l : ℕ → List ℕ}
    (step : ∀ k, n₀ ≤ k → k < n → stepOk (B k) (D k) M (l k) F k (U k) = true)
    {e : Fin N → List ℤ} {m : Fin N → Fin N → List ℤ} {r : Fin N → ℕ} (hr : ∀ i, r i < n)
    (rows : ∀ i, F (r i) = rowForm (K + i) (e i) (m i))
    (he : ∀ i, ∀ x : ℝ, 0 < x → x ∉ bad → evp (e i) x ≠ 0) :
    SystemTo (fam (fun i => S (Fin.castLE hN i)) fun _ => 0)
      (fun d x i => (sideVal (lab d x) x ((d : ℂ) - 4) (slopeSide (S (Fin.castLE hN i)))).re -
        (quotMat e m x *ᵥ fam (fun i => S (Fin.castLE hN i)) (fun _ => 0) d x) i)
      (fun _ => quotMat e m) (fun _ => quotMat e m) (fun _ => 0) bad :=
  system_of_forms hN seeds (fun i => rows i ▸
    Form.Vanishes.chain (fun k hk => (base k hk).vanishes conv) step _ (hr i)) he

end

end QED.FourLoop.LoopB.Passage
