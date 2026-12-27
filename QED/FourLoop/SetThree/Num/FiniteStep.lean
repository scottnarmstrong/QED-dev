/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.LimitSys
public import QED.FourLoop.SetThree.Num.Assembly

/-!
# The finite check of a derivative of a master

The masters of the closed system, `K b`, and the derivative `G` of one of them are combinations of
the independent integrals `v m`, up to terms of known orders in `t = d - 4`. The coefficients are
polynomials in `t` and `T`, divided by a product of powers of fixed factors (`RedRow`). The claim is
`G = Σ_b x_b K_b` up to the order `k`. It is enough that some `y_b` of the order `k` satisfy
`Σ_b (x_b + y_b) A_bm - R_m = O(t ^ (k + p_m))`, where `p_m` is the order of the pole of `v m`
(`bigO_step`). `stepK` is the check of this identity by one computation with large integers in the
kernel, for all `m` at once.

The check of the orders contains the denominators: they are products of factors, and
`stepK_bigO` has the hypothesis that no factor but `t` vanishes at `t = 0` for the values of `T` in
question.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert (evL)
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon mon_nil mon_sub mon_ne Ent leE subE)

namespace QED.FourLoop.SetThree.Num

/-! ### Rows and pieces -/

/-- A row of polynomials with a common denominator, for the independent integrals. -/
structure RedRow where
  /-- The integer in the denominator. -/
  con : ℕ
  /-- The powers of the factors in the denominator. -/
  exp : List ℕ
  /-- The numerators. -/
  num : List (List (List ℤ))

/-- The coefficient with the number `m`. -/
noncomputable def RedRow.val (F : List (List (List ℤ))) (r : RedRow) (m : ℕ) (t s : ℝ) : ℝ :=
  pv (r.num.getD m []) t s / (r.con * mon F r.exp t s)

/-- The product of an entry and a row, times the common denominator `K * mon F E`. -/
noncomputable def pieceOf (K : ℕ) (E : List ℕ) (u : Ent × RedRow) : Piece :=
  ⟨u.1.num, K / (u.1.con * u.2.con), subE (subE E u.1.exp) u.2.exp, u.2.num⟩

/-- The denominators divide the common denominator. -/
noncomputable def pieceOk (K : ℕ) (E : List ℕ) (u : Ent × RedRow) : Bool :=
  leE E u.1.exp && (leE (subE E u.1.exp) u.2.exp && Nat.beq (K % (u.1.con * u.2.con)) 0)

variable {F : List (List (List ℤ))} {K : ℕ} {E : List ℕ}

theorem pieceOf_val {u : Ent × RedRow} (h : pieceOk K E u = true) (hK : K ≠ 0) {t s : ℝ}
    (h0 : mon F E t s ≠ 0) (m : ℕ) : (pieceOf K E u).val F m t s =
      K * mon F E t s * (u.1.val F t s * u.2.val F m t s) := by
  rw [pieceOk, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := mon_sub t s F E u.1.exp h1
  have e2 := mon_sub t s F _ _ h2
  have e3 : u.1.con * u.2.con * (K / (u.1.con * u.2.con)) = K :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)
  have e4 : ((u.1.con : ℝ) * u.2.con) * ((K / (u.1.con * u.2.con) : ℕ) : ℝ) = K := by
    exact_mod_cast e3
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  rw [← e1, ← e2] at h0 ⊢
  rw [← e4] at hK' ⊢
  have h5 := left_ne_zero_of_mul h0
  have h6 := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h7 := left_ne_zero_of_mul (left_ne_zero_of_mul hK')
  have h8 := right_ne_zero_of_mul (left_ne_zero_of_mul hK')
  rw [Piece.val, pieceOf, Ent.val, RedRow.val]
  field_simp

/-- The products with an entry that is not the empty list. -/
def live (l : List (Ent × RedRow)) : List (Ent × RedRow) := l.filter fun u => !u.1.num.isEmpty

theorem sum_live (m : ℕ) (t s : ℝ) : ∀ l : List (Ent × RedRow),
    ((live l).map fun u => u.1.val F t s * u.2.val F m t s).sum =
      (l.map fun u => u.1.val F t s * u.2.val F m t s).sum
  | [] => rfl
  | u :: l => by
    have ih := sum_live m t s l
    rw [live] at ih ⊢
    cases h : u.1.num with
    | nil =>
      rw [List.filter_cons_of_neg (by simp [h]), ih, List.map_cons, List.sum_cons]
      simp [Ent.val, h]
    | cons a b => rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons]

/-- **The check**: the sum of the products of entries and rows has the orders `j` after
multiplication by the common denominator `K * mon F E`. `W`, `D`, `J` are the sizes. -/
noncomputable def stepK (W D J : ℕ) (F : List (List (List ℤ))) (K : ℕ) (E : List ℕ)
    (l : List (Ent × RedRow)) (j : List ℕ) : Bool :=
  (live l).all (pieceOk K E) && combK W D J F ((live l).map (pieceOf K E)) j

theorem stepK_ok {W D J : ℕ} {l : List (Ent × RedRow)} {j : List ℕ}
    (h : stepK W D J F K E l j = true) (hK : K ≠ 0) (hj : ∀ i ∈ j, i ≤ J) {m : ℕ}
    (hm : m < j.length) : ∃ g : List (ℕ × ℕ × ℤ), ∀ t s, mon F E t s ≠ 0 →
      (l.map fun u => u.1.val F t s * u.2.val F m t s).sum =
        t ^ j.getD m 0 * evL g (s - 1) t / (K * mon F E t s) := by
  rw [stepK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨g, hg⟩ := combK_ok h.2 hj m hm
  refine ⟨g, fun t s h0 => ?_⟩
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  rw [eq_div_iff (mul_ne_zero hK' h0), ← hg t s, ← sum_live, List.map_map, mul_comm,
    ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun u hu => (pieceOf_val (h.1 u hu) hK h0 m).symm)

/-! ### Orders -/

variable {S : Finset ℝ}

theorem BigO.sub {k : ℤ} {f g : ℝ → ℝ → ℝ} (hf : BigO S k f) (hg : BigO S k g) :
    BigO S k fun d T => f d T - g d T := by
  have h1 : BigO S 0 fun _ _ => (-1 : ℝ) := fun T₀ _ _ => ⟨1, Eventually.of_forall fun p => by simp⟩
  have h2 := h1.mul hg
  rw [zero_add] at h2
  exact (hf.add h2).congr (Near.of_forall fun d _ T _ => by ring)

theorem BigO.le {k l : ℤ} {f : ℝ → ℝ → ℝ} (hf : BigO S k f) (h : l ≤ k) : BigO S l f := by
  intro T₀ h0 h1
  obtain ⟨C, hC⟩ := hf T₀ h0 h1
  refine ⟨|C|, ?_⟩
  have h5 : ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 T₀, p.1 - 4 < 1 := by
    have h6 := tendsto_sub_four T₀
    exact h6.eventually_lt_const one_pos
  filter_upwards [hC, toFour_pos T₀, h5] with p e1 e2 e3
  refine e1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_pos e2 k).le).trans ?_)
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ e2 e3.le h) (abs_nonneg C)

theorem BigO.sum {ι : Type*} {s : Finset ι} {k : ℤ} {f : ι → ℝ → ℝ → ℝ}
    (hf : ∀ i ∈ s, BigO S k (f i)) : BigO S k fun d T => ∑ i ∈ s, f i d T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BigO.zero : BigO S k _)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A power of `d - 4` times a regular function. -/
theorem RegOn.bigO_zpow {f g : ℝ → ℝ → ℝ} (hg : RegOn S g) {k : ℤ}
    (h : Near S fun d T => f d T = (d - 4) ^ k * g d T) : BigO S k f := by
  intro T₀ h0 h1
  refine ⟨|g 4 T₀| + 1, ?_⟩
  filter_upwards [h T₀ h0 h1, toFour_pos T₀,
    (hg.tendsto h0 h1).abs.eventually_lt_const (lt_add_one _)] with p e1 e2 e3
  rw [e1, abs_mul, abs_of_pos (zpow_pos e2 k), mul_comm]
  exact mul_le_mul_of_nonneg_right e3.le (zpow_pos e2 k).le

/-- No factor vanishes at `t = 0`, for `T > 0` outside `S`. -/
def Factors (S : Finset ℝ) (G : List (List (List ℤ))) : Prop :=
  ∀ T, 0 < T → T ∉ S → ∀ f ∈ G, pv f 0 T ≠ 0

variable {G : List (List (List ℤ))}

theorem mon_tee_eq (e : List ℕ) (t s : ℝ) :
    mon (tee :: G) e t s = t ^ e.headD 0 * mon G e.tail t s := by
  cases e with
  | nil => simp [mon_nil]
  | cons k e => exact mon_tee G k e t s

/-- The denominators do not vanish near `d = 4`. -/
theorem near_mon (hG : Factors S G) (e : List ℕ) :
    Near S fun d T => mon (tee :: G) e (d - 4) T ≠ 0 := by
  have h1 : Near S fun d T => mon G e.tail (d - 4) T ≠ 0 :=
    (regOn_mon S G e.tail).ne fun T h0 hT => by
      rw [sub_self]; exact mon_ne (hG T h0 hT) _
  intro T₀ h0 hT
  filter_upwards [h1 T₀ h0 hT, near_ne S T₀ h0 hT] with p e1 e2
  rw [mon_tee_eq]
  exact mul_ne_zero (pow_ne_zero _ e2) e1

/-- **The order from an identity** with the common denominator `K * mon F E`. The exponent `i` is
the wanted order `n` plus the power of `t` in the common denominator. -/
theorem bigO_of_identity (hG : Factors S G) (hK : K ≠ 0) {f : ℝ → ℝ → ℝ} {i : ℕ}
    {g : List (ℕ × ℕ × ℤ)} (hg : ∀ t s, mon (tee :: G) E t s ≠ 0 →
      f t s = t ^ i * evL g (s - 1) t / (K * mon (tee :: G) E t s)) {n : ℕ}
    (hn : E.headD 0 + n = i) : BigO S n fun d T => f (d - 4) T := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have h1 : RegOn S fun d T => evL g (T - 1) (d - 4) / (K * mon G E.tail (d - 4) T) :=
    (regOn_evL S g).div ((regOn_const S (K : ℝ)).mul (regOn_mon S G E.tail)) fun T h0 hT => by
      rw [sub_self]; exact mul_ne_zero hK' (mon_ne (hG T h0 hT) _)
  refine h1.bigO_zpow fun T₀ h0 hT => ?_
  filter_upwards [near_mon hG E T₀ h0 hT, near_ne S T₀ h0 hT] with p e1 e2
  rw [hg _ _ e1, ← hn]
  rw [mon_tee_eq] at e1 ⊢
  have e3 := right_ne_zero_of_mul e1
  rw [pow_add, zpow_natCast]
  field_simp

/-- **The order from the check.** The exponents `j` are the wanted orders plus the power of `t` in
the common denominator. -/
theorem stepK_bigO (hG : Factors S G) {W D J : ℕ} {l : List (Ent × RedRow)} {j : List ℕ}
    (h : stepK W D J (tee :: G) K E l j = true) (hK : K ≠ 0) (hj : ∀ i ∈ j, i ≤ J) {m : ℕ}
    (hm : m < j.length) {n : ℕ} (hn : E.headD 0 + n = j.getD m 0) :
    BigO S n fun d T => (l.map fun u => u.1.val (tee :: G) (d - 4) T *
      u.2.val (tee :: G) m (d - 4) T).sum := by
  obtain ⟨g, hg⟩ := stepK_ok h hK hj hm
  exact bigO_of_identity hG hK hg hn

/-- The number of coefficient lists at the beginning which are zero. -/
def zer : List (List ℤ) → ℕ
  | [] => 0
  | r :: p => if r.all (· == 0) then zer p + 1 else 0

theorem ev_zero {r : List ℤ} (h : r.all (· == 0) = true) (s : ℝ) :
    QED.Quadrature.ListPoly.ev r s = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [QED.Quadrature.ListPoly.ev_cons, ih h.2, h.1]
    simp

theorem pv_zer (p : List (List ℤ)) (t s : ℝ) : pv p t s = t ^ zer p * pv (p.drop (zer p)) t s := by
  induction p with
  | nil => simp [zer]
  | cons r p ih =>
    rw [zer]
    split_ifs with h
    · rw [pv_cons, ev_zero h, ih, List.drop_succ_cons]
      ring
    · simp

/-- The entry has at least the order `n - w`. -/
def ordOk (n w : ℕ) (x : Ent) : Bool :=
  x.num.isEmpty || (x.con != 0 && decide (n + x.exp.headD 0 ≤ zer x.num + w))

theorem ordOk_bigO (hG : Factors S G) {n w : ℕ} {x : Ent} (h : ordOk n w x = true) :
    BigO S (n - w : ℤ) fun d T => x.val (tee :: G) (d - 4) T := by
  rw [ordOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with h | ⟨h2, h⟩
  · have h1 : x.num = [] := by simpa using h
    exact BigO.zero.congr (Near.of_forall fun d _ T _ => by simp [Ent.val, h1])
  · have hK' : (x.con : ℝ) ≠ 0 := by exact_mod_cast h2
    have h1 : RegOn S fun d T => pv (x.num.drop (zer x.num)) (d - 4) T /
        (x.con * mon G x.exp.tail (d - 4) T) :=
      (regOn_pv S _).div ((regOn_const S (x.con : ℝ)).mul (regOn_mon S G _)) fun T h0 hT => by
        rw [sub_self]; exact mul_ne_zero hK' (mon_ne (hG T h0 hT) _)
    refine BigO.le (k := (zer x.num : ℤ) - x.exp.headD 0) (h1.bigO_zpow fun T₀ h0 hT => ?_)
      (by omega)
    filter_upwards [near_mon hG x.exp T₀ h0 hT, near_ne S T₀ h0 hT] with p e1 e2
    rw [Ent.val, pv_zer]
    rw [mon_tee_eq] at e1 ⊢
    have e3 := right_ne_zero_of_mul e1
    rw [zpow_sub₀ e2, zpow_natCast, zpow_natCast]
    field_simp

/-! ### The conclusion -/

/-- **The finite check of a derivative**, with the values as functions. `G₀`: the derivative, `R` its
reduction; `K b`: the masters, `A b` their reductions; `v m`: the independent integrals. -/
theorem bigO_step {n M : ℕ} {k : ℤ} {w : Fin n → ℤ} {p : Fin M → ℤ} {G₀ : ℝ → ℝ → ℝ}
    {R v : Fin M → ℝ → ℝ → ℝ} {x y : Fin n → ℝ → ℝ → ℝ} {Q : Fin n → ℝ → ℝ → ℝ}
    {A : Fin n → Fin M → ℝ → ℝ → ℝ}
    (hG : BigO S k fun d T => G₀ d T - ∑ m, R m d T * v m d T)
    (hQ : ∀ b, BigO S (w b) fun d T => Q b d T - ∑ m, A b m d T * v m d T)
    (h0 : ∀ b, BigO S 0 (Q b)) (hv : ∀ m, BigO S (-p m) (v m))
    (hx : ∀ b, BigO S (k - w b) (x b)) (hy : ∀ b, BigO S (k - w b) (y b))
    (hy' : ∀ b, BigO S k (y b))
    (h : ∀ m, BigO S (k + p m) fun d T => ∑ b, (x b d T + y b d T) * A b m d T - R m d T) :
    BigO S k fun d T => G₀ d T - ∑ b, x b d T * Q b d T := by
  have h1 : BigO S k fun d T => ∑ m, (∑ b, (x b d T + y b d T) * A b m d T - R m d T) * v m d T :=
    BigO.sum fun m _ => by
      have := (h m).mul (hv m)
      rwa [add_neg_cancel_right] at this
  have h2 : BigO S k fun d T => ∑ b, (x b d T + y b d T) *
      (Q b d T - ∑ m, A b m d T * v m d T) := BigO.sum fun b _ => by
    have := ((hx b).add (hy b)).mul (hQ b)
    rwa [sub_add_cancel] at this
  have h3 : BigO S k fun d T => ∑ b, y b d T * Q b d T := BigO.sum fun b _ => by
    simpa using (hy' b).mul (h0 b)
  refine (((hG.sub h1).sub h2).add h3).congr (Near.of_forall fun d _ T _ => ?_)
  have e : ∑ m, (∑ b, (x b d T + y b d T) * A b m d T) * v m d T =
      ∑ b, (x b d T + y b d T) * ∑ m, A b m d T * v m d T := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp only [sub_mul, mul_sub, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at e ⊢
  linear_combination -e

/-- A sum over the common part of two lists. -/
theorem sum_zip {α β : Type*} {g : α → β → ℝ} {o : α} (r : β) (h0 : ∀ b, g o b = 0) :
    ∀ (x : List α) (y : List β) {n : ℕ}, y.length = n → x.length ≤ n →
      ((x.zip y).map fun u => g u.1 u.2).sum = ∑ b : Fin n, g (x.getD b o) (y.getD b r)
  | [], y, n, _, _ => by simp [h0]
  | _ :: _, [], n, h, h' => absurd h' (by rw [← h]; simp)
  | a :: x, b :: y, n, h, h' => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨y.length, by rw [← h]; simp⟩
    rw [Fin.sum_univ_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_zip r h0 x y (by simpa using h) (by simpa using h')]
    simp

theorem mon_append (H : List (List (List ℤ))) (t s : ℝ) : ∀ (F : List (List (List ℤ)))
    (e : List ℕ), e.length ≤ F.length → mon (F ++ H) e t s = mon F e t s
  | F, [], _ => by rw [mon_nil, mon_nil]
  | [], _ :: _, h => absurd h (by simp)
  | f :: F, k :: e, h => by
    rw [List.cons_append, mon, mon, mon_append H t s F e (by simpa using h)]

end QED.FourLoop.SetThree.Num

end
