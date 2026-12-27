/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.DimReg.WeightPole

/-!
# Kernel checks of the orders of poles

* `Prob.FamsOn`: like `Prob.Fams`, with the exponents and the rows of the families. The coefficients
  are linear in the parameter `t`;
* `poleOk`: the check of a table of orders for a packed label without numerators;
* `Prob.FamsOn.isBigO_value`: if the check holds with the order `p`, the value of the label is
  `O((d - 4) ^ (-p))` for `d → 4`, uniformly for `t` close to `t₀ > 0`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.LineCont QED.DimReg.Sector Matrix Set Filter Topology
open Asymptotics QED.DimReg.LineCont.FacetPole
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

variable {P : Prob} {k κ : ℕ} {E : List (List ℕ)} {U : List (List ℤ)}

/-- **Families for all `t > 0`** with the exponents `E`, the rows `U` and coefficients that are
linear in `t`. -/
def Prob.FamsOn (P : Prob) (k : ℕ) (E : List (List ℕ)) (U : List (List ℤ)) : Prop :=
  (∀ t, 0 < t → ((P.sec k).form P.L t).Lines (P.sec k).lines (P.sq t)) ∧
  ∃ (F : FacetFamily (P.sec k).N) (a b : List ℕ → ℝ),
    (F.G.map Prod.fst = E ∧ F.U = U ∧ F.Lp = P.L + 1) ∧
    ∃ A : ∀ t, 0 < t → ((P.sec k).form P.L t).Family (P.sec k).lines (P.sq t),
      ∀ t ht, (A t ht).W.F = F ∧ (A t ht).W.c = fun e => a e + b e * t

theorem Prob.FamsOn.fams (h : P.FamsOn k E U) : P.Fams k := by
  obtain ⟨h1, F, a, b, -, A, hA⟩ := h
  exact ⟨h1, A, fun t ht t' ht' => (hA t ht).1.trans (hA t' ht').1.symm⟩

/-- The families from the table, the rows and the finite checks. -/
theorem Prob.famsOn_of_check {τ : Tab} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))} {D : ℤ} {A : List (List ℤ)}
    (h₀ : (P.sec k).ok P.L D A = true)
    (h₁ : FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
      rowOf (P.sec k).N (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok P k = true) :
    P.FamsOn k ((τ.polyU ++ τ.polyΦ).map Prod.fst) U := by
  have hl (t : ℝ) (ht : 0 < t) := Sec.lines_of_check (s := P.sq t) h₀ ht.le
  simp only [Sec.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h₀
  exact ⟨hl, FacetFamily.ofCheck (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C h₁,
    fun e => (look τ.all e).1, fun e => (look τ.all e).2, ⟨rfl, rfl, rfl⟩,
    fun t ht => Sec.family h₁ h₂ h₃ (hl t ht) h₀.1 ht, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The case of an external square that is not negative. -/
theorem Prob.famsOn_of_ok {τ : Tab} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))} {D : ℤ} {A : List (List ℤ)}
    (h₀ : (P.sec k).ok P.L D A = true)
    (h₁ : FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
      rowOf (P.sec k).N (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok P k = true) (_ : ∀ t, 0 < t → 0 ≤ P.sq t) :
    P.FamsOn k ((τ.polyU ++ τ.polyΦ).map Prod.fst) U :=
  Prob.famsOn_of_check h₀ h₁ h₂ h₃

/-! ### The check -/

/-- The powers of the lines of a packed label. -/
def linePow (N κ : ℕ) (i : Fin N) : ℤ := (dgt κ i : ℤ) - 6

/-- **The check of a table of orders** for the packed label `κ` in the sector `k`: the lines have
positive powers, there are no numerators, each entry `(state, order, row)` of `T` passes `stepOk`,
and the entry of the label has the order `p`. -/
def poleOk (P : Prob) (k : ℕ) (E : List (List ℕ)) (U : List (List ℤ))
    (T : List (List ℤ × ℕ × ℕ)) (κ p : ℕ) : Bool :=
  decide (κ / 16 ^ 9 = k) &&
    (List.range (P.sec k).N).all (fun i => decide (7 ≤ dgt κ i)) &&
    (List.range (P.sec k).M).all (fun j => decide (dgt κ ((P.sec k).N + j) = 6)) &&
    T.all (fun e => stepOk (P.sec k).N U (FacetFamily.isDeg (P.sec k).N (P.L + 1)) E
      (fun v => T.lookup v) e.1 e.2.1 e.2.2) &&
    decide ((T.lookup (state U (linePow (P.sec k).N κ) 0)).map Prod.fst = some p)

theorem mem_of_lookup {α β : Type*} [BEq α] [LawfulBEq α] {v : α} {b : β} :
    ∀ {T : List (α × β)}, T.lookup v = some b → (v, b) ∈ T
  | [], h => by simp at h
  | (a, c) :: T, h => by
    rw [List.lookup_cons] at h
    cases hv : v == a with
    | true =>
      rw [hv] at h
      obtain rfl : c = b := by simpa using h
      exact eq_of_beq hv ▸ List.mem_cons_self
    | false =>
      rw [hv] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-! ### The bound -/

/-- Positive bounds for finitely many coefficients that are linear in the parameter. -/
theorem exists_bounds {G : NPoly} (hG : ∀ t ∈ G, 1 ≤ t.2) {a b : List ℕ → ℝ} {t₀ : ℝ}
    (h : ∀ t ∈ G, 0 < a t.1 + b t.1 * t₀) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ᶠ s in 𝓝 t₀, ∀ t ∈ G, δ * t.2 ≤ a t.1 + b t.1 * s ∧ a t.1 + b t.1 * s ≤ C * t.2 := by
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ G, δ * t.2 < a t.1 + b t.1 * t₀ := by
    refine nhdsWithin_le_nhds ((eventually_all_finite G.finite_toSet).2 fun t ht => ?_)
    have h2 : ContinuousAt (fun δ : ℝ => δ * t.2) 0 := by fun_prop
    exact h2.eventually_lt_const (by simpa using h t ht)
  have h3 : ∀ᶠ C : ℝ in atTop, ∀ t ∈ G, a t.1 + b t.1 * t₀ < C * t.2 := by
    refine (eventually_all_finite G.finite_toSet).2 fun t ht => ?_
    filter_upwards [eventually_gt_atTop (a t.1 + b t.1 * t₀)] with C hC
    have h4 : (1 : ℝ) ≤ t.2 := by exact_mod_cast hG t ht
    nlinarith [h t ht]
  obtain ⟨δ, h4, h5⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨C, h6, h7⟩ := (h3.and (eventually_gt_atTop 0)).exists
  refine ⟨δ, C, h5, h7, (eventually_all_finite G.finite_toSet).2 fun t ht => ?_⟩
  have h8 : ContinuousAt (fun s => a t.1 + b t.1 * s) t₀ := by fun_prop
  filter_upwards [h8.eventually_const_lt (h4 t ht), h8.eventually_lt_const (h6 t ht)] with s h9 h10
  exact ⟨h9.le, h10.le⟩

theorem weightFamily_ext {N : ℕ} {W W' : WeightFamily N} (hF : W.F = W'.F) (hc : W.c = W'.c) :
    W = W' := by
  cases W
  cases W'
  subst hF hc
  rfl

/-- **The order of the pole of a label**, uniformly in the parameter. -/
theorem Prob.FamsOn.isBigO_value (h : P.FamsOn k E U) {T : List (List ℤ × ℕ × ℕ)} {p : ℕ}
    (hT : poleOk P k E U T κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => P.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  obtain ⟨hL, F, a, b, ⟨rfl, rfl, hLp⟩, A, hA⟩ := h
  simp only [poleOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hT
  obtain ⟨⟨⟨⟨hκ, h1⟩, h2⟩, h3⟩, h4⟩ := hT
  set n : Fin (P.sec k).N → ℤ := linePow (P.sec k).N κ with hn
  have hn1 (i : Fin (P.sec k).N) : 1 ≤ n i := by
    have := h1 i i.2
    simp only [hn, linePow]
    omega
  have hpos (t : ℝ) (ht : 0 < t) : ∀ u ∈ F.G, 0 < a u.1 + b u.1 * t := by
    obtain ⟨h5, h6⟩ := hA t ht
    have h7 := (A t ht).W.pos
    rw [h5, h6] at h7
    exact h7
  obtain ⟨δ, C, hδ, hC, h5⟩ := exists_bounds F.coeff_pos (hpos t₀ ht₀)
  have hmax (s : ℝ) : 0 < max s (t₀ / 2) := lt_max_of_lt_right (by linarith)
  have hd : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 4) := tendsto_fst.mono_right hl
  have hs : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 t₀) := tendsto_snd
  have hs1 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, max x.2 (t₀ / 2) = x.2 := by
    filter_upwards [hs.eventually (lt_mem_nhds (show t₀ / 2 < t₀ by linarith))] with x hx
    exact max_eq_left hx.le
  have h6 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, ∀ t ∈ F.G, δ * t.2 ≤ a t.1 + b t.1 * max x.2 (t₀ / 2) ∧
      a t.1 + b t.1 * max x.2 (t₀ / 2) ≤ C * t.2 := by
    filter_upwards [hs.eventually h5, hs1] with x hx hx'
    rwa [hx']
  let B : WeightFamily.Params F (l ×ˢ 𝓝 t₀) :=
    { c := fun x e => a e + b e * max x.2 (t₀ / 2)
      pos := fun x => hpos _ (hmax x.2)
      y := fun x => (x.1 : ℂ)
      tendsto := by
        have := (Complex.continuous_ofReal.tendsto 4).comp hd
        rwa [Complex.ofReal_ofNat] at this
      irr := tendsto_fst.eventually hi
      δ := δ
      C := C
      δ_pos := hδ
      C_pos := hC
      lower := h6.mono fun x hx t ht => (hx t ht).1
      upper := h6.mono fun x hx t ht => (hx t ht).2 }
  obtain ⟨⟨q, m⟩, h7, rfl⟩ := Option.map_eq_some_iff.1 h4
  have h8 := B.isBigO_normJ (P := fun v => T.lookup v)
    (fun v p m hv => by
      have := h3 _ (mem_of_lookup hv)
      rwa [← hLp] at this) hn1 h7
  -- the factors which do not depend on the integral
  have h9 : (fun x : ℝ × ℝ => (Real.Gamma (x.1 / 2) : ℂ) *
      ∏ i, (Complex.Gamma (n i))⁻¹) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ) := by
    have h10 : ContinuousAt (fun d : ℝ => (Real.Gamma (d / 2) : ℂ) *
        ∏ i, (Complex.Gamma (n i))⁻¹) 4 := by
      have : ContinuousAt (fun d : ℝ => Real.Gamma (d / 2)) 4 :=
        ContinuousAt.comp (f := fun d : ℝ => d / 2) (g := Real.Gamma)
          (Real.differentiableAt_Gamma fun m => by
            have : (0 : ℝ) ≤ m := m.cast_nonneg
            linarith).continuousAt (by fun_prop)
      exact (Complex.continuous_ofReal.continuousAt.comp this).mul continuousAt_const
    exact (h10.tendsto.comp hd).isBigO_one ℂ
  refine ((h9.mul h8).congr' ?_ (.of_forall fun x => one_mul _))
  filter_upwards [hs1, hs.eventually (lt_mem_nhds ht₀), tendsto_fst.eventually hi,
    hd.eventually (lt_mem_nhds (show (0 : ℝ) < 4 by norm_num))] with x hx1 hx2 hx3 hx4
  have hW : (A x.2 hx2).W = B.fam x := by
    obtain ⟨h10, h11⟩ := hA x.2 hx2
    have h12 : (A x.2 hx2).W.c = B.c x := by
      rw [h11]
      funext e
      change _ = a e + b e * max x.2 (t₀ / 2)
      rw [hx1]
    exact weightFamily_ext h10 h12
  have hidx (i : Fin (P.sec k).N) :
      idx ((P.sec k).N + (P.sec k).M) κ ((P.sec k).lines i) = n i := rfl
  have h10 := (A x.2 hx2).val_eq (hL x.2 hx2) hx3 hx4 (n := idx _ κ) (fun i => hn1 i)
    fun j hj => by
      refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) j hj
      · exact absurd ⟨i, rfl⟩ hi
      · have h11 := h2 i i.2
        change (dgt κ ((P.sec k).N + i) : ℤ) - 6 = 0
        rw [h11]
        rfl
  simp only [hidx] at h10
  rw [P.value_eq hκ, Prob.val, h10, WeightFamily.Params.normJ, hW, FacetFamily.topS, hLp]
  have h11 : ((Real.Gamma ((P.L + 1) * (x.1 / 2) - ∑ i, (n i : ℝ)) : ℝ) : ℂ) =
      Complex.Gamma (((P.L + 1 : ℕ) : ℂ) * ((B.y x + 2 * (0 : ℕ)) / 2) - ∑ i, (n i : ℂ)) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    change _ = ((P.L + 1 : ℕ) : ℂ) * (((x.1 : ℂ) + 2 * (0 : ℕ)) / 2) - ∑ i, (n i : ℂ)
    push_cast
    ring
  have h12 : B.y x + 2 * ((0 : ℕ) : ℂ) = (x.1 : ℂ) := by
    change (x.1 : ℂ) + 2 * ((0 : ℕ) : ℂ) = x.1
    simp
  rw [← h11, h12]
  ring

end QED.DimReg.GaussCert
