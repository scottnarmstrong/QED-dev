/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.ConvBelow
public import QED.DimReg.GaussCert.Exchange
public import QED.FourLoop.GroupV.Bases
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FinCases

/-!
# The seventeen families of set 3 below the threshold

The mass of the electron is `1` and the external square is `p² = -z`. All statements hold for real
`z < 1`; the value `z = 0` is an ordinary point, except for the derivative.

For irrational `d` (and `d > 0` where it is needed):

* `below`, `fine`: every label has a value; `fine_one` is the same at `z = 1`;
* `ibp`, `relation`, `relation_pack`: all relations of integration by parts;
* `zero_pack`: the labels with the value `0`;
* `move_pack`: the relations between equivalent sectors, for `0 ≤ z < 1`;
* `slope_pack`: the derivative in `z` for `z ≠ 0`.

Near `d = 4`:

* `ext_label`: every label is `(d - 4) ^ (-4)` times a function that is holomorphic in the dimension
  and in `z`; `pole_label` is the bound `O((d - 4) ^ (-4))`;
* `limit_of_ext`: a function without a pole near each `(4, z₀)` has a limit for `d → 4`. **The limit
  is a real analytic function of `z`** on `z < 1`, and the derivatives converge too;
* `ext_mix`, `limit_mix`: a label that passes the check `Prob.mixOk` has no pole.

The function of a path from `z = 1` to `z = -∞` is written in the variable `t = 1 - z > 0`.
`eq_of_eq_near` extends an identity between analytic functions from a small interval to all `t > 0`,
so a differential equation has to be proved for `0 < z < 1` only.
-/

@[expose] public section

open Filter Topology Asymptotics Set QED.DimReg QED.DimReg.GaussCert QED.DimReg.GaussForm
open QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.GroupV

variable {d z : ℝ}

/-- **The families are below the threshold** for all `z < 1`. -/
theorem below (k : Fin 17) : prob.Below k fun z => z < 1 := by
  have hb : ∀ k : Fin 17, ∀ i : Fin (probShell.sec k).N, ((probShell.sec k).var i).b = 0 := by
    decide
  have h := (shell k).below (hb k) 0 (-1)
  exact ⟨h.line, h.photon, h.base, fun t ht => h.below t (by push_cast; linarith)⟩

/-- For irrational `d` and `z < 1`, the conditions `Prob.Fine` hold for every host, so every label
has a value. -/
theorem fine (hd : Irr d) (hz : z < 1) (k : Fin 17) : prob.Fine d z k := (below k).fine hd hz

/-- At `z = 1`, on the mass shell, every label has a value too. -/
theorem fine_one (hd : Irr d) (k : Fin 17) : prob.Fine d 1 k := by
  have h : probShell.Fine d 1 k := (shell k).fine hd (by norm_num)
  unfold Prob.Fine at h ⊢
  rw [sq_probShell] at h
  rw [sq_prob]
  exact h

/-! ### Relations -/

/-- **Integration by parts** in the host `k`: the momentum `j` is added to the loop momentum `i`;
`j = 4` is the external momentum. -/
theorem ibp (hd : Irr d) (hz : z < 1) (k : Fin 17) {i j : ℕ} (hi : i < 4) (hj : j ≤ 4)
    {n : Fin (prob.sec k).K → ℤ} (hn : Off (prob.sec k).lines n) :
    (if i = j then ((scal k).D : ℂ) * d else 0) * prob.val d z k n =
      ∑ v : Fin (prob.sec k).K, (n v : ℂ) *
        (∑ c : Fin (prob.sec k).K, (prob.relA k (scal k) i j v c : ℂ) *
            prob.val d z k (n + Pi.single v 1 - Pi.single c 1) +
          ((prob.relM k (scal k) i j v : ℂ) + prob.relT k (scal k) i j v * z) *
            prob.val d z k (n + Pi.single v 1)) :=
  Prob.ibp (scalOk k) (fine hd hz k) hi hj hn

/-- **The relations as lists of terms**, with coefficients that are affine in the powers and in
`1`, `d - 4`, `z`. -/
theorem relation (hd : Irr d) (hz : z < 1) (k : Fin 17) (o : ℕ) {i j : ℕ} (hi : i < 4) (hj : j ≤ 4)
    {n : Fin (prob.sec k).K → ℤ} (hn : Off (prob.sec k).lines n) :
    termSum (prob.relTerms k (scal k) o i j) (prob.val d z k) ((d : ℂ) - 4) z n = 0 :=
  Prob.relTerms_sum (scalOk k) (fine hd hz k) o hi hj hn

/-- **The relations for packed labels.** -/
theorem relation_pack (hd : Irr d) (hz : z < 1) (k : Fin 17) (o : ℕ) {i j : ℕ} (hi : i < 4)
    (hj : j ≤ 4) {κ : ℕ} (hκ : prob.Seed 14 k κ) :
    ((prob.relTerms k (scal k) o i j).map fun u => u.coeff ((d : ℂ) - 4) z 0 (idx 14 κ) *
      prob.packVal 14 d z (κ + shNum 14 u.sh - 16 ^ 14)).sum = 0 :=
  Prob.relTerms_pack (scalOk k) (fine hd hz k) (sec_K k) hκ o hi hj

/-- **The packed labels with the value `0`**: the number with all digits raised by one has no bit
in common with the mask of the lines outside a zero sector. -/
theorem zero_pack (hd : Irr d) (h0 : 0 < d) (hz : z < 1) (k : Fin 17) {y : ℕ × ℕ}
    (hy : y ∈ zeros k) {κ : ℕ} (hk : κ / 16 ^ 14 = k) (hκ : ∀ a < 14, dgt κ a ≤ 14)
    (hn : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    (hm : Nat.land (κ + upNum 14) (outMask 11 y.1) = 0) : prob.packVal 14 d z κ = 0 := by
  have hK := sec_K k
  have hN := sec_N k
  rw [Prob.packVal_eq hK hk]
  refine (below k).val_zero (zerosOk k) hd h0 hz hy
    (off_idx hK fun a ha h => hn a ha (by rwa [hN] at h)) fun i hi => ?_
  have h1 := zero_mask hκ hm (a := i) (by omega) (testBit_outMask (by omega) hi)
  change ((dgt κ i : ℕ) : ℤ) - 6 ≤ 0
  omega

section Move

variable {m : Chg} {k k' : Fin 17} {κ : ℕ}

/-- **The value of a label by values of labels in an equivalent sector**, for `0 ≤ z < 1`: `m` is a
change of the momenta from lines of the host `k` to lines of the host `k'`. -/
theorem move_pack (hd : Irr d) (h0 : 0 < d) (hz₀ : 0 ≤ z) (hz : z < 1) (hk : m.k = k)
    (hk' : m.k' = k') (h : prob.ChgOk m) (hκ : κ / 16 ^ 14 = k)
    (hl : ∀ a < 14, a ∈ m.ls.map Prod.fst → digSum 14 (m.num 14 κ) ≤ dgt κ a)
    (hn : ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt κ a ≤ 6) (hr : digSum 14 (m.num 14 κ) ≤ 6) :
    (m.D : ℂ) ^ digSum 14 (m.num 14 κ) * prob.packVal 14 d z κ =
      ((expn m.fs (m.num 14 κ)).map fun u => (u.2 : ℂ) * (z : ℂ) ^ (u.1 % 16) *
        prob.packVal 14 d z (m.base 14 κ - u.1 / 16)).sum :=
  Prob.move_pack h h0 hz₀ (hk ▸ fine hd hz k) (hk' ▸ fine hd hz k')
    (hk ▸ sec_K k) (hk' ▸ sec_K k') (hκ.trans hk.symm) hl hn hr

end Move

/-! ### The derivative in `z` -/

/-- **The derivative in `z` for packed labels**, for `z ≠ 0`. The powers are `n v = idx 14 κ v`, and
`2 z` times the derivative is `(4 d - 2 ∑ n v) I(n) + 2 ∑ n v I(n + e_v)`, where the second sum runs
over the variables with the constant `1`: the electrons. The label of `n + e_v` is `κ + 16 ^ v`. -/
theorem slope_pack (hd : Irr d) (h0 : 0 < d) (hz : z < 1) (hz₀ : z ≠ 0) (k : Fin 17) {κ : ℕ}
    (hκ : prob.Seed 14 k κ) : HasDerivAt (fun z => prob.packVal 14 d z κ)
      ((2 * (z : ℂ))⁻¹ * ((4 * d - 2 * ∑ v : Fin 14, (idx 14 κ v : ℂ)) * prob.packVal 14 d z κ +
        2 * ∑ v : Fin 14, (((prob.sec k).var v).a : ℂ) * idx 14 κ v *
          prob.packVal 14 d z (κ + 16 ^ (v : ℕ)))) z := by
  have hb : ∀ k : Fin 17, ∀ v : Fin ((prob.sec k).N + (prob.sec k).M),
      ((prob.sec k).var v).b = 0 := by decide
  have hsq : prob.sq z = -z := sq_prob z
  have h := (below k).hasDerivAt_pack (hb k) hd h0 (gt_mem_nhds hz)
    (by rw [hsq]; exact neg_ne_zero.2 hz₀) (sec_K k) hκ
  refine h.congr_deriv ?_
  have h1 : ((prob.s₁ : ℤ) : ℂ) / (2 * (prob.sq z : ℂ)) = (2 * (z : ℂ))⁻¹ := by
    have h2 : (z : ℂ) ≠ 0 := by exact_mod_cast hz₀
    rw [hsq, show prob.s₁ = -1 from rfl]
    push_cast
    field_simp
  rw [h1, prob_L]
  norm_num

/-! ### Labels near `d = 4` -/

variable {l : Filter ℝ}

/-- **The order of the pole of every packed label** is at most `4`, locally uniformly in `z < 1`. -/
theorem pole_label {κ : ℕ} (hk : κ / 16 ^ 14 < 17) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    prob.PackPole 14 (l ×ˢ 𝓝 z₀) 4 κ :=
  (below ⟨_, hk⟩).packPole (sec_K _) rfl (fun a ha h => hκ a ha (by rwa [sec_N] at h)) hl hi
    (gt_mem_nhds hz)

variable [l.NeBot]

/-- **Every packed label near `d = 4`**: `(d - 4) ^ 4` times the value has an extension that is
holomorphic in the dimension and in `z`, near each `(4, z₀)` with `z₀ < 1`. -/
theorem ext_label {κ : ℕ} (hk : κ / 16 ^ 14 < 17) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 4 fun x => prob.packVal 14 x.1 x.2 κ :=
  (below ⟨_, hk⟩).ext_pack (sec_K _) rfl (fun a ha h => hκ a ha (by rwa [sec_N] at h)) hl hi
    (gt_mem_nhds hz)

/-- **A packed label that passes the check** has no pole at `d = 4`. -/
theorem ext_mix {κ p : ℕ} {ws : List (ℕ × ℕ)} (hk : κ / 16 ^ 14 < 17)
    (hκ : prob.mixOk 14 baseTable κ p ws = true) (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {z₀ : ℝ} (hz : z₀ < 1) : Ext l z₀ 0 fun x => prob.packVal 14 x.1 x.2 κ :=
  (below ⟨_, hk⟩).ext_pack_of_mix (sec_K _) rfl (baseTable_eq ⟨_, hk⟩) hκ hl hi (gt_mem_nhds hz)

omit [l.NeBot] in
/-- The variable `t = 1 - z`. -/
theorem ext_one_sub {f : ℝ × ℝ → ℂ} {m : ℕ} {t₀ : ℝ} (h : Ext l (1 - t₀) m f) :
    Ext l t₀ m fun x => f (x.1, 1 - x.2) := by
  obtain ⟨G, hG, h1⟩ := h
  have h2 : Tendsto (fun p : ℂ × ℂ => (p.1, 1 - p.2)) (𝓝 ((4 : ℂ), (t₀ : ℂ)))
      (𝓝 ((4 : ℂ), ((1 - t₀ : ℝ) : ℂ))) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    push_cast
    rfl
  have h3 : Tendsto (fun x : ℝ × ℝ => (x.1, 1 - x.2)) (l ×ˢ 𝓝 t₀) (l ×ˢ 𝓝 (1 - t₀)) :=
    tendsto_fst.prodMk (((continuous_const.sub continuous_id).tendsto t₀).comp tendsto_snd)
  refine ⟨fun p => G (p.1, 1 - p.2), (h2.eventually hG).mono fun p hp => ⟨?_, hp.left, ?_⟩,
    (h3.eventually h1).mono fun x hx => ?_⟩
  · exact ContinuousAt.comp (f := fun p : ℂ × ℂ => (p.1, 1 - p.2)) (g := G) hp.cont (by fun_prop)
  · exact DifferentiableAt.comp (f := fun t : ℂ => 1 - t) (g := fun t => G (p.1, t)) p.2 hp.right
      (by fun_prop)
  · refine hx.trans (congrArg G (Prod.ext rfl ?_))
    simp [HolNear.cpt]

/-- **The limit of a function without a pole**, in the variable `t = 1 - z > 0`: it exists locally
uniformly in `t`, and is analytic in `t`. The derivatives in `t` converge to the derivative of the
limit. -/
theorem limit_of_ext {f : ℝ × ℝ → ℂ} (hl : l ≤ 𝓝 4) (hf : ∀ z₀ : ℝ, z₀ < 1 → Ext l z₀ 0 f) :
    ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g (Ioi 0) ∧ ∀ t₀ : ℝ, 0 < t₀ →
      Tendsto (fun x : ℝ × ℝ => f (x.1, 1 - x.2)) (l ×ˢ 𝓝 t₀) (𝓝 (g t₀)) ∧
      Tendsto (fun x : ℝ × ℝ => deriv (fun t : ℝ => f (x.1, 1 - t)) x.2)
        (l ×ˢ 𝓝 t₀) (𝓝 (deriv g t₀)) := by
  have h (t₀ : ℝ) (ht₀ : 0 < t₀) : Ext l t₀ 0 fun x => f (x.1, 1 - x.2) :=
    ext_one_sub (hf _ (sub_lt_self 1 ht₀))
  obtain ⟨g, h1, h2, h3⟩ := exists_limit hl h
  refine ⟨g, h1, fun t₀ ht₀ => ⟨h2 t₀ ht₀, ?_⟩⟩
  obtain ⟨G, hG, h4⟩ := h t₀ ht₀
  have h5 := h4.mono fun x h => show f (x.1, 1 - x.2) = G (HolNear.cpt x) by
    rw [← h, pow_zero, one_mul]
  rw [Filter.EventuallyEq.deriv_eq (h3 t₀ ht₀ G hG h5)]
  exact Ext.tendsto_deriv hl hG h5

/-- **The limit of a label that passes the check**, as in `limit_of_ext`. -/
theorem limit_mix {κ p : ℕ} {ws : List (ℕ × ℕ)} (hk : κ / 16 ^ 14 < 17)
    (hκ : prob.mixOk 14 baseTable κ p ws = true) (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g (Ioi 0) ∧ ∀ t₀ : ℝ, 0 < t₀ →
      Tendsto (fun x : ℝ × ℝ => prob.packVal 14 x.1 (1 - x.2) κ) (l ×ˢ 𝓝 t₀) (𝓝 (g t₀)) ∧
      Tendsto (fun x : ℝ × ℝ => deriv (fun t : ℝ => prob.packVal 14 x.1 (1 - t) κ) x.2)
        (l ×ˢ 𝓝 t₀) (𝓝 (deriv g t₀)) :=
  limit_of_ext (f := fun x => prob.packVal 14 x.1 x.2 κ) hl fun _ hz => ext_mix hk hκ hl hi hz

/-- **Uniqueness**: two analytic functions on `(0, ∞)` that agree on `(0, 1)` agree everywhere. In
terms of `z = 1 - t`: an identity for `0 < z < 1` holds for all `z < 1`. -/
theorem eq_of_eq_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (hg : AnalyticOnNhd ℝ g (Ioi 0))
    (h : ∀ t, 0 < t → t < 1 → f t = g t) {t : ℝ} (ht : 0 < t) : f t = g t :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioi
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num [mem_Ioi])
    (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num) : Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2))
      fun t ht => h t ht.1 ht.2) ht

end QED.FourLoop.GroupV

end
