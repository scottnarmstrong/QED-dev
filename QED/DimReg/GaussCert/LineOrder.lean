/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LinePole
public import QED.DimReg.GaussCert.LineSector
public import QED.DimReg.GaussCert.Relation
import Mathlib.Tactic.Linarith

/-!
# The order of the poles of all labels of a family of lines on the mass shell

`Prob.Shell.isBigO_val`: **the value of every label of a family is `O((d - 4) ^ (-L))`**, where `L`
is the number of the loop momenta, for `d → 4` along dimensions that are not rational, locally
uniformly in the parameter `t`. The label may have any powers of the lines, positive or not, and
any numerators. There is no table, and there is no list of sectors.

A label belongs to the lines with positive powers. If these lines do not span the loop momenta, or
if photons among them split off, then the value is `0`. In the other case it is the theorem
`GaussForm.isBigO_val_affine` for these lines.

`Prob.PackPole` is the statement for a packed label.
-/

@[expose] public section

open Filter Topology Asymptotics Finset QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.DimReg.GaussCert

variable {P : Prob} {k : ℕ} {c D : ℤ}

/-- **A label as an integral of a family.** The value of a label is `0` near `d = 4`, or it is the
integral `J.jetJ n` for the lines `f` with positive powers. The coefficients and the polynomial are
affine in the parameter. -/
theorem Prob.Shell.exists_jet (h : P.Shell k c D) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {t₀ : ℝ} (ht₀ : (c : ℝ) / D < t₀) :
    (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =ᶠ[l ×ˢ 𝓝 t₀] 0 ∨
    ∃ (N : ℕ) (f : Fin N ↪ Fin (P.sec k).N) (v : Fin N → Fin P.L → ℝ) (Hv El : Fin N → Prop)
      (Phi : (Fin (P.L + 1) → Fin N) → Prop) (hK : Kinds v Hv El Phi) (h0 : ∃ b, IsBase v b)
      (hv : ∀ i, v i ≠ 0) (hS : NonSplit v Hv El)
      (A : LineCont.WeightFamily.Params (lineFamily hK h0 hv hS) (l ×ˢ 𝓝 t₀))
      (J : LineCont.JetBound.JetParams A ((P.sec k).N + (P.sec k).M)),
      ((∀ i, v i = loopPart (fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) (f i)) ∧
        (∀ i, El i ↔ ((P.sec k).var (f i)).vec P.L (Fin.last P.L) ≠ 0) ∧
        ∀ i, Hv i ↔ ((P.sec k).var (f i)).vec P.L (Fin.last P.L) = 0 ∧
          0 < (((P.sec k).var (f i)).a : ℝ) + ((P.sec k).var (f i)).b * t₀) ∧
      (∀ i, J.g i = (P.sec k).lines (f i)) ∧ (∀ i, 1 ≤ n (J.g i)) ∧
      (∀ b ∉ Set.range J.g, n b ≤ 0) ∧ (∀ x, A.y x = x.1) ∧
      (∀ e : List ℕ, ∃ α β : ℝ, ∀ᶠ x in l ×ˢ 𝓝 t₀, A.c x e = α + β * x.2) ∧
      (∃ P₀ P₁ : MvPolynomial (Fin ((P.sec k).N + (P.sec k).M)) ℂ,
        ∀ᶠ x in l ×ˢ 𝓝 t₀, J.P x = P₀ + MvPolynomial.C (x.2 : ℂ) * P₁) ∧
      (∀ x, ∃ t : ℝ, J.P x = PolyJet.total ((P.sec k).form P.L t).polyU
        (((P.sec k).form P.L t).phi (-1))) ∧
      (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =ᶠ[l ×ˢ 𝓝 t₀] J.jetJ n := by
  classical
  let S := P.sec k
  let u : Fin S.N → Fin (P.L + 1) → ℝ := fun i => (S.var i).vec P.L
  have ho (t : ℝ) (ht : (c : ℝ) / D < t) :
      OnShell u fun i => ((S.var i).a : ℝ) + ((S.var i).b : ℝ) * t := h.shell.onShell (h.nonneg ht)
  have hsg (t : ℝ) (ht : (c : ℝ) / D < t) :
      Signs u fun i => ((S.var i).a : ℝ) + ((S.var i).b : ℝ) * t := h.signs_of ht
  have hB (i : Fin S.N) : (S.form P.L 0).B (S.lines i) = Matrix.vecMulVec (u i) (u i) :=
    h.shell.form_eq i
  have hab (i : Fin S.N) : (0 : ℝ) ≤ (S.var i).a ∧ (0 : ℝ) ≤ (S.var i).b := by
    have h1 := h.shell.line i
    simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨by exact_mod_cast h1.2.1, by exact_mod_cast h1.2.2.1⟩
  -- the lines with positive powers
  let p : Finset (Fin S.N) := univ.filter fun i => 1 ≤ n (S.lines i)
  have hp (i : Fin S.N) (hi : i ∉ p) : n (S.lines i) ≤ 0 := by
    have : ¬ 1 ≤ n (S.lines i) := fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
    omega
  let f : Fin p.card ↪ Fin S.N := (p.orderEmbOfFin rfl).toEmbedding
  have hf (i : Fin p.card) : f i ∈ p := p.orderEmbOfFin_mem rfl i
  have hf' (i : Fin S.N) (hi : i ∈ p) : ∃ j, f j = i := by
    have h1 : i ∈ Set.range (p.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    exact h1
  -- the labels with the value zero
  have hzero (Z : Finset (Fin S.N)) (hZ : (∃ b, IsBase (loopPart u) b ∧ ∀ j, b j ∈ p) →
      ∃ r ≠ 0, (∀ i ∈ Z, u i (Fin.last P.L) = 0 ∧ (S.var i).a = 0 ∧ (S.var i).b = 0) ∧
        ∀ b, IsBase (loopPart u) b → (∀ j, b j ∈ p) → cnt b Z = r) :
      (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =ᶠ[l ×ˢ 𝓝 t₀] 0 := by
    filter_upwards [tendsto_fst.eventually hi,
      (tendsto_fst.mono_right hl).eventually (lt_mem_nhds (show (0 : ℝ) < 4 by norm_num)),
      tendsto_snd.eventually (lt_mem_nhds ht₀)] with x h1 h2 h3
    refine (val_zero_of_mask h1 h2 (ho x.2 h3) (S.form_symm P.L x.2) hB h.base p hn hp (S := Z)
      fun hb => ?_)
    obtain ⟨r, hr, h4, h5⟩ := hZ hb
    refine ⟨r, hr, fun i hi => ⟨(h4 i hi).1, ?_⟩, h5⟩
    change (((S.var i).a : ℤ) : ℝ) + ((S.var i).b : ℤ) * x.2 = 0
    rw [(h4 i hi).2.1, (h4 i hi).2.2]
    simp
  by_cases h0 : ∃ b, IsBase (loopPart (u ∘ f)) b
  swap
  · refine .inl (hzero ∅ fun ⟨b, hb, hbp⟩ => absurd ?_ h0)
    choose b' hb' using fun j => hf' (b j) (hbp j)
    exact ⟨b', by rwa [← funext hb'] at hb⟩
  by_cases hN : NonSplit (loopPart (u ∘ f))
      (IsHeavy (u ∘ f) fun i => ((S.var (f i)).a : ℝ) + ((S.var (f i)).b : ℝ) * t₀)
      (IsElectron (u ∘ f))
  · refine .inr ?_
    obtain ⟨A, J, hJ, hy, hc, hP, hT, hval⟩ := exists_jet_affine (B := (S.form P.L 0).B)
      (a := fun h => ((S.var h).a : ℝ)) (b := fun h => ((S.var h).b : ℝ)) (g₀ := S.lines)
      (g := f.trans S.lines) (u := u ∘ f) (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
      (fun i => hB (f i)) (fun i => (hab (f i)).2) ht₀
      (fun t ht => (ho t ht).comp f) (fun t ht => (hsg t ht).comp f.injective) h0 hN
      (fun t ht => (ho t ht).lines (S.form_symm P.L t) hB h.base (-1))
      (fun d t hd ht => (ho t ht).valued hd (hsg t ht) (S.form_symm P.L t) hB h.base) hl hi
    have hoff : ∀ b ∉ Set.range (f.trans S.lines), n b ≤ 0 := fun b hb => by
      by_cases h2 : b ∈ Set.range S.lines
      · obtain ⟨i, rfl⟩ := h2
        refine hp i fun h3 => hb ?_
        obtain ⟨j, rfl⟩ := hf' i h3
        exact ⟨j, rfl⟩
      · exact hn b h2
    have hn1 (i) : 1 ≤ n ((f.trans S.lines) i) := (mem_filter.1 (hf i)).2
    refine ⟨_, f, _, _, _, _, _, _, _, _, A, J, ⟨fun i => rfl, fun i => .rfl, fun i => .rfl⟩,
      fun i => by rw [hJ]; rfl, by rwa [hJ], by rwa [hJ], hy, hc, hP,
      fun x => (hT x).imp fun t h => h.2, ?_⟩
    refine (EventuallyEq.of_eq (funext fun x => ?_)).trans (hval n hn1 hoff)
    rw [Prob.val, h.sq]
    rfl
  · rw [NonSplit] at hN
    push Not at hN
    obtain ⟨Z, ⟨i, hiZ⟩, hZ, hc⟩ := hN
    obtain ⟨b₀, hb₀⟩ := h0
    obtain ⟨b₁, j, hb₁, hj⟩ := hb₀.exists_mem (((ho t₀ ht₀).comp f).loop i)
    refine .inl (hzero (Z.map f) fun _ => ⟨cnt b₁ Z, ?_, fun i hi => ?_, fun b hb hbp => ?_⟩)
    · exact Nat.one_le_iff_ne_zero.1 (one_le_cnt (k := j) (by rwa [hj]))
    · obtain ⟨i, hi', rfl⟩ := mem_map.1 hi
      obtain ⟨h1, h2⟩ := hZ i hi'
      have h3 : u (f i) (Fin.last P.L) = 0 := not_not.1 h2
      have h4 : ¬ 0 < ((S.var (f i)).a : ℝ) + ((S.var (f i)).b : ℝ) * t₀ := fun h4 => h1 ⟨h3, h4⟩
      obtain ⟨h5, h6⟩ := hab (f i)
      have h7 : (0 : ℝ) < t₀ := lt_of_le_of_lt
        (div_nonneg (by exact_mod_cast h.num) (by exact_mod_cast h.den.le)) ht₀
      have h8 := mul_nonneg h6 h7.le
      have h9 : ((S.var (f i)).b : ℝ) * t₀ = 0 := by linarith
      have h10 : ((S.var (f i)).a : ℝ) = 0 := by linarith
      exact ⟨h3, by exact_mod_cast h10, by
        exact_mod_cast (mul_eq_zero.1 h9).resolve_right h7.ne'⟩
    · choose b' hb' using fun j => hf' (b j) (hbp j)
      have h1 : b = f ∘ b' := (funext hb').symm
      subst h1
      have h2 : cnt (f ∘ b') (Z.map f) = cnt b' Z := by
        simp [cnt_eq_sum]
      rw [h2]
      exact le_antisymm (hc b₁ b' hb₁ hb) (hc b' b₁ hb hb₁)

/-- **The order of the pole of every label of a family** is at most the number of the loop momenta,
locally uniformly in the parameter. -/
theorem Prob.Shell.isBigO_val (h : P.Shell k c D) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {t₀ : ℝ} (ht₀ : (c : ℝ) / D < t₀) :
    (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ P.L := by
  rcases h.exists_jet hn hl hi ht₀ with h1 | ⟨N, f, v, Hv, El, Phi, hK, h0, hv, hS, A, J, -, -, hn1,
    -, hy, -, -, -, h1⟩
  · exact (isBigO_zero _ _).congr' h1.symm .rfl
  · refine (J.isBigO_jetJ_of_bound (fun m j hm => A.isBigO_normJ_of_rank
      (lineFamily_rank _ _ _ _) hm j) hn1).congr' h1.symm ?_
    exact .of_forall fun x => by beta_reduce; rw [hy]

/-! ### Packed labels -/

/-- **The order of the pole of a packed label** with `N` digits is at most `p` along `l`, where the
pairs are `(d, t)`. -/
def Prob.PackPole (P : Prob) (N : ℕ) (l : Filter (ℝ × ℝ)) (p κ : ℕ) : Prop :=
  (fun x : ℝ × ℝ => P.packVal N x.1 x.2 κ) =O[l] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p

/-- The bound at one value of the parameter. -/
theorem Prob.PackPole.at_const {N p κ : ℕ} {l : Filter ℝ} {t : ℝ}
    (h : P.PackPole N (l ×ˢ 𝓝 t) p κ) :
    (fun d : ℝ => P.packVal N d t κ) =O[l] fun d => (((d : ℂ) - 4)⁻¹) ^ p := by
  rw [Prob.PackPole] at h
  have h1 : Tendsto (fun d : ℝ => (d, t)) l (l ×ˢ 𝓝 t) := tendsto_id.prodMk tendsto_const_nhds
  simpa only [Function.comp_def] using h.comp_tendsto h1

/-- **The order of the pole of every packed label.** The only condition is that the powers of the
numerators are at most `0`: their digits are at most `6`. -/
theorem Prob.Shell.packPole (h : P.Shell k c D) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hk : κ / 16 ^ N = k) (hκ : ∀ a < N, (P.sec k).N ≤ a → dgt κ a ≤ 6) {l : Filter ℝ}
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : (c : ℝ) / D < t₀) :
    P.PackPole N (l ×ˢ 𝓝 t₀) P.L κ := by
  have hoff : Off (P.sec k).lines (idx (P.sec k).K κ) := by
    intro b hb
    rw [mem_range_lines, not_lt] at hb
    have := hκ b (b.2.trans_eq hN) hb
    simp only [idx]
    omega
  refine (h.isBigO_val hoff hl hi ht₀).congr_left fun x => ?_
  rw [packVal_eq hN hk]

end QED.DimReg.GaussCert

end
