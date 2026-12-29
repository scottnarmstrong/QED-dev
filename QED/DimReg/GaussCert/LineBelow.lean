/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineHol
public import QED.DimReg.GaussCert.LineSlope
public import QED.DimReg.LineBelow
import Mathlib.Tactic.Linarith

/-!
# Families of lines below the threshold

The external square of a problem `P` is `P.sq t = s₀ + s₁ t`, and the constants of the lines are
affine in `t`. `P.Below k R` says that the lines of the sector `k` are below the threshold for all
`t` with the property `R`.

* `Prob.Shell.below`: **no new finite check is needed**. If the family passes the check on the mass
  shell, and the constants do not depend on `t`, then the family with the external square
  `s₀ + s₁ t` is below the threshold for all `t` with `1 + s₀ + s₁ t > 0`;
* `Prob.Below.fine`: every label has a value, so the relations of integration by parts hold;
* `Prob.Below.val_zero`: the labels with the value `0`, from the lists of `Prob.zerosOk`;
* `Prob.Below.isBigO_val`, `Prob.Below.packPole`: **the value of every label is
  `O((d - 4) ^ (-L))`**, where `L` is the number of the loop momenta;
* `Prob.Below.ext_val`, `Prob.Below.ext_pack`: **every label** is `(d - 4) ^ (-L)` times a function
  of the dimension and the parameter that is holomorphic near `(4, t₀)`;
* `Prob.Below.hasDerivAt`, `Prob.Below.hasDerivAt_pack`: **the derivative in the external square**,
  as a sum of labels.
-/

@[expose] public section

open Matrix Filter Topology Asymptotics Finset QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.DimReg.LineCont.JetBound
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.DimReg.GaussCert

variable {P : Prob} {k : ℕ} {R : ℝ → Prop} {d t : ℝ}

/-- The lines whose constant is not `0`. -/
def Prob.Heavy (P : Prob) (k : ℕ) (i : Fin (P.sec k).N) : Prop :=
  ¬ (((P.sec k).var i).a = 0 ∧ ((P.sec k).var i).b = 0)

/-- **The lines of the sector `k` are below the threshold** for all `t` with `R t`. -/
structure Prob.Below (P : Prob) (k : ℕ) (R : ℝ → Prop) : Prop where
  line : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).isLine P.L = true
  photon : ∀ i : Fin (P.sec k).N, ¬ P.Heavy k i → ((P.sec k).var i).u.getD P.L 0 = 0
  base : ∃ b, IsBase (loopPart (P.vecs k)) b
  below : ∀ t, R t → LineCone.Below (P.vecs k) (P.Heavy k) (P.masses k t) (P.sq t)

/-- The same families with the external square `s₀ + s₁ t`. -/
def Prob.withSq (P : Prob) (s₀ s₁ : ℤ) : Prob := ⟨P.L, s₀, s₁, P.secs⟩

/-- **From the mass shell to other external squares.** The constants do not depend on `t`, and the
family passes the check on the mass shell. -/
theorem Prob.Shell.below {c D : ℤ} (h : P.Shell k c D)
    (hb : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).b = 0) (s₀ s₁ : ℤ) :
    (P.withSq s₀ s₁).Below k fun t => 0 < 1 + (s₀ + s₁ * t) := by
  obtain ⟨T, hT⟩ := exists_gt ((c : ℝ) / D)
  have hm (t : ℝ) : (fun i => ((P.sec k).form P.L t).m ((P.sec k).lines i)) =
      fun i : Fin (P.sec k).N => (((P.sec k).var i).a : ℝ) := funext fun i => by
    change (((P.sec k).var i).a : ℝ) + ((P.sec k).var i).b * t = _
    rw [hb i]
    simp
  have ho := h.shell.onShell (h.nonneg hT)
  have hs := h.signs_of hT
  rw [hm] at ho hs
  have hH (i : Fin (P.sec k).N) : 0 < (((P.sec k).var i).a : ℝ) ↔
      (P.withSq s₀ s₁).Heavy k i := by
    have h1 := ho.mass_nonneg i
    have h2 : (P.withSq s₀ s₁).Heavy k i ↔ ¬ ((P.sec k).var i).a = 0 := by
      change ¬ (((P.sec k).var i).a = 0 ∧ ((P.sec k).var i).b = 0) ↔ _
      simp [hb i]
    rw [h2]
    exact ⟨fun h3 h4 => by simp [h4] at h3, fun h3 =>
      lt_of_le_of_ne h1 fun h4 => h3 (by exact_mod_cast h4.symm)⟩
  refine ⟨h.shell.line, fun i hi => ?_, h.base, fun t ht => ?_⟩
  · have h1 : ((P.sec k).var i).a = 0 := by
      by_contra h2
      exact hi fun h3 => h2 h3.1
    refine (h.shell.kind i).elim id fun h2 => ?_
    rw [h1] at h2
    exact mul_self_eq_zero.1 h2.2.symm
  · have h1 := LineCone.Below.of_signs ho.loop ho.mass_nonneg hs one_pos ht
    have h2 : (P.withSq s₀ s₁).masses k t =
        fun i : Fin (P.sec k).N => (((P.sec k).var i).a : ℝ) * 1 := by
      simp only [mul_one]
      exact hm t
    rw [h2, ← funext fun i => propext (hH i)]
    exact h1

namespace Prob.Below

/-- The quadratic form of a line of a sector below the threshold is the square of its vector. -/
theorem form_eq (h : P.Below k R) (i : Fin (P.sec k).N) :
    ((P.sec k).form P.L t).B ((P.sec k).lines i) = vecMulVec (P.vecs k i) (P.vecs k i) :=
  Sec.form_line (h := (P.sec k).lines i) (h.line i)

/-- A line with the constant `0` has no external momentum. -/
theorem last_eq (h : P.Below k R) (i : Fin (P.sec k).N) (hi : ¬ P.Heavy k i) :
    P.vecs k i (Fin.last P.L) = 0 := by
  rw [Prob.vecs, Var.vec, Fin.val_last, h.photon i hi, Int.cast_zero]

/-- **Every label of the family has a value**, for irrational `d` and all `t` with `R t`. -/
theorem fine (h : P.Below k R) (hd : Irr d) (ht : R t) : P.Fine d t k :=
  ⟨(h.below t ht).lines ((P.sec k).form_symm P.L t) h.form_eq h.base _,
    (h.below t ht).valued hd h.last_eq ((P.sec k).form_symm P.L t) h.form_eq h.base⟩

/-! ### Labels with the value zero -/

/-- **The labels with the value zero**: if the powers of all lines outside the first mask are at
most `0`, and the pair passed the check, then the value is `0`. -/
theorem val_zero (h' : P.Below k R) {zs : List (ℕ × ℕ)} (h : P.zerosOk k zs = true)
    (hd : Irr d) (hd0 : 0 < d) (ht : R t)
    {z : ℕ × ℕ} (hz : z ∈ zs) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n)
    (hp : ∀ i : Fin (P.sec k).N, z.1.testBit i = false → n ((P.sec k).lines i) ≤ 0) :
    P.val d t k n = 0 := by
  have h1 := List.all_eq_true.1 h z hz
  let p : Finset (Fin (P.sec k).N) := univ.filter fun i => z.1.testBit i = true
  let q : Finset (Fin (P.sec k).N) := univ.filter fun i => z.2.testBit i = true
  -- the bases in the first mask
  have hin (b : Fin P.L → Fin (P.sec k).N)
      (hb : IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b)
      (hp : ∀ j, b j ∈ p) : ∃ l ∈ (P.bases k).filter fun b => b.all (Nat.testBit z.1),
        cntM z.2 l = cnt b q := by
    obtain ⟨σ, hσ⟩ := exists_mem_bases hb
    refine ⟨_, List.mem_filter.2 ⟨hσ, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro i hi
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hi
      exact (mem_filter.1 (hp (σ j))).2
    · rw [cntM_ofFn z.2 fun j => b (σ j), cnt_eq_sum, cnt_eq_sum]
      exact Equiv.sum_comp σ fun j => if b j ∈ q then 1 else 0
  have hoff : ∀ i ∉ p, n ((P.sec k).lines i) ≤ 0 := fun i hi => hp i (by
    simpa [p] using hi)
  refine (h'.below t ht).val_zero hd hd0 ((P.sec k).form_symm P.L t) h'.form_eq h'.base p hn hoff
    (S := q) fun ⟨b₀, hb₀, hp₀⟩ => ?_
  obtain ⟨l₀, hl₀, h2⟩ := hin b₀ hb₀ hp₀
  rw [zeroPair] at h1
  generalize ((P.bases k).filter fun b => b.all (Nat.testBit z.1)) = l at h1 hin hl₀
  cases l with
  | nil => simp at hl₀
  | cons l₁ l =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', List.all_eq_true] at h1
    obtain ⟨h3, h4, h5⟩ := h1
    refine ⟨cntM z.2 l₁, fun h0 => by simp [h0] at h4, fun i hi => ?_, fun b hb hpb => ?_⟩
    · have h6 := (mem_filter.1 hi).2
      rw [← h3] at h6
      change ((z.2 &&& (P.sec k).phot P.L : ℕ).testBit i) = true at h6
      rw [Nat.testBit_and, Bool.and_eq_true] at h6
      obtain ⟨h7, h8, h9⟩ := phot_spec h6.2
      refine ⟨by rw [Prob.vecs, Var.vec, Fin.val_last, h7, Int.cast_zero], ?_⟩
      change ((((P.sec k).var i).a : ℤ) : ℝ) + ((P.sec k).var i).b * t = 0
      rw [h8, h9]
      simp
    · obtain ⟨l', hl', h6⟩ := hin b hb hpb
      rw [← h6]
      rcases List.mem_cons.1 hl' with rfl | hl'
      · rfl
      · exact h5 l' hl'

/-! ### The order of the poles -/

/-- **A label as an integral of a family.** The value of a label is `0` near `d = 4`, or it is the
integral `J.jetJ n` for the lines `f` with positive powers. The coefficients and the polynomial are
affine in the parameter. -/
theorem exists_jet (h : P.Below k R) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {t₀ : ℝ} (hR : ∀ᶠ t in 𝓝 t₀, R t) :
    (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =ᶠ[l ×ˢ 𝓝 t₀] 0 ∨
    ∃ (N : ℕ) (f : Fin N ↪ Fin (P.sec k).N) (v : Fin N → Fin P.L → ℝ) (Hv : Fin N → Prop)
      (Phi : (Fin (P.L + 1) → Fin N) → Prop) (hK : Kinds v Hv (fun _ => False) Phi)
      (h0 : ∃ b, IsBase v b)
      (hv : ∀ i, v i ≠ 0) (hS : NonSplit v Hv fun _ => False)
      (A : LineCont.WeightFamily.Params (lineFamily hK h0 hv hS) (l ×ˢ 𝓝 t₀))
      (J : LineCont.JetBound.JetParams A ((P.sec k).N + (P.sec k).M)),
      ((∀ i, v i = loopPart (P.vecs k) (f i)) ∧ ∀ i, Hv i ↔ P.Heavy k (f i)) ∧
      (∀ i, J.g i = (P.sec k).lines (f i)) ∧ (∀ i, 1 ≤ n (J.g i)) ∧
      (∀ b ∉ Set.range J.g, n b ≤ 0) ∧ (∀ x, A.y x = x.1) ∧
      (∀ e : List ℕ, ∃ α β : ℝ, ∀ᶠ x in l ×ˢ 𝓝 t₀, A.c x e = α + β * x.2) ∧
      (∃ P₀ P₁ : MvPolynomial (Fin ((P.sec k).N + (P.sec k).M)) ℂ,
        ∀ᶠ x in l ×ˢ 𝓝 t₀, J.P x = P₀ + MvPolynomial.C (x.2 : ℂ) * P₁) ∧
      (∀ x, ∃ t : ℝ, J.P x = PolyJet.total ((P.sec k).form P.L t).polyU
        (((P.sec k).form P.L t).phi (P.sq t))) ∧
      (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =ᶠ[l ×ˢ 𝓝 t₀] J.jetJ n := by
  classical
  let S := P.sec k
  let u : Fin S.N → Fin (P.L + 1) → ℝ := P.vecs k
  have hR₀ : R t₀ := hR.self_of_nhds
  have hu (i : Fin S.N) : loopPart u i ≠ 0 := (h.below t₀ hR₀).loop i
  have hB (i : Fin S.N) : (S.form P.L 0).B (S.lines i) = Matrix.vecMulVec (u i) (u i) :=
    h.form_eq i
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
      tendsto_snd.eventually hR] with x h1 h2 h3
    refine ((h.below x.2 h3).val_zero h1 h2 (S.form_symm P.L x.2) h.form_eq h.base p hn hp
      (S := Z) fun hb => ?_)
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
  by_cases hN : NonSplit (loopPart (u ∘ f)) (P.Heavy k ∘ f) fun _ => False
  · refine .inr ?_
    obtain ⟨A, J, hJ, hy, hc, hP, hT, hval⟩ := exists_jet_below (B := (S.form P.L 0).B)
      (a := fun h => ((S.var h).a : ℝ)) (b := fun h => ((S.var h).b : ℝ)) (s₀ := P.s₀) (s₁ := P.s₁)
      (g₀ := S.lines) (g := f.trans S.lines) (u := u ∘ f) (Hv := P.Heavy k ∘ f)
      (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩) (fun i => hB (f i)) hR₀ hR
      (fun t ht => (h.below t ht).comp f) h0 hN
      (fun t ht => (h.below t ht).lines (S.form_symm P.L t) h.form_eq h.base (P.sq t))
      (fun d t hd ht => (h.fine hd ht).2) hl hi
    have hoff : ∀ b ∉ Set.range (f.trans S.lines), n b ≤ 0 := fun b hb => by
      by_cases h2 : b ∈ Set.range S.lines
      · obtain ⟨i, rfl⟩ := h2
        refine hp i fun h3 => hb ?_
        obtain ⟨j, rfl⟩ := hf' i h3
        exact ⟨j, rfl⟩
      · exact hn b h2
    have hn1 (i) : 1 ≤ n ((f.trans S.lines) i) := (mem_filter.1 (hf i)).2
    refine ⟨_, f, _, _, _, _, _, _, _, A, J, ⟨fun i => rfl, fun i => .rfl⟩,
      fun i => by rw [hJ]; rfl, by rwa [hJ], by rwa [hJ], hy, hc, hP,
      fun x => (hT x).imp fun t h => h.2, ?_⟩
    exact hval n hn1 hoff
  · rw [NonSplit] at hN
    push Not at hN
    obtain ⟨Z, ⟨i, hiZ⟩, hZ, hc⟩ := hN
    obtain ⟨b₀, hb₀⟩ := h0
    obtain ⟨b₁, j, hb₁, hj⟩ := hb₀.exists_mem (fun hi => hu (f i) hi)
    refine .inl (hzero (Z.map f) fun _ => ⟨cnt b₁ Z, ?_, fun i hi => ?_, fun b hb hbp => ?_⟩)
    · exact Nat.one_le_iff_ne_zero.1 (one_le_cnt (k := j) (by rwa [hj]))
    · obtain ⟨i, hi', rfl⟩ := mem_map.1 hi
      have h1 : ¬ P.Heavy k (f i) := (hZ i hi').1
      exact ⟨h.last_eq _ h1, not_not.1 h1⟩
    · choose b' hb' using fun j => hf' (b j) (hbp j)
      have h1 : b = f ∘ b' := (funext hb').symm
      subst h1
      have h2 : cnt (f ∘ b') (Z.map f) = cnt b' Z := by
        simp [cnt_eq_sum]
      rw [h2]
      exact le_antisymm (hc b₁ b' hb₁ hb) (hc b' b₁ hb hb₁)

/-- **The order of the pole of every label of a family** is at most the number of the loop momenta,
locally uniformly in the parameter. -/
theorem isBigO_val (h : P.Below k R) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {t₀ : ℝ} (hR : ∀ᶠ t in 𝓝 t₀, R t) :
    (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ P.L := by
  rcases h.exists_jet hn hl hi hR with h1 | ⟨N, f, v, Hv, Phi, hK, h0, hv, hS, A, J, -, -, hn1,
    -, hy, -, -, -, h1⟩
  · exact (isBigO_zero _ _).congr' h1.symm .rfl
  · refine (J.isBigO_jetJ_of_bound (fun m j hm => A.isBigO_normJ_of_rank
      (lineFamily_rank _ _ _ _) hm j) hn1).congr' h1.symm ?_
    exact .of_forall fun x => by beta_reduce; rw [hy]

/-- **The order of the pole of every packed label.** The only condition is that the powers of the
numerators are at most `0`: their digits are at most `6`. -/
theorem packPole (h : P.Below k R) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hk : κ / 16 ^ N = k) (hκ : ∀ a < N, (P.sec k).N ≤ a → dgt κ a ≤ 6) {l : Filter ℝ}
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (hR : ∀ᶠ t in 𝓝 t₀, R t) :
    P.PackPole N (l ×ˢ 𝓝 t₀) P.L κ := by
  have hoff : Off (P.sec k).lines (idx (P.sec k).K κ) := by
    intro b hb
    rw [mem_range_lines, not_lt] at hb
    have := hκ b (b.2.trans_eq hN) hb
    simp only [idx]
    omega
  refine (h.isBigO_val hoff hl hi hR).congr_left fun x => ?_
  rw [packVal_eq hN hk]

/-! ### Holomorphic extensions -/

/-- **Every label of a family near `d = 4`**: `(d - 4) ^ L` times its value has a holomorphic
extension in the dimension and the parameter. -/
theorem ext_val (h : P.Below k R) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (hR : ∀ᶠ t in 𝓝 t₀, R t) :
    Ext l t₀ P.L fun x => P.val x.1 x.2 k n := by
  rcases h.exists_jet hn hl hi hR with h1 | ⟨N, f, v, Hv, Phi, hK, h0, hv, hS, A, J, -, -, hn1,
    -, hy, hc, ⟨P₀, P₁, hP⟩, -, h1⟩
  · exact Ext.zero.congr h1.symm
  have ht : ∀ a b : ℂ, Ext l t₀ 0 fun x : ℝ × ℝ => a + b * (x.2 : ℂ) := fun a b =>
    .right (g := fun t => a + b * t) (.of_forall fun _ => by fun_prop)
  obtain ⟨m, h2⟩ := J.exists_ext_jetJ hl hy (fun e _ => by
      obtain ⟨α, β, h3⟩ := hc e.1
      refine (ht α β).congr (h3.mono fun x hx => ?_)
      beta_reduce
      rw [hx]
      push_cast
      rfl) (fun α => by
      refine (ht (P₀.coeff α) (P₁.coeff α)).congr (hP.mono fun x hx => ?_)
      beta_reduce
      rw [hx, AddMonoidAlgebra.coeff_add]
      exact congrArg (_ + ·) ((mul_comm _ _).trans (MvPolynomial.coeff_C_mul α (x.2 : ℂ) P₁).symm))
      hn1
  exact (h2.congr h1.symm).of_isBigO hl (ne_four_of_irr hi) (h.isBigO_val hn hl hi hR)

/-- **Every packed label** is `(d - 4) ^ (-L)` times a function with a holomorphic extension. -/
theorem ext_pack (h : P.Below k R) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hk : κ / 16 ^ N = k) (hκ : ∀ a < N, (P.sec k).N ≤ a → dgt κ a ≤ 6) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (hR : ∀ᶠ t in 𝓝 t₀, R t) :
    Ext l t₀ P.L fun x => P.packVal N x.1 x.2 κ :=
  (h.ext_val (off_idx hN hκ) hl hi hR).congr
    (.of_forall fun x => (packVal_eq (d := x.1) (t := x.2) hN hk).symm)

/-! ### The derivative in the external square -/

/-- **The derivative of a value**, for constants of the variables that do not depend on `t` and at a
point where the external square `P.sq t` is not `0`. Let `a v` be the constant of the variable `v`,
and let `I(n)` be the value. The derivative is `s₁ / (2 (P.sq t))` times
`(L d - 2 (∑ n v)) I(n) + 2 ∑ a v n v I(n + e_v)`. The sums run over all lines and numerators. -/
theorem hasDerivAt (h : P.Below k R)
    (hb : ∀ v : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var v).b = 0) (hd : Irr d) (h0 : 0 < d)
    (hR : ∀ᶠ s in 𝓝 t, R s) (hs : P.sq t ≠ 0) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n) :
    HasDerivAt (fun t => P.val d t k n) ((P.s₁ : ℂ) / (2 * (P.sq t : ℂ)) *
      ((P.L * d - 2 * ∑ v : Fin ((P.sec k).N + (P.sec k).M), (n v : ℂ)) * P.val d t k n +
        2 * ∑ v : Fin ((P.sec k).N + (P.sec k).M), (((P.sec k).var v).a : ℂ) * n v *
          P.val d t k (n + Pi.single v 1))) t := by
  have hf (s : ℝ) : (P.sec k).form P.L s = (P.sec k).form P.L t := by
    refine congrArg₂ GaussForm.mk rfl (funext fun v => ?_)
    rw [hb v]
    simp
  have hB (s : ℝ) (hs : R s) : LineCone.Below (P.vecs k) (P.Heavy k)
      (fun i => ((P.sec k).form P.L t).m ((P.sec k).lines i)) (P.sq s) := by
    rw [← hf s]
    exact h.below s hs
  have h1 := hasDerivAt_val_square (E := (P.sec k).form P.L t) (σ₀ := P.s₀) (σ := P.s₁) hd h0 hB
    hR hs h.last_eq ((P.sec k).form_symm P.L t) h.form_eq h.base hn
  refine (h1.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · change ((P.sec k).form P.L s).val _ d (P.sq s) n = _
    rw [hf s]
    rfl
  · have hm (v : Fin ((P.sec k).N + (P.sec k).M)) :
        ((P.sec k).form P.L t).m v = ((P.sec k).var v).a := by
      rw [Sec.form_m, hb v]
      simp
    simp only [hm, Complex.ofReal_intCast]
    rfl

/-- Raising a digit does not change the number of the family. -/
theorem div_add_pow {κ b K : ℕ} (h : dgt κ b ≤ 14) (hb : b < K) :
    (κ + 16 ^ b) / 16 ^ K = κ / 16 ^ K := by
  have hp : 0 < 16 ^ b := pow_pos (by norm_num) b
  unfold dgt at h
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hb
  rw [hc, show 16 ^ (b + c + 1) = 16 ^ b * (16 * 16 ^ c) by ring, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_div_right _ hp]
  congr 1
  omega

/-- **The derivative of a packed label** in the external square, under the conditions of
`hasDerivAt`. The powers are `n v = idx N κ v`, and the label with the power `n v + 1` is
`κ + 16 ^ v`. -/
theorem hasDerivAt_pack (h : P.Below k R)
    (hb : ∀ v : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var v).b = 0) (hd : Irr d) (h0 : 0 < d)
    (hR : ∀ᶠ s in 𝓝 t, R s) (hs : P.sq t ≠ 0) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hκ : P.Seed N k κ) :
    HasDerivAt (fun t => P.packVal N d t κ) ((P.s₁ : ℂ) / (2 * (P.sq t : ℂ)) *
      ((P.L * d - 2 * ∑ v : Fin N, (idx N κ v : ℂ)) * P.packVal N d t κ +
        2 * ∑ v : Fin N, (((P.sec k).var v).a : ℂ) * idx N κ v *
          P.packVal N d t (κ + 16 ^ (v : ℕ)))) t := by
  subst hN
  have h1 (v : Fin (P.sec k).K) : P.packVal (P.sec k).K d t (κ + 16 ^ (v : ℕ)) =
      P.val d t k (idx (P.sec k).K κ + Pi.single v 1) := by
    have h2 := (hκ.dig v v.2).2
    rw [Prob.packVal_eq rfl ((div_add_pow h2 v.2).trans hκ.sec), idx_add h2 v.2]
  simp only [h1, Prob.packVal_eq rfl hκ.sec]
  exact h.hasDerivAt hb hd h0 hR hs (hκ.off rfl)

end Prob.Below

end QED.DimReg.GaussCert

end
