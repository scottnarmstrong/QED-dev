/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterVtx
public import QED.ThreeLoopE.SetELetterConv
public import QED.ThreeLoopE.SetEMerge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The vertex blocks of the three-loop families and those of `j₂`

The letters `P`, `Q` of f3a, f3b, f3c, f3d, f3g contain a vertex block in which the line with the
external vertex is doubled. After the two parameters are replaced by their sum (`int_loop_merge`)
the block is a part of the vertex block of `j₂`, with the vertex on that line. For all photon
parameters `a, b > 0`, in this order:

* `vtx_j2a`: `aP + cP + aQ` is the vertex block of f2a;
* `vtx_j2b`: `2 dP + 4 bP` is the vertex block of f2b;
* `vtx_aQ`: `aQ` is `aP` with the photons exchanged.

`vtx_rel` is the relation of the letters, in the mean over the two photons.
-/

public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.Engine.CPoly

namespace QED.ChainProof.SetECrossMaj

/-! ### Traces in the parameters of the lines -/

/-- The trace `V` of the block `q` is the polynomial `W` in `d / 2, R₀₀, R₀₁, R₁₁, x₀, x₁, …`. -/
@[expose] def trEq (q : List (ℤ × ℤ)) (V W : CPoly) : Bool :=
  eqv (substL ((List.range (4 + 2 * q.length)).map (vtxXR q)) V) W &&
    V.usesOnly (List.range (4 + 2 * q.length))

theorem eval_trEq {q : List (ℤ × ℤ)} {V W : CPoly} (h : trEq q V W = true) (a b s : ℝ)
    (x : Fin q.length → ℝ) :
    V.eval (fun i => vtxAtom q a b s i x) = W.eval (vtxVar q a b s x) := by
  rw [trEq, Bool.and_eq_true] at h
  rw [← eval_of_eqv h.1, eval_substL]
  refine eval_of_usesOnly h.2 fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  exact (eval_vtxXR q a b s x i).symm

/-- A block with a numerator in the parameters of the lines. -/
@[expose] noncomputable def varVal (q : List (ℤ × ℤ)) (W : CPoly) (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin q.length), W.eval (vtxVar q a b (d / 2) x) *
    loopU (vtxU q) (vtxV q) a b x ^ (-(d / 2))

theorem vtxVal_eq {q : List (ℤ × ℤ)} {V W : CPoly} (h : trEq q V W = true) (d a b : ℝ) :
    vtxVal q V d a b = varVal q W d a b := by
  simp only [vtxVal, varVal, eval_trEq h]

section

variable {q : List (ℤ × ℤ)} (hq : VtxConv q) {d a b : ℝ} (hd : 4 < d) (ha : 0 < a) (hb : 0 < b)
include hq hd ha hb

theorem vtx_integrable (V : CPoly) : IntegrableOn (fun x => V.eval (fun i =>
    vtxAtom q a b (d / 2) i x) * loopU (vtxU q) (vtxV q) a b x ^ (-(d / 2)))
      (orth (Fin q.length)) :=
  (vtxBlock q a b (d / 2) ha hb (hq a b (d / 2) ha hb (by linarith))).integrable V

theorem var_integrable {V W : CPoly} (h : trEq q V W = true) :
    IntegrableOn (fun x => W.eval (vtxVar q a b (d / 2) x) *
      loopU (vtxU q) (vtxV q) a b x ^ (-(d / 2))) (orth (Fin q.length)) := by
  have := vtx_integrable hq hd ha hb V
  simpa only [eval_trEq h] using this

/-- A trace that is a sum. -/
theorem vtxVal_sum {V V₁ V₂ V₃ : CPoly} (c₁ c₂ c₃ : ℤ)
    (h : eqv V (CPoly.add (smul c₁ V₁) (CPoly.add (smul c₂ V₂) (smul c₃ V₃))) = true) :
    vtxVal q V d a b = c₁ * vtxVal q V₁ d a b + (c₂ * vtxVal q V₂ d a b +
      c₃ * vtxVal q V₃ d a b) := by
  have i := vtx_integrable hq hd ha hb
  simp only [vtxVal]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i V₂).const_mul _) ((i V₃).const_mul _)]
  refine Eq.trans ?_ (integral_add ((i V₁).const_mul _)
    (((i V₂).const_mul _).add ((i V₃).const_mul _)))
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [eval_of_eqv h, eval_add, eval_smul]
  ring

end

/-! ### Merged lines -/

/-- The first momenta of `n` lines. -/
@[expose] def uN (q : List (ℤ × ℤ)) (n : ℕ) (l : Fin n) : ℝ := (q.getD l (0, 0)).1

/-- The second momenta of `n` lines. -/
@[expose] def vN (q : List (ℤ × ℤ)) (n : ℕ) (l : Fin n) : ℝ := (q.getD l (0, 0)).2

/-- The variables `vtxVar` for `n` lines. -/
@[expose] noncomputable def varN (q : List (ℤ × ℤ)) (n : ℕ) (a b s : ℝ) (x : Fin n → ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => loopR (uN q n) (vN q n) a b x 0
  | 2 => loopR (uN q n) (vN q n) a b x 1
  | 3 => loopR (uN q n) (vN q n) a b x 2
  | k + 4 => if h : k < n then x ⟨k, h⟩ else 0

/-- The integrand of a block with `n` lines. -/
@[expose] noncomputable def intN (q : List (ℤ × ℤ)) (n : ℕ) (W : CPoly) (d a b : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  W.eval (varN q n a b (d / 2) x) * loopU (uN q n) (vN q n) a b x ^ (-(d / 2))

theorem varVal_eq {q : List (ℤ × ℤ)} {n : ℕ} (e : q.length = n) (W : CPoly) (d a b : ℝ) :
    varVal q W d a b = ∫ x in orth (Fin n), intN q n W d a b x := by
  subst e; rfl

theorem intN_integrable {q : List (ℤ × ℤ)} {n : ℕ} (e : q.length = n) (hq : VtxConv q)
    {V W : CPoly} (h : trEq q V W = true) {d a b : ℝ} (hd : 4 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (intN q n W d a b) (orth (Fin n)) := by
  subst e; exact var_integrable hq hd ha hb h

/-- The variables of the shorter list in those of the longer one. -/
@[expose] def skip (i r : ℕ) : CPoly := atomP (if r < 4 + i then r else r + 1)

/-- The condition that the lines `i` of `q` and `j` of `q'` can be merged, for the numerator
`W = xᵢ ^ k w`, where `w` does not contain the parameter of the merged line. -/
@[expose] def mergeOK (m : ℕ) (q q' : List (ℤ × ℤ)) (i j k : ℕ) (W w : CPoly) : Bool :=
  (List.range m).all (fun l => q.getD (if l < i then l else l + 1) (0, 0) = q'.getD l (0, 0)) &&
    (q.getD i (0, 0) = q'.getD j (0, 0) &&
      (w.usesOnly ((List.range (4 + m)).filter (· ≠ 4 + j)) &&
        eqv W (mul (pow (atomP (4 + i)) k) (substL ((List.range (4 + m)).map (skip i)) w))))

theorem succAbove_val {m : ℕ} (i : Fin (m + 1)) (l : Fin m) :
    (i.succAbove l : ℕ) = if (l : ℕ) < i then (l : ℕ) else l + 1 := by
  rw [Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

/-- **One merged pair**: `∫ xᵢ ^ k w` over the longer list is `∫ yⱼ ^ (k + 1) / (k + 1) w` over the
shorter one. -/
theorem merge_val {m : ℕ} {q q' : List (ℤ × ℤ)} (i : Fin (m + 1)) (j : Fin m) (k : ℕ)
    {W w : CPoly} (h : mergeOK m q q' i j k W w = true) {d a b : ℝ}
    (hI : IntegrableOn (intN q (m + 1) W d a b) (orth (Fin (m + 1)))) :
    IntegrableOn (intN q' m (mul (pow (atomP (4 + j)) (k + 1)) w) d a b) (orth (Fin m)) ∧
      ∫ y in orth (Fin m), intN q' m (mul (pow (atomP (4 + j)) (k + 1)) w) d a b y =
        (k + 1) * ∫ x in orth (Fin (m + 1)), intN q (m + 1) W d a b x := by
  simp only [mergeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' (l : Fin m) : q.getD (i.succAbove l) (0, 0) = q'.getD l (0, 0) := by
    rw [succAbove_val]; exact h1 l (List.mem_range.2 l.2)
  have hu (l : Fin m) : uN q (m + 1) (i.succAbove l) = uN q' m l := by simp only [uN, h1']
  have hv (l : Fin m) : vN q (m + 1) (i.succAbove l) = vN q' m l := by simp only [vN, h1']
  have hui : uN q (m + 1) i = uN q' m j := by simp only [uN, h2]
  have hvi : vN q (m + 1) i = vN q' m j := by simp only [vN, h2]
  have var4 (q : List (ℤ × ℤ)) {n : ℕ} (x : Fin n → ℝ) (l : Fin n) :
      varN q n a b (d / 2) x (4 + l) = x l := by
    rw [Nat.add_comm, varN]; simp
  have hW (x : Fin (m + 1) → ℝ) : W.eval (varN q (m + 1) a b (d / 2) x) =
      x i ^ k * w.eval (varN q' m a b (d / 2) (mg i j x)) := by
    rw [eval_of_eqv h4, eval_mul, eval_pow, eval_atomP, var4, eval_substL]
    congr 1
    refine eval_of_usesOnly h3 fun r hr => ?_
    obtain ⟨hr, hj⟩ := List.mem_filter.1 hr
    have hr := List.mem_range.1 hr
    have hj : r ≠ 4 + j := by simpa using hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
    change (skip i r).eval _ = _
    rw [skip, eval_atomP]
    have hR := loopR_mg hu hv hui hvi a b x
    match r, hr, hj with
    | 0, _, _ => rw [ite_eq_left (by omega)]; rfl
    | 1, _, _ => rw [ite_eq_left (by omega)]; exact hR 0
    | 2, _, _ => rw [ite_eq_left (by omega)]; exact hR 1
    | 3, _, _ => rw [ite_eq_left (by omega)]; exact hR 2
    | l + 4, hr, hj =>
      have hl : l < m := by omega
      have e1 : (if l + 4 < 4 + (i : ℕ) then l + 4 else l + 4 + 1) =
          4 + (i.succAbove ⟨l, hl⟩ : ℕ) := by
        rw [succAbove_val]; dsimp only; split <;> split <;> omega
      have hlj : (⟨l, hl⟩ : Fin m) ≠ j := fun e => hj (by rw [← e]; dsimp only; omega)
      rw [e1, var4, varN, dite_eq_left hl, mg, Pi.single_eq_of_ne hlj, add_zero]
  obtain ⟨r1, r2⟩ := int_loop_merge hu hv hui hvi k
    (w := fun y => w.eval (varN q' m a b (d / 2) y)) hW hI
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have e (y : Fin m → ℝ) : intN q' m (mul (pow (atomP (4 + j)) (k + 1)) w) d a b y =
      (k + 1) * (y j ^ (k + 1) / (k + 1) * w.eval (varN q' m a b (d / 2) y) *
        loopU (uN q' m) (vN q' m) a b y ^ (-(d / 2))) := by
    rw [intN, eval_mul, eval_pow, eval_atomP, var4]
    field_simp
  have e' : intN q' m (mul (pow (atomP (4 + j)) (k + 1)) w) d a b = _ := funext e
  refine ⟨e' ▸ r1.const_mul _, ?_⟩
  simp only [e]
  rw [integral_const_mul, ← r2]
  rfl

/-- The merged pair for two traces. -/
theorem vtxVal_merge {m : ℕ} {q q' : List (ℤ × ℤ)} (hq : VtxConv q) (e : q.length = m + 1)
    (e' : q'.length = m) (i : Fin (m + 1)) (j : Fin m) (k : ℕ) {V W w V' : CPoly}
    (h : trEq q V W = true) (hm : mergeOK m q q' i j k W w = true)
    (h' : trEq q' V' (mul (pow (atomP (4 + j)) (k + 1)) w) = true) {d a b : ℝ} (hd : 4 < d)
    (ha : 0 < a) (hb : 0 < b) : vtxVal q' V' d a b = (k + 1) * vtxVal q V d a b := by
  rw [vtxVal_eq h, vtxVal_eq h', varVal_eq e, varVal_eq e',
    (merge_val i j k hm (intN_integrable e hq h hd ha hb)).2]

/-! ### The blocks -/

section

variable {d a b : ℝ} (hd : 4 < d) (ha : 0 < a) (hb : 0 < b)
include hd ha hb

theorem j2aPV1_val : vtxVal j2aPq j2aPV1 d a b = vtxVal aPq aPV d a b := by
  have := vtxVal_merge (m := 3) aPq_conv rfl rfl 0 0 0 (W := aPV) (w := aPV) (V := aPV)
    (V' := j2aPV1) (q' := j2aPq) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hd ha hb
  simpa using this

theorem j2aPV2_val : vtxVal j2aPq j2aPV2 d a b = vtxVal cPq cPV d a b := by
  have := vtxVal_merge (m := 3) cPq_conv rfl rfl 1 1 0 (W := cPV) (w := cPV) (V := cPV)
    (V' := j2aPV2) (q' := j2aPq) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hd ha hb
  simpa using this

theorem j2aPV3_val : vtxVal j2aPq j2aPV3 d a b = vtxVal aQq aQV d a b := by
  have := vtxVal_merge (m := 3) aQq_conv rfl rfl 2 2 0 (W := aQV) (w := aQV) (V := aQV)
    (V' := j2aPV3) (q' := j2aPq) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hd ha hb
  simpa using this

omit hd ha hb in
/-- **Control**: with the trace of `P` of f3c doubled the identity fails. -/
theorem j2aPV2_control : trEq j2aPq j2aPV2 (mul (atomP 5) (smul 2 cPV)) = false := by
  decide +kernel

/-- **The vertex block of f2a.** -/
theorem vtx_j2a : vtxVal j2aPq j2aPCert.value d a b =
    vtxVal aPq aPV d a b + (vtxVal cPq cPV d a b + vtxVal aQq aQV d a b) := by
  rw [vtxVal_sum j2aPq_conv hd ha hb (V₁ := j2aPV1) (V₂ := j2aPV2) (V₃ := j2aPV3) 1 1 1
    (by decide +kernel), j2aPV1_val hd ha hb, j2aPV2_val hd ha hb, j2aPV3_val hd ha hb]
  simp

/-- The traces of f3b and f3g without the parameter of the doubled line. -/
@[expose] def bw : CPoly := [([1, 1, 1], 32), ([1, 2], 32), ([2, 1, 1], -64), ([2, 2], -64),
  ([4, 1, 1], 64), ([4, 2], 64), ([5, 1, 1], -32), ([5, 2], -32)]

theorem j2bPV1_val : vtxVal j2bPq j2bPV1 d a b = 2 * vtxVal bPq bPV d a b := by
  have := vtxVal_merge (m := 2) bPq_conv rfl rfl 1 0 1 (W := mul (atomP 5) bw) (w := bw)
    (V := bPV) (V' := j2bPV1) (q' := j2bPq) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hd ha hb
  rw [this]; norm_num

/-- The block `P` of f3d has two merged pairs. -/
theorem j2bPV2_val : vtxVal j2bPq j2bPV2 d a b = vtxVal dPq dPV d a b := by
  have h1 := merge_val (m := 3) (q := dPq) (q' := [(1, 0), (1, 1), (1, 1)]) 3 0 0 (W := dPV)
    (w := dPV) (by decide +kernel)
    (intN_integrable rfl dPq_conv (V := dPV) (by decide +kernel) hd ha hb)
  have h2 := merge_val (m := 2) (q := [(1, 0), (1, 1), (1, 1)]) (q' := j2bPq) 2 1 0
    (w := mul (atomP 4) dPV) (by decide +kernel) h1.1
  rw [vtxVal_eq (V := dPV) (W := dPV) (by decide +kernel), varVal_eq (n := 4) rfl,
    vtxVal_eq (W := mul (pow (atomP (4 + (1 : Fin 2))) (0 + 1)) (mul (atomP 4) dPV))
      (by decide +kernel), varVal_eq (n := 2) rfl, h2.2, h1.2]
  simp

/-- **The vertex block of f2b.** -/
theorem vtx_j2b : vtxVal j2bPq j2bPCert.value d a b =
    2 * vtxVal dPq dPV d a b + 4 * vtxVal bPq bPV d a b := by
  rw [vtxVal_sum j2bPq_conv hd ha hb (V₁ := j2bPV1) (V₂ := j2bPV2) (V₃ := j2bPV1) 1 2 1
    (by decide +kernel), j2bPV1_val hd ha hb, j2bPV2_val hd ha hb]
  push_cast
  ring

end

/-! ### Other names of the lines and of the photons -/

section

variable {n : ℕ} (u v : Fin n → ℝ) (a b : ℝ) (x : Fin n → ℝ) (e : Equiv.Perm (Fin n))

theorem loopU_perm : loopU (u ∘ e) (v ∘ e) a b (x ∘ e) = loopU u v a b x := by
  simp only [loopU, loop00, loop01, loop11, Function.comp_apply]
  rw [Equiv.sum_comp e fun l => x l * u l ^ 2, Equiv.sum_comp e fun l => x l * v l ^ 2,
    Equiv.sum_comp e fun l => x l * (u l * v l)]

theorem loopR_perm (r : ℕ) : loopR (u ∘ e) (v ∘ e) a b (x ∘ e) r = loopR u v a b x r := by
  simp only [loopR, loopU_perm]
  simp only [loop00, loop01, loop11, Function.comp_apply]
  rw [Equiv.sum_comp e fun l => x l * u l ^ 2, Equiv.sum_comp e fun l => x l * v l ^ 2,
    Equiv.sum_comp e fun l => x l * (u l * v l)]

theorem loop01_swap : loop01 v u x = loop01 u v x := by
  simp only [loop01, mul_comm (v _)]

theorem loopU_swap : loopU v u b a x = loopU u v a b x := by
  simp only [loopU, loop01_swap u v x, loop00, loop11]
  ring

end

/-- The block `P` of f3g is that of f3b with other names of the lines. -/
theorem vtx_gP (d a b : ℝ) : vtxVal gPq gPV d a b = vtxVal bPq bPV d a b := by
  let e : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  rw [vtxVal_eq (W := mul (atomP 4) bw) (by decide +kernel), varVal_eq (n := 3) rfl,
    vtxVal_eq (V := bPV) (W := mul (atomP 5) bw) (by decide +kernel), varVal_eq (n := 3) rfl,
    ← integral_orth_perm e (intN bPq 3 _ d a b)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hu : uN bPq 3 = uN gPq 3 ∘ e := by funext l; fin_cases l <;> rfl
  have hv : vN bPq 3 = vN gPq 3 ∘ e := by funext l; fin_cases l <;> rfl
  have hw : bw.eval (varN bPq 3 a b (d / 2) (x ∘ e)) = bw.eval (varN gPq 3 a b (d / 2) x) :=
    eval_of_usesOnly (l := [0, 1, 2]) (by decide) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp only [varN, hu, hv, loopR_perm]
  have hx : varN bPq 3 a b (d / 2) (x ∘ e) 5 = varN gPq 3 a b (d / 2) x 4 := rfl
  simp only [intN, eval_mul, eval_atomP, hw, hx]
  rw [hu, hv, loopU_perm]

/-- **The block `Q` of f3a is the block `P` with the photons exchanged.** -/
theorem vtx_aQ (d a b : ℝ) : vtxVal aQq aQV d a b = vtxVal aPq aPV d b a := by
  rw [vtxVal_eq (W := aQV) (by decide +kernel), varVal_eq (n := 4) rfl,
    vtxVal_eq (V := aPV) (W := aPV) (by decide +kernel), varVal_eq (n := 4) rfl,
    ← integral_orth_perm Fin.revPerm (intN aPq 4 _ d b a)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hu : uN aPq 4 = vN aQq 4 ∘ Fin.revPerm := by funext l; fin_cases l <;> rfl
  have hv : vN aPq 4 = uN aQq 4 ∘ Fin.revPerm := by funext l; fin_cases l <;> rfl
  have hR : eqv aPV (substL [atomP 0, atomP 3, atomP 2, atomP 1] aQV) = true := by
    decide +kernel
  have hw : aPV.eval (varN aPq 4 b a (d / 2) (x ∘ Fin.revPerm)) =
      aQV.eval (varN aQq 4 a b (d / 2) x) := by
    rw [eval_of_eqv hR, eval_substL]
    refine eval_of_usesOnly (l := [0, 1, 2, 3]) (by decide) fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, eval_atomP, varN, hu, hv, loopR_perm]
    · simp only [loopR, loopU_swap, loop00, loop11]
    · simp only [loopR, loopU_swap, loop01_swap (uN aQq 4)]
    · simp only [loopR, loopU_swap, loop00, loop11]
  simp only [intN, hw]
  rw [hu, hv, loopU_perm, loopU_swap]

/-- **The vertex blocks of the three-loop families add up to those of `j₂`**, in the mean over the
two photons. -/
theorem vtx_rel {d a b : ℝ} (hd : 4 < d) (ha : 0 < a) (hb : 0 < b) (S : ℝ → ℝ → ℝ)
    (hS : ∀ a b, S a b = vtxVal aPq aPV d a b + vtxVal aQq aQV d a b +
      2 * vtxVal cPq cPV d a b + 2 * vtxVal dPq dPV d a b + 2 * vtxVal dQq dQV d a b +
      2 * vtxVal bPq bPV d a b + vtxVal gPq gPV d a b + vtxVal gQq gQV d a b) :
    S a b + S b a =
      2 * vtxVal j2aPq j2aPCert.value d a b + vtxVal j2bPq j2bPCert.value d a b +
        (2 * vtxVal j2aPq j2aPCert.value d b a + vtxVal j2bPq j2bPCert.value d b a) := by
  have h1 (a b : ℝ) : vtxVal dQq dQV d a b = vtxVal aPq aPV d a b := rfl
  have h2 (a b : ℝ) : vtxVal gQq gQV d a b = vtxVal bPq bPV d a b := rfl
  rw [hS, hS, vtx_j2a hd ha hb, vtx_j2a hd hb ha, vtx_j2b hd ha hb, vtx_j2b hd hb ha]
  simp only [h1, h2, vtx_gP, vtx_aQ]
  ring

/-- **The same with the damping**, in the form of the letters. -/
theorem vtxDamp_rel : ∀ d : ℝ, 4 < d → d < 5 → ∀ x y : ℝ, 0 < x → 0 < y →
    (vtxDamp aPq aPV d x y + vtxDamp aQq aQV d x y + 2 * vtxDamp cPq cPV d x y +
      2 * vtxDamp dPq dPV d x y + 2 * vtxDamp dQq dQV d x y + 2 * vtxDamp bPq bPV d x y +
      vtxDamp gPq gPV d x y + vtxDamp gQq gQV d x y) +
    (vtxDamp aPq aPV d y x + vtxDamp aQq aQV d y x + 2 * vtxDamp cPq cPV d y x +
      2 * vtxDamp dPq dPV d y x + 2 * vtxDamp dQq dQV d y x + 2 * vtxDamp bPq bPV d y x +
      vtxDamp gPq gPV d y x + vtxDamp gQq gQV d y x) =
    (2 * vtxDamp j2aPq j2aPCert.value d x y + vtxDamp j2bPq j2bPCert.value d x y) +
      (2 * vtxDamp j2aPq j2aPCert.value d y x + vtxDamp j2bPq j2bPCert.value d y x) := by
  intro d h4 _ x y hx hy
  have h := congrArg (fun t : ℝ => ((Real.exp (-(x + y)) * t : ℝ) : ℂ))
    (vtx_rel h4 hx hy _ fun _ _ => rfl)
  simp only [vtxDamp, Complex.ofReal_re, add_comm y x]
  push_cast at h ⊢
  linear_combination h

end QED.ChainProof.SetECrossMaj
