/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopCheck
public import QED.FourLoop.LoopD.LineStart
public import QED.FourLoop.SetFour.TraceLongRun

/-!
# Group IV(d): from a run of the trace program to its list

The words of the open line are divided into parts, and each part has its own run. The modulus is
`2 ^ N - 1` for an odd `N` above `230 (boxL F + 1) ^ 2`, with fields of `46` bits.

* `lineTop`, `lineReader`: the powers of the lines, and how the labels are read;
* `LineFits`: the conditions on the entries of a list, from the conclusions of `fits`;
* `lineCheck`: the comparison of a run with its list. The program computes the start;
* `PartPass`: **the sum over the words of a part is the polynomial of the list**, for every real
  dimension;
* `partPass_of_checks`: **this follows from the checks of a run**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel
open QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceKernel (Vec Col Steps Read Tab Tabs)
open QED.FourLoop.LoopC (placeKey kind exists_entry s3_val Bare.runC_eq)

namespace QED.FourLoop.LoopD

/-! ### The labels -/

/-- The powers of the lines: `3` for the three lines `4`, `5`, `6`, and `1` for the others. -/
def lineTop (h : Fin 14) : ℕ :=
  if h.val = 4 ∨ h.val = 5 ∨ h.val = 6 then 3 else if h.val < 11 then 1 else 0

/-- The power of two in the reading of a label. -/
def lineA : ℕ := ∑ h : Fin 14, if h.val < 11 then lineTop h + 6 else 0

/-- **How the labels are read.** -/
def lineReader (F : Fin 3) : Read :=
  .mk (∑ t : Fin 14, if t.val = 8 ∨ t.val = 10 then 0 else (lineTop t + 6) * 16 ^ t.val)
    (∑ t : Fin 14, if t.val = 8 ∨ t.val = 10 then 0 else 15 * 16 ^ t.val) 8 7 230 10 7
    (230 * (boxL F + 1)) lineA

/-- **The conditions on the entries**: the digits of each label are at most the largest ones, the
two packed lines have digits from `7 - boxL F` on, there are at most five powers of the dimension,
and the coefficients fit into the fields. -/
structure LineFits (F : Fin 3) (L : List (ℕ × List ℤ)) : Prop where
  digit : ∀ e ∈ L, ∀ h : Fin 14, dgt e.1 h ≤ lineTop h + 6
  eight : ∀ e ∈ L, 7 - boxL F ≤ dgt e.1 8
  ten : ∀ e ∈ L, 7 - boxL F ≤ dgt e.1 10
  line : ∀ e ∈ L, TraceModel.lineSum e.1 ≤ lineA
  length : ∀ e ∈ L, e.2.length ≤ 5
  size : ∀ j, (L.map fun e => |e.2.getD j 0| * 2 ^ (lineA - TraceModel.lineSum e.1)).sum ≤ 2 ^ 45

/-- **The conclusions of `fits`** give the conditions, for the smallest digits `lo` and the largest
digits `up`. -/
theorem lineFits_of_entries {F : Fin 3} {L : List (ℕ × List ℤ)} {lo up b : ℕ}
    (hlo : 7 - boxL F ≤ lo / 16 ^ 8 % 16 ∧ 7 - boxL F ≤ lo / 16 ^ 10 % 16)
    (hup : ∀ h : Fin 14, up / 16 ^ h.val % 16 ≤ lineTop h + 6) (hb : b ≤ 2 ^ 45)
    (h1 : ∀ e ∈ L, FitsEntry lineA lo up 4 e)
    (h2 : ∀ j, (L.map (cost lineA j)).sum < (b : ℤ)) : LineFits F L where
  digit e he h := ((h1 e he).2.1 h (by omega)).2.trans (hup h)
  eight e he := hlo.1.trans ((h1 e he).2.1 8 (by norm_num)).1
  ten e he := hlo.2.trans ((h1 e he).2.1 10 (by norm_num)).1
  line e he := (h1 e he).2.2
  length e he := (h1 e he).1
  size j := (h2 j).le.trans (by exact_mod_cast hb : (b : ℤ) ≤ 2 ^ 45)

/-! ### The comparison -/

/-- The polynomial of a list. -/
noncomputable def lineRead (L : List (ℕ × List ℤ)) : PolyZ :=
  readPoly (fun h : Fin 14 => h.val) lineA (fun h => lineTop h + 6) (oneEntries L)

/-- The number of the fields. -/
def fieldsD (F : Fin 3) : ℕ := 230 * (boxL F + 1) ^ 2

theorem widthD_eq : ∀ F, widthD F (some 8) = 46 * 5 ∧
    widthD F (some 10) = 46 * (5 * (boxL F + 1)) ∧
    ∀ i ∈ ({none, some 8, some 10}ᶜ : Finset (Option (Fin 14))), widthD F i = 0 := by
  decide +kernel

/-- **Equal packed values give equal polynomials.** -/
theorem eq_lineRead_of_pack {F : Fin 3} {N : ℕ} (hN : fieldsD F < N) (ho : Odd N)
    {W : List LineWord} (hW : W.Sublist lineWords) {L : List (ℕ × List ℤ)} (hL : LineFits F L)
    (h : linePack (2 ^ N - 1) F (linePoly F W (coefP F)) =
      linePack (2 ^ N - 1) F (lineRead L)) : linePoly F W (coefP F) = lineRead L := by
  obtain ⟨h1, h2⟩ := computed_bounds (F := F) hW
  obtain ⟨w1, w2, w3⟩ := widthD_eq F
  have hK : ∀ F, ∀ i ∈ ({none, some 8, some 10}ᶜ : Finset (Option (Fin 14))),
      box F (kind i) < 16 := by decide +kernel
  have hb : ∀ F, box F (kind none) < 5 ∧ box F (kind (some 8)) < boxL F + 1 ∧
      box F (kind (some 10)) < boxL F + 1 ∧ boxL F ≤ 7 := by decide +kernel
  obtain ⟨b1, b2, b3, b4⟩ := hb F
  have hc : ∀ h : Fin 14, lineTop h + 6 < 16 := by decide +kernel
  refine eq_of_fields (B := 46) (K := {none, some 8, some 10}ᶜ) (pos := fun i => i.elim 0 Fin.val)
    (i₀ := none) (i₁ := some 8) (i₂ := some 10) (n₀ := 5) (n₁ := boxL F + 1) (n₂ := boxL F + 1)
    (c := 2 ^ 45) (c' := 2 ^ 45) ?_ (by decide) (by decide) (by decide) (compl_compl _) ?_ w3 rfl w1
    w2 (fun m hm => ?_) (fun m hm => ?_) h1
    (fun m => (abs_coeff_readPoly_le L m).trans (hL.size (m none))) (by norm_num)
    ((show _ = fieldsD F by rw [fieldsD]; ring).trans_lt hN) ho h
  · intro i hi j hj hij
    rcases i with _ | i
    · simp at hi
    rcases j with _ | j
    · simp at hj
    exact congrArg some (Fin.ext hij)
  · decide +kernel
  · exact ⟨fun i hi => (h2 m hm i).trans_lt (hK F i hi), (h2 m hm none).trans_lt b1,
      (h2 m hm (some 8)).trans_lt b2, (h2 m hm (some 10)).trans_lt b3⟩
  · obtain ⟨⟨e, he, h3⟩, h4⟩ := readPoly_exp hL.length hm
    refine ⟨fun i hi => ?_, h4, ?_, ?_⟩
    · rcases i with _ | i
      · simp at hi
      · have := hc i
        rw [h3]
        omega
    · have h5 : 7 - boxL F ≤ dgt e.1 (8 : Fin 14).val := hL.eight e he
      rw [h3, show lineTop 8 = 1 from rfl]
      omega
    · have h5 : 7 - boxL F ≤ dgt e.1 (10 : Fin 14).val := hL.ten e he
      rw [h3, show lineTop 10 = 1 from rfl]
      omega

/-- **The comparison of the program gives the polynomial of the list for every real dimension.** The
two sides of the comparison contain the same power of `3`. -/
theorem realHom_of_run {F : Fin 3} {N : ℕ} (hN : fieldsD F < N) (ho : Odd N) {W : List LineWord}
    (hW : W.Sublist lineWords) {L : List (ℕ × List ℤ)} (hL : LineFits F L) {u e : ℕ}
    (hu : (u : ZMod (2 ^ N - 1)) = 3 ^ e)
    (h : AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) *
        linePack (2 ^ N - 1) F (linePoly F W (coefP F)) =
      (L.map fun e => AddMonoidAlgebra.single ((lineReader F).key e.1)
        ((u : ZMod (2 ^ N - 1)) * 2 ^ (lineReader F).pos e.1 *
          (((poly e.2).eval ((2 ^ 46 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ N - 1)))).sum) (d : ℝ) :
    realHom d (linePoly F W (coefP F)) = listPoly d lineTop (oneEntries L) := by
  have h2 := packHom_readPoly (M := 2 ^ N - 1) (B := 46) (A := lineA) (a₁ := 8) (a₂ := 10)
    (w₁ := 230) (w₂ := 230 * (boxL F + 1)) (c₁ := 7) (c₂ := 7) (t₁ := 8) (t₂ := 10)
    (C := fun h => lineTop h + 6)
    (pl := fun h : Fin 14 => h.val) Fin.val_injective (by decide) rfl rfl rfl rfl rfl rfl
    (L.map fun e => (e.1, poly e.2)) fun e he t => by
      obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
      exact hL.digit e h0 t
  have h3 : (((L.map fun e => (e.1, poly e.2)).map fun e => Finsupp.single e.1 e.2).sum :
      ℕ →₀ Polynomial ℤ) = oneEntries L := by
    rw [oneEntries, List.map_map]
    rfl
  rw [h3, List.map_map] at h2
  obtain ⟨v, hv⟩ := isUnit_three ho e
  have h4 : AddMonoidAlgebra.single (0 : ℕ) ((v⁻¹ : (ZMod (2 ^ N - 1))ˣ) : ZMod (2 ^ N - 1)) *
      AddMonoidAlgebra.single 0 (u : ZMod (2 ^ N - 1)) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, hu, ← hv, Units.inv_mul]
    rfl
  have h5 := congrArg (AddMonoidAlgebra.single (0 : ℕ)
    ((v⁻¹ : (ZMod (2 ^ N - 1))ˣ) : ZMod (2 ^ N - 1)) * ·) h
  simp only [← mul_assoc, h4, one_mul] at h5
  have h6 : linePoly F W (coefP F) = lineRead L := by
    refine eq_lineRead_of_pack hN ho hW hL (h5.trans (Eq.trans ?_ h2.symm))
    rw [← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    rw [Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, hu, ← hv, mul_assoc,
      ← mul_assoc, Units.inv_mul, one_mul]
    push_cast
    rfl
  have h7 := realHom_readPoly d lineA lineTop (L := oneEntries L) fun κ hκ => by
    obtain ⟨e, he, rfl⟩ := exists_entry hκ
    exact ⟨hL.digit e he, hL.line e he⟩
  rw [h6]
  exact mul_left_cancel₀ (by rw [Ne, C_eq_zero]; positivity) h7

/-! ### The packed data -/

theorem startD_scale {C : Type*} [CommRing C] (F : Fin 3) (W : List LineWord) (u : C)
    (c : LineWord → C) : startD F W (fun s => u * c s) = (startD F W c).scale u := by
  have h : ((W.map fun w => .single (codeD F w.1)
      (.single (128 * openTag 4 (codeD F w.1)) (4 * (u * c w)))).sum : Cols C) =
      u • (W.map fun w => .single (codeD F w.1)
        (.single (128 * openTag 4 (codeD F w.1)) (4 * c w))).sum := by
    rw [List.smul_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun w _ => ?_)
    rw [Function.comp_apply, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
      mul_left_comm u]
  rw [startD, h, startD, Quad.scale, smul_zero]

/-- **The packed value of the sum over the words**, times `u`: the steps for the packed data, with
`u` in the coefficients of the words. The factors `x` of the lines and the scalar products `e` of
the lines with the letters may be anything. -/
theorem single_mul_linePoly (N : ℕ) (F : Fin 3) (b : Bool) {W : List LineWord}
    (hW : ∀ w ∈ W, w ∈ lineWords ∧ twoPD w.1 = b) (c : LineWord → PolyZ) (u : ZMod (2 ^ N - 1))
    (x : ℕ → AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)
    (e : ℕ → ℕ → AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ) :
    (({ dataD F b (AddMonoidAlgebra.single 0 (2 ^ 46)) (lineGram (2 ^ N - 1) F) with x := x } :
        Data (AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)).runC e (stepsD F)
      (startD F W fun s => AddMonoidAlgebra.single 0 u * linePack (2 ^ N - 1) F (c s))).s3 0 0 =
      AddMonoidAlgebra.single 0 u * linePack (2 ^ N - 1) F (linePoly F W c) := by
  have hG : (fun a b => linePack (2 ^ N - 1) F (gramP F a b)) = lineGram (2 ^ N - 1) F := by
    funext a b; exact linePack_gramP _ F a b
  have h2 := map_runC (linePack (2 ^ N - 1) F) (dataD F b (X none) (gramP F)) 0 (stepsD F)
    (startD F W c)
  rw [map_dataD, linePack_none, base_startD, hG] at h2
  rw [startD_scale, runC_scale, Bare.runC_eq _ x _
    (fun i z => linePack (2 ^ N - 1) F ((0 : ℕ → ℕ → PolyZ) i z)) (bare_stepsD F), h2,
    ← run_eq F b hW]
  rfl

/-! ### The checks of a run -/

/-- **The comparison of a run with its lists**, modulo `2 ^ N - 1`. The program computes the start
from the words `W`; the coefficients get the factor `3 ^ e`. -/
noncomputable def lineCheck (N e : ℕ) (r : Read) (l : Steps) (basis : ℕ → Vec) (k1 k3 pv : Vec)
    (lineV : ℕ → Vec) (F : Fin 3) (W : List LineWord) (t : Tabs) : Bool :=
  TraceKernel.force (Nat.sub (Nat.pow (nat_lit 2) N) (nat_lit 1)) fun M =>
  TraceKernel.force (Nat.mod (Nat.pow (nat_lit 3) e) M) fun u =>
  TraceKernel.forceC (startCol M u F W) fun S =>
  checkRun2 M (nat_lit 70368744177664) u r (run2 (TraceKernel.adM M)
    (TraceKernel.scM M) (TraceKernel.dmM M (nat_lit 46)) basis k1 k3 pv (nat_lit 0) (nat_lit 0)
    lineV l (.mk .nil .nil .nil S)) t

/-- **What the checks of a run prove** for its lists: the sum over the words `W` is the polynomial
of the lists, for every real dimension. -/
structure PartPass (F : Fin 3) (W : List LineWord) (l : List Tab) : Prop where
  sum : ∀ d : ℝ, realHom d (linePoly F W (coefP F)) = listPoly d lineTop (l.map labels).sum
  labels : ∀ s ∈ l, ∀ a ∈ entries s, Under lineTop a.1

/-- **The checks of a run prove that its lists are those of the words `W`.** -/
theorem partPass_of_checks {F : Fin 3} {b : Bool} {W : List LineWord} {N e lo up B : ℕ} {r : Read}
    {l : Steps} {basis : ℕ → Vec} {k1 k3 pv : Vec} {lineV : ℕ → Vec} {t : Tabs}
    (hN : fieldsD F < N) (ho : Odd N) (hr : r = lineReader F) (hl : l = stepsD F)
    (hW : W.Sublist lineWords) (hb : ∀ w ∈ W, twoPD w.1 = b)
    (hlo : 7 - boxL F ≤ lo / 16 ^ 8 % 16 ∧ 7 - boxL F ≤ lo / 16 ^ 10 % 16)
    (hup : ∀ h : Fin 14, up / 16 ^ h.val % 16 ≤ lineTop h + 6) (hB : B ≤ 2 ^ 45)
    (h1 : argsOkD (2 ^ N - 1) F b basis k1 k3 pv lineV = true)
    (h3 : TraceKernel.checkFits r lo up 4 B t = true)
    (h4 : lineCheck N e r l basis k1 k3 pv lineV F W t = true) : PartPass F W (tabs t) := by
  subst hr hl
  have hM : 0 < 2 ^ N - 1 := by
    have := Nat.one_lt_two_pow (n := N) (by omega)
    omega
  have hW' : ∀ w ∈ W, w ∈ lineWords ∧ twoPD w.1 = b := fun w hw => ⟨hW.subset hw, hb w hw⟩
  have hfit : LineFits F ((tabs t).flatMap entries) := by
    obtain ⟨h5, h6⟩ := fits h3
    exact lineFits_of_entries hlo hup hB h5 h6
  rw [lineCheck, TraceModel.force_eq, TraceModel.force_eq, forceC_eq] at h4
  set u : ℕ := Nat.mod (Nat.pow 3 e) (Nat.sub (Nat.pow 2 N) 1) with hu
  have hu' : (u : ZMod (2 ^ N - 1)) = 3 ^ e := by
    rw [hu]
    change ((3 ^ e % (2 ^ N - 1) : ℕ) : ZMod (2 ^ N - 1)) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  have hD := shareRel_line h1 (dim := (2 : ZMod (2 ^ N - 1)) ^ 46)
  have hq := quadRel_start hM u F fun w hw => (hW' w hw).1
  have hrun (f) (hf : run2 (TraceKernel.adM (2 ^ N - 1)) (TraceKernel.scM (2 ^ N - 1))
      (TraceKernel.dmM (2 ^ N - 1) 46) basis k1 k3 pv 0 0 lineV (stepsD F)
      (.mk .nil .nil .nil (startCol (2 ^ N - 1) u F W)) f = true) :
      ∃ p, PolRel (RepMod (2 ^ N - 1)) p (.single 0 (u : ZMod (2 ^ N - 1)) *
        linePack (2 ^ N - 1) F (linePoly F W (coefP F))) ∧ f p = true := by
    have hf := run_of_run2 (lineD := fun _ _ => .nil) (kx := fun _ => 0) (sx := fun _ => 0) hf
    obtain ⟨p, Q, h6, h7, h8⟩ := runC_rel (arith_mod hM 46) (hasTwo_mod _) hD (ok_stepsD F) hq hf
    have h9 : _ = Q := s3_val h8
    refine ⟨p, ?_, h7⟩
    rw [← single_mul_linePoly N F b hW' (coefP F) u (fun _ => .single 0 2) fun _ _ => 0]
    exact h9 ▸ h6
  have h7 := checkRun2_eq (P₀ := .single 0 (u : ZMod (2 ^ N - 1)) *
    linePack (2 ^ N - 1) F (linePoly F W (coefP F))) hM (fun f hf => hrun f hf) h4
  refine ⟨fun d => ?_, fun s hs a ha h => hfit.digit a (List.mem_flatMap.2 ⟨s, hs, ha⟩) h⟩
  have h9 : ((tabs t).map labels).sum = oneEntries ((tabs t).flatMap entries) := sumLabels_eq t
  rw [h9]
  exact realHom_of_run hN ho hW hfit hu' h7 d

end QED.FourLoop.LoopD

end
