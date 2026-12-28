/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceShareModel

/-!
# The model of the trace program and ring maps

The steps of the model are linear maps whose coefficients are polynomials with integer
coefficients in the data. So a ring map `φ` can be applied to the data or to the result.

* `baseS`, `baseC`: the image of a state and of a family of states under `φ`;
* `Com`, `ComC`: a linear map and its image, with `φ (L S) = L' (φ S)`; `com_vect`, `com_gam`,
  `com_close`, `com_subst` and others: the steps have this property;
* `map_runC`: **a list of steps**.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceModel

variable {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C')

/-! ### States -/

/-- The image of a state. -/
noncomputable def baseS : State C →+ State C' := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

/-- The image of a family of states. -/
noncomputable def baseC : Cols C →+ Cols C' := Finsupp.mapRange.addMonoidHom (baseS φ)

theorem baseS_single (c : ℕ) (x : C) : baseS φ (.single c x) = .single c (φ x) :=
  Finsupp.mapRange_single (hf := map_zero φ)

theorem baseC_single (r : ℕ) (S : State C) : baseC φ (.single r S) = .single r (baseS φ S) :=
  Finsupp.mapRange_single (hf := map_zero (baseS φ))

theorem baseS_smul (c : C) (S : State C) : baseS φ (c • S) = φ c • baseS φ S := by
  ext i
  exact map_mul φ c (S i)

theorem baseC_smul (c : C) (X : Cols C) : baseC φ (c • X) = φ c • baseC φ X := by
  ext r i
  exact map_mul φ c (X r i)

theorem baseC_sub (X Y : Cols C) : baseC φ (X - Y) = baseC φ X - baseC φ Y := by
  ext r i
  exact map_sub φ (X r i) (Y r i)

/-- The linear map `L'` is the image of `L`. -/
structure Com (L : State C →ₗ[C] State C) (L' : State C' →ₗ[C'] State C') : Prop where
  eq : ∀ S, baseS φ (L S) = L' (baseS φ S)

/-- The same for families of states. -/
structure ComC (L : Cols C →ₗ[C] Cols C) (L' : Cols C' →ₗ[C'] Cols C') : Prop where
  eq : ∀ X, baseC φ (L X) = L' (baseC φ X)

variable {φ} {L K : State C →ₗ[C] State C} {L' K' : State C' →ₗ[C'] State C'}

theorem Com.add (h : Com φ L L') (k : Com φ K K') : Com φ (L + K) (L' + K') := ⟨fun S => by
  rw [LinearMap.add_apply, map_add, h.eq, k.eq, LinearMap.add_apply]⟩

theorem Com.comp (h : Com φ L L') (k : Com φ K K') : Com φ (L ∘ₗ K) (L' ∘ₗ K') := ⟨fun S => by
  rw [LinearMap.comp_apply, h.eq, k.eq, LinearMap.comp_apply]⟩

theorem Com.smul (h : Com φ L L') {c : C} {c' : C'} (hc : φ c = c') :
    Com φ (c • L) (c' • L') := ⟨fun S => by
  rw [LinearMap.smul_apply, baseS_smul, h.eq, hc, LinearMap.smul_apply]⟩

theorem com_zero : Com φ 0 0 := ⟨fun S => by
  rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply]⟩

theorem com_id : Com φ LinearMap.id LinearMap.id := ⟨fun _ => rfl⟩

theorem com_sum {ι : Type*} (s : Finset ι) {F : ι → State C →ₗ[C] State C}
    {F' : ι → State C' →ₗ[C'] State C'} (h : ∀ i, Com φ (F i) (F' i)) :
    Com φ (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := ⟨fun S => by
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => (h i).eq S⟩

theorem com_lift {f : ℕ → State C} {f' : ℕ → State C'} (h : ∀ c, baseS φ (f c) = f' c) :
    Com φ (lift f) (lift f') := by
  refine ⟨fun S => ?_⟩
  induction S using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | single c x =>
    rw [baseS_single, lift, lift, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, baseS_smul, h]

/-! ### The steps on states -/

theorem com_op (i : ℕ) (v : Bool) (g n x y : ℕ) {d : C} {d' : C'} (hd : φ d = d') :
    Com φ (op i v g n x y d) (op i v g n x y d') := com_lift fun c => by
  split_ifs
  · rw [baseS_single, map_mul, map_pow, map_neg, map_one, hd]
  · exact map_zero _

theorem com_op_one (i : ℕ) (v : Bool) (g n x y : ℕ) :
    Com φ (op i v g n x y 1) (op i v g n x y 1) := com_op i v g n x y (map_one φ)

theorem com_wedge (g n i : ℕ) : Com φ (wedge g n i) (wedge g n i) := by
  rw [wedge, wedge]
  split_ifs
  · exact com_zero
  · exact com_op_one ..

theorem com_tagged (g n j i o : ℕ) : Com φ (tagged g n j i o) (tagged g n j i o) :=
  com_op_one ..

variable (φ) in
/-- The image of a vector. -/
def Vect.base (v : Vect C) : Vect C' := ⟨v.w, fun j => φ (v.d j)⟩

theorem com_vect (g n : ℕ) (v : Vect C) : Com φ (vect g n v) (vect g n (v.base φ)) :=
  (com_sum _ fun i => (((com_wedge g n i).add (com_tagged ..)).add (com_tagged ..)).smul
    (map_intCast φ _)).add (com_sum _ fun _ => com_op _ _ _ _ _ _ rfl)

theorem com_gam (g q : ℕ) : Com φ (gam g q) (gam g q) :=
  (((com_wedge ..).add (com_sum _ fun _ => com_tagged ..)).add (com_op_one ..)).add (com_op_one ..)

theorem com_tag (o i : ℕ) : Com φ (tag o i) (tag o i) := com_lift fun c => by
  split_ifs
  · rw [baseS_single, map_one]
  · exact map_zero _

theorem com_delta : Com φ delta delta := com_lift fun c => by
  split_ifs
  · rw [baseS_single, map_one]
  · exact map_zero _

theorem com_cut (g : ℕ) : Com φ (cut g) (cut g) := com_lift fun c => by
  split_ifs
  · rw [baseS_single, map_one]
  · exact map_zero _

theorem com_around (dim : C) : Com φ (around dim) (around (φ dim)) := com_lift fun c => by
  rw [baseS_single, map_mul, map_pow, map_neg, map_one, map_sub, map_natCast]

theorem com_direct (dim : C) (g q : ℕ) : Com φ (direct dim g q) (direct (φ dim) g q) :=
  com_lift fun c => by
    split_ifs
    · exact map_zero _
    · rw [baseS_single, map_mul, map_pow, map_neg, map_one, map_sub, map_natCast]
    · exact map_zero _

theorem com_close (dim : C) (B : ℕ → Vect C) (g q : ℕ) :
    Com φ (close dim B g q) (close (φ dim) (fun i => (B i).base φ) g q) :=
  (com_sum _ fun _ => (com_vect ..).comp (com_tag ..)).add
    ((((com_gam ..).comp com_delta).add (com_direct ..)).comp (com_tag ..))

theorem com_mark (n o : ℕ) (w : ℕ → ℤ) : Com φ (mark n o w) (mark n o w) :=
  com_sum _ fun _ => (com_lift fun _ => by rw [baseS_single, map_one]).smul
    (by rw [map_mul, map_pow, map_neg, map_one, map_intCast])

theorem com_subst (q : ℕ) (v : Vect C) : Com φ (subst q v) (subst q (v.base φ)) :=
  (com_sum _ fun _ => (com_tag ..).smul rfl).add
    ((((com_mark ..).comp com_delta).add (com_sum _ fun _ =>
      ((com_op_one ..).smul (map_intCast φ _)).comp (com_op_one ..))).comp (com_tag ..))

variable (D : Data C)

theorem vecOf_map (z : ℕ) : (D.map φ).vecOf z = (D.vecOf z).base φ := by
  rw [Data.vecOf, Data.vecOf]
  split_ifs <;> rfl

theorem com_letterS (g z : ℕ) : Com φ (D.letterS g z) ((D.map φ).letterS g z) := by
  rw [Data.letterS, Data.letterS, vecOf_map]
  split_ifs
  · exact com_vect ..
  · exact com_close ..
  · exact com_gam ..

theorem com_compS (v : Vect C) (e : ℕ → C) (z : ℕ) :
    Com φ (compS v e z) (compS (v.base φ) (fun z => φ (e z)) z) := by
  rw [compS, compS]
  split_ifs
  · exact com_id.smul rfl
  · exact com_subst ..
  · exact com_mark ..

theorem com_prop (g i : ℕ) : Com φ (D.prop g i) ((D.map φ).prop g i) :=
  ((com_cut g).smul rfl).add (com_vect ..)

/-! ### Families of states -/

theorem comC_each (s : ℕ) {f : ℕ → State C →ₗ[C] State C} {f' : ℕ → State C' →ₗ[C'] State C'}
    (h : ∀ z, Com φ (f z) (f' z)) : ComC φ (each s f) (each s f') := by
  refine ⟨fun X => ?_⟩
  induction X using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | single r S =>
    rw [baseC_single, each, each, Finsupp.lsum_single, Finsupp.lsum_single]
    exact (baseC_single φ _ _).trans (congrArg _ ((h _).eq S))

theorem comC_all (h : Com φ L L') : ComC φ (all L) (all L') := by
  refine ⟨fun X => ?_⟩
  induction X using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | single r S =>
    rw [baseC_single, all, all, Finsupp.lsum_single, Finsupp.lsum_single]
    exact (baseC_single φ _ _).trans (congrArg _ (h.eq S))

theorem base_eq (Q : Quad C) :
    Q.base φ = ⟨baseC φ Q.s0, baseC φ Q.s1, baseC φ Q.s2, baseC φ Q.s3⟩ := rfl

theorem base_map {h : ℕ → Cols C →ₗ[C] Cols C} {h' : ℕ → Cols C' →ₗ[C'] Cols C'}
    (hh : ∀ n, ComC φ (h n) (h' n)) (Q : Quad C) : (Q.base φ).map h' = (Q.map h).base φ := by
  simp only [Quad.map, base_eq, (hh _).eq]

theorem base_lineC (e : ℕ → ℕ → C) (i g : ℕ) (Q : Quad C) :
    (D.map φ).lineC (fun i z => φ (e i z)) i g (Q.base φ) = (D.lineC e i g Q).base φ := by
  have pr (g) : ComC φ (D.propC g i) ((D.map φ).propC g i) := comC_all (com_prop D g i)
  have lt (g s) : ComC φ (D.letterC g s) ((D.map φ).letterC g s) :=
    comC_each s (com_letterS D g)
  have cp (s) : ComC φ (compC (D.line i) (e i) s)
    (compC ((D.map φ).line i) (fun z => φ (e i z)) s) := comC_each s (com_compS _ _)
  have ct (g) : ComC φ (cutC g) (cutC g) := comC_all (com_cut g)
  have hx : (D.map φ).x i = φ (D.x i) := rfl
  have h2 : φ 2 = 2 := map_ofNat φ 2
  rw [Data.lineC, Data.lineC]
  by_cases hg : g = 0
  · simp only [ite_eq_left hg, base_eq, map_zero, map_add, baseC_sub, baseC_smul, (pr _).eq, (lt
        _ _).eq,
      (cp _).eq, (ct _).eq, hx, h2]
  · simp only [ite_eq_right hg, base_eq, map_add, baseC_sub, baseC_smul, (pr _).eq, (lt _ _).eq,
      (cp _).eq, (ct _).eq, hx, h2]

/-- **A list of steps and a ring map.** -/
theorem map_runC {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (D : Data C)
    (e : ℕ → ℕ → C) (l : TraceKernel.Steps) (Q : Quad C) :
    (D.map φ).runC (fun i z => φ (e i z)) l (Q.base φ) = (D.runC e l Q).base φ := by
  induction l generalizing Q with
  | done => rfl
  | line i t ih => exact (congrArg _ (base_lineC D e i _ Q)).trans (ih _)
  | prop i t ih => exact (congrArg _ (base_map (fun _ => comC_all (com_prop D _ i)) Q)).trans (ih _)
  | site q t ih =>
    exact (congrArg _ (base_map (fun _ => comC_each q (com_letterS D _)) Q)).trans (ih _)
  | photon t ih => exact (congrArg _ (base_map (fun _ => comC_all (com_around _)) Q)).trans (ih _)
  | flip t ih =>
    refine (congrArg _ (base_map (fun n => ⟨fun X => ?_⟩) Q)).trans (ih _)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, baseC_smul]
    congr 1
    split_ifs
    · rw [map_neg, map_one]
    · exact map_one φ
  | square i t ih =>
    refine (congrArg _ (base_map (fun n => ⟨fun X => ?_⟩) Q)).trans (ih _)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, baseC_smul, map_pow]
    rfl

end QED.FourLoop.TraceModel

end
