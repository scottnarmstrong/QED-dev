/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceCheck
public import QED.FourLoop.SetFour.TraceColsMap
public import QED.FourLoop.SetFour.TraceColsRel
public import QED.FourLoop.SetFour.TraceColsScale
public import QED.FourLoop.SetFour.TraceShareSum
public import QED.FourLoop.SetFour.TraceTwo

/-!
# From the checks to the traces of group IV(b)

* `exists_run`: if a list of steps succeeds on numbers that represent the packed data, then it has
  computed the packed value of the polynomial of the model, times the unit `u`;
* `inBox_of_fits`: the check of the sizes gives the conditions for a list;
* `packE`: the ring homomorphism that packs the polynomials for the arrangement `E`;
* `eq_of_checks`: **the two checks prove that the polynomial of the model is that of the list**, for
  any set of words.
-/

public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table
open QED.FourLoop.TraceKernel (Read Tabs Pol Vec Dot Steps)

namespace QED.FourLoop.TraceModel

/-- **A list of steps on numbers computes the packed value of the model.** -/
theorem exists_run {C : Type*} [CommRing C] {M : ℕ} (hM : 0 < M)
    (φ : C →+* AddMonoidAlgebra (ZMod M) ℕ) {D : Data C} {e : ℕ → ℕ → C} {Q : Quad C}
    {l : Steps} (hl : StepsOk l) (u : ZMod M) {h : ℕ} {basis : ℕ → Vec} {k1 k3 pv : Vec}
    {mk mh : ℕ} {lineV : ℕ → Vec} {lineD : ℕ → ℕ → Dot} {kx sx : ℕ → ℕ}
    (hD : ShareRel (TermMod M) (2 ^ h) basis k1 k3 pv mk mh lineV lineD kx sx (D.map φ)
      fun i z => φ (e i z))
    {q : TraceKernel.Quad} (hq : QuadRel (RepMod M) q ((Q.base φ).scale (.single 0 u)))
    {f : Pol → Bool}
    (hf : TraceKernel.run (TraceKernel.adM M) (TraceKernel.scM M) (TraceKernel.dmM M h) basis
      k1 k3 pv mk mh lineV lineD kx sx l q f = true) :
    ∃ p, PolRel (RepMod M) p (.single 0 u * φ ((D.runC e l Q).s3 0 0)) ∧ f p = true := by
  obtain ⟨p, P, h1, h2, h3⟩ := runC_rel (arith_mod hM h) (hasTwo_mod M) hD hl hq hf
  refine ⟨p, ?_, h2⟩
  rw [runC_scale, map_runC] at h3
  have h4 := congrArg (fun X : Cols (AddMonoidAlgebra (ZMod M) ℕ) => X 0 0) h3
  simp only [Finsupp.single_eq_same] at h4
  rw [← h4] at h1
  exact h1

/-- **The check of the sizes** gives the conditions for a list. -/
theorem inBox_of_fits {K mask a1 c1 w1 a2 c2 w2 lo up b : ℕ} {l : Tabs}
    (h : TraceKernel.checkFits (.mk K mask a1 c1 w1 a2 c2 w2 84) lo up 3 b l = true) :
    InBox lo up b ((tabs l).flatMap entries) := by
  obtain ⟨h1, h2⟩ := fits h
  exact
    { len := fun e he => (h1 e he).1
      lab := fun e he t => (h1 e he).2.1 t (t.is_lt.trans (by norm_num))
      sum_le := fun e he => (h1 e he).2.2
      size := h2 }

/-- **The packed values for the arrangement `E`**, with fields of `B` bits modulo `2 ^ N - 1`. -/
@[expose] noncomputable def packE (E : Fin 3) (B N : ℕ) :
    PolyZ →+* AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ :=
  packHom (2 ^ N - 1)
    (readKey (fun h : Fin 14 => h.val) (packVar E).1.val (packVar E).2.val)
    (readWidth (fun h : Fin 14 => h.val) B (packVar E).1.val (B * 4) (packVar E).2.val
      (B * (4 * ((packTop E).1 + 1))))

/-- **The two checks prove that the polynomial of the model is that of the list.** -/
theorem eq_of_checks {E : Fin 3} {S : Finset (Fin 27)} {P : Finset Place} (hP : P ⊆ places)
    {T : PolyZ} (hT : T * (2 * X (some (lineVar E 0))) * ∏ i, (2 * X (some (lineVar E i))) =
      2 ^ 11 * traceSum E S P) {B N lo up b u n : ℕ} {r : Read} (hr : Layout E B N r lo up)
    (hb : 2 ^ 55 + b ≤ 2 ^ B) (hu : IsUnit (u : ZMod (2 ^ N - 1))) {l : Tabs}
    {loop : (Pol → Bool) → Bool}
    (hl : ∀ f, loop f = true → ∃ p, PolRel (RepMod (2 ^ N - 1)) p
      (.single 0 (u : ZMod (2 ^ N - 1)) * packE E B N T) ∧ f p = true)
    (h : TraceKernel.checkRun (2 ^ N - 1) (2 ^ B) u r n loop l = true)
    (h' : TraceKernel.checkFits r lo up 3 b l = true) :
    T = readPoly (fun h : Fin 14 => h.val) 84 (fun h => topT E h + 6) (sumLabels l) ∧
      ∀ κ ∈ (sumLabels l).support,
        (∀ h : Fin 14, dgt κ h ≤ topT E h + 6) ∧ lineSum κ ≤ 84 := by
  have hN : 0 < 2 ^ N - 1 := by
    have h1 : N ≠ 0 := by
      rintro rfl
      exact absurd hr.odd (by decide)
    have := Nat.one_lt_two_pow h1
    omega
  have h1 : InBox lo up b ((tabs l).flatMap entries) := by
    have h2 := h'
    rw [hr.read] at h2
    exact inBox_of_fits h2
  rw [sumLabels_eq]
  exact ⟨eq_readPoly hP hT hr h1 hb hu (checkRun_eq hN hl h), h1.support hr⟩

end QED.FourLoop.TraceModel

end
