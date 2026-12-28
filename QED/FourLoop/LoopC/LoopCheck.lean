/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopArgs
public import QED.FourLoop.LoopC.LoopRun
public import QED.FourLoop.LoopC.TableGroups

/-!
# Group IV(c): from the checks of a run to the lists of a trace

* `placeCheck`: the comparison of the result of the program with the lists, for the numbers of a
  run;
* `placePass_of_checks`: **the checks of a run prove that its lists are those of the trace `k`**,
  for every real dimension.
-/

@[expose] public section

open Finset MvPolynomial
open QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel
open QED.FourLoop.TraceKernel (Vec Col Steps Read Tabs)

namespace QED.FourLoop.LoopC

/-- **The comparison of a run with its lists**, modulo `2 ^ N - 1`. The coefficients at the start
get the factor `3 ^ e`. -/
noncomputable def placeCheck (N e n : ℕ) (r : Read) (l : Steps) (basis : ℕ → Vec) (k1 k3 pv : Vec)
    (lineV : ℕ → Vec) (start : Col) (t : Tabs) : Bool :=
  TraceKernel.force (Nat.sub (Nat.pow (nat_lit 2) N) (nat_lit 1)) fun M =>
  TraceKernel.force (Nat.mod (Nat.pow (nat_lit 3) e) M) fun u =>
  TraceKernel.forceC (scaleCol M u start) fun S =>
  TraceKernel.checkRun M (nat_lit 281474976710656) u r n (TraceKernel.run (TraceKernel.adM M)
    (TraceKernel.scM M) (TraceKernel.dmM M (nat_lit 48)) basis k1 k3 pv (nat_lit 0) (nat_lit 0)
    lineV (fun _ _ => .nil) (fun _ => nat_lit 0) (fun _ => nat_lit 0) l (.mk .nil .nil .nil S)) t

theorem s3_val {C : Type*} [CommRing C] {X : Quad C} {P : C} (h : X.s3 = .single 0 (.single 0 P)) :
    X.s3 0 0 = P := by
  rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]

/-- **The checks of a run prove that its lists are those of the trace `k`.** -/
theorem placePass_of_checks {k : Fin 8} {N e n lo up b : ℕ} {r : Read} {l : Steps}
    {basis : ℕ → Vec} {k1 k3 pv : Vec} {lineV : ℕ → Vec} {start : Col} {t : Tabs}
    (hN : 4608 < N) (ho : Odd N) (hr : r = placeReader k) (hl : l = stepsP k)
    (hlo : 3 ≤ lo / 16 ^ 8 % 16 ∧ 5 ≤ lo / 16 ^ 10 % 16)
    (hup : ∀ h : Fin 14, up / 16 ^ h.val % 16 ≤ placeC k h) (hb : b ≤ 2 ^ 47)
    (h1 : argsOkP (2 ^ N - 1) (colOf placeKey) (colOf placeWidth) k basis k1 k3 pv lineV = true)
    (h2 : startOkP (2 ^ N - 1) (colOf placeKey) (colOf placeWidth) start = true)
    (h3 : TraceKernel.checkFits r lo up 3 b t = true)
    (h4 : placeCheck N e n r l basis k1 k3 pv lineV start t = true) :
    PlacePass k (tabs t) := by
  subst hr hl
  have hM : 0 < 2 ^ N - 1 := by
    have := Nat.one_lt_two_pow (n := N) (by omega)
    omega
  have hfit : PlaceFits k ((tabs t).flatMap entries) := by
    obtain ⟨h5, h6⟩ := fits h3
    exact placeFits_of_entries hlo hup hb h5 h6
  rw [placeCheck, force_eq, force_eq, forceC_eq] at h4
  set u : ℕ := Nat.mod (Nat.pow 3 e) (Nat.sub (Nat.pow 2 N) 1) with hu
  have hu' : (u : ZMod (2 ^ N - 1)) = 3 ^ e := by
    rw [hu]
    change ((3 ^ e % (2 ^ N - 1) : ℕ) : ZMod (2 ^ N - 1)) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  have hD := shareRel_place h1 (dim := (2 : ZMod (2 ^ N - 1)) ^ 48)
  have hq := quadRel_place hM u h2
  let P := (({ placeData k (AddMonoidAlgebra.single 0 (2 ^ 48)) (placeGram N k) with
    x := fun _ => .single 0 2 } : Data (AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)).runC
      (fun _ _ => 0) (stepsP k) (startL fun v => .single 0 (u : ZMod (2 ^ N - 1)) *
        placePack N (startP v.1))).s3 0 0
  have hrun (f) (hf : TraceKernel.run (TraceKernel.adM (2 ^ N - 1)) (TraceKernel.scM (2 ^ N - 1))
      (TraceKernel.dmM (2 ^ N - 1) 48) basis k1 k3 pv 0 0 lineV (fun _ _ => .nil) (fun _ => 0)
      (fun _ => 0) (stepsP k) (.mk .nil .nil .nil (scaleCol (2 ^ N - 1) u start)) f = true) :=
    runC_rel (arith_mod hM 48) (hasTwo_mod _) hD (ok_stepsP k) hq hf
  have hP : (({ placeData k (AddMonoidAlgebra.single 0 (2 ^ 48)) (placeGram N k) with
      x := fun _ => .single 0 2 } : Data (AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ)).runC
        (fun _ _ => 0) (stepsP k) (startL fun v => .single 0 (u : ZMod (2 ^ N - 1)) *
          placePack N (startP v.1))).s3 = .single 0 (.single 0 P) := by
    obtain ⟨p, Q, -, -, h5⟩ := hrun _ h4
    have h6 : P = Q := s3_val h5
    rw [h6]
    exact h5
  have h7 := checkRun_eq (P₀ := P) hM (fun f hf => by
    obtain ⟨p, Q, h8, h9, h5⟩ := hrun f hf
    have h6 : P = Q := s3_val h5
    exact ⟨p, h6 ▸ h8, h9⟩) h4
  refine ⟨fun d => ?_, fun s hs a ha h => ?_⟩
  · have h8 := isPlace_of_model hN ho hfit hu' (c := fun v => startP v.1)
      (fun v hv => startP_mul _ hv) hP h7 d
    have h9 : ((tabs t).map labels).sum = oneEntries ((tabs t).flatMap entries) :=
      sumLabels_eq t
    rwa [h9]
  · have h10 : ∀ k h, placeC k h ≤ placeTop k h + 6 := by decide +kernel
    exact (hfit.digit a (List.mem_flatMap.2 ⟨s, hs, ha⟩) h).trans (h10 k h)

end QED.FourLoop.LoopC

end
