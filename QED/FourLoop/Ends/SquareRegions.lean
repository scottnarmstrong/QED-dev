/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.SquareCheck

/-!
# The check of the explicit bound for a squared numerator, region by region

The kernel keeps the intermediate results of an evaluation until the theorem is finished, so a long
certificate needs much memory if one theorem checks all regions. Here each region has its own check
with its own number.

* `squareRegionOk`: the check of one region with its number;
* `squareFrameOk`: the check of the rest of the certificate, with the sum of the numbers;
* `squareBoundOk_of_regions`: **both together give the check** `squareBoundOk`.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.Ends

/-- **The check of the region** `r` of the certificate `c`, with its number `v`. -/
def squareRegionOk (P : Prob) (k q Dd : ℕ) (c : FastLab NumSquare) (r : FastReg NumSquare)
    (v : ℕ) : Bool :=
  let b := (P.sec k).var (c.bs.getD 0 0)
  let V := c.num.V P k
  r.o.ok P.L c.on.length V b.u b.v && r.f.ok P.L c.on.length V (c.num.bk P k) &&
    r.ws.all (·.ok P.L c.on.length c.tb r.f.up) &&
    decide (numF r.f r.ws c.on.length c.hs (2 * Dd - q) (2 * Dd + q) Dd c.pw 1
      (merT c.on.length (r.o.terms P.L c.on.length V b.u b.v)) r.ix = some v)

/-- **The check of the certificate without its regions**, with the list `vs` of their numbers. -/
def squareFrameOk (P : Prob) (K k : ℕ) (c : FastLab NumSquare) (vs : List ℕ) : Bool :=
  let V := c.num.V P k
  let bk := c.num.bk P k
  Nat.beq c.bs.length 2 && Nat.beq (c.bs.getD 0 0) (c.bs.getD 1 0) && c.num.lineOk P K k &&
    Nat.beq bk.length c.on.length &&
    (List.range c.on.length).all (fun i => !(Nat.beq (bk.getD i 0) 2)) &&
    extOk P.L c.on.length V bk && coverOk bk (c.rs.map (·.f.reg₀)) && Nat.blt 0 c.tb.length &&
    tabFast P.L c.on.length V c.tb &&
    Nat.ble (9 * vs.sum * 2 ^ powSum c) (c.B * unit * facProd c.lab * 2 ^ (2 * P.L + 2))

/-- The sum of a list of numbers that are all given. -/
private theorem sumUp_of_forall₂ {A : Type} {f : A → Option ℕ} {rs : List A} {vs : List ℕ}
    (h : List.Forall₂ (fun r v => f r = some v) rs vs) : sumUp (rs.map f) = some vs.sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, sumUp, h, ih, List.sum_cons]; rfl

/-- A property of a list that each element has together with its number. -/
private theorem all_of_forall₂ {A : Type} {p : A → Bool} {Q : A → ℕ → Prop} {rs : List A}
    {vs : List ℕ} (h : List.Forall₂ Q rs vs) (hp : ∀ r v, Q r v → p r = true) :
    rs.all p = true := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.all_cons, hp _ _ h, ih]; rfl

/-- **The checks of the regions and of the rest** give the check of the explicit bound. -/
theorem squareBoundOk_of_regions {P : Prob} {K k q Dd : ℕ} {c : FastLab NumSquare} {vs : List ℕ}
    (h : squareFrameOk P K k c vs = true)
    (hr : List.Forall₂ (fun r v => squareRegionOk P k q Dd c r v = true) c.rs vs) :
    squareBoundOk P K k q Dd c = true := by
  simp only [squareFrameOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  simp only [squareRegionOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hs : c.sum q Dd 1 (fun o => o.terms P.L c.on.length (c.num.V P k)
      ((P.sec k).var (c.bs.getD 0 0)).u ((P.sec k).var (c.bs.getD 0 0)).v) = some vs.sum :=
    sumUp_of_forall₂ (hr.imp fun _ _ h => h.2)
  have hc := all_of_forall₂ hr (p := fun r => r.o.ok P.L c.on.length (c.num.V P k)
    ((P.sec k).var (c.bs.getD 0 0)).u ((P.sec k).var (c.bs.getD 0 0)).v) fun _ _ h => h.1.1.1
  have hg := all_of_forall₂ hr (p := fun r => r.f.ok P.L c.on.length (c.num.V P k) (c.num.bk P k) &&
    r.ws.all (·.ok P.L c.on.length c.tb r.f.up)) fun _ _ h => by
      rw [Bool.and_eq_true]
      exact ⟨h.1.1.2, h.1.2⟩
  simp only [squareBoundOk, FastLab.geo, geoF, Bool.and_eq_true]
  rw [hs]
  exact ⟨⟨⟨⟨⟨h1, h2⟩, hc⟩, h3⟩, h4, h5, h6, h7, h8, h9, hg⟩, h10⟩

end QED.FourLoop.Ends

end
