/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMassVal
public import QED.ChainProof.SetELetterMir
public import QED.ChainProof.SetELetF3bAos
public import QED.ChainProof.SetELetF3gAos
public meta import QED.ThreeLoopE.SetESplitElab
public meta import QED.ThreeLoopE.SetEMassBlock

/-!
# The mass insertions of f3b and f3g on one massive two-loop block

The letters `A:os` of f3b and f3g have the numerators `F3b.AosG0` (powers `2, 2, 3` of the lines)
and `F3g.AosG0` (powers `2, 3, 2`). Two integrations by parts for each raise the powers to
`3, 3, 3`, the powers of the form factor with one mass insertion.

* `uN`: the numerator with the powers `3, 3, 3`, symmetric under the mirror.
* `massVal_uN`: its value is `4` times the sum of the values of f3b, of f3b with the photons
  exchanged, and of f3g, for every pair of photon parameters.

The polynomials are computed at elaboration; the kernel checks the certificate.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj.V1a

run_cmd do
  let b ← Lean.Elab.Command.liftTermElabM (El.rdPoly (Lean.mkConst ``F3b.AosG0))
  let g ← Lean.Elab.Command.liftTermElabM (El.rdPoly (Lean.mkConst ``F3g.AosG0))
  let o : CPoly := [([], 1)]
  let add (p q : CPoly) : CPoly := El.comb o p o q
  let sc (c : ℤ) (p : CPoly) : CPoly := El.comb [([], c)] p [] []
  let mir (p : CPoly) : CPoly := p.map fun t =>
    ([2, 1, 0, 4, 3, 6, 5, 8, 7, 9, 10].map (t.1.getD · 0), t.2)
  let T := massTwoTab [(1, 0), (1, 1), (0, 1)]
  -- `x k ∂ₖ` of the product with the weight, plus the polynomial
  let ibp (k : ℕ) (p : CPoly) : CPoly :=
    (List.range 11).foldl (fun r i =>
      let dp : CPoly := p.filterMap fun t =>
        if t.1.getD i 0 == 0 then none else some (t.1.set i (t.1.getD i 0 - 1), t.2 * t.1.getD i 0)
      El.comb o r (T.datom k i) dp) (El.comb (add o (T.dlog k)) p [] [])
  let up (k : ℕ) (p : CPoly) : CPoly := add (ibp k p) (sc (-2) p)
  let b0 := up 0 b
  let g0 := up 0 g
  let b1 := up 1 b0
  let lit := ThmR.El.addList (α := List ℕ × ℤ) (k := 500)
  lit `p0 (sc (-2) (add b g))
  lit `p1 (add b0 (mir b0))
  lit `p2 (add g0 (sc (-2) (mir b)))
  lit `wN (add b (add (mir b) g))
  lit `uN (add (add b1 (mir b1)) (up 2 g0))

/-- The certificate for the value `4 W`: two integrations by parts for each family. -/
noncomputable def certOf (W : CPoly) : LetterCert where
  data := uN
  kNum := [([], 4)]
  kDen := [([], 1)]
  value := W
  prim := [(0, p0), (1, p1), (2, p2)]
  mult := []

/-- `wN` is the sum of the numerators of f3b, of its mirror and of f3g. -/
theorem wN_eq : CPoly.eqv wN (F3b.AosG0 ++ (mirP F3b.AosG0 ++ F3g.AosG0)) = true := by
  decide +kernel

/-- The parameters of the packed check. -/
def par : Pack.Par := ⟨[4, 4, 4, 1, 1, 8, 8, 13, 13, 9, 10], [2, 2, 2, 0, 0, 5, 5, 10, 10, 6, 8],
  1170, 34⟩

/-- **The kernel accepts the certificate.** -/
theorem cert_check : (certOf wN).packedCheck par (massTwoTab crossMom) = true := by decide +kernel

/-- **Control**: with the value of f3b alone the certificate fails. -/
theorem cert_control : (certOf F3b.AosG0).packedCheck par (massTwoTab crossMom) = false := by decide +kernel

/-- **The mass insertions of f3b and f3g** with the powers `3, 3, 3`, for every pair of photon
parameters. -/
theorem massVal_uN {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal crossMom uN d a b = 4 * (massVal crossMom F3b.AosG0 d a b +
      massVal crossMom F3b.AosG0 d b a + massVal crossMom F3g.AosG0 d a b) := by
  have hq : massOK crossMom = true := by decide
  have h1 := massVal_cert (C := certOf wN) cert_check (massOK_iff hq) hd.le ha hb
    (fun _ => 1) (mem_orth.2 fun _ => one_pos) (by simp [certOf, CPoly.eval, Mono.eval])
  have h2 (P Q : CPoly) : massVal crossMom (P ++ Q) d a b =
      massVal crossMom P d a b + massVal crossMom Q d a b := by
    rw [massVal_comb hq (N := P ++ Q) (P₁ := P) (P₂ := Q) (c₁ := [([], 1)]) (c₂ := [([], 1)])
      (fun v => by simp [CPoly.eval_append, CPoly.eval_cons, CPoly.eval_nil, Mono.eval]) (by decide) (by decide)
      hd ha hb]
    simp [CPoly.eval, Mono.eval]
  rw [massVal_mir (by decide +kernel) d a b]
  have h3 : massVal crossMom wN d a b = massVal crossMom F3b.AosG0 d a b +
      (massVal crossMom (mirP F3b.AosG0) d a b + massVal crossMom F3g.AosG0 d a b) := by
    rw [← h2, ← h2]
    simp only [massVal, CPoly.eval_of_eqv wN_eq]
  refine h1.trans ?_
  change _ / _ * massVal crossMom wN d a b = _
  rw [h3]
  simp [certOf, CPoly.eval, Mono.eval]
  ring

end QED.ChainProof.SetECrossMaj.V1a
