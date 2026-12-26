/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Labels
public import QED.FourLoop.Results.FiftyFiveResidual

/-!
# The amplitude of the 55 diagrams in terms of shapes

The amplitude of `FiftyFive.fifty_five` is the sum of the graphs with the shapes I(a), I(b), II(a),
II(c), and of two parts of the open-line group V: what V changes when the counterterm shares of
II(a) and II(c) are subtracted. No table and no label occurs in the statement.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.OrderNine.Campaign.Ledger (roster)

namespace QED.FourLoop

/-- The sum of all one-particle-irreducible graphs of order nine with the shape `S`, at the
counterterms `D` and the prescription parameter `ε`. -/
noncomputable def shapeAmplitude (S : Selection) : Amplitude := fun P D p' p ε =>
  Graded.familyVertex { P with ε } (flavors P) D (fun C g => IsOnePI C ∧ S C g) 9 p' p

/-- Group V as a shape: every vertex is on the open line. -/
theorem raw_V : raw (lookup roster) .V =
    shapeAmplitude fun C _ => ThreeLoop.IsOpenLineOnly C := by
  rw [open_job]
  rfl

/-- **The amplitude of the 55 diagrams, written with shapes only.** -/
theorem amplitude_shapes :
    FiftyFive.amplitude Single.scheme =
      shapeAmplitude (fun C _ => VPChain.IsVPChain 3 C) + shapeAmplitude (fun C g => IsSetIb C g) +
      (shapeAmplitude (fun C g => IsSetIIc C g) + fun P D =>
        shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
            (Donor.remove (Single.portion P) D) -
          shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
            (Donor.remove (Balance.portion P) (Donor.remove (Single.portion P) D))) +
      (shapeAmplitude (fun C g => IsSetIIa C g) + fun P D =>
        shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P D -
          shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
            (Donor.remove (Single.portion P) D)) := by
  rw [FiftyFive.amplitude, Nineteen.amplitude, knownPart_eq, Single.contribution,
    Balance.contribution, two_loop_insertion, same_line, raw_IIa, raw_IIc, raw_V]
  rfl

end QED.FourLoop

end
