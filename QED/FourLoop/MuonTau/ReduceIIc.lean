module

public import QED.FourLoop.MuonTau.ReduceIIc.ProjectionLimit

/-! The exact fixed-regulator reduction of group II(c) for every finite heavy-flavour theory. -/

@[expose] public section

noncomputable section

open QED.OrderNine
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.PowerCounting
open QFT.Corner (square)
open MeasureTheory Complex

namespace QED.FourLoop.MuonTau

/-- The selected order-nine family with its prescribed level-two share has
the normalized soft Pauli value of the real host applied to the full double
polarization line, for arbitrary independent fermion regulator blocks. -/
theorem reduceIIc : Evaluation .IIc := by
  intro n P H D hp hd _ hr
  obtain ⟨E,he⟩ := hp.electronPhysical.toRegulated.lower_exists
  have h := chainSoft_complex hp hd he hr
  have hs := chainScalar hp hd he
  have hi := Family.soft_im_eq_zero .IIc hp hd hr
  apply Complex.ext
  · rw [h, hs, add_re, ofReal_re]
    unfold Joint.normalization Campaign.Soft.reading
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div, re_ofReal_mul, ofReal_re]
  · simpa only [ofReal_im] using hi

end QED.FourLoop.MuonTau

end

end
