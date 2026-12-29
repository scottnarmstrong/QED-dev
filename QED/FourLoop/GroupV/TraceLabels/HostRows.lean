/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostTerms
public import QED.FourLoop.GroupV.TraceLabels.TargetRegister

/-! # The sum over a host with the stored rows as target

`host_sum_rows`: the theorem `host_sum` with the finite tests of the registers. The register of the
target is `rowBlk` of the stored numbers. -/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.LineTrace.PackedSound
noncomputable section

/-- **The terms of a host add up to the stored target**, from the kernel tests of the sum and the
values of its sources. The conclusion is the hypothesis of `isStoredSum_of_hosts` for the host `k`.
-/
theorem host_sum_rows {C : List (Fin 17 × ReadingTerm)} {B : TargetRows.Data} {k : Fin 17} {d : ℝ}
    -- the registers: the sources `rs`, the target `t`, and the last one, which is empty
    {T : Table} {rs : List ℕ} {N : ℕ} (hr : (rs.all fun j => okReg N (T.reg j)) = true)
    {t b p n : ℕ} {es : PackedTest.NL} (hb : 23 ≤ b ∧ b < 30) (hT : T.reg t =
        (b, 6, PackedTest.rowBlk p n es (B.B k)))
    (hB : PackedTest.okRows p n es (B.B k) = true) {e : ℕ} (he : (T.reg e).2.2 = .nil)
    -- the parts of the sum and the notes: each source with its shifts and factors, and the target
    -- with the factor `-m`
    {ps : List Part} (ht : Tested T ps) {gs : Sources} {m : ℕ} (hm : m ≠ 0)
    (h : okHost (t :: rs) ps e (gs ++ [(t, [(0, [-(m : ℤ)])])]) = true)
    -- the terms of the host, and what each source stands for
    {ts : List (List ReadingTerm)} (hC : ((C.filter fun κ => κ.1 = k).map Prod.snd).Perm ts.flatten)
    (hP : List.Forall₂ (fun g κs => factorOf d g.2 * labelValue d (T.reg g.1).2.2 =
      ((16 * m : ℚ) : ℝ) • ((nine⁻¹ : HostLabelsˣ) *
          (κs.map (termLabels (hostPhotons k) (hostDots k) d)).sum)) gs ts) :
    ((C.filter fun κ => κ.1 = k).map fun κ => termLabels (hostPhotons κ.1) (hostDots κ.1) d κ.2).sum
        =
      targetOnHost hostLabels B.coefficientsOf (fun _ => [1]) k d := by
  obtain ⟨h1, h2, h3⟩ := target_spec hB
  refine host_sum (fun j hj => ?_) ht he hm h hC hP ?_
  · rcases List.mem_cons.mp hj with rfl | hj
    · rw [Table.Fine, Table.st, hT]; exact ⟨⟨hb.2, by norm_num, h1 b hb.1⟩, h2⟩
    · exact okRegs_spec hr j hj
  · rw [hT, labelValue_eq, h3]; rfl
end
end QED.FourLoop.LineTrace.PackedSound
