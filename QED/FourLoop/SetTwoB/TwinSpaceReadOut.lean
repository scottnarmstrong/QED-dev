/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceSystemProof
public import QED.FourLoop.SetTwoB.TwinSpaceFar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The coefficient of group II(b) as an integral over one variable

For almost every `s` the integral over `t > s` of the density with the photon factor is a
combination of the fifty-four functions. Thus one eighth of the integral over the quadrant is one
quarter of the integral of `integrand` over `s > 0`, and this integral converges absolutely.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Sys
noncomputable section
open Tele (root)
variable {s : ℝ}

/-! ### The limits of the certificate -/

/-- The certificate with the counterterms at `t = s` has a limit. -/
theorem tail_start (hs : 0 < s) : Tendsto (fun d => Tele.tailTotal s (s + d) +
    ∑ j, Tele.total j s * (Forms.residue j s * log d)) (𝓝[>] 0)
      (𝓝 (Rim.value s (Rim.startAll 3))) := by
  have o : ∀ r ∈ Tele.certTotal, Ends.startOk r.2.1 r.1 = true := by decide +kernel
  have z₀ := Rim.value_zero hs Rim.start_test₀
  have z₁ := Rim.value_zero hs Rim.start_test₁
  have z₂ := Rim.value_zero hs Rim.start_test₂
  have v (i : Fin 4) : Rim.value s (Rim.startAll i) = Ends.total (root s)
      (fun m c => Ends.startTerm m c s) Tele.certTotal i :=
    Rim.value_cert s _ fun r _ => Rim.start_value hs _ _ i
  rw [Rim.value_append, v, Rim.value_row (n := 1) s (h := fun j _ => Forms.residue j s) (i := 0)
    (fun k => Rim.residue_value hs k), ← Ends.rowTotal_eq] at z₂
  rw [v] at z₀ z₁
  have h := (Ends.start_tail hs _ o).add (Ends.start_log
    (∑ j, Tele.entryAt Tele.rowTotal j (root s) * Forms.residue j s))
  have k := h.limit (by simpa using z₀) (by simpa using z₁) (by simpa using z₂)
  rw [v]
  refine (k.congr fun d => ?_).trans_eq (by simp)
  rw [Finset.sum_mul]
  simp only [Tele.tailTotal, Tele.total, mul_assoc]

/-- The certificate with the counterterms at infinity has a limit. -/
theorem tail_end (hs : 0 < s) : Tendsto (fun d => Tele.tailTotal s (s + d) +
    ∑ j, Tele.total j s * Large.tailVal (Forms.headA j) (Forms.headB j) s d) atTop
      (𝓝 (Rim.value s (Rim.endAll 4))) := by
  have o : ∀ r ∈ Tele.certTotal, Rim.farOk r.2.1 r.1 = true := by decide +kernel
  have h := (Rim.far_tail hs _ o).add (Rim.far_of (Ends.count_row (s := s) Tele.rowTotal))
  have v (i : Fin 7) : Rim.value s (Rim.certComb (fun m c => Rim.farComb m c i) Tele.certTotal) =
      Ends.total (root s) (fun m c i => Rim.value s (Rim.farComb m c i)) Tele.certTotal i :=
    Rim.value_cert s _ fun r _ => rfl
  have w (i : Fin 5) : Rim.value s (Rim.rowComb (fun k => Rim.countComb k i) Tele.rowTotal) =
      Ends.rowTotal (root s) (fun j => Ends.countVal j s) Tele.rowTotal i :=
    Rim.value_row s (fun k => Rim.count_value hs k i) _
  have z₀ := Rim.value_zero hs Rim.end_test₀
  have z₁ := Rim.value_zero hs Rim.end_test₁
  have z₂ := Rim.value_zero hs Rim.end_test₂
  have z₃ := Rim.value_zero hs Rim.end_test₃
  have z₅ := Rim.value_zero hs Rim.end_test₅
  have z₆ := Rim.value_zero hs Rim.end_test₆
  have n : ∀ l, Rim.value s (Rim.rowComb (fun _ => []) l) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih => rw [Rim.rowComb, Rim.value_append, Rim.value_times, ih, Rim.value_nil]; simp
  have c : Ends.rowTotal (root s) (fun j => Ends.countVal j s) Tele.rowTotal 4 = 0 := by
    rw [← Ends.rowTotal_eq]
    exact Finset.sum_eq_zero fun j _ => mul_zero _
  have a (i : Fin 7) (T : Fin 40 → Tele.Comb) (e : Rim.endAll i = Rim.certComb
      (fun m c => Rim.farComb m c i) Tele.certTotal ++ Rim.rowComb T Tele.rowTotal) :
      Rim.value s (Rim.endAll i) = Ends.total (root s)
        (fun m c i => Rim.value s (Rim.farComb m c i)) Tele.certTotal i +
          Rim.value s (Rim.rowComb T Tele.rowTotal) := by
    rw [e, Rim.value_append, v]
  rw [a 0 _ rfl] at z₀
  rw [a 1 _ rfl] at z₁
  rw [a 2 _ rfl] at z₂
  rw [a 3 _ rfl] at z₃
  rw [a 5 _ rfl] at z₅
  rw [a 6 _ rfl] at z₆
  have k := h.limit ((congrArg _ (w 0).symm).trans z₀) ((congrArg _ (w 1).symm).trans z₁)
    ((congrArg _ (w 2).symm).trans z₂) ((congrArg _ (w 3).symm).trans z₃)
    ((congrArg _ (n _).symm).trans z₅) ((congrArg _ (n _).symm).trans z₆)
  have q := k.comp (tendsto_atTop_add_const_left atTop s tendsto_id)
  rw [a 4 _ rfl]
  refine (q.congr fun d => ?_).trans_eq
    (congrArg 𝓝 (congrArg _ (c.trans (n Tele.rowTotal).symm)))
  simp [Tele.tailTotal, Tele.total]

/-! ### The inner integral -/

theorem rimVal_eq (s : ℝ) : ∀ l, Rim.rimVal s l = rowSum (root s) (rim s) l
  | [] => rfl
  | r :: l => by
    have e : ∀ j : Fin 14, Rim.near s (Fin.castAdd 2 j) = Ends.edges j s := by
      intro j; fin_cases j <;> rfl
    rw [Rim.rimVal, rimVal_eq s l, rowSum, e, rim_edges]

theorem form_local (hs : 0 < s) (j : Fin 40) : Inner.Local fun d => Tele.form j s (s + d) := by
  obtain ⟨U, hU, -, P, Q, C, -, -, -, -, F⟩ := Forms.form_tamed hs j
  exact F.isLocal (mem_of_mem_nhds hU)

/-- **The inner integral.** If the density is integrable over `t > s`, then its integral is the
combination of the fifty-four functions with the coefficients `readOut`. -/
theorem inner_value (hs : 0 < s)
    (hi : IntegrableOn (fun t => dressing t * rho s t) (Ioi s)) :
    ∫ t in Ioi s, dressing t * rho s t = ∑ l, readOut l s * outer s l := by
  have m := measurePreserving_add_left (volume : Measure ℝ) s
  have b := measurableEmbedding_addLeft s
  have p : (fun d => s + d) ⁻¹' Ioi s = Ioi 0 := by ext d; simp
  have e : ∫ t in Ioi s, dressing t * rho s t =
      ∫ d in Ioi (0 : ℝ), dressing (s + d) * rho s (s + d) := by
    rw [← m.setIntegral_preimage_emb b (fun t => dressing t * rho s t), p]
  have hd : IntegrableOn (fun d => dressing (s + d) * rho s (s + d)) (Ioi 0) := by
    have := (m.integrableOn_comp_preimage b).mpr hi
    rwa [p] at this
  obtain ⟨hl, hp⟩ := Inner.part_integral hd
  have k := Inner.part_split (p := 0) (q := 0) (g₀ := Rim.value s (Rim.startAll 3))
    (g₁ := Rim.value s (Rim.endAll 4)) (c := fun j => Tele.total j s)
    (φ := fun j d => Tele.form j s (s + d)) hl
    (form_local hs)
    (fun j => part_finite j s hs) (fun d hd => Tele.telescope_total_line hs hd)
    (by simpa using tail_start hs) (by simpa using tail_end hs)
  have t := Rim.value_zero hs Rim.value_test
  rw [Rim.value_append, Rim.value_times, Rim.value_append, Rim.value_num, Rim.rim_value,
    rimVal_eq] at t
  push_cast at t
  have r : ∑ l, readOut l s * outer s l = ∑ j, Tele.total j s * part j s +
      rowSum (root s) (rim s) boundTotal := by
    simp only [readOut, readRow]
    rw [joinRow_sum, ← sum_entryAt]
    rfl
  rw [e, hp.unique k, r]
  linarith

/-! ### The integral over the first square -/

/-- For almost every `s` the function `integrand` is the inner integral. -/
theorem integrand_eq : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
    dressing s * ∫ t in Ioi s, dressing t * rho s t = integrand s := by
  filter_upwards [(half_eq Decay.spectral_integrable).2.1, ae_restrict_mem measurableSet_Ioi]
    with s h hs
  by_cases z : dressing s = 0
  · rw [integrand, z, zero_mul, zero_mul]
  · have hi : IntegrableOn (fun t => dressing t * rho s t) (Ioi s) :=
      (integrable_const_mul_iff (IsUnit.mk0 _ z) _).mp h
    rw [integrand, inner_value hs hi]

/-- **The integrand is integrable** up to `s = 0` and up to infinity. -/
theorem endStatement : EndStatement :=
  (half_eq Decay.spectral_integrable).1.congr integrand_eq

/-- **The coefficient of the group as an integral over one variable.** -/
theorem readOutStatement : ReadOutStatement := by
  rw [ReadOutStatement, Decay.coefficient_exact.2, half, integral_congr_ae integrand_eq]

end
end QED.ChainPilot.Twin.Space.Sys
end
