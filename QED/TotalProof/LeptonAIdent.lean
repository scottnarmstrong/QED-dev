/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetAKSIdent
public import QED.ChainProof.SetAKSKWRhoBK
public import QED.GradedProof.RPi4FaceIdDone

/-!
# The limit `Π_∞` of the vacuum polarization with heavy leptons

The sealed `QED.Graded.vacuumPolarizationPart_two_lepton_limit` gives, for `n` heavy leptons, a
limit function `Π_∞` without naming it. This file identifies it.

* `la_pinf_eq_of_decRep`: `Π_∞` is the sum over the leptons of the per-flavour function at the
  lepton mass (the version for `n` leptons of `QED.ChainProof.SetAKS.pinf_eq_of_decRep`).
* **`la_pinf_eq`**: `Π_∞(s)` is the sum over the electron and the heavy leptons of the
  Källén–Sabry function `Π̂⁽⁴⁾(s/m_ℓ²)/(16π⁴)`.
-/

@[expose] public section

open Complex Filter Topology
open QED.WickModel (Params)
open QED.Graded QED.GradedProof.RPi4 QED.ChainProof.SetAKS

namespace QED.TotalProof.LeptonA

variable {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ)

/-- The terms of a sum of absolute values are at most the sum. -/
theorem la_le_sum_abs (f : Fin n → ℝ) (ℓ : Fin n) : f ℓ ≤ ∑ i, |f i| :=
  (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ℓ))

/-- **`Π_∞` against a per-flavour representation**, for `n` heavy leptons. -/
theorem la_pinf_eq_of_decRep (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ)
    (hId : AsmFaceIds P₀ mH) {T : ℝ → ℝ → ℝ → ℂ} (hrep : DecRep P₀ mH T)
    (hdec : ∀ μ, 0 < μ → DecDecay T μ) {Pinf : ℝ → ℂ} {C : ℝ} (hB : RPi4Body P₀ mH Pinf C)
    {s : ℝ} (hs : -(4 * P₀.m ^ 2) < s) :
    Pinf s = T P₀.m (P₀.m ^ 2) s + ∑ ℓ, T (mH ℓ) (mH ℓ ^ 2) s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hN : 0 < 4 + 2 * (n : ℝ) := by positivity
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (4 + 2 * (n : ℝ)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hmH0 : ∀ ℓ, 0 < mH ℓ := fun ℓ => hm.trans (hmH ℓ)
  obtain ⟨RM, hRM⟩ := hB s s η hs hη0
  obtain ⟨R, hR⟩ := hdec P₀.m hm s s η hη0
  choose RH hRH using fun ℓ => hdec (mH ℓ) (hmH0 ℓ) s s η hη0
  -- the fermion regulators, the same pair for all leptons
  have hS1 := la_le_sum_abs mH
  have hS2 := la_le_sum_abs RH
  have hS10 : 0 ≤ ∑ i, |mH i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS20 : 0 ≤ ∑ i, |RH i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨M₁, hM₁d⟩ : ∃ M₁, M₁ = |RM| + |R| + P₀.m + 1 + ∑ i, |mH i| + ∑ i, |RH i| := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂d⟩ : ∃ M₂, M₂ = M₁ + 1 := ⟨_, rfl⟩
  have hRM0 := le_abs_self RM
  have hR0 := le_abs_self R
  have hRa := abs_nonneg RM
  have hRb := abs_nonneg R
  have hM₁ : P₀.m < M₁ := by linarith
  have hM₂ : P₀.m < M₂ := by linarith
  have hRM₁ : RM < M₁ := by linarith
  have hRM₂ : RM < M₂ := by linarith
  have hH₁ : ∀ ℓ, mH ℓ < M₁ := fun ℓ => by linarith [hS1 ℓ]
  have hH₂ : ∀ ℓ, mH ℓ < M₂ := fun ℓ => by linarith [hH₁ ℓ]
  have hsq : ∀ {r : ℝ}, r ≤ M₁ → r ≤ M₁ ^ 2 ∧ r ≤ M₂ ^ 2 := fun {r} h => by
    have h1 : 1 ≤ M₁ := by linarith
    have h2 : 1 ≤ M₂ := by linarith
    exact ⟨h.trans (le_self_pow₀ h1 two_ne_zero),
      (h.trans (by linarith)).trans (le_self_pow₀ h2 two_ne_zero)⟩
  have hR₁₂ := hsq (r := R) (by linarith)
  have hRH₁₂ := fun ℓ => hsq (r := RH ℓ) (by linarith [hS2 ℓ])
  have hne : M₁ ^ 2 - M₂ ^ 2 ≠ 0 := by
    have e : M₁ ^ 2 - M₂ ^ 2 = -(2 * M₁ + 1) := by rw [hM₂d]; ring
    rw [e]
    exact (by linarith : -(2 * M₁ + 1) < 0).ne
  set c₁ : ℝ := pvC₁ P₀.m M₁ M₂
  set d : Fin n → ℝ := fun ℓ => pvC₁ (mH ℓ) M₁ M₂
  have hc₁ := pvC_sum P₀.m M₁ M₂
  have hc₂ := pvC_mass (m := P₀.m) hne
  have hd₁ : ∀ ℓ, 1 + d ℓ + (-1 - d ℓ) = 0 := fun ℓ => pvC_sum (mH ℓ) M₁ M₂
  have hd₂ : ∀ ℓ, mH ℓ ^ 2 + d ℓ * M₁ ^ 2 + (-1 - d ℓ) * M₂ ^ 2 = 0 :=
    fun ℓ => pvC_mass (m := mH ℓ) hne
  obtain ⟨δ, hδ, R', hR'⟩ := hRM M₁ M₂ c₁ (-1 - c₁) hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂
    (fun _ => M₁) (fun _ => M₂) d (fun ℓ => -1 - d ℓ) hH₁ hH₂ (fun _ => hRM₁) (fun _ => hRM₂)
    hd₁ hd₂
  -- the photon-regulator limit at these regulators
  set H := heavyH mH (fun _ => M₁) (fun _ => M₂) d (fun ℓ => -1 - d ℓ)
  set Φ := asmΦ P₀ mH M₁ M₂ c₁ (-1 - c₁) (fun _ => M₁) (fun _ => M₂) d (fun ℓ => -1 - d ℓ)
  have hmass : ∀ g, P₀.m ≤ Φ.mass g :=
    le_leptonFlavors_mass (regP P₀ M₁ M₂ c₁ (-1 - c₁) P₀.mγ P₀.Λ) H hM₁ hM₂ hmH hH₁ hH₂
  have hPV₁ := leptonFlavors_blockPV₁ (regP P₀ M₁ M₂ c₁ (-1 - c₁) P₀.mγ P₀.Λ) H hc₁ hd₁
  have hPV₂ := leptonFlavors_blockPV₂ (regP P₀ M₁ M₂ c₁ (-1 - c₁) P₀.mγ P₀.Λ) H hc₂ hd₂
  have h00 : -(4 * P₀.m ^ 2) < 0 := neg_lt_zero.2 (by positivity)
  obtain ⟨C₈, hC₈⟩ := asm_exists_norm_sub_polLim_le Φ leptonRep P₀ hm hmass leptonRep_idem
    hPV₁ hPV₂ he hs fun s' h₀ h₁ =>
      hId M₁ M₂ c₁ (-1 - c₁) hM₁ hM₂ hc₁ hc₂ _ _ d (fun ℓ => -1 - d ℓ) hH₁ hH₂ hd₁ hd₂ _ s'
        (by linarith [abs_nonneg (max s 0)]) ((lt_min hs h00).trans_le h₀)
        (h₁.trans_lt (asm_max_lt_two_mul_sq s))
  -- the photon regulators
  have he4 : 0 < |P₀.e| ^ 4 := by positivity
  set r : ℝ := η * |P₀.e| ^ 4 / (2 * (|C₈| + 1)) with hr
  have hr0 : 0 < r := by positivity
  set mγ : ℝ := min (δ / 2) (min 1 ((r / 2) ^ 2)) with hmγd
  set Λ : ℝ := max (|R'| + 1) (max 1 (2 / r)) with hΛd
  have hmγ : 0 < mγ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hmγδ : mγ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hmγ1 : mγ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmγr : mγ ≤ (r / 2) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ1
  have hRΛ : R' < Λ := by
    have := le_abs_self R'
    have : |R'| + 1 ≤ Λ := le_max_left _ _
    linarith
  have hΛr : 2 / r ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  have hsqrt : Real.sqrt mγ ≤ r / 2 := by
    rw [show r / 2 = Real.sqrt ((r / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hmγr
  have hinv : Λ⁻¹ ≤ r / 2 := by
    rw [inv_le_comm₀ hΛ0 (by positivity), inv_div]
    exact hΛr
  obtain ⟨⟨D, hD⟩, hall⟩ := hR' mγ Λ hmγ hΛ0 hmγδ hRΛ
  obtain ⟨⟨Pol, hPol⟩, hPolAll⟩ := hall D hD
  have hb := (hPolAll Pol hPol).1 s le_rfl le_rfl
  have hmass' : ∀ g, P₀.m ≤
      (Lepton.leptonFlavors (regP P₀ M₁ M₂ c₁ (-1 - c₁) mγ Λ) H).mass g := hmass
  have hpol : Pol s = qPair Φ leptonRep P₀.e mγ Λ s - qPair Φ leptonRep P₀.e mγ Λ 0 :=
    pol_eq_qPair_sub _ leptonRep hm hmass' leptonRep_idem hPV₁ hPV₂
      (regP P₀ M₁ M₂ c₁ (-1 - c₁) mγ Λ) D he hmγ hΛ0 hD hPol hs
  have e8 := hC₈ s le_rfl le_rfl mγ Λ hmγ hmγ1 hΛ1
  have h8 : ‖(qPair Φ leptonRep P₀.e mγ Λ s - qPair Φ leptonRep P₀.e mγ Λ 0 -
      asmPolLim Φ leptonRep P₀.e s) / (P₀.e : ℂ) ^ 4‖ ≤ η := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ he4]
    have hsum0 : 0 ≤ Real.sqrt mγ + Λ⁻¹ := by positivity
    have hC : |C₈| * r ≤ η * |P₀.e| ^ 4 / 2 := by
      rw [hr, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 0 ≤ η * |P₀.e| ^ 4 := by positivity
      nlinarith only [h1, abs_nonneg C₈]
    calc _ ≤ C₈ * (Real.sqrt mγ + Λ⁻¹) := e8
      _ ≤ |C₈| * (Real.sqrt mγ + Λ⁻¹) := mul_le_mul_of_nonneg_right (le_abs_self _) hsum0
      _ ≤ |C₈| * r := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ η * |P₀.e| ^ 4 := by linarith [mul_pos hη0 he4]
  -- the decoupling of the blocks
  have hrep' := hrep M₁ M₂ c₁ (-1 - c₁) hM₁ hM₂ hc₁ hc₂ _ _ d (fun ℓ => -1 - d ℓ) hH₁ hH₂
    hd₁ hd₂ s hs
  have h9 := dec_norm_decBlock_sub_le hm hM₁ hM₂ hc₁ hc₂ hR₁₂.1 hR₁₂.2
    (fun x y hx hxy => hR s le_rfl le_rfl x y hx hxy)
  have h10 : ‖∑ ℓ, (decBlock T (mH ℓ) M₁ M₂ (d ℓ) (-1 - d ℓ) s - T (mH ℓ) (mH ℓ ^ 2) s)‖ ≤
      n * (2 * η) := by
    refine (norm_sum_le_of_le _ fun ℓ _ => dec_norm_decBlock_sub_le (hmH0 ℓ) (hH₁ ℓ) (hH₂ ℓ)
      (hd₁ ℓ) (hd₂ ℓ) (hRH₁₂ ℓ).1 (hRH₁₂ ℓ).2
      (fun x y hx hxy => hRH ℓ s le_rfl le_rfl x y hx hxy)).trans ?_
    simp
  have hsplit : Pinf s - (T P₀.m (P₀.m ^ 2) s + ∑ ℓ, T (mH ℓ) (mH ℓ ^ 2) s) =
      -(Pol s / (P₀.e : ℂ) ^ 4 - Pinf s) +
        (qPair Φ leptonRep P₀.e mγ Λ s - qPair Φ leptonRep P₀.e mγ Λ 0 -
          asmPolLim Φ leptonRep P₀.e s) / (P₀.e : ℂ) ^ 4 +
        ((decBlock T P₀.m M₁ M₂ c₁ (-1 - c₁) s - T P₀.m (P₀.m ^ 2) s) +
          ∑ ℓ, (decBlock T (mH ℓ) M₁ M₂ (d ℓ) (-1 - d ℓ) s - T (mH ℓ) (mH ℓ ^ 2) s)) := by
    rw [Finset.sum_sub_distrib, hpol, sub_div (_ - _), hrep']
    ring
  rw [dist_eq_norm, hsplit]
  refine norm_add₃_le.trans ?_
  have h11 := norm_add_le (decBlock T P₀.m M₁ M₂ c₁ (-1 - c₁) s - T P₀.m (P₀.m ^ 2) s)
    (∑ ℓ, (decBlock T (mH ℓ) M₁ M₂ (d ℓ) (-1 - d ℓ) s - T (mH ℓ) (mH ℓ ^ 2) s))
  rw [norm_neg]
  have hεη : ε = (4 + 2 * (n : ℝ)) * η := by rw [hη]; field_simp
  rw [hεη]
  linarith [hb.le]

/-- **`Π_∞` is the sum of the Källén–Sabry functions of all leptons**, on `s > -4m²`. -/
theorem la_pinf_eq (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) {Pinf : ℝ → ℂ}
    {C : ℝ} (hB : RPi4Body P₀ mH Pinf C) {s : ℝ} (hs : -(4 * P₀.m ^ 2) < s) :
    Pinf s = ksPinf P₀.m s + ∑ ℓ, ksPinf (mH ℓ) s := by
  have hF := faceId_decFaceGen_all P₀.e
  obtain ⟨φ, κ, δ, L, α, β, hδ, hL, hφ0, hφ, hT⟩ := ksV_setAKSScal_of_core ksWY_ksCore he
  rw [la_pinf_eq_of_decRep P₀ mH he hm hmH (maj_asmFaceIds_of_decFaceGen P₀ mH hm hmH hF)
    (decRep_ksG_of_scal P₀ mH he hm hmH hF hT)
    (fun μ hμ => decDecay_decT_ksG hδ hL hφ0 hφ hμ) hB hs, decT_ksG_diag φ κ hm.ne']
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ => decT_ksG_diag φ κ (hm.trans (hmH ℓ)).ne' s

end QED.TotalProof.LeptonA

end
