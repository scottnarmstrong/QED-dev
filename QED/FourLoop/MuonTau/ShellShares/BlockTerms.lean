module

public import QED.FourLoop.MuonTau.ShellShares.PairBlocks
public import QED.TotalProof.LeptonCCt

/-! Local counterterms of an independent lepton block agree with the full
solution at level zero; the photon counterterms add over blocks. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params onShellδ₂ onShellδm)
open Graded
open GradedProof.RPi4
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own sorted rep_sorted mass_sorted coeff_sorted)
open OrderNine (Ct Fields flavors lower)
open TotalProof.LeptonC (BlockAdm d3_zero)
open OneLoop.VertexLimit (chargeZ eq_chargeZ_of_isChargeNormalized)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

private theorem levelZero_fermion {F : Type} [Fintype F] [DecidableEq F]
    {Φ : Lepton.Flavors F} {rep : F → F} {D : Counterterms F}
    (he : P.e ≠ 0) (hγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hD : IsRenormalizedThrough P Φ D rep 2)
    {f : F} (hf : rep f = f) (hm : 0 < Φ.mass f) :
    P.e ^ 2 * D.d₂ f 0 = onShellδ₂ {P with m := Φ.mass f} ∧
    P.e ^ 2 * D.dm f 0 = onShellδm {P with m := Φ.mass f} ∧
    1 + P.e ^ 2 * D.d₁ f 0 = chargeZ P.e (Φ.mass f) P.mγ P.Λ := by
  obtain ⟨hS, hV⟩ := (hD.2 1 le_rfl (by decide)).1 f hf
  have hs := (GradedProof.isOnShellAt_one_iff' P Φ D f hm hγ hΛ).1 hS
  obtain ⟨ha, hb⟩ := (TwoLoop.Ward.isElectronOnShell_iff
    {P with m := Φ.mass f, δ₂ := P.e ^ 2 * D.d₂ f 0, δm := P.e ^ 2 * D.dm f 0} hm hγ hΛ).1 hs
  have hc := (GradedProof.isChargeNormalizedAt_one_iff' P Φ D f hm hγ hΛ).1 hV
  exact ⟨ha, hb, eq_chargeZ_of_isChargeNormalized he hm hγ hΛ hc⟩

/-- All fermion coefficients used inside a fourth-order polarization element
agree with the coefficients of an independent lower solution of that block. -/
theorem block_fermion_terms (hp : Physical P H) (hd : Lower P H D) (b : Option (Fin n))
    {E : Ct} (he : lower (own P H b) E) (f : Fields) :
    D.d₁ (sorted (b,f)) 0 = E.d₁ f 0 ∧ D.d₂ (sorted (b,f)) 0 = E.d₂ f 0 ∧
      D.dm (sorted (b,f)) 0 = E.dm f 0 := by
  have hs := hp.own_physical b
  have hf := hd.1 (sorted (b,f)) 0 (by decide)
  have hf' := he.1 f 0 (by decide)
  rw [rep_sorted, OrderNine.rep_eq] at hf
  rw [OrderNine.rep_eq] at hf'
  have hrep : leptonRep (sorted (b, (OrderNine.electron : Fields))) = sorted (b, OrderNine.electron) := by
    rw [rep_sorted]; rfl
  have hm : 0 < (leptonFlavors P H).mass (sorted (b, (OrderNine.electron : Fields))) := by
    rw [mass_sorted]; exact hs.hm
  obtain ⟨h₂, hₘ, h₁⟩ := levelZero_fermion hp.he hp.photon (hp.photon.trans hp.ordered) hd hrep hm
  obtain ⟨e₂, eₘ, e₁⟩ := levelZero_fermion hs.he hs.hγ hs.hΛ he (f := OrderNine.electron) rfl hs.hm
  rw [mass_sorted] at h₂ hₘ h₁
  have hr (Q : Params) : (flavors Q).mass OrderNine.electron = Q.m := rfl
  rw [hr] at h₂ hₘ h₁ e₂ eₘ e₁
  have heq : (own P H b).e = P.e := by cases b <;> rfl
  have hγ : (own P H b).mγ = P.mγ := by cases b <;> rfl
  have hΛ : (own P H b).Λ = P.Λ := by cases b <;> rfl
  have he₂ : onShellδ₂ {P with m := (own P H b).m} = onShellδ₂ (own P H b) := by cases b <;> rfl
  have heₘ : onShellδm {P with m := (own P H b).m} = onShellδm (own P H b) := by cases b <;> rfl
  rw [he₂] at h₂
  rw [heₘ] at hₘ
  have hx : P.e ^ 2 * E.d₂ OrderNine.electron 0 = onShellδ₂ (own P H b) := by
    change (own P H b).e ^ 2 * E.d₂ OrderNine.electron 0 = onShellδ₂ (own P H b) at e₂
    exact (congrArg (fun e : ℝ => e ^ 2 * E.d₂ OrderNine.electron 0) heq).symm.trans e₂
  have hy : P.e ^ 2 * E.dm OrderNine.electron 0 = onShellδm (own P H b) := by
    change (own P H b).e ^ 2 * E.dm OrderNine.electron 0 = onShellδm (own P H b) at eₘ
    exact (congrArg (fun e : ℝ => e ^ 2 * E.dm OrderNine.electron 0) heq).symm.trans eₘ
  have hz := e₁
  rw [heq, hγ, hΛ] at hz
  refine ⟨hf.1.trans ((mul_left_cancel₀ (pow_ne_zero 2 hp.he) (by linarith [h₁, hz])).trans hf'.1.symm),
    hf.2.1.trans ((mul_left_cancel₀ (pow_ne_zero 2 hp.he) (h₂.trans hx.symm)).trans hf'.2.1.symm),
    hf.2.2.trans ((mul_left_cancel₀ (pow_ne_zero 2 hp.he) (hₘ.trans hy.symm)).trans hf'.2.2.symm)⟩

private theorem d3_moment (hp : Physical P H) (hd : Lower P H D) :
    P.e ^ 2 * D.d₃ 0 = P.e ^ 2 / (12 * Real.pi ^ 2) *
      ∑ f, (leptonFlavors P H).coeff f * Real.log ((leptonFlavors P H).mass f ^ 2) := by
  have hB : BlockAdm P (fun i => (H i).m) P.M₁ P.M₂ P.c₁ P.c₂ (fun i => (H i).M₁)
      (fun i => (H i).M₂) (fun i => (H i).c₁) (fun i => (H i).c₂) :=
    ⟨hp.hm, hp.heavy, hp.electron.first, hp.electron.second, hp.electron.charge, hp.electron.mass,
      fun i => (hp.pairs i).first, fun i => (hp.pairs i).second, fun i => (hp.pairs i).charge,
      fun i => (hp.pairs i).mass⟩
  have he : heavyH (fun i => (H i).m) (fun i => (H i).M₁) (fun i => (H i).M₂)
      (fun i => (H i).c₁) (fun i => (H i).c₂) = H := by
    funext i
    rfl
  have hD : TotalProof.LeptonC.Ren P (fun i => (H i).m) P.M₁ P.M₂ P.c₁ P.c₂ P.mγ P.Λ
      (fun i => (H i).M₁) (fun i => (H i).M₂) (fun i => (H i).c₁) (fun i => (H i).c₂) D := by
    unfold TotalProof.LeptonC.Ren TotalProof.LeptonLink.regFlavors
    rw [he]
    exact hd
  have h := d3_zero hD hB
  rw [TotalProof.LeptonLink.regFlavors, he] at h
  exact h

/-- The level-zero photon counterterm is the sum of the independent ones. -/
theorem block_photon_zero (hp : Physical P H) (hd : Lower P H D) {E : Option (Fin n) → Ct}
    (he : ∀ b, lower (own P H b) (E b)) : D.d₃ 0 = ∑ b, (E b).d₃ 0 := by
  have hb (b : Option (Fin n)) : P.e ^ 2 * (E b).d₃ 0 = P.e ^ 2 / (12 * Real.pi ^ 2) *
      ∑ f, (flavors (own P H b)).coeff f * Real.log ((flavors (own P H b)).mass f ^ 2) := by
    have hphys := hp.own_physical b
    have h : Physical (own P H b) OrderNine.noHeavy :=
      ⟨⟨hphys.he, hphys.hm, fun i => i.elim0, ⟨hphys.h₁, hphys.h₂, hphys.ha, hphys.hb⟩,
          fun i => i.elim0⟩, hphys.hγ, hphys.hL, hphys.ht⟩
    have hx := d3_moment h (he b)
    have heq : (own P H b).e = P.e := by cases b <;> rfl
    rw [heq] at hx
    exact hx
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.he)
  rw [d3_moment hp hd]
  calc
    _ = ∑ b, P.e ^ 2 / (12 * Real.pi ^ 2) *
        ∑ f, (flavors (own P H b)).coeff f * Real.log ((flavors (own P H b)).mass f ^ 2) := by
      rw [← Finset.mul_sum, ← sorted.sum_comp, Fintype.sum_prod_type]
      simp only [mass_sorted, coeff_sorted]
    _ = ∑ b, P.e ^ 2 * (E b).d₃ 0 := Finset.sum_congr rfl fun b _ => (hb b).symm
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem d3_pair (hp : Physical P H) (hd : Lower P H D) :
    ((P.e ^ 4 * D.d₃ 1 : ℝ) : ℂ) = qPair (leptonFlavors P H) leptonRep P.e P.mγ P.Λ 0 := by
  have hf := hp.toFermions.config
  have hΛ := hp.photon.trans hp.ordered
  have hpos (f : Flavour n) := hp.hm.trans_le (hf.mass f)
  obtain ⟨Pol, hPol⟩ := exists_pol P (leptonFlavors P H) D leptonRep P.m hp.hm hf.mass
    hp.photon hΛ hf.repr hf.pv₁ hf.pv₂ hd
  have ht : 0 < 4 * P.m ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hp.hm)
  have hzero := pol_zero P (leptonFlavors P H) D ht hPol (hd.2 2 (by decide) (by decide)).2
  have h₁ := d₁_eq_d₂_of_renormalized P (leptonFlavors P H) D (by decide) hp.he
    hpos hp.photon hΛ hf.repr hd
  have h := e4d₃_eq_qSum_zero P (leptonFlavors P H) D leptonRep hp.hm hf.mass hf.repr hf.pv₁ hf.pv₂
    (hD_of_renormalized P (leptonFlavors P H) D hd) hp.photon hΛ h₁ hPol
  rw [hzero, sub_zero, qSum_eq_qPair (leptonFlavors P H) leptonRep hp.hm hf.mass hf.repr hf.pv₁ hf.pv₂
    P D hp.he hp.photon hΛ hd (neg_lt_zero.mpr ht)] at h
  exact h

/-- The level-one photon counterterm also adds over the physical blocks,
with the mass subtraction of its own block. -/
theorem block_photon_one (hp : Physical P H) (hd : Lower P H D) {E : Option (Fin n) → Ct}
    (he : ∀ b, lower (own P H b) (E b)) : D.d₃ 1 = ∑ b, (E b).d₃ 1 := by
  have hb (b : Option (Fin n)) : ((P.e ^ 4 * (E b).d₃ 1 : ℝ) : ℂ) =
      qPair (flavors (own P H b)) leptonRep P.e P.mγ P.Λ 0 := by
    have hphys := hp.own_physical b
    have h : Physical (own P H b) OrderNine.noHeavy :=
      ⟨⟨hphys.he, hphys.hm, fun i => i.elim0, ⟨hphys.h₁, hphys.h₂, hphys.ha, hphys.hb⟩,
          fun i => i.elim0⟩, hphys.hγ, hphys.hL, hphys.ht⟩
    have hx := d3_pair h (he b)
    have heq : (own P H b).e = P.e := by cases b <;> rfl
    have hγ : (own P H b).mγ = P.mγ := by cases b <;> rfl
    have hΛ : (own P H b).Λ = P.Λ := by cases b <;> rfl
    rw [heq, hγ, hΛ] at hx
    exact hx
  have h0 : -(4 * P.m ^ 2) < (0 : ℝ) := by nlinarith [hp.hm]
  have h := d3_pair hp hd
  rw [qPair_blocks hp h0, ← Finset.sum_congr rfl (fun b _ => (hb b))] at h
  rw [← Complex.ofReal_sum, ← Finset.mul_sum] at h
  exact mul_left_cancel₀ (pow_ne_zero 4 hp.he) (Complex.ofReal_injective h)

end QED.FourLoop.MuonTau

end
