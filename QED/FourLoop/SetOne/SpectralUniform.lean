/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralJacobian

/-!
# The endpoint bound for eight photon denominators

For r ≤ 2 the existing estimate on all spectral variables applies.
For r = 3 use the two Jacobians from SpectralJacobian to insert one
spectral mass at the end of the photon list. Of the resulting nine
masses, only the first eight have to be bounded above.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

namespace QED.ChainPilot.Spectral
noncomputable section

def ms8 (P : Params) : Fin (6+2) → ℝ :=
  ![P.mγ,P.Λ,P.mγ,P.Λ,P.mγ,P.Λ,P.mγ,P.Λ]
def floorM (P : Params) := min P.m P.mγ
theorem low (P : Params) : floorM P ≤ P.m := min_le_left _ _

variable {P : Params} {p' p : Vec} {N : Vec → ℂ} {r j : ℕ}

theorem pos (hp : ChainAdmissible P) : 0 < floorM P := lt_min hp.hm hp.hmγ
theorem ge (hp : ChainAdmissible P) (i : Fin 8) : floorM P ≤ ms8 P i := by
  have a : floorM P ≤ P.mγ := min_le_right _ _
  have b := a.trans hp.hmγΛ.le
  fin_cases i <;> first | exact a | exact b

theorem x_mem {r : ℕ} {t : Fin r → ℝ} (ht : Inside t) (i : Fin r) :
    xs t i ∈ Ioo (0:ℝ) 1 := x_open (ht i)

def integrand (P : Params) (a : Fin r → Slot P.m) (N : Vec → ℂ) (p' p : Vec)
    (j : ℕ) (ε : ℝ) (t : Fin r → ℝ) (ℓ : Vec) :=
  coeff a t * specInt N P.m (j+r) (ms8 P) (fun _ => ε) (ms a) (xs t) ε p' p ℓ

def answer (P : Params) (a : Fin r → Slot P.m) (N : Vec → ℂ) (p' p : Vec)
    (j : ℕ) (α : ℂ) (t : Fin r → ℝ) :=
  coeff a t * specLimit α N P.m p' p (j+r) r (ms8 P) (ms a) (xs t)

theorem integrand_meas (a : Fin r → Slot P.m) (hn : QuadN N) (j : ℕ) (p' p : Vec) (ε : ℝ) :
    Measurable fun q : (Spatial × (Fin r → ℝ)) × ℝ =>
      integrand P a N p' p j ε q.1.2 (Fin.cons q.2 q.1.1 : Vec) := by
  apply measurable_comp_cons (g:=integrand P a N p' p j ε)
  exact ((coeff_cont a).measurable.comp measurable_fst).mul
    (measurable_specInt_param hn.cont P.m (j+r) (ms8 P) _ (ms a) (xs:=xs)
      (fun i => (show Continuous (fun t : Fin r → ℝ => xs t i) by unfold xs X; fun_prop).measurable)
      ε p' p)

def Uniform (g : ℝ → (Fin r → ℝ) → Vec → ℂ) := ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  ∃ G : Spatial → ℝ, ∀ᵐ t ∂cube r, Good (g ε t) C G

theorem small (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p) (hn : QuadN N)
    (a : Fin r → Slot P.m) (hr : r ≤ 2) (hj : j ≤ 3) :
    Uniform (integrand P a N p' p j) := by
  obtain ⟨α,hα⟩ := hn.quad
  obtain ⟨L,hL⟩ := hn.bound
  obtain ⟨K,_,g⟩ := exists_good_specInt hp.hm (pos hp) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hn.cont hα hL (low P) r (j+r) 6 (by omega) (by omega)
  obtain ⟨C,hC,hc⟩ := price a
  let T := ∑ i, ms8 P i ^2 + 1
  refine ⟨C * ((1+T)^(j+r+r) * K),fun ε hε hε1 => ?_⟩
  obtain ⟨G,_,hg⟩ := g ε ε hε hε le_rfl
  refine ⟨fun v => C * ((1+T)^(j+r+r) * G v),?_⟩
  filter_upwards [inside r] with t ht
  have hq := hg T (by unfold T; positivity) (ms8 P) (fun _ => ε) (ge hp) (fun _ => le_rfl)
    (fun i _ => norm_massShift_le_T _ hε.le hε1 i) (ms a) (xs t) (fun i => (a i).lower) (x_mem ht)
  exact hq.mul_le ((hc t ht).trans (mul_le_of_le_one_right hC (prod_B_le ht)))

theorem permuted (P : Params) (a : Fin r → Slot P.m) (N : Vec → ℂ)
    (p' p : Vec) (j : ℕ) (ε : ℝ) (t : Fin r → ℝ) (σ : Equiv.Perm (Fin r)) (ℓ : Vec) :
    integrand P a N p' p j ε t ℓ = coeff a t *
      specInt N P.m (j+r) (ms8 P) (fun _ => ε) (ms a ∘ σ) (xs t ∘ σ) ε p' p ℓ := by
  unfold integrand specInt
  rw [← Equiv.prod_comp σ (fun i => (fDen (ms a i) ε (xs t i) ℓ)⁻¹)]
  rfl

theorem three (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p) (hn : QuadN N)
    (a : Fin 3 → Slot P.m) (hj : j ≤ 3) :
    Uniform (integrand P a N p' p j) := by
  obtain ⟨α,hα⟩ := hn.quad
  obtain ⟨L,hL⟩ := hn.bound
  obtain ⟨K,_,g⟩ := exists_good_specInt hp.hm (pos hp) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hn.cont hα hL (low P) 2 (j+3) 7 (by omega) (by omega)
  obtain ⟨C,hC,hc⟩ := price a
  let T := ∑ i, ms8 P i ^2 + 1
  refine ⟨C * ((1+T)^(j+3+2) * K),fun ε hε hε1 => ?_⟩
  obtain ⟨G,_,hg⟩ := g ε ε hε hε le_rfl
  refine ⟨fun v => C * ((1+T)^(j+3+2) * G v),?_⟩
  filter_upwards [inside 3] with t ht
  obtain ⟨i,hi⟩ := choose_extract ht
  let σ := Equiv.swap (0 : Fin 3) i
  let M := ms a ∘ σ
  let u := xs t ∘ σ
  have hx : ∀ k, u k ∈ Ioo (0:ℝ) 1 := fun k => x_mem ht (σ k)
  have hM : ∀ k, P.m ≤ M k := fun k => (a (σ k)).lower
  have hμ := (low P).trans ((hM 0).trans (specMu_ge (hp.hm.trans_le (hM 0)) (hx 0)))
  have hη := specEta_ge hε (hx 0)
  have hq := hg T (by unfold T; positivity) (Fin.snoc (ms8 P) (specMu (M 0) (u 0)))
    (Fin.snoc (fun _ : Fin 8 => ε) (specEta ε (u 0)))
    (fun x => Fin.lastCases (by simpa only [Fin.snoc_last] using hμ) (fun i => by simpa using ge hp i) x)
    (fun x => Fin.lastCases (by simpa only [Fin.snoc_last] using hη) (fun i => by simp) x)
    (fun x h => by
      rw [snoc_castSucc_of_lt (ms8 P) _ x (by omega),
        snoc_castSucc_of_lt (k:=6) (fun _ => ε) _ x (by omega)]
      exact norm_massShift_le_T _ hε.le hε1 _)
    (Fin.tail M) (Fin.tail u) (fun k => hM _) (fun k => hx _)
  have hw : ‖coeff a t * ((u 0 * (1-u 0) : ℝ) : ℂ)⁻¹‖ ≤ C := by
    have h0 : u 0 = X (t i) := by simp [u,σ,xs]
    have hpos : 0 < u 0 * (1-u 0) := b_pos (hx 0)
    rw [norm_mul,norm_inv,Complex.norm_real, Real.norm_eq_abs,abs_of_pos hpos,
      ← div_eq_mul_inv, div_le_iff₀ hpos, h0]
    exact (hc t ht).trans (mul_le_mul_of_nonneg_left hi hC)
  refine (hq.mul_le hw).congr fun ℓ => ?_
  rw [permuted P a N p' p j ε t σ,
    specInt_succ_lim N P.m (j+3) (ms8 P) _ M u hε (hx 0),mul_assoc]

end
end QED.ChainPilot.Spectral
end
