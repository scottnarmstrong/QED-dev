/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralUniform

/-!
# Scalar operations and the single spectral block
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

namespace QED.ChainPilot.Spectral
noncomputable section

variable {m : ℝ} {r j d : ℕ} {N : Vec → ℂ} {p' p : Vec} {P : Params}

def Slot.line (a : Slot m) (ε s t : ℝ) : ℂ :=
  a.coef t * (s:ℂ) * (((vacuumPolarizationFeynmanMass a.mass s (X t) : ℝ) : ℂ) - ε*I)⁻¹

def Slot.fn (a : Slot m) (ε s : ℝ) := ∫ t, a.line ε s t ∂ν

def packet (a : Fin r → Slot m) : Scalar := fun ε s => ∏ i, (a i).fn ε s

def weighted (P : Params) (N : Vec → ℂ) (p' p : Vec) (j : ℕ) (F : Scalar)
    (ε : ℝ) (ℓ : Vec) : ℂ :=
  powInt N P.m j (ms8 P) (fun _ => ε) ε p' p ℓ * F ε (Minkowski.dot ℓ ℓ)

theorem packed (a : Fin r → Slot P.m) (N : Vec → ℂ) (p' p : Vec) (j : ℕ) (ε : ℝ) :
    weighted P N p' p j (packet a) ε =
      fun ℓ => ∫ t, integrand P a N p' p j ε t ℓ ∂cube r := by
  funext ℓ
  have he (t : Fin r → ℝ) : integrand P a N p' p j ε t ℓ =
      powInt N P.m j (ms8 P) (fun _ => ε) ε p' p ℓ *
        ∏ i, (a i).line ε (Minkowski.dot ℓ ℓ) (t i) := by
    simp only [integrand,specInt,Slot.line,fDen,coeff,ms,xs,powInt,pow_add,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  simp_rw [he]
  rw [integral_const_mul,cube,integral_fintype_prod_eq_prod
    (fun i => (a i).line ε (Minkowski.dot ℓ ℓ))]
  rfl

/-- A family of scalars with a proof of its spectral degree. -/
inductive Built (m : ℝ) (d : ℕ) : Scalar → Prop
| base {r : ℕ} (a : Fin r → Slot m) (hr : r ≤ d) : Built m d (packet a)
| add {F G} : Built m d F → Built m d G → Built m d (fun ε s => F ε s + G ε s)
| scale {F} {c : ℝ → ℂ} : AtZero c → Built m d F → Built m d (fun ε s => c ε * F ε s)

namespace Built

variable {F G : Scalar} {d' : ℕ}

theorem mono (h : Built m d F) (hd : d ≤ d') : Built m d' F := by
  induction h with
  | base a ha => exact base a (ha.trans hd)
  | add _ _ i k => exact add i k
  | scale hc _ i => exact scale hc i

theorem one : Built m d (fun _ _ => 1) := by
  have hh := base (m:=m) (d:=d) (fun i : Fin 0 => i.elim0) (Nat.zero_le d)
  unfold packet at hh
  simpa using hh

theorem scalar {c : ℝ → ℂ} (hc : AtZero c) : Built m d (fun ε _ => c ε) := by
  simpa using scale hc (one (m:=m) (d:=d))

theorem const (c : ℂ) : Built m d (fun _ _ => c) :=
  scalar (c:=fun _ => c) tendsto_const_nhds

theorem mul (hf : Built m d F) (hg : Built m d' G) :
    Built m (d+d') (fun ε s => F ε s * G ε s) := by
  induction hf with
  | add _ _ i k => simpa only [add_mul] using i.add k
  | scale hc _ i => simpa only [mul_assoc] using i.scale hc
  | @base r a ha =>
    induction hg with
    | add _ _ i k => simpa only [mul_add] using i.add k
    | @scale F c hc _ i =>
      convert i.scale hc using 1
      funext ε s
      ring
    | base b hb =>
      have he := base (m:=m) (Fin.append a b) (Nat.add_le_add ha hb)
      unfold packet at he ⊢
      simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right] at he
      exact he

theorem neg (hf : Built m d F) : Built m d (fun ε s => -F ε s) := by
  simpa using scale (c:=fun _ => -1) tendsto_const_nhds hf

theorem sub (hf : Built m d F) (hg : Built m d G) :
    Built m d (fun ε s => F ε s - G ε s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type} (s : Finset ι) {f : ι → Scalar} (hf : ∀ i ∈ s, Built m d (f i)) :
    Built m d (fun ε u => ∑ i ∈ s, f i ε u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (m:=m) (d:=d) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem single (a : Slot m) : Built m 1 a.fn := by
  have hh := base (m:=m) (d:=1) (fun _ : Fin 1 => a) le_rfl
  unfold packet at hh
  simpa using hh

theorem pow (hf : Built m 1 F) (n : ℕ) : Built m n (fun ε s => F ε s ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end Built

/-- Both integrability and convergence of the regulated energy-first integral. -/
def HasValue (g : ℝ → Vec → ℂ) (A : ℂ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0:ℝ), EFInt (g ε)) ∧
  Tendsto (fun ε => energyFirstIntegral (g ε)) (𝓝[>] 0) (𝓝 A)

theorem HasValue.scale {g : ℝ → Vec → ℂ} {A : ℂ} {c : ℝ → ℂ}
    (ha : HasValue g A) (hc : AtZero c) :
    HasValue (fun ε ℓ => c ε * g ε ℓ) (c 0 * A) := by
  exact ⟨ha.1.mono fun _ h => h.const_mul _, by
    simp only [efi_const_mul]; exact hc.mul ha.2⟩

theorem HasValue.add {g h : ℝ → Vec → ℂ} {A C : ℂ} (ha : HasValue g A) (hc : HasValue h C) :
    HasValue (fun ε ℓ => g ε ℓ + h ε ℓ) (A+C) := by
  refine ⟨(ha.1.and hc.1).mono fun _ x => x.1.add x.2, (ha.2.add hc.2).congr' ?_⟩
  filter_upwards [ha.1,hc.1] with ε h1 h2
  exact (efi_add h1 h2).symm

theorem HasValue.congr {g h : ℝ → Vec → ℂ} {A : ℂ} (ha : HasValue g A)
    (e : ∀ᶠ ε in 𝓝[>] (0:ℝ), g ε = h ε) : HasValue h A :=
  ⟨(ha.1.and e).mono fun _ x => x.2 ▸ x.1,ha.2.congr' (e.mono fun _ h' => congrArg _ h')⟩

theorem weighted_scale (P : Params) (N : Vec → ℂ) (p' p : Vec) (j : ℕ) (F : Scalar) (c : ℝ → ℂ) :
    weighted P N p' p j (fun ε s => c ε * F ε s) =
    fun ε ℓ => c ε * weighted P N p' p j F ε ℓ := by
  funext ε ℓ
  exact mul_left_comm _ _ _

theorem weighted_add (P : Params) (N : Vec → ℂ) (p' p : Vec) (j : ℕ) (F G : Scalar) :
    weighted P N p' p j (fun ε s => F ε s + G ε s) =
    fun ε ℓ => weighted P N p' p j F ε ℓ + weighted P N p' p j G ε ℓ := by
  funext ε ℓ
  exact mul_add _ _ _

end
end QED.ChainPilot.Spectral
end
