/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralLorentz

/-!
# Entrywise limits and covariance for the spinor numerator

Covariance is proved at the limiting four-momentum integral after the
prescription has been removed. No invariance of the finite-prescription
energy-first integral under a boost is used.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
namespace QED.ChainPilot.Spectral
noncomputable section

abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
abbrev Lor := Matrix (Fin 4) (Fin 4) ℝ
abbrev VM := Fin 4 → Spin
abbrev Family := Vec → Vec → ℝ → Vec → VM
abbrev Num := Vec → Vec → Fin 4 → Vec → Spin

def mix (c : ℝ → ℂ) (f : Family) : Family :=
  fun p' p ε ℓ => c ε • f p' p ε ℓ

def Stable (m : ℝ) (f : Family) := ∃ V : Vec → Vec → VM,
  (∀ p' p, IsPairQ m p' p → ∀ μ i j,
    HasValue (fun ε ℓ => f p' p ε ℓ μ i j) (V p' p μ i j)) ∧
  (∀ (L : Lor) (S T : Spin), IsSpinLift L S T → ∀ p' p, IsPairQ m p' p →
    0 < (L *ᵥ p') 0 → 0 < (L *ᵥ p) 0 → CovRel L S T (V p' p) (V (L *ᵥ p') (L *ᵥ p)))

variable {m : ℝ} {f g : Family} {c : ℝ → ℂ}

theorem Stable.add (hf : Stable m f) (hg : Stable m g) : Stable m (f+g) := by
  obtain ⟨V,hv,cv⟩ := hf
  obtain ⟨W,hw,cw⟩ := hg
  exact ⟨V+W,fun a b h μ i j => (hv a b h μ i j).add (hw a b h μ i j),
    fun L S T h a b hs h0 h1 => (cv L S T h a b hs h0 h1).add (cw L S T h a b hs h0 h1)⟩

theorem Stable.scale (hf : Stable m f) (hc : AtZero c) : Stable m (mix c f) := by
  obtain ⟨V,hv,cv⟩ := hf
  exact ⟨fun p' p => c 0 • V p' p, fun a b h μ i j => (hv a b h μ i j).scale hc,
    fun L S T h a b hs h0 h1 => (cv L S T h a b hs h0 h1).smul _⟩

theorem Stable.const_mul (hf : Stable m f) (z : ℂ) : Stable m (mix (fun _ => z) f) :=
  hf.scale tendsto_const_nhds

theorem Stable.congr (hf : Stable m f)
    (h : ∀ p' p, IsPairQ m p' p → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ℓ μ i j,
      f p' p ε ℓ μ i j = g p' p ε ℓ μ i j) : Stable m g := by
  obtain ⟨V,hv,cv⟩ := hf
  exact ⟨V, fun a b hx μ i j => (hv a b hx μ i j).congr
    ((h a b hx).mono fun _ h' => funext fun ℓ => h' ℓ μ i j),cv⟩

structure Numerator (N : Num) : Prop where
  quad : ∀ p' p μ i j, QuadN (fun ℓ => N p' p μ ℓ i j)
  poly : ∀ p' p μ i j, IsLoopPoly 2 4 fun ℓ => N p' p μ (ℓ 0) i j
  cov : ∀ {L : Lor} {S T : Spin}, IsSpinLift L S T → ∀ p' p μ ℓ,
      S * N (L *ᵥ p') (L *ᵥ p) μ (L *ᵥ ℓ) * T = vecAct L (fun ν => N p' p ν ℓ) μ

variable {N : Num} {P : Params} {r j d : ℕ}

def mat (P : Params) (N : Num) (j : ℕ) (F : Scalar) : Family :=
  fun p' p ε ℓ μ => Matrix.of fun a b => weighted P (fun k => N p' p μ k a b) p' p j F ε ℓ

theorem packet_stable (hp : ChainAdmissible P) (hn : Numerator N) (a : Fin r → Slot P.m)
    (hr : r ≤ 3) (hj : j ≤ 3) : Stable P.m (mat P N j (packet a)) := by
  let E := fun p' p μ i k ℓ => N p' p μ ℓ i k
  choose α hα using fun p' p μ i k => (hn.quad p' p μ i k).quad
  let VF := fun p' p (t : Fin r → ℝ) =>
    coeff a t • specM (α p' p) (E p' p) P.m p' p (j+r) r (ms8 P) (ms a) (xs t)
  have hv (p' p) (hs : IsPairQ P.m p' p) (μ i k : Fin 4) :=
    eval_cube hp hs (hn.quad p' p μ i k) (hα p' p μ i k) a hr hj
  refine ⟨fun p' p μ => Matrix.of fun i k => ∫ t, VF p' p t μ i k ∂cube r,
    fun p' p hs μ i k => (hv p' p hs μ i k).2,?_⟩
  intro L S T h p' p hs h0 h1
  have hs' := isPairQ_map h hs h0 h1
  refine covRel_integral (F:=VF p' p) (F':=VF (L *ᵥ p') (L *ᵥ p)) (ν:=cube r)
    (fun μ i k => (hv p' p hs μ i k).1) (fun μ i k => (hv _ _ hs' μ i k).1) ?_
  filter_upwards [inside r] with t ht
  unfold VF
  apply CovRel.smul
  refine covRel_specM_long (pos hp) ?_ _ _ _ _ _ _ (by omega) (by omega)
    (ge hp) (fun i => (low P).trans (a i).lower) (x_mem ht)
  exact covRel_prodM_long hp.hm (pos hp) h hs.1 hs.2.1 hs.2.2.2.2.le hs.2.2.1 hs.2.2.2.1
    h0 h1 N hn.poly (hn.cov h p' p) (fun _ _ _ _ _ => (hn.quad ..).cont)
    (fun _ _ _ _ _ => (hn.quad ..).bound) (hα p' p) (hα _ _)

theorem Built.stable (hp : ChainAdmissible P) (hn : Numerator N)
    {F : Scalar} (h : Built P.m d F) (hd : d ≤ 3) (hj : j ≤ 3) :
    Stable P.m (mat P N j F) := by
  induction h with
  | base a ha => exact packet_stable hp hn a (ha.trans hd) hj
  | add _ _ i k =>
    apply (i.add k).congr
    exact fun _ _ _ => .of_forall fun ε ℓ μ a b => (mul_add _ _ _).symm
  | scale hc _ i =>
    apply (i.scale hc).congr
    exact fun _ _ _ => .of_forall fun ε ℓ μ a b => mul_left_comm _ _ _

theorem NG_ok (m : ℝ) : Numerator (NG m) where
  quad p' p μ i j := by simpa only [NG_apply] using
    (show QuadN (fun ℓ => numG m p' p μ i j ℓ) from quadN_numG ..)
  poly := isLoopPoly_NG m
  cov h := NG_cov h m

theorem NS_ok : Numerator (fun _ _ => NS) where
  quad _ _ μ i j := by simp only [NS_apply]; exact quadN_numS ..
  poly _ _ := isLoopPoly_NS
  cov h _ _ := NS_cov h

theorem NL_ok (m : ℝ) : Numerator (NL m) where
  quad p' p μ i j := by simp only [NL_apply]; exact quadN_numL ..
  poly := isLoopPoly_NL m
  cov h := NL_cov h m

theorem NQ_ok (m : ℝ) : Numerator (NQ m) where
  quad p' p μ i j := by simp only [NQ_apply]; exact quadN_numQ ..
  poly := isLoopPoly_NQ m
  cov h := NQ_cov h m

end
end QED.ChainPilot.Spectral
end
