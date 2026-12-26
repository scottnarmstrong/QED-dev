/-
Adapted from QED-dev, GradedProof by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelInputs

/-!
# Transport of the analytic data under a change of counterterms

All three comparisons are made at each positive prescription and the
trees then pass through the limit. This works in both directions.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
namespace QED.Numerical.Level
noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {k : ℕ}
variable {P : Params} {Φ : Lepton.Flavors F} {D E : Counterterms F} {f : F} {s a b c : ℝ}

theorem SelfData.move (h : SelfData P Φ D (k+2) f s a) (he : Agree E D (k+1))
    {x y : ℝ} (hx : x = P.e ^ (2*(k+2)) * (E.d₂ f (k+1) - D.d₂ f (k+1)))
    (hy : y = P.e ^ (2*(k+2)) * (E.dm f (k+1) - D.dm f (k+1))) :
    SelfData P Φ E (k+2) f (s + x * Φ.mass f - y * Φ.mass f) (a-x) := by
  obtain ⟨r,hr,A,B,hlim,hv,hd⟩ := h
  set M := Φ.mass f
  let A' : ℝ → ℂ := fun q => A q - x
  let B' : ℝ → ℂ := fun q => B q - y
  have hSig : ∀ ε p α β, selfEnergyPart { P with ε := ε } Φ E f (k+2) p α β =
      selfEnergyPart { P with ε := ε } Φ D f (k+2) p α β -
        ((x : ℂ) • Dirac.slash p + ((y * M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β := by
    intro ε p α β
    have h0 := self_plus { P with ε := ε } Φ E D he f p α β
    rw [hx,hy]
    simp only [fermionTree,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,M] at h0 ⊢
    push_cast at h0 ⊢
    linear_combination h0
  refine ⟨r,hr,A',B',?_,?_,?_⟩
  · intro p hp α β
    have ht := (hlim p hp α β).sub (tendsto_const_nhds (x :=
      ((x : ℂ) • Dirac.slash p + ((y * M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β))
    simp only [← hSig] at ht
    convert ht using 2
    simp only [A',B',Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [A',B']
    push_cast
    rw [← hv]
    push_cast
    ring
  · have hs : shellFun A' B' M = fun z => shellFun A B M z - ((x : ℂ) * z + (y*M:ℝ)) := by
      funext z
      simp only [shellFun,A',B']
      push_cast
      ring
    rw [hs, Complex.ofReal_sub]
    refine hd.sub ?_
    simpa using ((hasDerivAt_id (-M)).ofReal_comp.const_mul (x : ℂ)).add_const
      (((y * M : ℝ) : ℂ))

theorem PhotonData.move (h : PhotonData P Φ D (k+2) b) (he : Agree E D (k+1)) :
    PhotonData P Φ E (k+2) (b + P.e ^ (2*(k+2)) * (E.d₃ (k+1) - D.d₃ (k+1))) := by
  intro p hp μ ν
  let x := P.e ^ (2*(k+2)) * (E.d₃ (k+1) - D.d₃ (k+1))
  have ht := (h p hp μ ν).add (tendsto_const_nhds (x := ((x * (p μ*p ν) : ℝ):ℂ)))
  have hb : Tendsto (fun ε : ℝ => vacuumPolarizationPart { P with ε := ε } Φ D (k+2) p μ ν +
      ((x * (p μ*p ν) : ℝ):ℂ)) (𝓝[>] 0) (𝓝 (((b+x) * (p μ*p ν) : ℝ) : ℂ)) := by
    convert ht using 2
    push_cast
    ring
  refine hb.congr fun ε => ?_
  have hv := photon_plus { P with ε := ε } Φ E D he p μ ν
  simp only [vpT, hp, zero_mul, zero_sub] at hv
  unfold x
  push_cast at hv ⊢
  linear_combination -hv

theorem ChargeData.move (h : ChargeData P Φ D (k+2) f c) (he : Agree E D (k+1)) :
    ChargeData P Φ E (k+2) f (c + P.e ^ (2*(k+2)+1) * (E.d₁ f (k+1) - D.d₁ f (k+1))) := by
  intro p hp hp0 μ u w hu hw
  let x := P.e ^ (2*(k+2)+1) * (E.d₁ f (k+1) - D.d₁ f (k+1))
  have ht := (h p hp hp0 μ u w hu hw).add (tendsto_const_nhds (x :=
    (x:ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))))
  have hb : Tendsto (fun ε : ℝ => w ⬝ᵥ (vertexPart { P with ε := ε } Φ D f (k+2) p p μ *ᵥ u) +
      (x:ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))) (𝓝[>] 0)
      (𝓝 (((c+x:ℝ):ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u)))) := by
    convert ht using 2
    push_cast
    ring
  refine hb.congr fun ε => ?_
  rw [vertex_add { P with ε := ε } Φ E D he, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end
end QED.Numerical.Level
end
