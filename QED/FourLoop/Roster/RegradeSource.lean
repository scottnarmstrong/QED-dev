/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradeValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Only the photon reading is needed for the ten residual families
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


open Numerical.Level Graded ChainPilot

def photonData (D : Ct) (w : ℝ) : Ct :=
  {D with d₃ := fun j => if j = 2 then w else D.d₃ j}

theorem bounded_calls (j : Job) :
    ∀ u ∈ calls j, u.change.photon < 3 ∧ (u.change.photon = 2 → j = .Id) := by
  cases j <;> decide +kernel

theorem shared_entries (j : Job) : ∀ v ∈ accounts j, v.index ∈ shared := by
  cases j <;> decide +kernel

theorem base_agree (P : Params) (D : Ct) (s a c b : ℝ) :
    Agree (canonical P D s a c b) D 2 := by
  constructor
  · intro f i hi
    simp [canonical,cleared,replaceAt,Counterterms.withLevel,hi.ne,show i ≠ 3 by omega]
  · intro i hi
    simp [canonical,cleared,replaceAt,Counterterms.withLevel,hi.ne,show i ≠ 3 by omega]

theorem patch_eq (P : Params) (D : Ct) (s a c b : ℝ) (j : Job)
    {u : Reuse} (hu : u ∈ calls j) :
    u.change.patch P.e (canonical P D s a c b) =
    u.change.patch P.e (photonData D (-b / P.e^6)) := by
  have hf := (valid_calls j u hu).2.1
  have hp := (bounded_calls j u hu).1
  simp [Change.patch,canonical,cleared,replaceAt,Counterterms.withLevel,coeffs,photonData,
    hf.ne,show u.change.fermion ≠ 3 by omega,hp.ne]

theorem term_agree (P : Params) {D E : Ct} (h : Agree D E 2)
    (p' p : Momentum) (μ a b : Fin 4) (r : RepC N) (hr : ∀ i, r.grad i < 2) :
    term P D p' p μ a b r = term P E p' p μ a b r := by
  rw [term,term,row_low P _ D E r.rep _ _ _ _ _ _ h r.grad hr]

theorem todo_agree (j : Job) (P : Params) {D E : Ct} (h : Agree D E 2)
    (p' p : Momentum) (μ a b : Fin 4) :
    todo j P D p' p μ a b = todo j P E p' p μ a b := by
  unfold todo
  refine Finset.sum_congr rfl fun n _ => congrArg List.sum (List.map_inj_left.mpr fun r hr => ?_)
  exact term_agree P h p' p μ a b r (by rw [(plain_grades hr).1]; exact fun _ => Nat.zero_lt_succ _)

theorem passed_agree (j : Job) (P : Params) {D E : Ct} (h : Agree D E 2)
    (p' p : Momentum) (μ a b : Fin 4) :
    passed j P D p' p μ a b = passed j P E p' p μ a b := by
  unfold passed
  refine congrArg List.sum (List.map_inj_left.mpr fun v hv => ?_)
  rw [Bill.value,Bill.value,term_agree P h p' p μ a b _
    (low_basis _ (member_basis (shared_entries j v hv)))]
  simp only [Bill.cost,VertexReduction.delta,(h.1 electron 0 (by decide)).1,
    (h.1 electron 1 (by decide)).1]

def reducedJob (j : Job) (w : ℝ) : Amplitude := fun P D p' p ε μ => Matrix.of fun a b =>
  (1/I) * (todo j {P with ε} D p' p μ a b +
    called j {P with ε} (photonData D w) p' p μ a b + passed j {P with ε} D p' p μ a b)

theorem called_eq (P : Params) (D : Ct) (s a c b : ℝ) (j : Job)
    (p' p : Momentum) (ε : ℝ) (μ i k : Fin 4) :
    called j {P with ε} (canonical P D s a c b) p' p μ i k =
      called j {P with ε} (photonData D (-b/P.e^6)) p' p μ i k := by
  unfold called
  refine congrArg List.sum (List.map_inj_left.mpr fun u hu => ?_)
  unfold Reuse.response
  rw [show (Params.e {P with ε}) = P.e from rfl,patch_eq P D s a c b j hu]

theorem job_eq {P : Params} {D : Ct} {s a c b : ℝ} (hp : Regulated P)
    (hd : lower P D) (hl : Source.Limits P D s a c b) (j : Job) :
    signed roster j P (canonical P D s a c b) = reducedJob j (-b / P.e^6) P D := by
  have hm := ((Source.source_iff ..).mpr hl).renorm hp hd
  have h := base_agree P D s a c b
  rw [original_eq hm]
  funext p' p ε μ
  ext i k
  rw [compact,reducedJob,Matrix.of_apply,Matrix.of_apply,todo_agree j _ h,passed_agree j _ h]
  rw [called_eq]

def tenJobs (w : ℝ) : Amplitude := ∑ j ∈ fresh.toFinset, reducedJob j w

theorem residual_eq {P : Params} {D : Ct} {s a c b : ℝ} (hp : Regulated P)
    (hd : lower P D) (hl : Source.Limits P D s a c b) :
    Source.residual P (canonical P D s a c b) = tenJobs (-b / P.e^6) P D := by
  simp only [Source.residual,tenJobs,Finset.sum_apply,job_eq hp hd hl]

end
end QED.OrderNine.Campaign.Charge
end
