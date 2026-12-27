/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRim
public import QED.FourLoop.SetTwoB.TwinSpaceSystemData
public import QED.FourLoop.SetTwoB.TwinSpaceTeleDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The boundary values of the certificate of the integrand

The expansions at `t = s` and at infinity of a certificate and of the counterterms of a combination
of forms, as combinations of fourteen functions of `s`. For the certificate of the integrand the
divergent parts cancel, and the difference of the constant parts is a list of coefficients.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Rim
noncomputable section
open Tele Forms Ends
variable {s x : ℝ}

/-! ### Terms as combinations -/

/-- The expansion of one term at `t = s`. -/
def startComb (m : Fin 12) (c : Fin 16) (i : Fin 4) : Comb :=
  if m = 10 then ![[], comb (jetLin c 0), [], comb (jetLin c 1)] i else
    if m = 11 then comb (jetLin c i) else
      ![[], [], [], Comb.times (powerAt m).frac (comb (wholeLin c))] i

/-- A constant which is a multiple of the first function. -/
def lone (c : Coef) : Comb := [(0, c.frac)]

/-- The expansions of the sixteen functions at infinity, multiplied by a simple pole. -/
def poleComb (c : Fin 16) : Fin 5 → Comb :=
  if c = 1 then ![[], [], [], [], lone (num 1)] else
    if c = 3 ∨ c = 12 then ![[], [], [], lone (num 1), []] else fun _ => []

/-- The expansions of the sixteen functions at infinity. -/
def plainComb (c : Fin 16) : Fin 5 → Comb :=
  ![![[], [], [], [], lone (num 1)], ![lone (num 1), [], [], [], lone (num 2)],
    ![[], [], [], lone (num 1), []], ![[], lone (num 1), [], lone (num 2), lone (num 2)],
    fun _ => [], fun _ => [], ![[], [], [], [], lone (num 1)], fun _ => [], fun _ => [],
    fun _ => [], ![[], [], [], lone (num 1), []], fun _ => [],
    ![[], lone (num 1), [], lone (num 2), lone (num 2)], ![[], [], [], lone ratio, []],
    fun _ => [], fun _ => []] c

/-- The expansions at infinity of the functions multiplied by `t`. -/
def timesComb (c : Fin 16) : Fin 5 → Comb :=
  ![![lone (num 1), [], [], [], []], fun _ => [], ![[], lone (num 1), [], [], lone (num 2)],
    fun _ => [], ![[], [], [], [], lone (num 1)], fun _ => [], ![lone (num 1), [], [], [], []],
    ![[], [], [], [], lone ratio], fun _ => [], fun _ => [],
    ![[], lone (num 1), [], lone (num 1), lone (num 2)], ![[], [], [], lone (num 1), []],
    fun _ => [], fun _ => [], fun _ => [], fun _ => []] c

/-- The expansion of one term at infinity. -/
def endComb (m : Fin 12) (c : Fin 16) (i : Fin 5) : Comb :=
  if m = 0 then plainComb c i else if m = 1 then timesComb c i else
    if m = 2 then
      (if c = 4 then ![lone (num 1), [], [], [], lone (num (-1))] i else
        ![[], [], [], [], lone (num 1)] i) else
      if m = 5 ∨ m = 11 then [] else poleComb c i

/-- The third coefficient of the average of `1/(A B C)`. -/
def kiteCoef : Coef := ⟨[0, -5, -1], 2, ![0, 1, 0, 0, 0, 0]⟩

/-- The terms which grow faster, or in which later coefficients of the averages occur. -/
def lateComb (m : Fin 12) (c : Fin 16) : Option (Fin 7 → Comb) :=
  if c = 0 ∧ m = 2 then some ![[], [], [], [], [], lone (num 1), []] else
  if c = 1 ∧ m = 1 then some ![lone (num 2), [], [], [], lone (num (-2)), lone (num 1), []] else
  if c = 2 ∧ m = 2 then some ![lone (num 2), [], [], [], lone (num (-3)), [], lone (num 1)] else
  if c = 3 ∧ m = 1 then
    some ![lone (num 2), lone (num 2), [], lone (num (-2)), lone (num 1), [], lone (num 1)] else
  if c = 7 ∧ m = 2 then
    some ![lone ratio, [], [], [], Comb.times (num (-1)).frac (lone ratio), [], []] else
  if c = 8 ∧ m = 2 then some ![[], [], [], [], lone (num 1), [], []] else
  if c = 9 ∧ m = 2 then some ![[], [], [], [], lone ratio, [], []] else
  if c = 9 ∧ m = 3 then some ![lone ratio, [], [], [], lone kiteCoef, [], []] else
  if c = 13 ∧ m = 1 then
    some ![[], lone ratio, [], lone ratio, Comb.times (num 2).frac (lone ratio), [], []] else
  if c = 14 ∧ m = 1 then some ![[], [], [], lone (num 1), [], [], []] else
  if c = 15 ∧ m = 1 then some ![[], [], [], lone ratio, [], [], []] else
  if c = 15 ∧ m = 2 then
    some ![[], lone ratio, [], lone kiteCoef ++ Comb.times (num 2).frac (lone ratio),
      Comb.times (num 2).frac (lone ratio), [], []] else
  if m = 5 ∨ m = 6 then some fun _ => [] else none

/-- The expansion of one term at infinity with the two terms of higher order. -/
def farComb (m : Fin 12) (c : Fin 16) (i : Fin 7) : Comb :=
  (lateComb m c).elim (![endComb m c 0, endComb m c 1, endComb m c 2, endComb m c 3,
    endComb m c 4, [], []] i) fun v => v i

/-- The expansion of the counterterm of form `k` at infinity. -/
def countComb (k : Fin 40) : Fin 5 → Comb :=
  ![lone (headAt k 0) ++ Comb.times (num (-1)).frac (lone (headAt k 2)), lone (headAt k 2),
    Comb.times ⟨[], 2, []⟩ (lone (headAt k 3)), lone (headAt k 1), []]

/-- The residue of form `k` at `t = s`. -/
def residueComb (k : Fin 40) : Comb :=
  if (shape k).2 = 10 then comb (wholeLin (shape k).1) else []

/-- The sum over a certificate. -/
def certComb (T : Fin 12 → Fin 16 → Comb) : List (Fin 16 × Fin 12 × Coef) → Comb
  | [] => []
  | r :: l => Comb.times r.2.2.frac (T r.2.1 r.1) ++ certComb T l

/-- The sum over a combination of forms. -/
def rowComb (T : Fin 40 → Comb) : List (Fin 40 × Coef) → Comb
  | [] => []
  | r :: l => Comb.times r.2.frac (T r.1) ++ rowComb T l

/-- A combination of the fourteen functions. -/
def rimComb (l : List (Fin 14 × Coef)) : Comb := l.map fun r => (Fin.castAdd 2 r.1, r.2.frac)

/-! ### Their values -/

section
variable (s)

/-- The value of a combination of the fourteen functions; the second variable does not occur. -/
def value (l : Comb) : ℝ := Comb.val (root s) (s + 1) (near s) l

theorem value_nil : value s [] = 0 := rfl

theorem value_append (l q : Comb) : value s (l ++ q) = value s l + value s q := Comb.val_append l q

theorem value_times (c : Coef) (l : Comb) :
    value s (Comb.times c.frac l) = c.val (root s) * value s l := by
  rw [value, Comb.val_times, coef_val, value]

theorem value_comb (l : Lin) : value s (comb l) = linVal (root s) (near s) l := comb_val _ l

theorem value_lone (c : Coef) : value s (lone c) = c.val (root s) := by
  simp [value, lone, Comb.val, coef_val, near]

theorem value_num (n : ℤ) : (num n).val (root s) = n := by simp [num, Coef.val, Rows.val₁]

theorem value_cert {n : ℕ} {T : Fin 12 → Fin 16 → Comb} {h : Fin 12 → Fin 16 → Fin n → ℝ}
    {i : Fin n} : ∀ l : List (Fin 16 × Fin 12 × Coef),
    (∀ r ∈ l, value s (T r.2.1 r.1) = h r.2.1 r.1 i) →
      value s (certComb T l) = Ends.total (root s) h l i
  | [], _ => rfl
  | r :: l, H => by
    rw [certComb, value_append, value_times, H r (by simp),
      value_cert l fun q hq => H q (by simp [hq])]
    rfl

theorem value_row {n : ℕ} {T : Fin 40 → Comb} {h : Fin 40 → Fin n → ℝ} {i : Fin n}
    (H : ∀ k, value s (T k) = h k i) : ∀ l : List (Fin 40 × Coef),
      value s (rowComb T l) = Ends.rowTotal (root s) h l i
  | [] => rfl
  | r :: l => by
    rw [rowComb, value_append, value_times, H, value_row H l]
    rfl

end

theorem start_value (hs : 0 < s) (m : Fin 12) (c : Fin 16) (i : Fin 4) :
    value s (startComb m c i) = startTerm m c s i := by
  unfold startComb startTerm
  by_cases h₁ : m = 10
  · rw [ite_eq_left h₁, ite_eq_left h₁]
    fin_cases i
    · exact rfl
    · exact (value_comb s _).trans (jet_table hs c 0)
    · exact rfl
    · exact (value_comb s _).trans (jet_table hs c 1)
  rw [ite_eq_right h₁, ite_eq_right h₁]
  by_cases h₂ : m = 11
  · rw [ite_eq_left h₂, ite_eq_left h₂, value_comb, jet_table hs]
  rw [ite_eq_right h₂, ite_eq_right h₂]
  fin_cases i
  · exact rfl
  · exact rfl
  · exact rfl
  · refine (value_times s _ _).trans ?_
    rw [value_comb, whole_table hs, power_table hs m (by omega)]
    rfl

theorem ratio_value (hs : 0 < s) : ratio.val (root s) = phi s := by
  simp [ratio, Coef.val, Rows.val₁, (point hs).p]

theorem end_value (hs : 0 < s) (m : Fin 12) (c : Fin 16) (i : Fin 5) :
    value s (endComb m c i) = endTerm m c s i := by
  have p := ratio_value hs
  have z := value_nil s
  unfold endComb endTerm
  split_ifs
  · fin_cases c <;> fin_cases i <;> simp [plainComb, endOne, value_lone, value_num, z, p]
  · fin_cases c <;> fin_cases i <;> simp [timesComb, endTimes, value_lone, value_num, z, p]
  · fin_cases i <;> simp [value_lone, value_num, z]
  · fin_cases i <;> simp [value_lone, value_num, z]
  · exact rfl
  · fin_cases c <;> fin_cases i <;> simp [poleComb, endPole, value_lone, value_num, z]

theorem count_value (hs : 0 < s) (k : Fin 40) (i : Fin 5) :
    value s (countComb k i) = countVal k s i := by
  have h (j : Fin 4) : value s (lone (headAt k j)) = head k s j :=
    (value_lone s _).trans (head_table hs k j)
  fin_cases i
  · refine (value_append s _ _).trans ?_
    rw [value_times, h, h, value_num]
    simp only [countVal]
    push_cast; ring
  · exact h 2
  · refine (Comb.val_times _ _).trans ?_
    refine (congrArg _ (h 3)).trans ?_
    simp [Frac.val, prodVal, low, countVal]
    ring
  · exact h 1
  · exact rfl

theorem residue_value (hs : 0 < s) (k : Fin 40) : value s (residueComb k) = residue k s := by
  unfold residueComb residue
  split_ifs
  · rw [value_comb, whole_table hs]
  · exact rfl

/-- The sum of a list of the fourteen functions. -/
def rimVal (s : ℝ) : List (Fin 14 × Coef) → ℝ
  | [] => 0
  | r :: l => r.2.val (root s) * near s (Fin.castAdd 2 r.1) + rimVal s l

theorem rim_value : ∀ l, value s (rimComb l) = rimVal s l
  | [] => rfl
  | r :: l => by
    have ih := rim_value l
    unfold value rimComb at ih ⊢
    simp only [List.map, Comb.val, ih, rimVal, coef_val]

/-- A combination which passes the test has the value zero. -/
theorem value_zero (hs : 0 < s) {l : Comb} (h : l.zero = true) : value s l = 0 :=
  Comb.val_zero (good hs (by linarith)) h

/-! ### The certificate of the integrand -/

/-- The coefficients at `t = s` of the certificate of the integrand and the counterterms. -/
def startAll (i : Fin 4) : Comb := certComb (fun m c => startComb m c i) certTotal

/-- The coefficients at infinity. -/
def endAll (i : Fin 7) : Comb := certComb (fun m c => farComb m c i) certTotal ++
  rowComb (fun k => ![countComb k 0, countComb k 1, countComb k 2, countComb k 3, [], [], []] i)
    Tele.rowTotal

theorem start_test₀ : (startAll 0).zero = true := by decide +kernel
theorem start_test₁ : (startAll 1).zero = true := by decide +kernel
theorem start_test₂ : (startAll 2 ++ rowComb residueComb Tele.rowTotal).zero = true := by
  decide +kernel
theorem end_test₀ : (endAll 0).zero = true := by decide +kernel
theorem end_test₁ : (endAll 1).zero = true := by decide +kernel
theorem end_test₂ : (endAll 2).zero = true := by decide +kernel
theorem end_test₃ : (endAll 3).zero = true := by decide +kernel
theorem end_test₅ : (endAll 5).zero = true := by decide +kernel
theorem end_test₆ : (endAll 6).zero = true := by decide +kernel
theorem value_test : (endAll 4 ++ Comb.times (num (-1)).frac
    (startAll 3 ++ rimComb Sys.boundTotal)).zero = true := by decide +kernel

end
end QED.ChainPilot.Twin.Space.Rim
end
