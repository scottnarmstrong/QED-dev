/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Family

/-!
# A family with another first numerator

* `replaceNum`: the lines of a family and, as the first numerator, the product `v ⬝ w`;
* `furtherFams`: further families for a list of hosts;
* `shell_further`: they satisfy the conditions on the mass shell, if the hosts do. The conditions
  depend on the lines alone, so they need no new check.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.F3cJet

namespace QED.FourLoop.Ends

/-- The family with the lines of `S` and with `v ⬝ w` as the first numerator. -/
def replaceNum (S : Sec) (v w : List ℤ) : Sec :=
  ⟨S.N, S.M, S.vars.take S.N ++ (⟨0, 0, v, w⟩ : Var) :: S.vars.drop (S.N + 1)⟩

/-- The lines do not change. -/
private theorem replaceNum_var {S : Sec} (v w : List ℤ) (hS : S.N ≤ S.vars.length) {i : ℕ}
    (hi : i < S.N) : (replaceNum S v w).var i = S.var i := by
  have h : i < (S.vars.take S.N).length := by simp [hi, hi.trans_le hS]
  simp only [Sec.var, replaceNum, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left h, List.getElem?_take_of_lt hi]

/-- The conditions on the mass shell depend on the lines alone. -/
private theorem shell_of_lines {L : ℕ} {a b c D : ℤ} {secs secs' : List Sec} {k k' : ℕ}
    (h : (⟨L, a, b, secs⟩ : Prob).Shell k c D)
    (hN : ((⟨L, a, b, secs'⟩ : Prob).sec k').N = ((⟨L, a, b, secs⟩ : Prob).sec k).N)
    (hv : ∀ i < ((⟨L, a, b, secs⟩ : Prob).sec k).N,
      ((⟨L, a, b, secs'⟩ : Prob).sec k').var i = ((⟨L, a, b, secs⟩ : Prob).sec k).var i) :
    (⟨L, a, b, secs'⟩ : Prob).Shell k' c D := by
  obtain ⟨hsq, hD, hc, hs, hb, hsigns⟩ := h
  generalize (⟨L, a, b, secs⟩ : Prob).sec k = S at hN hv hs hb hsigns
  refine ⟨hsq, hD, hc, ?_, ?_, ?_⟩ <;>
  generalize (⟨L, a, b, secs'⟩ : Prob).sec k' = S' at hN hv ⊢ <;>
  obtain ⟨N, M, vars⟩ := S <;> obtain ⟨N', M', vars'⟩ := S' <;> dsimp only at hN <;> subst hN
  · exact ⟨fun i => (congrArg (·.isLine L) (hv i i.2)).trans (hs.line i), fun i => by
      rw [hv i i.2]
      exact hs.kind i⟩
  · simpa only [hv _ (Fin.is_lt _)] using hb
  · convert hsigns using 3
    exact funext fun i => congrArg (·.row L c D) (hv i i.2)

/-- The families with the lines of a host and with another first numerator: `(h, v, w)` stands for
the host `h` with the product `v ⬝ w`. -/
def furtherFams (hosts : List Sec) (nums : List (ℕ × List ℤ × List ℤ)) : List Sec :=
  nums.map fun x => replaceNum (hosts.getD x.1 ⟨0, 0, []⟩) x.2.1 x.2.2

/-- The family `j` of the further families. -/
private theorem sec_further {L : ℕ} {a b : ℤ} {hosts : List Sec}
    {nums : List (ℕ × List ℤ × List ℤ)} {j : ℕ} (hj : j < nums.length) :
    (⟨L, a, b, hosts ++ furtherFams hosts nums⟩ : Prob).sec (hosts.length + j) =
      replaceNum ((⟨L, a, b, hosts⟩ : Prob).sec nums[j].1) nums[j].2.1 nums[j].2.2 := by
  simp [Prob.sec, furtherFams, List.getD_eq_getElem?_getD, hj]

/-- **The further families satisfy the conditions on the mass shell**, if the hosts do. -/
theorem shell_further {L : ℕ} {a b c D : ℤ} {hosts : List Sec}
    {nums : List (ℕ × List ℤ × List ℤ)}
    (h : ∀ k < hosts.length, (⟨L, a, b, hosts⟩ : Prob).Shell k c D)
    (hh : ∀ S ∈ hosts, S.N ≤ S.vars.length) (hn : ∀ x ∈ nums, x.1 < hosts.length) {j : ℕ}
    (hj : j < nums.length) :
    (⟨L, a, b, hosts ++ furtherFams hosts nums⟩ : Prob).Shell (hosts.length + j) c D := by
  have hk := hn _ (List.getElem_mem hj)
  have hS : ((⟨L, a, b, hosts⟩ : Prob).sec nums[j].1).N ≤
      ((⟨L, a, b, hosts⟩ : Prob).sec nums[j].1).vars.length := by
    refine hh _ ?_
    rw [Prob.sec, List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  refine shell_of_lines (h _ hk) (by rw [sec_further hj]; rfl) fun i hi => ?_
  rw [sec_further hj, replaceNum_var _ _ hS hi]

end QED.FourLoop.Ends

end
