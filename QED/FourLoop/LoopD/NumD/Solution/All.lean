/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.System
public import QED.FourLoop.LoopD.NumD.Solution.Combinations
public import QED.FourLoop.LoopD.NumD.Solution.DerLimits0
public import QED.FourLoop.LoopD.NumD.Solution.DerLimits1
public import QED.FourLoop.LoopD.NumD.Solution.DerLimits2
public import QED.FourLoop.LoopD.NumD.Solution.DerLimits3
public import QED.FourLoop.LoopD.NumD.Solution.DerOk0
public import QED.FourLoop.LoopD.NumD.Solution.DerOk1
public import QED.FourLoop.LoopD.NumD.Solution.DerOk2
public import QED.FourLoop.LoopD.NumD.Solution.DerOk3
public import QED.FourLoop.LoopD.NumD.Solution.DerOk4
public import QED.FourLoop.LoopD.NumD.Solution.DerOk5
public import QED.FourLoop.LoopD.NumD.Solution.DerOk6
public import QED.FourLoop.LoopD.NumD.Solution.DerOk7

/-!
# The equations of all functions at `d = 4`
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB

/-- **The points that are left out**: those of the solution, and the zeros of the factors of the
equations. -/
noncomputable def points : Finset ℝ := by
  classical
  exact ((S.sys T.col T.rel).zeros ∪
    (Finset.range 309).biUnion fun i => (listPoly (D.eq i).g).roots.toFinset) ∪
      ((listPoly (P.eq 0).g).roots.toFinset ∪
        ((listPoly E.q0.g).roots.toFinset ∪ (listPoly E.q1.g).roots.toFinset))

variable {bad : Finset ℝ}

theorem zeros_subset (hb : points ⊆ bad) : (S.sys T.col T.rel).zeros ⊆ bad := by
  classical
  exact (Finset.subset_union_left.trans Finset.subset_union_left).trans hb

theorem factor_subset (hb : points ⊆ bad) (i : ℕ) (hi : i < 309) :
    (listPoly (D.eq i).g).roots.toFinset ⊆ bad := by
  classical
  refine subset_trans ?_ ((Finset.subset_union_right.trans Finset.subset_union_left).trans hb)
  exact fun x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hx⟩

theorem factorP_subset (hb : points ⊆ bad) : (listPoly (P.eq 0).g).roots.toFinset ⊆ bad := by
  classical
  exact (Finset.subset_union_left.trans Finset.subset_union_right).trans hb

theorem factor0_subset (hb : points ⊆ bad) : (listPoly E.q0.g).roots.toFinset ⊆ bad := by
  classical
  exact ((Finset.subset_union_left.trans Finset.subset_union_right).trans
    Finset.subset_union_right).trans hb

theorem factor1_subset (hb : points ⊆ bad) : (listPoly E.q1.g).roots.toFinset ⊆ bad := by
  classical
  exact ((Finset.subset_union_right.trans Finset.subset_union_right).trans
    Finset.subset_union_right).trans hb

theorem der_limits : ∀ i < 309, ((D.rel i).form D.col).Vanishes bad W := by
  refine Range.all ?_
  refine GroupData.range_cons D.lim0 ?_
  refine GroupData.range_cons D.lim1 ?_
  refine GroupData.range_cons D.lim2 ?_
  refine GroupData.range_cons D.lim3 ?_
  refine GroupData.range_cons D.lim4 ?_
  refine GroupData.range_cons D.lim5 ?_
  refine GroupData.range_cons D.lim6 ?_
  refine GroupData.range_cons D.lim7 ?_
  refine GroupData.range_cons D.lim8 ?_
  refine GroupData.range_cons D.lim9 ?_
  refine GroupData.range_cons D.lim10 ?_
  refine GroupData.range_cons D.lim11 ?_
  refine GroupData.range_cons D.lim12 ?_
  refine GroupData.range_cons D.lim13 ?_
  refine GroupData.range_cons D.lim14 ?_
  refine GroupData.range_cons D.lim15 ?_
  refine GroupData.range_cons D.lim16 ?_
  refine GroupData.range_cons D.lim17 ?_
  refine GroupData.range_cons D.lim18 ?_
  refine GroupData.range_cons D.lim19 ?_
  refine GroupData.range_cons D.lim20 ?_
  refine GroupData.range_cons D.lim21 ?_
  refine GroupData.range_cons D.lim22 ?_
  refine GroupData.range_cons D.lim23 ?_
  refine GroupData.range_cons D.lim24 ?_
  refine GroupData.range_cons D.lim25 ?_
  refine GroupData.range_cons D.lim26 ?_
  refine GroupData.range_cons D.lim27 ?_
  refine GroupData.range_cons D.lim28 ?_
  refine GroupData.range_cons D.lim29 ?_
  refine GroupData.range_cons D.lim30 ?_
  refine GroupData.range_cons D.lim31 ?_
  refine GroupData.range_cons D.lim32 ?_
  refine GroupData.range_cons D.lim33 ?_
  refine GroupData.range_cons D.lim34 ?_
  refine GroupData.range_cons D.lim35 ?_
  refine GroupData.range_cons D.lim36 ?_
  refine GroupData.range_cons D.lim37 ?_
  refine GroupData.range_cons D.lim38 ?_
  refine GroupData.range_cons D.lim39 ?_
  refine GroupData.range_cons D.lim40 ?_
  refine GroupData.range_cons D.lim41 ?_
  refine GroupData.range_cons D.lim42 ?_
  refine GroupData.range_cons D.lim43 ?_
  refine GroupData.range_cons D.lim44 ?_
  refine GroupData.range_cons D.lim45 ?_
  refine GroupData.range_cons D.lim46 ?_
  refine GroupData.range_cons D.lim47 ?_
  refine GroupData.range_cons D.lim48 ?_
  refine GroupData.range_cons D.lim49 ?_
  refine GroupData.range_cons D.lim50 ?_
  refine GroupData.range_cons D.lim51 ?_
  refine GroupData.range_cons D.lim52 ?_
  refine GroupData.range_cons D.lim53 ?_
  refine GroupData.range_cons D.lim54 ?_
  refine GroupData.range_cons D.lim55 ?_
  refine GroupData.range_cons D.lim56 ?_
  refine GroupData.range_cons D.lim57 ?_
  refine GroupData.range_cons D.lim58 ?_
  refine GroupData.range_cons D.lim59 ?_
  refine GroupData.range_cons D.lim60 ?_
  refine GroupData.range_cons D.lim61 ?_
  refine GroupData.range_cons D.lim62 ?_
  refine GroupData.range_cons D.lim63 ?_
  refine GroupData.range_cons D.lim64 ?_
  refine GroupData.range_cons D.lim65 ?_
  refine GroupData.range_cons D.lim66 ?_
  refine GroupData.range_cons D.lim67 ?_
  refine GroupData.range_cons D.lim68 ?_
  refine GroupData.range_cons D.lim69 ?_
  refine GroupData.range_cons D.lim70 ?_
  refine GroupData.range_cons D.lim71 ?_
  refine GroupData.range_cons D.lim72 ?_
  refine GroupData.range_cons D.lim73 ?_
  refine GroupData.range_cons D.lim74 ?_
  refine GroupData.range_cons D.lim75 ?_
  refine GroupData.range_cons D.lim76 ?_
  refine GroupData.range_cons D.lim77 ?_
  refine GroupData.range_cons D.lim78 ?_
  refine GroupData.range_cons D.lim79 ?_
  refine GroupData.range_cons D.lim80 ?_
  refine GroupData.range_cons D.lim81 ?_
  refine GroupData.range_cons D.lim82 ?_
  refine GroupData.range_cons D.lim83 ?_
  refine GroupData.range_cons D.lim84 ?_
  refine GroupData.range_cons D.lim85 ?_
  refine GroupData.range_cons D.lim86 ?_
  refine GroupData.range_cons D.lim87 ?_
  refine GroupData.range_cons D.lim88 ?_
  refine GroupData.range_cons D.lim89 ?_
  refine GroupData.range_cons D.lim90 ?_
  refine GroupData.range_cons D.lim91 ?_
  refine GroupData.range_cons D.lim92 ?_
  refine GroupData.range_cons D.lim93 ?_
  refine GroupData.range_cons D.lim94 ?_
  refine GroupData.range_cons D.lim95 ?_
  refine GroupData.range_cons D.lim96 ?_
  refine GroupData.range_cons D.lim97 ?_
  refine GroupData.range_cons D.lim98 ?_
  refine GroupData.range_cons D.lim99 ?_
  refine GroupData.range_cons D.lim100 ?_
  refine GroupData.range_cons D.lim101 ?_
  refine GroupData.range_cons D.lim102 ?_
  refine GroupData.range_cons D.lim103 ?_
  refine GroupData.range_cons D.lim104 ?_
  refine GroupData.range_cons D.lim105 ?_
  refine GroupData.range_cons D.lim106 ?_
  refine GroupData.range_cons D.lim107 ?_
  refine GroupData.range_cons D.lim108 ?_
  refine GroupData.range_cons D.lim109 ?_
  refine GroupData.range_cons D.lim110 ?_
  refine GroupData.range_cons D.lim111 ?_
  refine GroupData.range_cons D.lim112 ?_
  refine GroupData.range_cons D.lim113 ?_
  refine GroupData.range_cons D.lim114 ?_
  refine GroupData.range_cons D.lim115 ?_
  refine GroupData.range_cons D.lim116 ?_
  refine GroupData.range_cons D.lim117 ?_
  refine GroupData.range_cons D.lim118 ?_
  refine GroupData.range_cons D.lim119 ?_
  refine GroupData.range_cons D.lim120 ?_
  refine GroupData.range_cons D.lim121 ?_
  refine GroupData.range_cons D.lim122 ?_
  refine GroupData.range_cons D.lim123 ?_
  refine GroupData.range_cons D.lim124 ?_
  refine GroupData.range_cons D.lim125 ?_
  refine GroupData.range_cons D.lim126 ?_
  refine GroupData.range_cons D.lim127 ?_
  refine GroupData.range_cons D.lim128 ?_
  refine GroupData.range_cons D.lim129 ?_
  refine GroupData.range_cons D.lim130 ?_
  refine GroupData.range_cons D.lim131 ?_
  refine GroupData.range_cons D.lim132 ?_
  refine GroupData.range_cons D.lim133 ?_
  refine GroupData.range_cons D.lim134 ?_
  refine GroupData.range_cons D.lim135 ?_
  refine GroupData.range_cons D.lim136 ?_
  refine GroupData.range_cons D.lim137 ?_
  refine GroupData.range_cons D.lim138 ?_
  refine GroupData.range_cons D.lim139 ?_
  refine GroupData.range_cons D.lim140 ?_
  refine GroupData.range_cons D.lim141 ?_
  refine GroupData.range_cons D.lim142 ?_
  refine GroupData.range_cons D.lim143 ?_
  refine GroupData.range_cons D.lim144 ?_
  refine GroupData.range_cons D.lim145 ?_
  refine GroupData.range_cons D.lim146 ?_
  refine GroupData.range_cons D.lim147 ?_
  refine GroupData.range_cons D.lim148 ?_
  refine GroupData.range_cons D.lim149 ?_
  refine GroupData.range_cons D.lim150 ?_
  refine GroupData.range_cons D.lim151 ?_
  refine GroupData.range_cons D.lim152 ?_
  refine GroupData.range_cons D.lim153 ?_
  refine GroupData.range_cons D.lim154 ?_
  refine GroupData.range_cons D.lim155 ?_
  refine GroupData.range_cons D.lim156 ?_
  refine GroupData.range_cons D.lim157 ?_
  refine GroupData.range_cons D.lim158 ?_
  refine GroupData.range_cons D.lim159 ?_
  refine GroupData.range_cons D.lim160 ?_
  refine GroupData.range_cons D.lim161 ?_
  refine GroupData.range_cons D.lim162 ?_
  refine GroupData.range_cons D.lim163 ?_
  refine GroupData.range_cons D.lim164 ?_
  refine GroupData.range_cons D.lim165 ?_
  refine GroupData.range_cons D.lim166 ?_
  refine GroupData.range_cons D.lim167 ?_
  refine GroupData.range_cons D.lim168 ?_
  refine GroupData.range_cons D.lim169 ?_
  refine GroupData.range_cons D.lim170 ?_
  refine GroupData.range_cons D.lim171 ?_
  refine GroupData.range_cons D.lim172 ?_
  refine GroupData.range_cons D.lim173 ?_
  refine GroupData.range_cons D.lim174 ?_
  refine GroupData.range_cons D.lim175 ?_
  refine GroupData.range_cons D.lim176 ?_
  refine GroupData.range_cons D.lim177 ?_
  refine GroupData.range_cons D.lim178 ?_
  refine GroupData.range_cons D.lim179 ?_
  refine GroupData.range_cons D.lim180 ?_
  refine GroupData.range_cons D.lim181 ?_
  refine GroupData.range_cons D.lim182 ?_
  refine GroupData.range_cons D.lim183 ?_
  refine GroupData.range_cons D.lim184 ?_
  refine GroupData.range_cons D.lim185 ?_
  refine GroupData.range_cons D.lim186 ?_
  refine GroupData.range_cons D.lim187 ?_
  refine GroupData.range_cons D.lim188 ?_
  refine GroupData.range_cons D.lim189 ?_
  refine GroupData.range_cons D.lim190 ?_
  refine GroupData.range_cons D.lim191 ?_
  refine GroupData.range_cons D.lim192 ?_
  refine GroupData.range_cons D.lim193 ?_
  refine GroupData.range_cons D.lim194 ?_
  refine GroupData.range_cons D.lim195 ?_
  refine GroupData.range_cons D.lim196 ?_
  refine GroupData.range_cons D.lim197 ?_
  refine GroupData.range_cons D.lim198 ?_
  refine GroupData.range_cons D.lim199 ?_
  refine GroupData.range_cons D.lim200 ?_
  refine GroupData.range_cons D.lim201 ?_
  refine GroupData.range_cons D.lim202 ?_
  refine GroupData.range_cons D.lim203 ?_
  refine GroupData.range_cons D.lim204 ?_
  refine GroupData.range_cons D.lim205 ?_
  refine GroupData.range_cons D.lim206 ?_
  refine GroupData.range_cons D.lim207 ?_
  refine GroupData.range_cons D.lim208 ?_
  refine GroupData.range_cons D.lim209 ?_
  refine GroupData.range_cons D.lim210 ?_
  refine GroupData.range_cons D.lim211 ?_
  refine GroupData.range_cons D.lim212 ?_
  refine GroupData.range_cons D.lim213 ?_
  refine GroupData.range_cons D.lim214 ?_
  refine GroupData.range_cons D.lim215 ?_
  refine GroupData.range_cons D.lim216 ?_
  refine GroupData.range_cons D.lim217 ?_
  refine GroupData.range_cons D.lim218 ?_
  refine GroupData.range_cons D.lim219 ?_
  refine GroupData.range_cons D.lim220 ?_
  refine GroupData.range_cons D.lim221 ?_
  refine GroupData.range_cons D.lim222 ?_
  refine GroupData.range_cons D.lim223 ?_
  refine GroupData.range_cons D.lim224 ?_
  refine GroupData.range_cons D.lim225 ?_
  refine GroupData.range_cons D.lim226 ?_
  refine GroupData.range_cons D.lim227 ?_
  refine GroupData.range_cons D.lim228 ?_
  refine GroupData.range_cons D.lim229 ?_
  refine GroupData.range_cons D.lim230 ?_
  refine GroupData.range_cons D.lim231 ?_
  refine GroupData.range_cons D.lim232 ?_
  refine GroupData.range_cons D.lim233 ?_
  refine GroupData.range_cons D.lim234 ?_
  refine GroupData.range_cons D.lim235 ?_
  refine GroupData.range_cons D.lim236 ?_
  refine GroupData.range_cons D.lim237 ?_
  refine GroupData.range_cons D.lim238 ?_
  refine GroupData.range_cons D.lim239 ?_
  refine GroupData.range_cons D.lim240 ?_
  refine GroupData.range_cons D.lim241 ?_
  refine GroupData.range_cons D.lim242 ?_
  refine GroupData.range_cons D.lim243 ?_
  refine GroupData.range_cons D.lim244 ?_
  refine GroupData.range_cons D.lim245 ?_
  refine GroupData.range_cons D.lim246 ?_
  refine GroupData.range_cons D.lim247 ?_
  refine GroupData.range_cons D.lim248 ?_
  refine GroupData.range_cons D.lim249 ?_
  refine GroupData.range_cons D.lim250 ?_
  refine GroupData.range_cons D.lim251 ?_
  refine GroupData.range_cons D.lim252 ?_
  refine GroupData.range_cons D.lim253 ?_
  refine GroupData.range_cons D.lim254 ?_
  refine GroupData.range_cons D.lim255 ?_
  refine GroupData.range_cons D.lim256 ?_
  refine GroupData.range_cons D.lim257 ?_
  refine GroupData.range_cons D.lim258 ?_
  refine GroupData.range_cons D.lim259 ?_
  refine GroupData.range_cons D.lim260 ?_
  refine GroupData.range_cons D.lim261 ?_
  refine GroupData.range_cons D.lim262 ?_
  refine GroupData.range_cons D.lim263 ?_
  refine GroupData.range_cons D.lim264 ?_
  refine GroupData.range_cons D.lim265 ?_
  refine GroupData.range_cons D.lim266 ?_
  refine GroupData.range_cons D.lim267 ?_
  refine GroupData.range_cons D.lim268 ?_
  refine GroupData.range_cons D.lim269 ?_
  refine GroupData.range_cons D.lim270 ?_
  refine GroupData.range_cons D.lim271 ?_
  refine GroupData.range_cons D.lim272 ?_
  refine GroupData.range_cons D.lim273 ?_
  refine GroupData.range_cons D.lim274 ?_
  refine GroupData.range_cons D.lim275 ?_
  refine GroupData.range_cons D.lim276 ?_
  refine GroupData.range_cons D.lim277 ?_
  refine GroupData.range_cons D.lim278 ?_
  refine GroupData.range_cons D.lim279 ?_
  refine GroupData.range_cons D.lim280 ?_
  refine GroupData.range_cons D.lim281 ?_
  refine GroupData.range_cons D.lim282 ?_
  refine GroupData.range_cons D.lim283 ?_
  refine GroupData.range_cons D.lim284 ?_
  refine GroupData.range_cons D.lim285 ?_
  refine GroupData.range_cons D.lim286 ?_
  refine GroupData.range_cons D.lim287 ?_
  refine GroupData.range_cons D.lim288 ?_
  refine GroupData.range_cons D.lim289 ?_
  refine GroupData.range_cons D.lim290 ?_
  refine GroupData.range_cons D.lim291 ?_
  refine GroupData.range_cons D.lim292 ?_
  refine GroupData.range_cons D.lim293 ?_
  refine GroupData.range_cons D.lim294 ?_
  refine GroupData.range_cons D.lim295 ?_
  refine GroupData.range_cons D.lim296 ?_
  refine GroupData.range_cons D.lim297 ?_
  refine GroupData.range_cons D.lim298 ?_
  refine GroupData.range_cons D.lim299 ?_
  refine GroupData.range_cons D.lim300 ?_
  refine GroupData.range_cons D.lim301 ?_
  refine GroupData.range_cons D.lim302 ?_
  refine GroupData.range_cons D.lim303 ?_
  refine GroupData.range_cons D.lim304 ?_
  refine GroupData.range_cons D.lim305 ?_
  refine GroupData.range_cons D.lim306 ?_
  refine GroupData.range_cons D.lim307 ?_
  refine GroupData.range_cons D.lim308 ?_
  exact GroupData.range_nil 309

/-- **The equations of the functions, and of the parts of the sum, tend to zero.** -/
theorem ders (hb : points ⊆ bad) : ∀ i < 309, (D.eq i).form.Vanishes bad W := by
  have h {G : Group} {a k c : ℕ} (hl : S.lamOk G = true) (hk : a + k ≤ 309)
      (ht : GroupData.rangeAll (fun i => S.derOk G D.col c (D.rel i) (D.eq i)) a k = true) :
      Range (fun i => (D.eq i).form.Vanishes bad W) a (a + k) :=
    GroupData.der_range fits entries solution_ok (zeros_subset hb) limits (factor_subset hb)
      der_limits hl hk ht
  refine Range.all ?_
  refine range_step (b := 16) (h DG0.lam_ok (by decide) DG0.ders) rfl ?_
  refine range_step (b := 32) (h DG1.lam_ok (by decide) DG1.ders) rfl ?_
  refine range_step (b := 48) (h DG2.lam_ok (by decide) DG2.ders) rfl ?_
  refine range_step (b := 64) (h DG3.lam_ok (by decide) DG3.ders) rfl ?_
  refine range_step (b := 80) (h DG4.lam_ok (by decide) DG4.ders) rfl ?_
  refine range_step (b := 96) (h DG5.lam_ok (by decide) DG5.ders) rfl ?_
  refine range_step (b := 112) (h DG6.lam_ok (by decide) DG6.ders) rfl ?_
  refine range_step (b := 128) (h DG7.lam_ok (by decide) DG7.ders) rfl ?_
  refine range_step (b := 144) (h DG8.lam_ok (by decide) DG8.ders) rfl ?_
  refine range_step (b := 160) (h DG9.lam_ok (by decide) DG9.ders) rfl ?_
  refine range_step (b := 176) (h DG10.lam_ok (by decide) DG10.ders) rfl ?_
  refine range_step (b := 192) (h DG11.lam_ok (by decide) DG11.ders) rfl ?_
  refine range_step (b := 208) (h DG12.lam_ok (by decide) DG12.ders) rfl ?_
  refine range_step (b := 224) (h DG13.lam_ok (by decide) DG13.ders) rfl ?_
  refine range_step (b := 240) (h DG14.lam_ok (by decide) DG14.ders) rfl ?_
  refine range_step (b := 256) (h DG15.lam_ok (by decide) DG15.ders) rfl ?_
  refine range_step (b := 272) (h DG16.lam_ok (by decide) DG16.ders) rfl ?_
  refine range_step (b := 288) (h DG17.lam_ok (by decide) DG17.ders) rfl ?_
  refine range_step (b := 304) (h DG18.lam_ok (by decide) DG18.ders) rfl ?_
  refine range_step (b := 309) (h DG19.lam_ok (by decide) DG19.ders) rfl ?_
  exact GroupData.range_nil 309

/-- The equation without a derivative, which the function `297` needs, tends to zero. -/
theorem derP (hb : points ⊆ bad) : (P.eq 0).form.Vanishes bad W :=
  GroupData.der_range (M := 1) fits entries solution_ok (zeros_subset hb) limits
    (fun i hi => Nat.lt_one_iff.1 hi ▸ factorP_subset hb)
    (fun i hi => Nat.lt_one_iff.1 hi ▸ P.lim) PG.lam_ok (by decide) PG.ders 0 le_rfl one_pos

/-- **The equation of the function `297`**, a combination of two. -/
theorem der297 (hb : points ⊆ bad) : E.q0.form.Vanishes bad W := by
  refine vanishes_of_comb (B := 96) (D := 40) (M := 1727)
    (c := [([0, 0, 1, -1], (D.eq 297).form), ([-1], (P.eq 0).form)])
    (by decide +kernel) (by decide +kernel) (factor0_subset hb) fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ders hb 297 (by decide)
  · exact derP hb

/-- **The equation of the sum**, a combination of the equations of its parts. -/
theorem der298 (hb : points ⊆ bad) : E.q1.form.Vanishes bad W := by
  refine vanishes_of_comb (B := 96) (D := 40) (M := 1727) (c := [
  ([0, 648, -1296, 0, 1296, -648], (D.eq 298).form),
  ([-8, 8, 8, -8], (D.eq 299).form),
  ([-8, 8, 8, -8], (D.eq 300).form),
  ([0, 648, -648, -648, 648], (D.eq 301).form),
  ([0, 2592, -2592, -2592, 2592], (D.eq 302).form),
  ([-6, 0, 6], (D.eq 303).form),
  ([-6, 0, 6], (D.eq 304).form),
  ([-648], (D.eq 305).form),
  ([54, 0, -54], (D.eq 306).form),
  ([-6, 6, 6, -6], (D.eq 307).form),
  ([5, -5, -5, 5], (D.eq 308).form)])
    (by decide +kernel) (by decide +kernel) (factor1_subset hb) fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ders hb 298 (by decide)
  · exact ders hb 299 (by decide)
  · exact ders hb 300 (by decide)
  · exact ders hb 301 (by decide)
  · exact ders hb 302 (by decide)
  · exact ders hb 303 (by decide)
  · exact ders hb 304 (by decide)
  · exact ders hb 305 (by decide)
  · exact ders hb 306 (by decide)
  · exact ders hb 307 (by decide)
  · exact ders hb 308 (by decide)

end QED.FourLoop.LoopD.NumD.Solution
