module

public import QED.FourLoop.MuonTau.VertexData8
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData8_valid : vertexValidList vertexData8 := ⟨vertexNode8_0_valid, vertexNode8_1_valid, vertexNode8_2_valid, vertexNode8_3_valid, vertexNode8_4_valid, vertexNode8_5_valid, vertexNode8_6_valid, vertexNode8_7_valid, vertexNode8_8_valid, vertexNode8_9_valid, vertexNode8_10_valid, vertexNode8_11_valid, vertexNode8_12_valid, vertexNode8_13_valid, vertexNode8_14_valid, vertexNode8_15_valid, vertexNode8_16_valid, vertexNode8_17_valid, vertexNode8_18_valid, vertexNode8_19_valid, vertexNode8_20_valid, vertexNode8_21_valid, vertexNode8_22_valid, vertexNode8_23_valid, vertexNode8_24_valid, vertexNode8_25_valid, vertexNode8_26_valid, vertexNode8_27_valid, vertexNode8_28_valid, vertexNode8_29_valid, vertexNode8_30_valid, vertexNode8_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData8_indices : vertexData8.map (fun d => d.d.j) = (List.range vertexData8.length).map (fun n : ℕ => (-382:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_false_aMu : vertexBlock false .aMu vertexData8 = (⟨40316947681245667157560729581249375406272768043240912968493835487714821160824584628579407738877960990010291, 40316947681245667157567420227884087492110330627769830652325641442074240813459099038115645675518799291172334, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_false_aTau : vertexBlock false .aTau vertexData8 = (⟨142537973225346892774597027603306983834245804384310530790501989399181640922560459055152216150113166780941, 142537973225346892774620681953790526767378449229384599554714479969105259789879194824025227402877401696251, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_false_cMu : vertexBlock false .cMu vertexData8 = (⟨178033893963473648912743635704957487820944993757928032424430106435397488119943, 178033893963473648912967958411351464618575192062227592523900316304112546118665, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_false_cTau : vertexBlock false .cTau vertexData8 = (⟨629420036550691897254159397513021592012763086346906925622977480883600191017, 629420036550691897254952466759075463803303826821420568272497645788758724259, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_false_cMixed : vertexBlock false .cMixed vertexData8 = (⟨14722199032832213767734747525913877687164637158566842980778661035228573, 14722199032832213767753297496695246276511994626931458184159879202843870, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_true_aMu : vertexBlock true .aMu vertexData8 = (⟨40316951349202889094731250506422083436010902238500682148530623770643076669148342683439120973304434865996307, 40316951349202889094737941153665497495947501608990013147307068521085639071114763887794828083338084761389846, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_true_aTau : vertexBlock true .aTau vertexData8 = (⟨142575646669750192419883867721240950439330721830093929466434082869149397030487553406015120413464202279557, 142575646669750192419907528323678535324921574764959012938465528002661222008858853653540950603490769104436, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_true_cMu : vertexBlock true .cMu vertexData8 = (⟨178033910160839315038088542470352122651920623364897333285137266437225572753015, 178033910160839315038312865197154780188868756251734148093932123327293758917356, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_true_cTau : vertexBlock true .cTau vertexData8 = (⟨629586395179185413854303341626217416388423052591250782877154232168704881456, 629586395179185413855096620484143190009879974567402537436787713227726636713, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData8_true_cMixed : vertexBlock true .cMixed vertexData8 = (⟨14726091517758073556895584120271660431210394255418275859473012805485093, 14726091517758073556914138995584035603892094380981636501470382580179879, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
