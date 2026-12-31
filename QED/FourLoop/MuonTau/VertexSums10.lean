module

public import QED.FourLoop.MuonTau.VertexData10
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData10_valid : vertexValidList vertexData10 := ⟨vertexNode10_0_valid, vertexNode10_1_valid, vertexNode10_2_valid, vertexNode10_3_valid, vertexNode10_4_valid, vertexNode10_5_valid, vertexNode10_6_valid, vertexNode10_7_valid, vertexNode10_8_valid, vertexNode10_9_valid, vertexNode10_10_valid, vertexNode10_11_valid, vertexNode10_12_valid, vertexNode10_13_valid, vertexNode10_14_valid, vertexNode10_15_valid, vertexNode10_16_valid, vertexNode10_17_valid, vertexNode10_18_valid, vertexNode10_19_valid, vertexNode10_20_valid, vertexNode10_21_valid, vertexNode10_22_valid, vertexNode10_23_valid, vertexNode10_24_valid, vertexNode10_25_valid, vertexNode10_26_valid, vertexNode10_27_valid, vertexNode10_28_valid, vertexNode10_29_valid, vertexNode10_30_valid, vertexNode10_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData10_indices : vertexData10.map (fun d => d.d.j) = (List.range vertexData10.length).map (fun n : ℕ => (-318:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_false_aMu : vertexBlock false .aMu vertexData10 = (⟨1534265149010138171766375569312430391877931202767852719882835692954975780167650218520319217772908319423396935217088, 1534265149010138171766630182484963684075997042667705065374076926799531207231875576303158884204259011575641275842982, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_false_aTau : vertexBlock false .aTau vertexData10 = (⟨5424295669880757910253200086017084515326825185423126293025099732347519762244875066946742267769349024907789479647, 5424295669880757910254100254498495946468809730965211461391230472687750990975028599884887269993709076123808034079, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_false_cMu : vertexBlock false .cMu vertexData10 = (⟨766520867733665391764194866243187256425621948360268843928134659145028644100178401702214011, 766520867733665391765160682536531674819245445404057243309154850063748543731557379151845097, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_false_cTau : vertexBlock false .cTau vertexData10 = (⟨2709953604029895886028882197187894329766497023612420470876558721136204080924057353042008, 2709953604029895886032296738728971998582895577118096455950051358150008835755358472791729, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_false_cMixed : vertexBlock false .cMixed vertexData10 = (⟨63386091975888257173025213603137866980282542708407980815657297731765441502960596414, 63386091975888257173105080079027486184320604973237860679452648887227018300117629815, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_true_aMu : vertexBlock true .aMu vertexData10 = (⟨1534265288594587326285545614166243457776551269344600477604506253658966469134982841475895800410635050205799650031819, 1534265288594587326285800227361940959536747558829459599319881267986477010234972660320028699655600718989960228144472, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_true_aTau : vertexBlock true .aTau vertexData10 = (⟨5425729336269596198794059635702162883876537024751726741336135085970657097251937488257840881686840868522534348905, 5425729336269596198794960042102259916377429668082249125327623787786079288157305186335316067228046226400817182097, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_true_cMu : vertexBlock true .cMu vertexData10 = (⟨766520937471053644054687724895623550485671056208845668550750684343733659627247450065693380, 766520937471053644055653541276837078077180574254591772511547557557028716588313084338135337, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_true_cTau : vertexBlock true .cTau vertexData10 = (⟨2710669857308577724753888176607272927697581287238188133125381418229746991414929906480153, 2710669857308577724757303620627481735630773348849342547334483025723034662329215275334514, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData10_true_cMixed : vertexBlock true .cMixed vertexData10 = (⟨63402850980910202056662783597215203744330852923036831923696838761586064030986463630, 63402850980910202056742671189451150598922298539410088426802899214435843316449346906, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
