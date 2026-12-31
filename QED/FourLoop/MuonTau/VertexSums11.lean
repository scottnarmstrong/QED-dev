module

public import QED.FourLoop.MuonTau.VertexData11
public import QED.FourLoop.MuonTau.VertexBlocks

/-! Checked projected sums on consecutive vertex nodes. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Verified real-function inputs at every node of this block. -/
theorem vertexData11_valid : vertexValidList vertexData11 := ⟨vertexNode11_0_valid, vertexNode11_1_valid, vertexNode11_2_valid, vertexNode11_3_valid, vertexNode11_4_valid, vertexNode11_5_valid, vertexNode11_6_valid, vertexNode11_7_valid, vertexNode11_8_valid, vertexNode11_9_valid, vertexNode11_10_valid, vertexNode11_11_valid, vertexNode11_12_valid, vertexNode11_13_valid, vertexNode11_14_valid, vertexNode11_15_valid, vertexNode11_16_valid, vertexNode11_17_valid, vertexNode11_18_valid, vertexNode11_19_valid, vertexNode11_20_valid, vertexNode11_21_valid, vertexNode11_22_valid, vertexNode11_23_valid, vertexNode11_24_valid, vertexNode11_25_valid, vertexNode11_26_valid, vertexNode11_27_valid, vertexNode11_28_valid, vertexNode11_29_valid, vertexNode11_30_valid, vertexNode11_31_valid, trivial⟩

/-- Consecutive outer indices. -/
theorem vertexData11_indices : vertexData11.map (fun d => d.d.j) = (List.range vertexData11.length).map (fun n : ℕ => (-286:ℤ)+n) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_false_aMu : vertexBlock false .aMu vertexData11 = (⟨9464699011859685167204938142610476435836184040973249395469280828986186926556686760925798215416645944770201351312688199, 9464699011859685167206508820953810418711256715713496189478010670428921271774021111683794747896901060968816506279489712, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_false_aTau : vertexBlock false .aTau vertexData11 = (⟨33461834090331629236146201617186061233942686596731244978552100766840992047414462126468784855162002890673392216657046, 33461834090331629236151754649360466512121317338741547205356261898050776849754182898140418561319928910526561968139499, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_false_cMu : vertexBlock false .cMu vertexData11 = (⟨1590503496641505757973997097184729375240191405484879910808666075228352423348646749334757424447372, 1590503496641505757976001131590497672495242031714347947749592367315059147361281671287546416161849, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_false_cTau : vertexBlock false .cTau vertexData11 = (⟨5623057198285454469930228722773164359820520696256387880643580606343977407041033222302852058489, 5623057198285454469937313774843004032452644769009621614070569425729892871712519001810733824169, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_false_cMixed : vertexBlock false .cMixed vertexData11 = (⟨131523883001603715725571781743748159863256501956084578432363319568217854255989920446586355, 131523883001603715725737501836330180545070952300484836161977757126255654464538291173962237, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_true_aMu : vertexBlock true .aMu vertexData11 = (⟨9464699872939531004872648883926555584658562890080710288300667804755364673348251755684047328663998388984089700199708414, 9464699872939531004874219562412786818047769494184683396492793643613768683391603152396614621907662663551260314786806415, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_true_aTau : vertexBlock true .aTau vertexData11 = (⟨33470678207570770493301302505061280397043641875303617383889877165651619454801987653589760454962986387248221678793249, 33470678207570770493306857004927727019542118558848133584191236256595019538118440112424286628356920609959146186564451, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_true_cMu : vertexBlock true .cMu vertexData11 = (⟨1590503641344102296355003534332039696738325110913738456413151492763504237322321856126892884202781, 1590503641344102296357007568920133265631735805254320513920072109196069265411508868328196395142708, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_true_cTau : vertexBlock true .cTau vertexData11 = (⟨5624543398325373322957024820508468133241777805324415781443722728296863634532548739776670902384, 5624543398325373322964111745190358103628715644328371362609474766731830034372174181292934895290, true⟩ : GridInterval) := by decide +kernel

/-- Exact interval sum on this block. -/
theorem vertexData11_true_cMixed : vertexBlock true .cMixed vertexData11 = (⟨131558657340059035512343110856775199861137729058285389026626437327382793562688757577479493, 131558657340059035512508874765023674245883511338152457028627490317620148884424606084939069, true⟩ : GridInterval) := by decide +kernel


end QED.FourLoop.MuonTau
end
