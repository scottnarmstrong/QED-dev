module

public import QED.FourLoop.MuonTau.PhotonNodes0
public import QED.FourLoop.MuonTau.PhotonNodes1
public import QED.FourLoop.MuonTau.PhotonNodes2
public import QED.FourLoop.MuonTau.PhotonNodes3
public import QED.FourLoop.MuonTau.PhotonNodes4
public import QED.FourLoop.MuonTau.PhotonNodes5
public import QED.FourLoop.MuonTau.PhotonNodes6
public import QED.FourLoop.MuonTau.PhotonNodes7
public import QED.FourLoop.MuonTau.PhotonNodes8
public import QED.FourLoop.MuonTau.PhotonNodes9
public import QED.FourLoop.MuonTau.PhotonNodes10
public import QED.FourLoop.MuonTau.PhotonNodes11
public import QED.FourLoop.MuonTau.PhotonNodes12
public import QED.FourLoop.MuonTau.PhotonNodes13
public import QED.FourLoop.MuonTau.PhotonNodes14
public import QED.FourLoop.MuonTau.PhotonNodes15
public import QED.FourLoop.MuonTau.PhotonNodes16
public import QED.FourLoop.MuonTau.PhotonNodes17
public import QED.FourLoop.MuonTau.PhotonNodes18
public import QED.FourLoop.MuonTau.PhotonNodes19
public import QED.FourLoop.MuonTau.PhotonNodes20
public import QED.FourLoop.MuonTau.PhotonNodes21
public import QED.FourLoop.MuonTau.PhotonNodes22
public import QED.FourLoop.MuonTau.PhotonNodes23
public import QED.FourLoop.MuonTau.PhotonNodes24
public import QED.FourLoop.MuonTau.PhotonNodes25
public import QED.FourLoop.MuonTau.PhotonNodes26
public import QED.FourLoop.MuonTau.PhotonNodes27
public import QED.FourLoop.MuonTau.PhotonNodes28
public import QED.FourLoop.MuonTau.PhotonNodes29
public import QED.FourLoop.MuonTau.PhotonNodes30
public import QED.FourLoop.MuonTau.PhotonNodes31
public import QED.FourLoop.MuonTau.PhotonNodes32
public import QED.FourLoop.MuonTau.PhotonNodes33
public import QED.FourLoop.MuonTau.PhotonNodes34
public import QED.FourLoop.MuonTau.PhotonNodes35
public import QED.FourLoop.MuonTau.PhotonNodes36
public import QED.FourLoop.MuonTau.PhotonNodes37
public import QED.FourLoop.MuonTau.PhotonNodes38
public import QED.FourLoop.MuonTau.PhotonNodes39
public import QED.FourLoop.MuonTau.PhotonNodes40
public import QED.FourLoop.MuonTau.PhotonNodes41
public import QED.FourLoop.MuonTau.PhotonNodes42
public import QED.FourLoop.MuonTau.PhotonNodes43

/-! Rational comparisons for the complete finite projected sums at both corners. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- Candidate node blocks at the low corner. -/
def photonBlocksLow : List (List (PhotonNode NodeInterval)) := [
  photonNodesLow0,
  photonNodesLow1,
  photonNodesLow2,
  photonNodesLow3,
  photonNodesLow4,
  photonNodesLow5,
  photonNodesLow6,
  photonNodesLow7,
  photonNodesLow8,
  photonNodesLow9,
  photonNodesLow10,
  photonNodesLow11,
  photonNodesLow12,
  photonNodesLow13,
  photonNodesLow14,
  photonNodesLow15,
  photonNodesLow16,
  photonNodesLow17,
  photonNodesLow18,
  photonNodesLow19,
  photonNodesLow20,
  photonNodesLow21,
  photonNodesLow22,
  photonNodesLow23,
  photonNodesLow24,
  photonNodesLow25,
  photonNodesLow26,
  photonNodesLow27,
  photonNodesLow28,
  photonNodesLow29,
  photonNodesLow30,
  photonNodesLow31,
  photonNodesLow32,
  photonNodesLow33,
  photonNodesLow34,
  photonNodesLow35,
  photonNodesLow36,
  photonNodesLow37,
  photonNodesLow38,
  photonNodesLow39,
  photonNodesLow40,
  photonNodesLow41,
  photonNodesLow42,
  photonNodesLow43]

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIaMuonLow :
    (sumBlocks .IaMuon photonBlocksLow).geRat (2264474348260003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IaMuon photonBlocksLow).leRat (2264474553959997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIaTauLow :
    (sumBlocks .IaTau photonBlocksLow).geRat (8023214560003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IaTau photonBlocksLow).leRat (8025335099997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIaMixedLow :
    (sumBlocks .IaMixed photonBlocksLow).geRat (11993429403 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IaMixed photonBlocksLow).leRat (11996580097 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIbMuonLow :
    (sumBlocks .IbMuon photonBlocksLow).geRat (17041531822070003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IbMuon photonBlocksLow).leRat (17041533371789997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIbTauLow :
    (sumBlocks .IbTau photonBlocksLow).geRat (60282221810003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IbTau photonBlocksLow).leRat (60298154619997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIbMixedLow :
    (sumBlocks .IbMixed photonBlocksLow).geRat (14097218003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IbMixed photonBlocksLow).leRat (14100935597 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIIaMuonLow :
    (sumBlocks .IIaMuon photonBlocksLow).geRat (-864505196084099997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIaMuon photonBlocksLow).leRat (-864505124315200003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIIaTauLow :
    (sumBlocks .IIaTau photonBlocksLow).geRat (-4567151128999997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIaTau photonBlocksLow).leRat (-4566015000000003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIIcMuonLow :
    (sumBlocks .IIcMuon photonBlocksLow).geRat (-951012506937199997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIcMuon photonBlocksLow).leRat (-951012434390700003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIIcTauLow :
    (sumBlocks .IIcTau photonBlocksLow).geRat (-7177570543999997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIcTau photonBlocksLow).leRat (-7175887542000003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the low corner, with room for the outer error. -/
theorem finiteIIcMixedLow :
    (sumBlocks .IIcMixed photonBlocksLow).geRat (-1188488060999997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIcMixed photonBlocksLow).leRat (-1188255378000003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Candidate node blocks at the high corner. -/
def photonBlocksHigh : List (List (PhotonNode NodeInterval)) := [
  photonNodesHigh0,
  photonNodesHigh1,
  photonNodesHigh2,
  photonNodesHigh3,
  photonNodesHigh4,
  photonNodesHigh5,
  photonNodesHigh6,
  photonNodesHigh7,
  photonNodesHigh8,
  photonNodesHigh9,
  photonNodesHigh10,
  photonNodesHigh11,
  photonNodesHigh12,
  photonNodesHigh13,
  photonNodesHigh14,
  photonNodesHigh15,
  photonNodesHigh16,
  photonNodesHigh17,
  photonNodesHigh18,
  photonNodesHigh19,
  photonNodesHigh20,
  photonNodesHigh21,
  photonNodesHigh22,
  photonNodesHigh23,
  photonNodesHigh24,
  photonNodesHigh25,
  photonNodesHigh26,
  photonNodesHigh27,
  photonNodesHigh28,
  photonNodesHigh29,
  photonNodesHigh30,
  photonNodesHigh31,
  photonNodesHigh32,
  photonNodesHigh33,
  photonNodesHigh34,
  photonNodesHigh35,
  photonNodesHigh36,
  photonNodesHigh37,
  photonNodesHigh38,
  photonNodesHigh39,
  photonNodesHigh40,
  photonNodesHigh41,
  photonNodesHigh42,
  photonNodesHigh43]

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIaMuonHigh :
    (sumBlocks .IaMuon photonBlocksHigh).geRat (2264474348260003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IaMuon photonBlocksHigh).leRat (2264474553959997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIaTauHigh :
    (sumBlocks .IaTau photonBlocksHigh).geRat (8023214560003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IaTau photonBlocksHigh).leRat (8025335099997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIaMixedHigh :
    (sumBlocks .IaMixed photonBlocksHigh).geRat (11993429403 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IaMixed photonBlocksHigh).leRat (11996580097 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIbMuonHigh :
    (sumBlocks .IbMuon photonBlocksHigh).geRat (17041531822070003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IbMuon photonBlocksHigh).leRat (17041533371789997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIbTauHigh :
    (sumBlocks .IbTau photonBlocksHigh).geRat (60282221810003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IbTau photonBlocksHigh).leRat (60298154619997 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIbMixedHigh :
    (sumBlocks .IbMixed photonBlocksHigh).geRat (14097218003 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IbMixed photonBlocksHigh).leRat (14100935597 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIIaMuonHigh :
    (sumBlocks .IIaMuon photonBlocksHigh).geRat (-864505196084099997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIaMuon photonBlocksHigh).leRat (-864505124315200003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIIaTauHigh :
    (sumBlocks .IIaTau photonBlocksHigh).geRat (-4567151128999997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIaTau photonBlocksHigh).leRat (-4566015000000003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIIcMuonHigh :
    (sumBlocks .IIcMuon photonBlocksHigh).geRat (-951012506937199997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIcMuon photonBlocksHigh).leRat (-951012434390700003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIIcTauHigh :
    (sumBlocks .IIcTau photonBlocksHigh).geRat (-7177570543999997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIcTau photonBlocksHigh).leRat (-7175887542000003 / 10000000000000000000000 : ℚ) = true := by decide +kernel

/-- Finite projected sum at the high corner, with room for the outer error. -/
theorem finiteIIcMixedHigh :
    (sumBlocks .IIcMixed photonBlocksHigh).geRat (-1188488060999997 / 10000000000000000000000 : ℚ) = true ∧
    (sumBlocks .IIcMixed photonBlocksHigh).leRat (-1188255378000003 / 10000000000000000000000 : ℚ) = true := by decide +kernel


end QED.FourLoop.MuonTau
end
