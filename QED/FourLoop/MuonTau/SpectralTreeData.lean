module

public import QED.FourLoop.MuonTau.SpectralTreePart0
public import QED.FourLoop.MuonTau.SpectralTreePart1
public import QED.FourLoop.MuonTau.SpectralTreePart2
public import QED.FourLoop.MuonTau.SpectralTreePart3
public import QED.FourLoop.MuonTau.SpectralTreePart4
public import QED.FourLoop.MuonTau.SpectralTreePart5
public import QED.FourLoop.MuonTau.SpectralTreePart6
public import QED.FourLoop.MuonTau.SpectralTreePart7
public import QED.FourLoop.MuonTau.SpectralTreePart8
public import QED.FourLoop.MuonTau.SpectralTreePart9
public import QED.FourLoop.MuonTau.SpectralTreePart10
public import QED.FourLoop.MuonTau.SpectralTreePart11
public import QED.FourLoop.MuonTau.SpectralTreePart12
public import QED.FourLoop.MuonTau.SpectralTreePart13
public import QED.FourLoop.MuonTau.SpectralTreePart14
public import QED.FourLoop.MuonTau.SpectralTreePart15
public import QED.FourLoop.MuonTau.SpectralTreePart16
public import QED.FourLoop.MuonTau.SpectralTreePart17
public import QED.FourLoop.MuonTau.SpectralTreePart18
public import QED.FourLoop.MuonTau.SpectralTreePart19
public import QED.FourLoop.MuonTau.SpectralTreePart20
public import QED.FourLoop.MuonTau.SpectralTreePart21
public import QED.FourLoop.MuonTau.SpectralTreePart22
public import QED.FourLoop.MuonTau.SpectralTreePart23
public import QED.FourLoop.MuonTau.SpectralTreePart24
public import QED.FourLoop.MuonTau.SpectralTreePart25
public import QED.FourLoop.MuonTau.SpectralTreePart26
public import QED.FourLoop.MuonTau.SpectralTreePart27
public import QED.FourLoop.MuonTau.SpectralTreePart28
public import QED.FourLoop.MuonTau.SpectralTreePart29
public import QED.FourLoop.MuonTau.SpectralTreePart30
public import QED.FourLoop.MuonTau.SpectralTreePart31
public import QED.FourLoop.MuonTau.SpectralTreePart32
public import QED.FourLoop.MuonTau.SpectralTreePart33
public import QED.FourLoop.MuonTau.SpectralTreePart34
public import QED.FourLoop.MuonTau.SpectralTreePart35
public import QED.FourLoop.MuonTau.SpectralTreePart36
public import QED.FourLoop.MuonTau.SpectralTreePart37
public import QED.FourLoop.MuonTau.SpectralTreePart38
public import QED.FourLoop.MuonTau.SpectralTreePart39
public import QED.FourLoop.MuonTau.SpectralTreePart40
public import QED.FourLoop.MuonTau.SpectralTreePart41
public import QED.FourLoop.MuonTau.SpectralTreePart42
public import QED.FourLoop.MuonTau.SpectralTreePart43
public import QED.FourLoop.MuonTau.SpectralTreePart44
public import QED.FourLoop.MuonTau.SpectralTreePart45
public import QED.FourLoop.MuonTau.SpectralTreePart46
public import QED.FourLoop.MuonTau.SpectralTreePart47
public import QED.FourLoop.MuonTau.SpectralTreePart48
public import QED.FourLoop.MuonTau.SpectralTreePart49
public import QED.FourLoop.MuonTau.SpectralTreePart50
public import QED.FourLoop.MuonTau.SpectralTreePart51
public import QED.FourLoop.MuonTau.SpectralTreePart52
public import QED.FourLoop.MuonTau.SpectralTreePart53
public import QED.FourLoop.MuonTau.SpectralTreePart54
public import QED.FourLoop.MuonTau.SpectralTreePart55
public import QED.FourLoop.MuonTau.SpectralTreePart56
public import QED.FourLoop.MuonTau.SpectralTreePart57
public import QED.FourLoop.MuonTau.SpectralTreePart58
public import QED.FourLoop.MuonTau.SpectralTreePart59
public import QED.FourLoop.MuonTau.SpectralTreePart60
public import QED.FourLoop.MuonTau.SpectralTreePart61
public import QED.FourLoop.MuonTau.SpectralTreePart62
public import QED.FourLoop.MuonTau.SpectralTreePart63

/-! The complete checked spectral table and its packed evaluation. -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- The complete spectral table. -/
def spectralTree : SpectralTree :=
SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart0) (spectralTreePart1)) (SpectralTree.branch (spectralTreePart2) (spectralTreePart3))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart4) (spectralTreePart5)) (SpectralTree.branch (spectralTreePart6) (spectralTreePart7)))) (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart8) (spectralTreePart9)) (SpectralTree.branch (spectralTreePart10) (spectralTreePart11))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart12) (spectralTreePart13)) (SpectralTree.branch (spectralTreePart14) (spectralTreePart15))))) (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart16) (spectralTreePart17)) (SpectralTree.branch (spectralTreePart18) (spectralTreePart19))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart20) (spectralTreePart21)) (SpectralTree.branch (spectralTreePart22) (spectralTreePart23)))) (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart24) (spectralTreePart25)) (SpectralTree.branch (spectralTreePart26) (spectralTreePart27))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart28) (spectralTreePart29)) (SpectralTree.branch (spectralTreePart30) (spectralTreePart31)))))) (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart32) (spectralTreePart33)) (SpectralTree.branch (spectralTreePart34) (spectralTreePart35))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart36) (spectralTreePart37)) (SpectralTree.branch (spectralTreePart38) (spectralTreePart39)))) (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart40) (spectralTreePart41)) (SpectralTree.branch (spectralTreePart42) (spectralTreePart43))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart44) (spectralTreePart45)) (SpectralTree.branch (spectralTreePart46) (spectralTreePart47))))) (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart48) (spectralTreePart49)) (SpectralTree.branch (spectralTreePart50) (spectralTreePart51))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart52) (spectralTreePart53)) (SpectralTree.branch (spectralTreePart54) (spectralTreePart55)))) (SpectralTree.branch (SpectralTree.branch (SpectralTree.branch (spectralTreePart56) (spectralTreePart57)) (SpectralTree.branch (spectralTreePart58) (spectralTreePart59))) (SpectralTree.branch (SpectralTree.branch (spectralTreePart60) (spectralTreePart61)) (SpectralTree.branch (spectralTreePart62) (spectralTreePart63))))))

/-- Every spectral input has the required absolute error. -/
theorem spectralTree_check : spectralTree.check = true := by
  simp only [spectralTree, SpectralTree.check, spectralTreePart0_check, spectralTreePart1_check, spectralTreePart2_check, spectralTreePart3_check, spectralTreePart4_check, spectralTreePart5_check, spectralTreePart6_check, spectralTreePart7_check, spectralTreePart8_check, spectralTreePart9_check, spectralTreePart10_check, spectralTreePart11_check, spectralTreePart12_check, spectralTreePart13_check, spectralTreePart14_check, spectralTreePart15_check, spectralTreePart16_check, spectralTreePart17_check, spectralTreePart18_check, spectralTreePart19_check, spectralTreePart20_check, spectralTreePart21_check, spectralTreePart22_check, spectralTreePart23_check, spectralTreePart24_check, spectralTreePart25_check, spectralTreePart26_check, spectralTreePart27_check, spectralTreePart28_check, spectralTreePart29_check, spectralTreePart30_check, spectralTreePart31_check, spectralTreePart32_check, spectralTreePart33_check, spectralTreePart34_check, spectralTreePart35_check, spectralTreePart36_check, spectralTreePart37_check, spectralTreePart38_check, spectralTreePart39_check, spectralTreePart40_check, spectralTreePart41_check, spectralTreePart42_check, spectralTreePart43_check, spectralTreePart44_check, spectralTreePart45_check, spectralTreePart46_check, spectralTreePart47_check, spectralTreePart48_check, spectralTreePart49_check, spectralTreePart50_check, spectralTreePart51_check, spectralTreePart52_check, spectralTreePart53_check, spectralTreePart54_check, spectralTreePart55_check, spectralTreePart56_check, spectralTreePart57_check, spectralTreePart58_check, spectralTreePart59_check, spectralTreePart60_check, spectralTreePart61_check, spectralTreePart62_check, spectralTreePart63_check, Bool.and_self]

/-- The emitted balanced tree evaluates the same packed integer expression. -/
theorem spectralTree_packed (u : ℕ) : spectralTree.packed u = packedSum u := by rfl

/-- The table fits in the two separate lanes. -/
theorem spectralTree_valid : spectralTree.Valid := SpectralTree.validCheck_sound (by decide +kernel)

/-- The complete node count keeps the first lane below the second. -/
theorem spectralTree_no_carry : spectralTree.size * (packedScale * packedScale) < packedLane := by decide +kernel

end QED.FourLoop.MuonTau
end
