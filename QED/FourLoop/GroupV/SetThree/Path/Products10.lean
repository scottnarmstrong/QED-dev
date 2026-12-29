/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits07
public import QED.FourLoop.GroupV.SetThree.Path.Limits08

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 619 to 795

The kernel checks for each row that its products with the 438 new columns have the limits of the
table `Limits`, by the test of `RowProducts`. The numbers in a theorem are the bits of a digit, the
number of powers of `z` for which there is room, and the largest power of `d - 4` in the
denominators of the columns.
-/

-- one theorem after the other: together they would need more than 14 GB
set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay RowFactors Columns

theorem products619 :
    checkProducts factors groups 432 92 4 ProductRows.row619 Limits.row619 = true := by
  decide +kernel

theorem products620 :
    checkProducts factors groups 432 94 4 ProductRows.row620 Limits.row620 = true := by
  decide +kernel

theorem products621 :
    checkProducts factors groups 432 91 4 ProductRows.row621 Limits.row621 = true := by
  decide +kernel

theorem products622 :
    checkProducts factors groups 432 94 4 ProductRows.row622 Limits.row622 = true := by
  decide +kernel

theorem products623 :
    checkProducts factors groups 432 92 4 ProductRows.row623 Limits.row623 = true := by
  decide +kernel

theorem products624 :
    checkProducts factors groups 432 93 4 ProductRows.row624 Limits.row624 = true := by
  decide +kernel

theorem products625 :
    checkProducts factors groups 432 94 4 ProductRows.row625 Limits.row625 = true := by
  decide +kernel

theorem products626 :
    checkProducts factors groups 432 95 4 ProductRows.row626 Limits.row626 = true := by
  decide +kernel

theorem products627 :
    checkProducts factors groups 432 95 4 ProductRows.row627 Limits.row627 = true := by
  decide +kernel

theorem products628 :
    checkProducts factors groups 432 103 4 ProductRows.row628 Limits.row628 = true := by
  decide +kernel

theorem products629 :
    checkProducts factors groups 432 99 4 ProductRows.row629 Limits.row629 = true := by
  decide +kernel

theorem products630 :
    checkProducts factors groups 432 103 4 ProductRows.row630 Limits.row630 = true := by
  decide +kernel

theorem products631 :
    checkProducts factors groups 432 99 4 ProductRows.row631 Limits.row631 = true := by
  decide +kernel

theorem products632 :
    checkProducts factors groups 432 96 4 ProductRows.row632 Limits.row632 = true := by
  decide +kernel

theorem products633 :
    checkProducts factors groups 432 97 4 ProductRows.row633 Limits.row633 = true := by
  decide +kernel

theorem products634 :
    checkProducts factors groups 432 100 4 ProductRows.row634 Limits.row634 = true := by
  decide +kernel

theorem products635 :
    checkProducts factors groups 432 102 4 ProductRows.row635 Limits.row635 = true := by
  decide +kernel

theorem products636 :
    checkProducts factors groups 432 91 4 ProductRows.row636 Limits.row636 = true := by
  decide +kernel

theorem products637 :
    checkProducts factors groups 432 93 4 ProductRows.row637 Limits.row637 = true := by
  decide +kernel

theorem products638 :
    checkProducts factors groups 432 95 4 ProductRows.row638 Limits.row638 = true := by
  decide +kernel

theorem products639 :
    checkProducts factors groups 432 95 4 ProductRows.row639 Limits.row639 = true := by
  decide +kernel

theorem products640 :
    checkProducts factors groups 432 100 4 ProductRows.row640 Limits.row640 = true := by
  decide +kernel

theorem products641 :
    checkProducts factors groups 432 99 4 ProductRows.row641 Limits.row641 = true := by
  decide +kernel

theorem products642 :
    checkProducts factors groups 432 91 4 ProductRows.row642 Limits.row642 = true := by
  decide +kernel

theorem products643 :
    checkProducts factors groups 432 100 4 ProductRows.row643 Limits.row643 = true := by
  decide +kernel

theorem products644 :
    checkProducts factors groups 432 97 4 ProductRows.row644 Limits.row644 = true := by
  decide +kernel

theorem products645 :
    checkProducts factors groups 432 93 4 ProductRows.row645 Limits.row645 = true := by
  decide +kernel

theorem products646 :
    checkProducts factors groups 432 88 4 ProductRows.row646 Limits.row646 = true := by
  decide +kernel

theorem products647 :
    checkProducts factors groups 432 86 4 ProductRows.row647 Limits.row647 = true := by
  decide +kernel

theorem products648 :
    checkProducts factors groups 432 91 4 ProductRows.row648 Limits.row648 = true := by
  decide +kernel

theorem products649 :
    checkProducts factors groups 432 92 4 ProductRows.row649 Limits.row649 = true := by
  decide +kernel

theorem products650 :
    checkProducts factors groups 432 87 4 ProductRows.row650 Limits.row650 = true := by
  decide +kernel

theorem products651 :
    checkProducts factors groups 432 98 4 ProductRows.row651 Limits.row651 = true := by
  decide +kernel

theorem products652 :
    checkProducts factors groups 432 98 4 ProductRows.row652 Limits.row652 = true := by
  decide +kernel

theorem products653 :
    checkProducts factors groups 432 93 4 ProductRows.row653 Limits.row653 = true := by
  decide +kernel

theorem products654 :
    checkProducts factors groups 432 88 4 ProductRows.row654 Limits.row654 = true := by
  decide +kernel

theorem products655 :
    checkProducts factors groups 432 91 4 ProductRows.row655 Limits.row655 = true := by
  decide +kernel

theorem products656 :
    checkProducts factors groups 432 88 4 ProductRows.row656 Limits.row656 = true := by
  decide +kernel

theorem products657 :
    checkProducts factors groups 432 89 4 ProductRows.row657 Limits.row657 = true := by
  decide +kernel

theorem products658 :
    checkProducts factors groups 432 91 4 ProductRows.row658 Limits.row658 = true := by
  decide +kernel

theorem products659 :
    checkProducts factors groups 432 90 4 ProductRows.row659 Limits.row659 = true := by
  decide +kernel

theorem products660 :
    checkProducts factors groups 432 91 4 ProductRows.row660 Limits.row660 = true := by
  decide +kernel

theorem products661 :
    checkProducts factors groups 432 90 4 ProductRows.row661 Limits.row661 = true := by
  decide +kernel

theorem products662 :
    checkProducts factors groups 432 92 4 ProductRows.row662 Limits.row662 = true := by
  decide +kernel

theorem products663 :
    checkProducts factors groups 432 89 4 ProductRows.row663 Limits.row663 = true := by
  decide +kernel

theorem products664 :
    checkProducts factors groups 432 86 4 ProductRows.row664 Limits.row664 = true := by
  decide +kernel

theorem products665 :
    checkProducts factors groups 432 87 4 ProductRows.row665 Limits.row665 = true := by
  decide +kernel

theorem products666 :
    checkProducts factors groups 432 89 4 ProductRows.row666 Limits.row666 = true := by
  decide +kernel

theorem products667 :
    checkProducts factors groups 432 82 4 ProductRows.row667 Limits.row667 = true := by
  decide +kernel

theorem products668 :
    checkProducts factors groups 432 90 4 ProductRows.row668 Limits.row668 = true := by
  decide +kernel

theorem products669 :
    checkProducts factors groups 432 93 4 ProductRows.row669 Limits.row669 = true := by
  decide +kernel

theorem products670 :
    checkProducts factors groups 432 92 4 ProductRows.row670 Limits.row670 = true := by
  decide +kernel

theorem products671 :
    checkProducts factors groups 432 87 4 ProductRows.row671 Limits.row671 = true := by
  decide +kernel

theorem products672 :
    checkProducts factors groups 432 93 4 ProductRows.row672 Limits.row672 = true := by
  decide +kernel

theorem products673 :
    checkProducts factors groups 432 90 4 ProductRows.row673 Limits.row673 = true := by
  decide +kernel

theorem products674 :
    checkProducts factors groups 432 92 4 ProductRows.row674 Limits.row674 = true := by
  decide +kernel

theorem products675 :
    checkProducts factors groups 432 99 4 ProductRows.row675 Limits.row675 = true := by
  decide +kernel

theorem products676 :
    checkProducts factors groups 432 96 4 ProductRows.row676 Limits.row676 = true := by
  decide +kernel

theorem products677 :
    checkProducts factors groups 432 100 4 ProductRows.row677 Limits.row677 = true := by
  decide +kernel

theorem products678 :
    checkProducts factors groups 432 96 4 ProductRows.row678 Limits.row678 = true := by
  decide +kernel

theorem products679 :
    checkProducts factors groups 432 84 4 ProductRows.row679 Limits.row679 = true := by
  decide +kernel

theorem products680 :
    checkProducts factors groups 432 89 4 ProductRows.row680 Limits.row680 = true := by
  decide +kernel

theorem products681 :
    checkProducts factors groups 432 92 4 ProductRows.row681 Limits.row681 = true := by
  decide +kernel

theorem products682 :
    checkProducts factors groups 432 87 4 ProductRows.row682 Limits.row682 = true := by
  decide +kernel

theorem products683 :
    checkProducts factors groups 432 90 4 ProductRows.row683 Limits.row683 = true := by
  decide +kernel

theorem products684 :
    checkProducts factors groups 432 96 4 ProductRows.row684 Limits.row684 = true := by
  decide +kernel

theorem products685 :
    checkProducts factors groups 432 91 4 ProductRows.row685 Limits.row685 = true := by
  decide +kernel

theorem products686 :
    checkProducts factors groups 432 91 4 ProductRows.row686 Limits.row686 = true := by
  decide +kernel

theorem products687 :
    checkProducts factors groups 432 94 4 ProductRows.row687 Limits.row687 = true := by
  decide +kernel

theorem products688 :
    checkProducts factors groups 432 94 4 ProductRows.row688 Limits.row688 = true := by
  decide +kernel

theorem products689 :
    checkProducts factors groups 432 88 4 ProductRows.row689 Limits.row689 = true := by
  decide +kernel

theorem products690 :
    checkProducts factors groups 432 90 4 ProductRows.row690 Limits.row690 = true := by
  decide +kernel

theorem products691 :
    checkProducts factors groups 432 86 4 ProductRows.row691 Limits.row691 = true := by
  decide +kernel

theorem products692 :
    checkProducts factors groups 432 90 4 ProductRows.row692 Limits.row692 = true := by
  decide +kernel

theorem products693 :
    checkProducts factors groups 432 87 4 ProductRows.row693 Limits.row693 = true := by
  decide +kernel

theorem products694 :
    checkProducts factors groups 432 89 4 ProductRows.row694 Limits.row694 = true := by
  decide +kernel

theorem products695 :
    checkProducts factors groups 432 91 4 ProductRows.row695 Limits.row695 = true := by
  decide +kernel

theorem products696 :
    checkProducts factors groups 432 92 4 ProductRows.row696 Limits.row696 = true := by
  decide +kernel

theorem products697 :
    checkProducts factors groups 432 91 4 ProductRows.row697 Limits.row697 = true := by
  decide +kernel

theorem products698 :
    checkProducts factors groups 432 85 4 ProductRows.row698 Limits.row698 = true := by
  decide +kernel

theorem products699 :
    checkProducts factors groups 432 87 4 ProductRows.row699 Limits.row699 = true := by
  decide +kernel

theorem products700 :
    checkProducts factors groups 432 87 4 ProductRows.row700 Limits.row700 = true := by
  decide +kernel

theorem products701 :
    checkProducts factors groups 432 87 4 ProductRows.row701 Limits.row701 = true := by
  decide +kernel

theorem products702 :
    checkProducts factors groups 432 96 4 ProductRows.row702 Limits.row702 = true := by
  decide +kernel

theorem products703 :
    checkProducts factors groups 432 93 4 ProductRows.row703 Limits.row703 = true := by
  decide +kernel

theorem products704 :
    checkProducts factors groups 432 98 4 ProductRows.row704 Limits.row704 = true := by
  decide +kernel

theorem products705 :
    checkProducts factors groups 432 98 4 ProductRows.row705 Limits.row705 = true := by
  decide +kernel

theorem products706 :
    checkProducts factors groups 432 98 4 ProductRows.row706 Limits.row706 = true := by
  decide +kernel

theorem products707 :
    checkProducts factors groups 432 98 4 ProductRows.row707 Limits.row707 = true := by
  decide +kernel

theorem products708 :
    checkProducts factors groups 432 92 4 ProductRows.row708 Limits.row708 = true := by
  decide +kernel

theorem products709 :
    checkProducts factors groups 432 95 4 ProductRows.row709 Limits.row709 = true := by
  decide +kernel

theorem products710 :
    checkProducts factors groups 432 98 4 ProductRows.row710 Limits.row710 = true := by
  decide +kernel

theorem products711 :
    checkProducts factors groups 432 98 4 ProductRows.row711 Limits.row711 = true := by
  decide +kernel

theorem products712 :
    checkProducts factors groups 432 89 4 ProductRows.row712 Limits.row712 = true := by
  decide +kernel

theorem products713 :
    checkProducts factors groups 432 86 4 ProductRows.row713 Limits.row713 = true := by
  decide +kernel

theorem products714 :
    checkProducts factors groups 432 86 4 ProductRows.row714 Limits.row714 = true := by
  decide +kernel

theorem products715 :
    checkProducts factors groups 432 89 4 ProductRows.row715 Limits.row715 = true := by
  decide +kernel

theorem products716 :
    checkProducts factors groups 432 92 4 ProductRows.row716 Limits.row716 = true := by
  decide +kernel

theorem products717 :
    checkProducts factors groups 432 91 4 ProductRows.row717 Limits.row717 = true := by
  decide +kernel

theorem products718 :
    checkProducts factors groups 432 89 4 ProductRows.row718 Limits.row718 = true := by
  decide +kernel

theorem products719 :
    checkProducts factors groups 432 88 4 ProductRows.row719 Limits.row719 = true := by
  decide +kernel

theorem products720 :
    checkProducts factors groups 432 94 4 ProductRows.row720 Limits.row720 = true := by
  decide +kernel

theorem products721 :
    checkProducts factors groups 432 91 4 ProductRows.row721 Limits.row721 = true := by
  decide +kernel

theorem products722 :
    checkProducts factors groups 432 87 4 ProductRows.row722 Limits.row722 = true := by
  decide +kernel

theorem products723 :
    checkProducts factors groups 432 89 4 ProductRows.row723 Limits.row723 = true := by
  decide +kernel

theorem products724 :
    checkProducts factors groups 432 91 4 ProductRows.row724 Limits.row724 = true := by
  decide +kernel

theorem products725 :
    checkProducts factors groups 432 91 4 ProductRows.row725 Limits.row725 = true := by
  decide +kernel

theorem products726 :
    checkProducts factors groups 432 88 4 ProductRows.row726 Limits.row726 = true := by
  decide +kernel

theorem products727 :
    checkProducts factors groups 432 85 4 ProductRows.row727 Limits.row727 = true := by
  decide +kernel

theorem products728 :
    checkProducts factors groups 432 90 4 ProductRows.row728 Limits.row728 = true := by
  decide +kernel

theorem products729 :
    checkProducts factors groups 432 95 4 ProductRows.row729 Limits.row729 = true := by
  decide +kernel

theorem products730 :
    checkProducts factors groups 432 94 4 ProductRows.row730 Limits.row730 = true := by
  decide +kernel

theorem products731 :
    checkProducts factors groups 432 94 4 ProductRows.row731 Limits.row731 = true := by
  decide +kernel

theorem products732 :
    checkProducts factors groups 432 90 4 ProductRows.row732 Limits.row732 = true := by
  decide +kernel

theorem products733 :
    checkProducts factors groups 432 92 4 ProductRows.row733 Limits.row733 = true := by
  decide +kernel

theorem products734 :
    checkProducts factors groups 432 91 4 ProductRows.row734 Limits.row734 = true := by
  decide +kernel

theorem products735 :
    checkProducts factors groups 432 90 4 ProductRows.row735 Limits.row735 = true := by
  decide +kernel

theorem products736 :
    checkProducts factors groups 432 91 4 ProductRows.row736 Limits.row736 = true := by
  decide +kernel

theorem products737 :
    checkProducts factors groups 432 88 4 ProductRows.row737 Limits.row737 = true := by
  decide +kernel

theorem products738 :
    checkProducts factors groups 432 92 4 ProductRows.row738 Limits.row738 = true := by
  decide +kernel

theorem products739 :
    checkProducts factors groups 432 88 4 ProductRows.row739 Limits.row739 = true := by
  decide +kernel

theorem products740 :
    checkProducts factors groups 432 89 4 ProductRows.row740 Limits.row740 = true := by
  decide +kernel

theorem products741 :
    checkProducts factors groups 432 92 4 ProductRows.row741 Limits.row741 = true := by
  decide +kernel

theorem products742 :
    checkProducts factors groups 432 91 4 ProductRows.row742 Limits.row742 = true := by
  decide +kernel

theorem products743 :
    checkProducts factors groups 432 93 4 ProductRows.row743 Limits.row743 = true := by
  decide +kernel

theorem products744 :
    checkProducts factors groups 432 94 4 ProductRows.row744 Limits.row744 = true := by
  decide +kernel

theorem products745 :
    checkProducts factors groups 432 94 4 ProductRows.row745 Limits.row745 = true := by
  decide +kernel

theorem products746 :
    checkProducts factors groups 432 99 4 ProductRows.row746 Limits.row746 = true := by
  decide +kernel

theorem products747 :
    checkProducts factors groups 432 85 4 ProductRows.row747 Limits.row747 = true := by
  decide +kernel

theorem products748 :
    checkProducts factors groups 432 84 4 ProductRows.row748 Limits.row748 = true := by
  decide +kernel

theorem products749 :
    checkProducts factors groups 432 82 4 ProductRows.row749 Limits.row749 = true := by
  decide +kernel

theorem products750 :
    checkProducts factors groups 432 82 4 ProductRows.row750 Limits.row750 = true := by
  decide +kernel

theorem products751 :
    checkProducts factors groups 432 82 4 ProductRows.row751 Limits.row751 = true := by
  decide +kernel

theorem products752 :
    checkProducts factors groups 432 91 4 ProductRows.row752 Limits.row752 = true := by
  decide +kernel

theorem products753 :
    checkProducts factors groups 432 91 4 ProductRows.row753 Limits.row753 = true := by
  decide +kernel

theorem products754 :
    checkProducts factors groups 432 93 4 ProductRows.row754 Limits.row754 = true := by
  decide +kernel

theorem products755 :
    checkProducts factors groups 432 93 4 ProductRows.row755 Limits.row755 = true := by
  decide +kernel

theorem products756 :
    checkProducts factors groups 432 84 4 ProductRows.row756 Limits.row756 = true := by
  decide +kernel

theorem products757 :
    checkProducts factors groups 432 85 4 ProductRows.row757 Limits.row757 = true := by
  decide +kernel

theorem products758 :
    checkProducts factors groups 432 90 4 ProductRows.row758 Limits.row758 = true := by
  decide +kernel

theorem products759 :
    checkProducts factors groups 432 89 4 ProductRows.row759 Limits.row759 = true := by
  decide +kernel

theorem products760 :
    checkProducts factors groups 432 86 4 ProductRows.row760 Limits.row760 = true := by
  decide +kernel

theorem products761 :
    checkProducts factors groups 432 88 4 ProductRows.row761 Limits.row761 = true := by
  decide +kernel

theorem products762 :
    checkProducts factors groups 432 88 4 ProductRows.row762 Limits.row762 = true := by
  decide +kernel

theorem products763 :
    checkProducts factors groups 432 87 4 ProductRows.row763 Limits.row763 = true := by
  decide +kernel

theorem products764 :
    checkProducts factors groups 432 90 4 ProductRows.row764 Limits.row764 = true := by
  decide +kernel

theorem products765 :
    checkProducts factors groups 432 92 4 ProductRows.row765 Limits.row765 = true := by
  decide +kernel

theorem products766 :
    checkProducts factors groups 432 89 4 ProductRows.row766 Limits.row766 = true := by
  decide +kernel

theorem products767 :
    checkProducts factors groups 432 89 4 ProductRows.row767 Limits.row767 = true := by
  decide +kernel

theorem products768 :
    checkProducts factors groups 432 91 4 ProductRows.row768 Limits.row768 = true := by
  decide +kernel

theorem products769 :
    checkProducts factors groups 432 90 4 ProductRows.row769 Limits.row769 = true := by
  decide +kernel

theorem products770 :
    checkProducts factors groups 432 85 4 ProductRows.row770 Limits.row770 = true := by
  decide +kernel

theorem products771 :
    checkProducts factors groups 432 82 4 ProductRows.row771 Limits.row771 = true := by
  decide +kernel

theorem products772 :
    checkProducts factors groups 432 87 4 ProductRows.row772 Limits.row772 = true := by
  decide +kernel

theorem products773 :
    checkProducts factors groups 432 90 4 ProductRows.row773 Limits.row773 = true := by
  decide +kernel

theorem products774 :
    checkProducts factors groups 432 97 4 ProductRows.row774 Limits.row774 = true := by
  decide +kernel

theorem products775 :
    checkProducts factors groups 432 91 4 ProductRows.row775 Limits.row775 = true := by
  decide +kernel

theorem products776 :
    checkProducts factors groups 432 94 4 ProductRows.row776 Limits.row776 = true := by
  decide +kernel

theorem products777 :
    checkProducts factors groups 432 93 4 ProductRows.row777 Limits.row777 = true := by
  decide +kernel

theorem products778 :
    checkProducts factors groups 432 86 4 ProductRows.row778 Limits.row778 = true := by
  decide +kernel

theorem products779 :
    checkProducts factors groups 432 89 4 ProductRows.row779 Limits.row779 = true := by
  decide +kernel

theorem products780 :
    checkProducts factors groups 432 88 4 ProductRows.row780 Limits.row780 = true := by
  decide +kernel

theorem products781 :
    checkProducts factors groups 432 90 4 ProductRows.row781 Limits.row781 = true := by
  decide +kernel

theorem products782 :
    checkProducts factors groups 432 94 4 ProductRows.row782 Limits.row782 = true := by
  decide +kernel

theorem products783 :
    checkProducts factors groups 432 93 4 ProductRows.row783 Limits.row783 = true := by
  decide +kernel

theorem products784 :
    checkProducts factors groups 432 88 4 ProductRows.row784 Limits.row784 = true := by
  decide +kernel

theorem products785 :
    checkProducts factors groups 432 89 4 ProductRows.row785 Limits.row785 = true := by
  decide +kernel

theorem products786 :
    checkProducts factors groups 432 90 4 ProductRows.row786 Limits.row786 = true := by
  decide +kernel

theorem products787 :
    checkProducts factors groups 432 83 4 ProductRows.row787 Limits.row787 = true := by
  decide +kernel

theorem products788 :
    checkProducts factors groups 432 87 4 ProductRows.row788 Limits.row788 = true := by
  decide +kernel

theorem products789 :
    checkProducts factors groups 432 82 4 ProductRows.row789 Limits.row789 = true := by
  decide +kernel

theorem products790 :
    checkProducts factors groups 432 85 4 ProductRows.row790 Limits.row790 = true := by
  decide +kernel

theorem products791 :
    checkProducts factors groups 432 87 4 ProductRows.row791 Limits.row791 = true := by
  decide +kernel

theorem products792 :
    checkProducts factors groups 432 91 4 ProductRows.row792 Limits.row792 = true := by
  decide +kernel

theorem products793 :
    checkProducts factors groups 432 94 4 ProductRows.row793 Limits.row793 = true := by
  decide +kernel

theorem products794 :
    checkProducts factors groups 432 94 4 ProductRows.row794 Limits.row794 = true := by
  decide +kernel

theorem products795 :
    checkProducts factors groups 432 82 4 ProductRows.row795 Limits.row795 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
