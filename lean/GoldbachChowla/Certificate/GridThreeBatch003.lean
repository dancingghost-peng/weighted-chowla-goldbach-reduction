import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_0768 :
    gridThreeBaseSlice 665 1433 256 = 21393787879 := by
  decide +kernel

theorem gridThree_slice_upper_0768 :
    gridThreeSlice 665 1433 256 ≤ 21393787879 := by
  have h := gridThreeSlice_le_base 665 1433 256
  rw [gridThree_base_slice_0768] at h
  exact h

theorem gridThree_base_slice_0769 :
    gridThreeBaseSlice 665 1689 256 = 11315656542 := by
  decide +kernel

theorem gridThree_slice_upper_0769 :
    gridThreeSlice 665 1689 256 ≤ 11315656542 := by
  have h := gridThreeSlice_le_base 665 1689 256
  rw [gridThree_base_slice_0769] at h
  exact h

theorem gridThree_base_slice_0770 :
    gridThreeBaseSlice 666 666 256 = 45503160057 := by
  decide +kernel

theorem gridThree_slice_upper_0770 :
    gridThreeSlice 666 666 256 ≤ 45503160057 := by
  have h := gridThreeSlice_le_base 666 666 256
  rw [gridThree_base_slice_0770] at h
  exact h

theorem gridThree_base_slice_0771 :
    gridThreeBaseSlice 666 922 256 = 16010251336 := by
  decide +kernel

theorem gridThree_slice_upper_0771 :
    gridThreeSlice 666 922 256 ≤ 16010251336 := by
  have h := gridThreeSlice_le_base 666 922 256
  rw [gridThree_base_slice_0771] at h
  exact h

theorem gridThree_base_slice_0772 :
    gridThreeBaseSlice 666 1178 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0772 :
    gridThreeSlice 666 1178 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 666 1178 256
  rw [gridThree_base_slice_0772] at h
  exact h

theorem gridThree_base_slice_0773 :
    gridThreeBaseSlice 666 1434 256 = 22212087460 := by
  decide +kernel

theorem gridThree_slice_upper_0773 :
    gridThreeSlice 666 1434 256 ≤ 22212087460 := by
  have h := gridThreeSlice_le_base 666 1434 256
  rw [gridThree_base_slice_0773] at h
  exact h

theorem gridThree_base_slice_0774 :
    gridThreeBaseSlice 666 1690 256 = 10467984374 := by
  decide +kernel

theorem gridThree_slice_upper_0774 :
    gridThreeSlice 666 1690 256 ≤ 10467984374 := by
  have h := gridThreeSlice_le_base 666 1690 256
  rw [gridThree_base_slice_0774] at h
  exact h

theorem gridThree_base_slice_0775 :
    gridThreeBaseSlice 667 667 256 = 45411329961 := by
  decide +kernel

theorem gridThree_slice_upper_0775 :
    gridThreeSlice 667 667 256 ≤ 45411329961 := by
  have h := gridThreeSlice_le_base 667 667 256
  rw [gridThree_base_slice_0775] at h
  exact h

theorem gridThree_base_slice_0776 :
    gridThreeBaseSlice 667 923 256 = 15833343220 := by
  decide +kernel

theorem gridThree_slice_upper_0776 :
    gridThreeSlice 667 923 256 ≤ 15833343220 := by
  have h := gridThreeSlice_le_base 667 923 256
  rw [gridThree_base_slice_0776] at h
  exact h

theorem gridThree_base_slice_0777 :
    gridThreeBaseSlice 667 1179 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0777 :
    gridThreeSlice 667 1179 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 667 1179 256
  rw [gridThree_base_slice_0777] at h
  exact h

theorem gridThree_base_slice_0778 :
    gridThreeBaseSlice 667 1435 256 = 23028911510 := by
  decide +kernel

theorem gridThree_slice_upper_0778 :
    gridThreeSlice 667 1435 256 ≤ 23028911510 := by
  have h := gridThreeSlice_le_base 667 1435 256
  rw [gridThree_base_slice_0778] at h
  exact h

theorem gridThree_base_slice_0779 :
    gridThreeBaseSlice 667 1691 256 = 10039719169 := by
  decide +kernel

theorem gridThree_slice_upper_0779 :
    gridThreeSlice 667 1691 256 ≤ 10039719169 := by
  have h := gridThreeSlice_le_base 667 1691 256
  rw [gridThree_base_slice_0779] at h
  exact h

theorem gridThree_base_slice_0780 :
    gridThreeBaseSlice 668 668 256 = 45319888708 := by
  decide +kernel

theorem gridThree_slice_upper_0780 :
    gridThreeSlice 668 668 256 ≤ 45319888708 := by
  have h := gridThreeSlice_le_base 668 668 256
  rw [gridThree_base_slice_0780] at h
  exact h

theorem gridThree_base_slice_0781 :
    gridThreeBaseSlice 668 924 256 = 15656952193 := by
  decide +kernel

theorem gridThree_slice_upper_0781 :
    gridThreeSlice 668 924 256 ≤ 15656952193 := by
  have h := gridThreeSlice_le_base 668 924 256
  rw [gridThree_base_slice_0781] at h
  exact h

theorem gridThree_base_slice_0782 :
    gridThreeBaseSlice 668 1180 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0782 :
    gridThreeSlice 668 1180 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 668 1180 256
  rw [gridThree_base_slice_0782] at h
  exact h

theorem gridThree_base_slice_0783 :
    gridThreeBaseSlice 668 1436 256 = 23844268913 := by
  decide +kernel

theorem gridThree_slice_upper_0783 :
    gridThreeSlice 668 1436 256 ≤ 23844268913 := by
  have h := gridThreeSlice_le_base 668 1436 256
  rw [gridThree_base_slice_0783] at h
  exact h

theorem gridThree_base_slice_0784 :
    gridThreeBaseSlice 668 1692 256 = 9194830175 := by
  decide +kernel

theorem gridThree_slice_upper_0784 :
    gridThreeSlice 668 1692 256 ≤ 9194830175 := by
  have h := gridThreeSlice_le_base 668 1692 256
  rw [gridThree_base_slice_0784] at h
  exact h

theorem gridThree_base_slice_0785 :
    gridThreeBaseSlice 669 669 256 = 45228834227 := by
  decide +kernel

theorem gridThree_slice_upper_0785 :
    gridThreeSlice 669 669 256 ≤ 45228834227 := by
  have h := gridThreeSlice_le_base 669 669 256
  rw [gridThree_base_slice_0785] at h
  exact h

theorem gridThree_base_slice_0786 :
    gridThreeBaseSlice 669 925 256 = 15481075548 := by
  decide +kernel

theorem gridThree_slice_upper_0786 :
    gridThreeSlice 669 925 256 ≤ 15481075548 := by
  have h := gridThreeSlice_le_base 669 925 256
  rw [gridThree_base_slice_0786] at h
  exact h

theorem gridThree_base_slice_0787 :
    gridThreeBaseSlice 669 1181 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0787 :
    gridThreeSlice 669 1181 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 669 1181 256
  rw [gridThree_base_slice_0787] at h
  exact h

theorem gridThree_base_slice_0788 :
    gridThreeBaseSlice 669 1437 256 = 24658168490 := by
  decide +kernel

theorem gridThree_slice_upper_0788 :
    gridThreeSlice 669 1437 256 ≤ 24658168490 := by
  have h := gridThreeSlice_le_base 669 1437 256
  rw [gridThree_base_slice_0788] at h
  exact h

theorem gridThree_base_slice_0789 :
    gridThreeBaseSlice 669 1693 256 = 8768568207 := by
  decide +kernel

theorem gridThree_slice_upper_0789 :
    gridThreeSlice 669 1693 256 ≤ 8768568207 := by
  have h := gridThreeSlice_le_base 669 1693 256
  rw [gridThree_base_slice_0789] at h
  exact h

theorem gridThree_base_slice_0790 :
    gridThreeBaseSlice 670 670 256 = 45138164471 := by
  decide +kernel

theorem gridThree_slice_upper_0790 :
    gridThreeSlice 670 670 256 ≤ 45138164471 := by
  have h := gridThreeSlice_le_base 670 670 256
  rw [gridThree_base_slice_0790] at h
  exact h

theorem gridThree_base_slice_0791 :
    gridThreeBaseSlice 670 926 256 = 15305710624 := by
  decide +kernel

theorem gridThree_slice_upper_0791 :
    gridThreeSlice 670 926 256 ≤ 15305710624 := by
  have h := gridThreeSlice_le_base 670 926 256
  rw [gridThree_base_slice_0791] at h
  exact h

theorem gridThree_base_slice_0792 :
    gridThreeBaseSlice 670 1182 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0792 :
    gridThreeSlice 670 1182 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 670 1182 256
  rw [gridThree_base_slice_0792] at h
  exact h

theorem gridThree_base_slice_0793 :
    gridThreeBaseSlice 670 1438 256 = 25470619062 := by
  decide +kernel

theorem gridThree_slice_upper_0793 :
    gridThreeSlice 670 1438 256 ≤ 25470619062 := by
  have h := gridThreeSlice_le_base 670 1438 256
  rw [gridThree_base_slice_0793] at h
  exact h

theorem gridThree_base_slice_0794 :
    gridThreeBaseSlice 670 1694 256 = 7926430758 := by
  decide +kernel

theorem gridThree_slice_upper_0794 :
    gridThreeSlice 670 1694 256 ≤ 7926430758 := by
  have h := gridThreeSlice_le_base 670 1694 256
  rw [gridThree_base_slice_0794] at h
  exact h

theorem gridThree_base_slice_0795 :
    gridThreeBaseSlice 671 671 256 = 45047877399 := by
  decide +kernel

theorem gridThree_slice_upper_0795 :
    gridThreeSlice 671 671 256 ≤ 45047877399 := by
  have h := gridThreeSlice_le_base 671 671 256
  rw [gridThree_base_slice_0795] at h
  exact h

theorem gridThree_base_slice_0796 :
    gridThreeBaseSlice 671 927 256 = 15130854734 := by
  decide +kernel

theorem gridThree_slice_upper_0796 :
    gridThreeSlice 671 927 256 ≤ 15130854734 := by
  have h := gridThreeSlice_le_base 671 927 256
  rw [gridThree_base_slice_0796] at h
  exact h

theorem gridThree_base_slice_0797 :
    gridThreeBaseSlice 671 1183 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0797 :
    gridThreeSlice 671 1183 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 671 1183 256
  rw [gridThree_base_slice_0797] at h
  exact h

theorem gridThree_base_slice_0798 :
    gridThreeBaseSlice 671 1439 256 = 26281629354 := by
  decide +kernel

theorem gridThree_slice_upper_0798 :
    gridThreeSlice 671 1439 256 ≤ 26281629354 := by
  have h := gridThreeSlice_le_base 671 1439 256
  rw [gridThree_base_slice_0798] at h
  exact h

theorem gridThree_base_slice_0799 :
    gridThreeBaseSlice 671 1695 256 = 7502145957 := by
  decide +kernel

theorem gridThree_slice_upper_0799 :
    gridThreeSlice 671 1695 256 ≤ 7502145957 := by
  have h := gridThreeSlice_le_base 671 1695 256
  rw [gridThree_base_slice_0799] at h
  exact h

theorem gridThree_base_slice_0800 :
    gridThreeBaseSlice 672 672 256 = 44957970997 := by
  decide +kernel

theorem gridThree_slice_upper_0800 :
    gridThreeSlice 672 672 256 ≤ 44957970997 := by
  have h := gridThreeSlice_le_base 672 672 256
  rw [gridThree_base_slice_0800] at h
  exact h

theorem gridThree_base_slice_0801 :
    gridThreeBaseSlice 672 928 256 = 14956505253 := by
  decide +kernel

theorem gridThree_slice_upper_0801 :
    gridThreeSlice 672 928 256 ≤ 14956505253 := by
  have h := gridThreeSlice_le_base 672 928 256
  rw [gridThree_base_slice_0801] at h
  exact h

theorem gridThree_base_slice_0802 :
    gridThreeBaseSlice 672 1184 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0802 :
    gridThreeSlice 672 1184 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 672 1184 256
  rw [gridThree_base_slice_0802] at h
  exact h

theorem gridThree_base_slice_0803 :
    gridThreeBaseSlice 672 1440 256 = 27091208070 := by
  decide +kernel

theorem gridThree_slice_upper_0803 :
    gridThreeSlice 672 1440 256 ≤ 27091208070 := by
  have h := gridThreeSlice_le_base 672 1440 256
  rw [gridThree_base_slice_0803] at h
  exact h

theorem gridThree_base_slice_0804 :
    gridThreeBaseSlice 672 1696 256 = 6662728740 := by
  decide +kernel

theorem gridThree_slice_upper_0804 :
    gridThreeSlice 672 1696 256 ≤ 6662728740 := by
  have h := gridThreeSlice_le_base 672 1696 256
  rw [gridThree_base_slice_0804] at h
  exact h

theorem gridThree_base_slice_0805 :
    gridThreeBaseSlice 673 673 256 = 44868443251 := by
  decide +kernel

theorem gridThree_slice_upper_0805 :
    gridThreeSlice 673 673 256 ≤ 44868443251 := by
  have h := gridThreeSlice_le_base 673 673 256
  rw [gridThree_base_slice_0805] at h
  exact h

theorem gridThree_base_slice_0806 :
    gridThreeBaseSlice 673 929 256 = 14782659539 := by
  decide +kernel

theorem gridThree_slice_upper_0806 :
    gridThreeSlice 673 929 256 ≤ 14782659539 := by
  have h := gridThreeSlice_le_base 673 929 256
  rw [gridThree_base_slice_0806] at h
  exact h

theorem gridThree_base_slice_0807 :
    gridThreeBaseSlice 673 1185 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0807 :
    gridThreeSlice 673 1185 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 673 1185 256
  rw [gridThree_base_slice_0807] at h
  exact h

theorem gridThree_base_slice_0808 :
    gridThreeBaseSlice 673 1441 256 = 27899363883 := by
  decide +kernel

theorem gridThree_slice_upper_0808 :
    gridThreeSlice 673 1441 256 ≤ 27899363883 := by
  have h := gridThreeSlice_le_base 673 1441 256
  rw [gridThree_base_slice_0808] at h
  exact h

theorem gridThree_base_slice_0809 :
    gridThreeBaseSlice 673 1697 256 = 6240395324 := by
  decide +kernel

theorem gridThree_slice_upper_0809 :
    gridThreeSlice 673 1697 256 ≤ 6240395324 := by
  have h := gridThreeSlice_le_base 673 1697 256
  rw [gridThree_base_slice_0809] at h
  exact h

theorem gridThree_base_slice_0810 :
    gridThreeBaseSlice 674 674 256 = 44779292158 := by
  decide +kernel

theorem gridThree_slice_upper_0810 :
    gridThreeSlice 674 674 256 ≤ 44779292158 := by
  have h := gridThreeSlice_le_base 674 674 256
  rw [gridThree_base_slice_0810] at h
  exact h

theorem gridThree_base_slice_0811 :
    gridThreeBaseSlice 674 930 256 = 14609314971 := by
  decide +kernel

theorem gridThree_slice_upper_0811 :
    gridThreeSlice 674 930 256 ≤ 14609314971 := by
  have h := gridThreeSlice_le_base 674 930 256
  rw [gridThree_base_slice_0811] at h
  exact h

theorem gridThree_base_slice_0812 :
    gridThreeBaseSlice 674 1186 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0812 :
    gridThreeSlice 674 1186 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 674 1186 256
  rw [gridThree_base_slice_0812] at h
  exact h

theorem gridThree_base_slice_0813 :
    gridThreeBaseSlice 674 1442 256 = 28706105384 := by
  decide +kernel

theorem gridThree_slice_upper_0813 :
    gridThreeSlice 674 1442 256 ≤ 28706105384 := by
  have h := gridThreeSlice_le_base 674 1442 256
  rw [gridThree_base_slice_0813] at h
  exact h

theorem gridThree_base_slice_0814 :
    gridThreeBaseSlice 674 1698 256 = 5403667342 := by
  decide +kernel

theorem gridThree_slice_upper_0814 :
    gridThreeSlice 674 1698 256 ≤ 5403667342 := by
  have h := gridThreeSlice_le_base 674 1698 256
  rw [gridThree_base_slice_0814] at h
  exact h

theorem gridThree_base_slice_0815 :
    gridThreeBaseSlice 675 675 256 = 44690515736 := by
  decide +kernel

theorem gridThree_slice_upper_0815 :
    gridThreeSlice 675 675 256 ≤ 44690515736 := by
  have h := gridThreeSlice_le_base 675 675 256
  rw [gridThree_base_slice_0815] at h
  exact h

theorem gridThree_base_slice_0816 :
    gridThreeBaseSlice 675 931 256 = 14436468958 := by
  decide +kernel

theorem gridThree_slice_upper_0816 :
    gridThreeSlice 675 931 256 ≤ 14436468958 := by
  have h := gridThreeSlice_le_base 675 931 256
  rw [gridThree_base_slice_0816] at h
  exact h

theorem gridThree_base_slice_0817 :
    gridThreeBaseSlice 675 1187 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0817 :
    gridThreeSlice 675 1187 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 675 1187 256
  rw [gridThree_base_slice_0817] at h
  exact h

theorem gridThree_base_slice_0818 :
    gridThreeBaseSlice 675 1443 256 = 29511441146 := by
  decide +kernel

theorem gridThree_slice_upper_0818 :
    gridThreeSlice 675 1443 256 ≤ 29511441146 := by
  have h := gridThreeSlice_le_base 675 1443 256
  rw [gridThree_base_slice_0818] at h
  exact h

theorem gridThree_base_slice_0819 :
    gridThreeBaseSlice 675 1699 256 = 4983259792 := by
  decide +kernel

theorem gridThree_slice_upper_0819 :
    gridThreeSlice 675 1699 256 ≤ 4983259792 := by
  have h := gridThreeSlice_le_base 675 1699 256
  rw [gridThree_base_slice_0819] at h
  exact h

theorem gridThree_base_slice_0820 :
    gridThreeBaseSlice 676 676 256 = 44602112036 := by
  decide +kernel

theorem gridThree_slice_upper_0820 :
    gridThreeSlice 676 676 256 ≤ 44602112036 := by
  have h := gridThreeSlice_le_base 676 676 256
  rw [gridThree_base_slice_0820] at h
  exact h

theorem gridThree_base_slice_0821 :
    gridThreeBaseSlice 676 932 256 = 14264118922 := by
  decide +kernel

theorem gridThree_slice_upper_0821 :
    gridThreeSlice 676 932 256 ≤ 14264118922 := by
  have h := gridThreeSlice_le_base 676 932 256
  rw [gridThree_base_slice_0821] at h
  exact h

theorem gridThree_base_slice_0822 :
    gridThreeBaseSlice 676 1188 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0822 :
    gridThreeSlice 676 1188 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 676 1188 256
  rw [gridThree_base_slice_0822] at h
  exact h

theorem gridThree_base_slice_0823 :
    gridThreeBaseSlice 676 1444 256 = 30315379700 := by
  decide +kernel

theorem gridThree_slice_upper_0823 :
    gridThreeSlice 676 1444 256 ≤ 30315379700 := by
  have h := gridThreeSlice_le_base 676 1444 256
  rw [gridThree_base_slice_0823] at h
  exact h

theorem gridThree_base_slice_0824 :
    gridThreeBaseSlice 676 1700 256 = 4149190366 := by
  decide +kernel

theorem gridThree_slice_upper_0824 :
    gridThreeSlice 676 1700 256 ≤ 4149190366 := by
  have h := gridThreeSlice_le_base 676 1700 256
  rw [gridThree_base_slice_0824] at h
  exact h

theorem gridThree_base_slice_0825 :
    gridThreeBaseSlice 677 677 256 = 44514079077 := by
  decide +kernel

theorem gridThree_slice_upper_0825 :
    gridThreeSlice 677 677 256 ≤ 44514079077 := by
  have h := gridThreeSlice_le_base 677 677 256
  rw [gridThree_base_slice_0825] at h
  exact h

theorem gridThree_base_slice_0826 :
    gridThreeBaseSlice 677 933 256 = 14092262273 := by
  decide +kernel

theorem gridThree_slice_upper_0826 :
    gridThreeSlice 677 933 256 ≤ 14092262273 := by
  have h := gridThreeSlice_le_base 677 933 256
  rw [gridThree_base_slice_0826] at h
  exact h

theorem gridThree_base_slice_0827 :
    gridThreeBaseSlice 677 1189 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0827 :
    gridThreeSlice 677 1189 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 677 1189 256
  rw [gridThree_base_slice_0827] at h
  exact h

theorem gridThree_base_slice_0828 :
    gridThreeBaseSlice 677 1445 256 = 31117929510 := by
  decide +kernel

theorem gridThree_slice_upper_0828 :
    gridThreeSlice 677 1445 256 ≤ 31117929510 := by
  have h := gridThreeSlice_le_base 677 1445 256
  rw [gridThree_base_slice_0828] at h
  exact h

theorem gridThree_base_slice_0829 :
    gridThreeBaseSlice 677 1701 256 = 3730683416 := by
  decide +kernel

theorem gridThree_slice_upper_0829 :
    gridThreeSlice 677 1701 256 ≤ 3730683416 := by
  have h := gridThreeSlice_le_base 677 1701 256
  rw [gridThree_base_slice_0829] at h
  exact h

theorem gridThree_base_slice_0830 :
    gridThreeBaseSlice 678 678 256 = 44426414935 := by
  decide +kernel

theorem gridThree_slice_upper_0830 :
    gridThreeSlice 678 678 256 ≤ 44426414935 := by
  have h := gridThreeSlice_le_base 678 678 256
  rw [gridThree_base_slice_0830] at h
  exact h

theorem gridThree_base_slice_0831 :
    gridThreeBaseSlice 678 934 256 = 13920896473 := by
  decide +kernel

theorem gridThree_slice_upper_0831 :
    gridThreeSlice 678 934 256 ≤ 13920896473 := by
  have h := gridThreeSlice_le_base 678 934 256
  rw [gridThree_base_slice_0831] at h
  exact h

theorem gridThree_base_slice_0832 :
    gridThreeBaseSlice 678 1190 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0832 :
    gridThreeSlice 678 1190 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 678 1190 256
  rw [gridThree_base_slice_0832] at h
  exact h

theorem gridThree_base_slice_0833 :
    gridThreeBaseSlice 678 1446 256 = 31919099025 := by
  decide +kernel

theorem gridThree_slice_upper_0833 :
    gridThreeSlice 678 1446 256 ≤ 31919099025 := by
  have h := gridThreeSlice_le_base 678 1446 256
  rw [gridThree_base_slice_0833] at h
  exact h

theorem gridThree_base_slice_0834 :
    gridThreeBaseSlice 678 1702 256 = 2899242170 := by
  decide +kernel

theorem gridThree_slice_upper_0834 :
    gridThreeSlice 678 1702 256 ≤ 2899242170 := by
  have h := gridThreeSlice_le_base 678 1702 256
  rw [gridThree_base_slice_0834] at h
  exact h

theorem gridThree_base_slice_0835 :
    gridThreeBaseSlice 679 679 256 = 44339117678 := by
  decide +kernel

theorem gridThree_slice_upper_0835 :
    gridThreeSlice 679 679 256 ≤ 44339117678 := by
  have h := gridThreeSlice_le_base 679 679 256
  rw [gridThree_base_slice_0835] at h
  exact h

theorem gridThree_base_slice_0836 :
    gridThreeBaseSlice 679 935 256 = 13750018981 := by
  decide +kernel

theorem gridThree_slice_upper_0836 :
    gridThreeSlice 679 935 256 ≤ 13750018981 := by
  have h := gridThreeSlice_le_base 679 935 256
  rw [gridThree_base_slice_0836] at h
  exact h

theorem gridThree_base_slice_0837 :
    gridThreeBaseSlice 679 1191 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0837 :
    gridThreeSlice 679 1191 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 679 1191 256
  rw [gridThree_base_slice_0837] at h
  exact h

theorem gridThree_base_slice_0838 :
    gridThreeBaseSlice 679 1447 256 = 32718896625 := by
  decide +kernel

theorem gridThree_slice_upper_0838 :
    gridThreeSlice 679 1447 256 ≤ 32718896625 := by
  have h := gridThreeSlice_le_base 679 1447 256
  rw [gridThree_base_slice_0838] at h
  exact h

theorem gridThree_base_slice_0839 :
    gridThreeBaseSlice 679 1703 256 = 2482610829 := by
  decide +kernel

theorem gridThree_slice_upper_0839 :
    gridThreeSlice 679 1703 256 ≤ 2482610829 := by
  have h := gridThreeSlice_le_base 679 1703 256
  rw [gridThree_base_slice_0839] at h
  exact h

theorem gridThree_base_slice_0840 :
    gridThreeBaseSlice 680 680 256 = 44252185390 := by
  decide +kernel

theorem gridThree_slice_upper_0840 :
    gridThreeSlice 680 680 256 ≤ 44252185390 := by
  have h := gridThreeSlice_le_base 680 680 256
  rw [gridThree_base_slice_0840] at h
  exact h

theorem gridThree_base_slice_0841 :
    gridThreeBaseSlice 680 936 256 = 13579627278 := by
  decide +kernel

theorem gridThree_slice_upper_0841 :
    gridThreeSlice 680 936 256 ≤ 13579627278 := by
  have h := gridThreeSlice_le_base 680 936 256
  rw [gridThree_base_slice_0841] at h
  exact h

theorem gridThree_base_slice_0842 :
    gridThreeBaseSlice 680 1192 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0842 :
    gridThreeSlice 680 1192 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 680 1192 256
  rw [gridThree_base_slice_0842] at h
  exact h

theorem gridThree_base_slice_0843 :
    gridThreeBaseSlice 680 1448 256 = 33517330673 := by
  decide +kernel

theorem gridThree_slice_upper_0843 :
    gridThreeSlice 680 1448 256 ≤ 33517330673 := by
  have h := gridThreeSlice_le_base 680 1448 256
  rw [gridThree_base_slice_0843] at h
  exact h

theorem gridThree_base_slice_0844 :
    gridThreeBaseSlice 680 1704 256 = 1653767687 := by
  decide +kernel

theorem gridThree_slice_upper_0844 :
    gridThreeSlice 680 1704 256 ≤ 1653767687 := by
  have h := gridThreeSlice_le_base 680 1704 256
  rw [gridThree_base_slice_0844] at h
  exact h

theorem gridThree_base_slice_0845 :
    gridThreeBaseSlice 681 681 256 = 44165616170 := by
  decide +kernel

theorem gridThree_slice_upper_0845 :
    gridThreeSlice 681 681 256 ≤ 44165616170 := by
  have h := gridThreeSlice_le_base 681 681 256
  rw [gridThree_base_slice_0845] at h
  exact h

theorem gridThree_base_slice_0846 :
    gridThreeBaseSlice 681 937 256 = 13409718845 := by
  decide +kernel

theorem gridThree_slice_upper_0846 :
    gridThreeSlice 681 937 256 ≤ 13409718845 := by
  have h := gridThreeSlice_le_base 681 937 256
  rw [gridThree_base_slice_0846] at h
  exact h

theorem gridThree_base_slice_0847 :
    gridThreeBaseSlice 681 1193 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0847 :
    gridThreeSlice 681 1193 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 681 1193 256
  rw [gridThree_base_slice_0847] at h
  exact h

theorem gridThree_base_slice_0848 :
    gridThreeBaseSlice 681 1449 256 = 34314409465 := by
  decide +kernel

theorem gridThree_slice_upper_0848 :
    gridThreeSlice 681 1449 256 ≤ 34314409465 := by
  have h := gridThreeSlice_le_base 681 1449 256
  rw [gridThree_base_slice_0848] at h
  exact h

theorem gridThree_base_slice_0849 :
    gridThreeBaseSlice 681 1705 256 = 1238987211 := by
  decide +kernel

theorem gridThree_slice_upper_0849 :
    gridThreeSlice 681 1705 256 ≤ 1238987211 := by
  have h := gridThreeSlice_le_base 681 1705 256
  rw [gridThree_base_slice_0849] at h
  exact h

theorem gridThree_base_slice_0850 :
    gridThreeBaseSlice 682 682 256 = 44079408126 := by
  decide +kernel

theorem gridThree_slice_upper_0850 :
    gridThreeSlice 682 682 256 ≤ 44079408126 := by
  have h := gridThreeSlice_le_base 682 682 256
  rw [gridThree_base_slice_0850] at h
  exact h

theorem gridThree_base_slice_0851 :
    gridThreeBaseSlice 682 938 256 = 13240291192 := by
  decide +kernel

theorem gridThree_slice_upper_0851 :
    gridThreeSlice 682 938 256 ≤ 13240291192 := by
  have h := gridThreeSlice_le_base 682 938 256
  rw [gridThree_base_slice_0851] at h
  exact h

theorem gridThree_base_slice_0852 :
    gridThreeBaseSlice 682 1194 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0852 :
    gridThreeSlice 682 1194 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 682 1194 256
  rw [gridThree_base_slice_0852] at h
  exact h

theorem gridThree_base_slice_0853 :
    gridThreeBaseSlice 682 1450 256 = 35110141265 := by
  decide +kernel

theorem gridThree_slice_upper_0853 :
    gridThreeSlice 682 1450 256 ≤ 35110141265 := by
  have h := gridThreeSlice_le_base 682 1450 256
  rw [gridThree_base_slice_0853] at h
  exact h

theorem gridThree_base_slice_0854 :
    gridThreeBaseSlice 682 1706 256 = 412712398 := by
  decide +kernel

theorem gridThree_slice_upper_0854 :
    gridThreeSlice 682 1706 256 ≤ 412712398 := by
  have h := gridThreeSlice_le_base 682 1706 256
  rw [gridThree_base_slice_0854] at h
  exact h

theorem gridThree_base_slice_0855 :
    gridThreeBaseSlice 683 683 256 = 43993559397 := by
  decide +kernel

theorem gridThree_slice_upper_0855 :
    gridThreeSlice 683 683 256 ≤ 43993559397 := by
  have h := gridThreeSlice_le_base 683 683 256
  rw [gridThree_base_slice_0855] at h
  exact h

theorem gridThree_base_slice_0856 :
    gridThreeBaseSlice 683 939 256 = 13071341847 := by
  decide +kernel

theorem gridThree_slice_upper_0856 :
    gridThreeSlice 683 939 256 ≤ 13071341847 := by
  have h := gridThreeSlice_le_base 683 939 256
  rw [gridThree_base_slice_0856] at h
  exact h

theorem gridThree_base_slice_0857 :
    gridThreeBaseSlice 683 1195 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0857 :
    gridThreeSlice 683 1195 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 683 1195 256
  rw [gridThree_base_slice_0857] at h
  exact h

theorem gridThree_base_slice_0858 :
    gridThreeBaseSlice 683 1451 256 = 35904292604 := by
  decide +kernel

theorem gridThree_slice_upper_0858 :
    gridThreeSlice 683 1451 256 ≤ 35904292604 := by
  have h := gridThreeSlice_le_base 683 1451 256
  rw [gridThree_base_slice_0858] at h
  exact h

theorem gridThree_base_slice_0859 :
    gridThreeBaseSlice 684 684 256 = 43908068103 := by
  decide +kernel

theorem gridThree_slice_upper_0859 :
    gridThreeSlice 684 684 256 ≤ 43908068103 := by
  have h := gridThreeSlice_le_base 684 684 256
  rw [gridThree_base_slice_0859] at h
  exact h

theorem gridThree_base_slice_0860 :
    gridThreeBaseSlice 684 940 256 = 12902868341 := by
  decide +kernel

theorem gridThree_slice_upper_0860 :
    gridThreeSlice 684 940 256 ≤ 12902868341 := by
  have h := gridThreeSlice_le_base 684 940 256
  rw [gridThree_base_slice_0860] at h
  exact h

theorem gridThree_base_slice_0861 :
    gridThreeBaseSlice 684 1196 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0861 :
    gridThreeSlice 684 1196 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 684 1196 256
  rw [gridThree_base_slice_0861] at h
  exact h

theorem gridThree_base_slice_0862 :
    gridThreeBaseSlice 684 1452 256 = 35873619092 := by
  decide +kernel

theorem gridThree_slice_upper_0862 :
    gridThreeSlice 684 1452 256 ≤ 35873619092 := by
  have h := gridThreeSlice_le_base 684 1452 256
  rw [gridThree_base_slice_0862] at h
  exact h

theorem gridThree_base_slice_0863 :
    gridThreeBaseSlice 685 685 256 = 43822932407 := by
  decide +kernel

theorem gridThree_slice_upper_0863 :
    gridThreeSlice 685 685 256 ≤ 43822932407 := by
  have h := gridThreeSlice_le_base 685 685 256
  rw [gridThree_base_slice_0863] at h
  exact h

theorem gridThree_base_slice_0864 :
    gridThreeBaseSlice 685 941 256 = 12734868233 := by
  decide +kernel

theorem gridThree_slice_upper_0864 :
    gridThreeSlice 685 941 256 ≤ 12734868233 := by
  have h := gridThreeSlice_le_base 685 941 256
  rw [gridThree_base_slice_0864] at h
  exact h

theorem gridThree_base_slice_0865 :
    gridThreeBaseSlice 685 1197 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0865 :
    gridThreeSlice 685 1197 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 685 1197 256
  rw [gridThree_base_slice_0865] at h
  exact h

theorem gridThree_base_slice_0866 :
    gridThreeBaseSlice 685 1453 256 = 36254207136 := by
  decide +kernel

theorem gridThree_slice_upper_0866 :
    gridThreeSlice 685 1453 256 ≤ 36254207136 := by
  have h := gridThreeSlice_le_base 685 1453 256
  rw [gridThree_base_slice_0866] at h
  exact h

theorem gridThree_base_slice_0867 :
    gridThreeBaseSlice 686 686 256 = 43738150464 := by
  decide +kernel

theorem gridThree_slice_upper_0867 :
    gridThreeSlice 686 686 256 ≤ 43738150464 := by
  have h := gridThreeSlice_le_base 686 686 256
  rw [gridThree_base_slice_0867] at h
  exact h

theorem gridThree_base_slice_0868 :
    gridThreeBaseSlice 686 942 256 = 12567339065 := by
  decide +kernel

theorem gridThree_slice_upper_0868 :
    gridThreeSlice 686 942 256 ≤ 12567339065 := by
  have h := gridThreeSlice_le_base 686 942 256
  rw [gridThree_base_slice_0868] at h
  exact h

theorem gridThree_base_slice_0869 :
    gridThreeBaseSlice 686 1198 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0869 :
    gridThreeSlice 686 1198 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 686 1198 256
  rw [gridThree_base_slice_0869] at h
  exact h

theorem gridThree_base_slice_0870 :
    gridThreeBaseSlice 686 1454 256 = 36223406490 := by
  decide +kernel

theorem gridThree_slice_upper_0870 :
    gridThreeSlice 686 1454 256 ≤ 36223406490 := by
  have h := gridThreeSlice_le_base 686 1454 256
  rw [gridThree_base_slice_0870] at h
  exact h

theorem gridThree_base_slice_0871 :
    gridThreeBaseSlice 687 687 256 = 43653720465 := by
  decide +kernel

theorem gridThree_slice_upper_0871 :
    gridThreeSlice 687 687 256 ≤ 43653720465 := by
  have h := gridThreeSlice_le_base 687 687 256
  rw [gridThree_base_slice_0871] at h
  exact h

theorem gridThree_base_slice_0872 :
    gridThreeBaseSlice 687 943 256 = 12400278440 := by
  decide +kernel

theorem gridThree_slice_upper_0872 :
    gridThreeSlice 687 943 256 ≤ 12400278440 := by
  have h := gridThreeSlice_le_base 687 943 256
  rw [gridThree_base_slice_0872] at h
  exact h

theorem gridThree_base_slice_0873 :
    gridThreeBaseSlice 687 1199 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0873 :
    gridThreeSlice 687 1199 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 687 1199 256
  rw [gridThree_base_slice_0873] at h
  exact h

theorem gridThree_base_slice_0874 :
    gridThreeBaseSlice 687 1455 256 = 36603152041 := by
  decide +kernel

theorem gridThree_slice_upper_0874 :
    gridThreeSlice 687 1455 256 ≤ 36603152041 := by
  have h := gridThreeSlice_le_base 687 1455 256
  rw [gridThree_base_slice_0874] at h
  exact h

theorem gridThree_base_slice_0875 :
    gridThreeBaseSlice 688 688 256 = 43569640567 := by
  decide +kernel

theorem gridThree_slice_upper_0875 :
    gridThreeSlice 688 688 256 ≤ 43569640567 := by
  have h := gridThreeSlice_le_base 688 688 256
  rw [gridThree_base_slice_0875] at h
  exact h

theorem gridThree_base_slice_0876 :
    gridThreeBaseSlice 688 944 256 = 12233683942 := by
  decide +kernel

theorem gridThree_slice_upper_0876 :
    gridThreeSlice 688 944 256 ≤ 12233683942 := by
  have h := gridThreeSlice_le_base 688 944 256
  rw [gridThree_base_slice_0876] at h
  exact h

theorem gridThree_base_slice_0877 :
    gridThreeBaseSlice 688 1200 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0877 :
    gridThreeSlice 688 1200 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 688 1200 256
  rw [gridThree_base_slice_0877] at h
  exact h

theorem gridThree_base_slice_0878 :
    gridThreeBaseSlice 688 1456 256 = 36572227582 := by
  decide +kernel

theorem gridThree_slice_upper_0878 :
    gridThreeSlice 688 1456 256 ≤ 36572227582 := by
  have h := gridThreeSlice_le_base 688 1456 256
  rw [gridThree_base_slice_0878] at h
  exact h

theorem gridThree_base_slice_0879 :
    gridThreeBaseSlice 689 689 256 = 43485908995 := by
  decide +kernel

theorem gridThree_slice_upper_0879 :
    gridThreeSlice 689 689 256 ≤ 43485908995 := by
  have h := gridThreeSlice_le_base 689 689 256
  rw [gridThree_base_slice_0879] at h
  exact h

theorem gridThree_base_slice_0880 :
    gridThreeBaseSlice 689 945 256 = 12067553176 := by
  decide +kernel

theorem gridThree_slice_upper_0880 :
    gridThreeSlice 689 945 256 ≤ 12067553176 := by
  have h := gridThreeSlice_le_base 689 945 256
  rw [gridThree_base_slice_0880] at h
  exact h

theorem gridThree_base_slice_0881 :
    gridThreeBaseSlice 689 1201 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0881 :
    gridThreeSlice 689 1201 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 689 1201 256
  rw [gridThree_base_slice_0881] at h
  exact h

theorem gridThree_base_slice_0882 :
    gridThreeBaseSlice 689 1457 256 = 36951138954 := by
  decide +kernel

theorem gridThree_slice_upper_0882 :
    gridThreeSlice 689 1457 256 ≤ 36951138954 := by
  have h := gridThreeSlice_le_base 689 1457 256
  rw [gridThree_base_slice_0882] at h
  exact h

theorem gridThree_base_slice_0883 :
    gridThreeBaseSlice 690 690 256 = 43402523962 := by
  decide +kernel

theorem gridThree_slice_upper_0883 :
    gridThreeSlice 690 690 256 ≤ 43402523962 := by
  have h := gridThreeSlice_le_base 690 690 256
  rw [gridThree_base_slice_0883] at h
  exact h

theorem gridThree_base_slice_0884 :
    gridThreeBaseSlice 690 946 256 = 11901883767 := by
  decide +kernel

theorem gridThree_slice_upper_0884 :
    gridThreeSlice 690 946 256 ≤ 11901883767 := by
  have h := gridThreeSlice_le_base 690 946 256
  rw [gridThree_base_slice_0884] at h
  exact h

theorem gridThree_base_slice_0885 :
    gridThreeBaseSlice 690 1202 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0885 :
    gridThreeSlice 690 1202 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 690 1202 256
  rw [gridThree_base_slice_0885] at h
  exact h

theorem gridThree_base_slice_0886 :
    gridThreeBaseSlice 690 1458 256 = 36920093983 := by
  decide +kernel

theorem gridThree_slice_upper_0886 :
    gridThreeSlice 690 1458 256 ≤ 36920093983 := by
  have h := gridThreeSlice_le_base 690 1458 256
  rw [gridThree_base_slice_0886] at h
  exact h

theorem gridThree_base_slice_0887 :
    gridThreeBaseSlice 691 691 256 = 43319483672 := by
  decide +kernel

theorem gridThree_slice_upper_0887 :
    gridThreeSlice 691 691 256 ≤ 43319483672 := by
  have h := gridThreeSlice_le_base 691 691 256
  rw [gridThree_base_slice_0887] at h
  exact h

theorem gridThree_base_slice_0888 :
    gridThreeBaseSlice 691 947 256 = 11736673349 := by
  decide +kernel

theorem gridThree_slice_upper_0888 :
    gridThreeSlice 691 947 256 ≤ 11736673349 := by
  have h := gridThreeSlice_le_base 691 947 256
  rw [gridThree_base_slice_0888] at h
  exact h

theorem gridThree_base_slice_0889 :
    gridThreeBaseSlice 691 1203 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0889 :
    gridThreeSlice 691 1203 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 691 1203 256
  rw [gridThree_base_slice_0889] at h
  exact h

theorem gridThree_base_slice_0890 :
    gridThreeBaseSlice 691 1459 256 = 37298179405 := by
  decide +kernel

theorem gridThree_slice_upper_0890 :
    gridThreeSlice 691 1459 256 ≤ 37298179405 := by
  have h := gridThreeSlice_le_base 691 1459 256
  rw [gridThree_base_slice_0890] at h
  exact h

theorem gridThree_base_slice_0891 :
    gridThreeBaseSlice 692 692 256 = 43236786379 := by
  decide +kernel

theorem gridThree_slice_upper_0891 :
    gridThreeSlice 692 692 256 ≤ 43236786379 := by
  have h := gridThreeSlice_le_base 692 692 256
  rw [gridThree_base_slice_0891] at h
  exact h

theorem gridThree_base_slice_0892 :
    gridThreeBaseSlice 692 948 256 = 11571919577 := by
  decide +kernel

theorem gridThree_slice_upper_0892 :
    gridThreeSlice 692 948 256 ≤ 11571919577 := by
  have h := gridThreeSlice_le_base 692 948 256
  rw [gridThree_base_slice_0892] at h
  exact h

theorem gridThree_base_slice_0893 :
    gridThreeBaseSlice 692 1204 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0893 :
    gridThreeSlice 692 1204 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 692 1204 256
  rw [gridThree_base_slice_0893] at h
  exact h

theorem gridThree_base_slice_0894 :
    gridThreeBaseSlice 692 1460 256 = 37267017160 := by
  decide +kernel

theorem gridThree_slice_upper_0894 :
    gridThreeSlice 692 1460 256 ≤ 37267017160 := by
  have h := gridThreeSlice_le_base 692 1460 256
  rw [gridThree_base_slice_0894] at h
  exact h

theorem gridThree_base_slice_0895 :
    gridThreeBaseSlice 693 693 256 = 43154430326 := by
  decide +kernel

theorem gridThree_slice_upper_0895 :
    gridThreeSlice 693 693 256 ≤ 43154430326 := by
  have h := gridThreeSlice_le_base 693 693 256
  rw [gridThree_base_slice_0895] at h
  exact h

theorem gridThree_base_slice_0896 :
    gridThreeBaseSlice 693 949 256 = 11407620106 := by
  decide +kernel

theorem gridThree_slice_upper_0896 :
    gridThreeSlice 693 949 256 ≤ 11407620106 := by
  have h := gridThreeSlice_le_base 693 949 256
  rw [gridThree_base_slice_0896] at h
  exact h

theorem gridThree_base_slice_0897 :
    gridThreeBaseSlice 693 1205 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0897 :
    gridThreeSlice 693 1205 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 693 1205 256
  rw [gridThree_base_slice_0897] at h
  exact h

theorem gridThree_base_slice_0898 :
    gridThreeBaseSlice 693 1461 256 = 37644284797 := by
  decide +kernel

theorem gridThree_slice_upper_0898 :
    gridThreeSlice 693 1461 256 ≤ 37644284797 := by
  have h := gridThreeSlice_le_base 693 1461 256
  rw [gridThree_base_slice_0898] at h
  exact h

theorem gridThree_base_slice_0899 :
    gridThreeBaseSlice 694 694 256 = 43072413787 := by
  decide +kernel

theorem gridThree_slice_upper_0899 :
    gridThreeSlice 694 694 256 ≤ 43072413787 := by
  have h := gridThreeSlice_le_base 694 694 256
  rw [gridThree_base_slice_0899] at h
  exact h

theorem gridThree_base_slice_0900 :
    gridThreeBaseSlice 694 950 256 = 11243772613 := by
  decide +kernel

theorem gridThree_slice_upper_0900 :
    gridThreeSlice 694 950 256 ≤ 11243772613 := by
  have h := gridThreeSlice_le_base 694 950 256
  rw [gridThree_base_slice_0900] at h
  exact h

theorem gridThree_base_slice_0901 :
    gridThreeBaseSlice 694 1206 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0901 :
    gridThreeSlice 694 1206 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 694 1206 256
  rw [gridThree_base_slice_0901] at h
  exact h

theorem gridThree_base_slice_0902 :
    gridThreeBaseSlice 694 1462 256 = 37613008477 := by
  decide +kernel

theorem gridThree_slice_upper_0902 :
    gridThreeSlice 694 1462 256 ≤ 37613008477 := by
  have h := gridThreeSlice_le_base 694 1462 256
  rw [gridThree_base_slice_0902] at h
  exact h

theorem gridThree_base_slice_0903 :
    gridThreeBaseSlice 695 695 256 = 42990735000 := by
  decide +kernel

theorem gridThree_slice_upper_0903 :
    gridThreeSlice 695 695 256 ≤ 42990735000 := by
  have h := gridThreeSlice_le_base 695 695 256
  rw [gridThree_base_slice_0903] at h
  exact h

theorem gridThree_base_slice_0904 :
    gridThreeBaseSlice 695 951 256 = 11080374789 := by
  decide +kernel

theorem gridThree_slice_upper_0904 :
    gridThreeSlice 695 951 256 ≤ 11080374789 := by
  have h := gridThreeSlice_le_base 695 951 256
  rw [gridThree_base_slice_0904] at h
  exact h

theorem gridThree_base_slice_0905 :
    gridThreeBaseSlice 695 1207 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0905 :
    gridThreeSlice 695 1207 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 695 1207 256
  rw [gridThree_base_slice_0905] at h
  exact h

theorem gridThree_base_slice_0906 :
    gridThreeBaseSlice 695 1463 256 = 37989466407 := by
  decide +kernel

theorem gridThree_slice_upper_0906 :
    gridThreeSlice 695 1463 256 ≤ 37989466407 := by
  have h := gridThreeSlice_le_base 695 1463 256
  rw [gridThree_base_slice_0906] at h
  exact h

theorem gridThree_base_slice_0907 :
    gridThreeBaseSlice 696 696 256 = 42909392279 := by
  decide +kernel

theorem gridThree_slice_upper_0907 :
    gridThreeSlice 696 696 256 ≤ 42909392279 := by
  have h := gridThreeSlice_le_base 696 696 256
  rw [gridThree_base_slice_0907] at h
  exact h

theorem gridThree_base_slice_0908 :
    gridThreeBaseSlice 696 952 256 = 10917424346 := by
  decide +kernel

theorem gridThree_slice_upper_0908 :
    gridThreeSlice 696 952 256 ≤ 10917424346 := by
  have h := gridThreeSlice_le_base 696 952 256
  rw [gridThree_base_slice_0908] at h
  exact h

theorem gridThree_base_slice_0909 :
    gridThreeBaseSlice 696 1208 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0909 :
    gridThreeSlice 696 1208 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 696 1208 256
  rw [gridThree_base_slice_0909] at h
  exact h

theorem gridThree_base_slice_0910 :
    gridThreeBaseSlice 696 1464 256 = 37958079187 := by
  decide +kernel

theorem gridThree_slice_upper_0910 :
    gridThreeSlice 696 1464 256 ≤ 37958079187 := by
  have h := gridThreeSlice_le_base 696 1464 256
  rw [gridThree_base_slice_0910] at h
  exact h

theorem gridThree_base_slice_0911 :
    gridThreeBaseSlice 697 697 256 = 42828383912 := by
  decide +kernel

theorem gridThree_slice_upper_0911 :
    gridThreeSlice 697 697 256 ≤ 42828383912 := by
  have h := gridThreeSlice_le_base 697 697 256
  rw [gridThree_base_slice_0911] at h
  exact h

theorem gridThree_base_slice_0912 :
    gridThreeBaseSlice 697 953 256 = 10754918985 := by
  decide +kernel

theorem gridThree_slice_upper_0912 :
    gridThreeSlice 697 953 256 ≤ 10754918985 := by
  have h := gridThreeSlice_le_base 697 953 256
  rw [gridThree_base_slice_0912] at h
  exact h

theorem gridThree_base_slice_0913 :
    gridThreeBaseSlice 697 1209 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0913 :
    gridThreeSlice 697 1209 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 697 1209 256
  rw [gridThree_base_slice_0913] at h
  exact h

theorem gridThree_base_slice_0914 :
    gridThreeBaseSlice 697 1465 256 = 38333735396 := by
  decide +kernel

theorem gridThree_slice_upper_0914 :
    gridThreeSlice 697 1465 256 ≤ 38333735396 := by
  have h := gridThreeSlice_le_base 697 1465 256
  rw [gridThree_base_slice_0914] at h
  exact h

theorem gridThree_base_slice_0915 :
    gridThreeBaseSlice 698 698 256 = 42747708204 := by
  decide +kernel

theorem gridThree_slice_upper_0915 :
    gridThreeSlice 698 698 256 ≤ 42747708204 := by
  have h := gridThreeSlice_le_base 698 698 256
  rw [gridThree_base_slice_0915] at h
  exact h

theorem gridThree_base_slice_0916 :
    gridThreeBaseSlice 698 954 256 = 10592856450 := by
  decide +kernel

theorem gridThree_slice_upper_0916 :
    gridThreeSlice 698 954 256 ≤ 10592856450 := by
  have h := gridThreeSlice_le_base 698 954 256
  rw [gridThree_base_slice_0916] at h
  exact h

theorem gridThree_base_slice_0917 :
    gridThreeBaseSlice 698 1210 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0917 :
    gridThreeSlice 698 1210 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 698 1210 256
  rw [gridThree_base_slice_0917] at h
  exact h

theorem gridThree_base_slice_0918 :
    gridThreeBaseSlice 698 1466 256 = 38302240393 := by
  decide +kernel

theorem gridThree_slice_upper_0918 :
    gridThreeSlice 698 1466 256 ≤ 38302240393 := by
  have h := gridThreeSlice_le_base 698 1466 256
  rw [gridThree_base_slice_0918] at h
  exact h

theorem gridThree_base_slice_0919 :
    gridThreeBaseSlice 699 699 256 = 42667363465 := by
  decide +kernel

theorem gridThree_slice_upper_0919 :
    gridThreeSlice 699 699 256 ≤ 42667363465 := by
  have h := gridThreeSlice_le_base 699 699 256
  rw [gridThree_base_slice_0919] at h
  exact h

theorem gridThree_base_slice_0920 :
    gridThreeBaseSlice 699 955 256 = 10431234469 := by
  decide +kernel

theorem gridThree_slice_upper_0920 :
    gridThreeSlice 699 955 256 ≤ 10431234469 := by
  have h := gridThreeSlice_le_base 699 955 256
  rw [gridThree_base_slice_0920] at h
  exact h

theorem gridThree_base_slice_0921 :
    gridThreeBaseSlice 699 1211 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0921 :
    gridThreeSlice 699 1211 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 699 1211 256
  rw [gridThree_base_slice_0921] at h
  exact h

theorem gridThree_base_slice_0922 :
    gridThreeBaseSlice 699 1467 256 = 38677102802 := by
  decide +kernel

theorem gridThree_slice_upper_0922 :
    gridThreeSlice 699 1467 256 ≤ 38677102802 := by
  have h := gridThreeSlice_le_base 699 1467 256
  rw [gridThree_base_slice_0922] at h
  exact h

theorem gridThree_base_slice_0923 :
    gridThreeBaseSlice 700 700 256 = 42587348024 := by
  decide +kernel

theorem gridThree_slice_upper_0923 :
    gridThreeSlice 700 700 256 ≤ 42587348024 := by
  have h := gridThreeSlice_le_base 700 700 256
  rw [gridThree_base_slice_0923] at h
  exact h

theorem gridThree_base_slice_0924 :
    gridThreeBaseSlice 700 956 256 = 10270050809 := by
  decide +kernel

theorem gridThree_slice_upper_0924 :
    gridThreeSlice 700 956 256 ≤ 10270050809 := by
  have h := gridThreeSlice_le_base 700 956 256
  rw [gridThree_base_slice_0924] at h
  exact h

theorem gridThree_base_slice_0925 :
    gridThreeBaseSlice 700 1212 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0925 :
    gridThreeSlice 700 1212 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 700 1212 256
  rw [gridThree_base_slice_0925] at h
  exact h

theorem gridThree_base_slice_0926 :
    gridThreeBaseSlice 700 1468 256 = 38645503129 := by
  decide +kernel

theorem gridThree_slice_upper_0926 :
    gridThreeSlice 700 1468 256 ≤ 38645503129 := by
  have h := gridThreeSlice_le_base 700 1468 256
  rw [gridThree_base_slice_0926] at h
  exact h

theorem gridThree_base_slice_0927 :
    gridThreeBaseSlice 701 701 256 = 42507660254 := by
  decide +kernel

theorem gridThree_slice_upper_0927 :
    gridThreeSlice 701 701 256 ≤ 42507660254 := by
  have h := gridThreeSlice_le_base 701 701 256
  rw [gridThree_base_slice_0927] at h
  exact h

theorem gridThree_base_slice_0928 :
    gridThreeBaseSlice 701 957 256 = 10109303235 := by
  decide +kernel

theorem gridThree_slice_upper_0928 :
    gridThreeSlice 701 957 256 ≤ 10109303235 := by
  have h := gridThreeSlice_le_base 701 957 256
  rw [gridThree_base_slice_0928] at h
  exact h

theorem gridThree_base_slice_0929 :
    gridThreeBaseSlice 701 1213 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0929 :
    gridThreeSlice 701 1213 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 701 1213 256
  rw [gridThree_base_slice_0929] at h
  exact h

theorem gridThree_base_slice_0930 :
    gridThreeBaseSlice 701 1469 256 = 39019579585 := by
  decide +kernel

theorem gridThree_slice_upper_0930 :
    gridThreeSlice 701 1469 256 ≤ 39019579585 := by
  have h := gridThreeSlice_le_base 701 1469 256
  rw [gridThree_base_slice_0930] at h
  exact h

theorem gridThree_base_slice_0931 :
    gridThreeBaseSlice 702 702 256 = 42428298460 := by
  decide +kernel

theorem gridThree_slice_upper_0931 :
    gridThreeSlice 702 702 256 ≤ 42428298460 := by
  have h := gridThreeSlice_le_base 702 702 256
  rw [gridThree_base_slice_0931] at h
  exact h

theorem gridThree_base_slice_0932 :
    gridThreeBaseSlice 702 958 256 = 9948989527 := by
  decide +kernel

theorem gridThree_slice_upper_0932 :
    gridThreeSlice 702 958 256 ≤ 9948989527 := by
  have h := gridThreeSlice_le_base 702 958 256
  rw [gridThree_base_slice_0932] at h
  exact h

theorem gridThree_base_slice_0933 :
    gridThreeBaseSlice 702 1214 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0933 :
    gridThreeSlice 702 1214 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 702 1214 256
  rw [gridThree_base_slice_0933] at h
  exact h

theorem gridThree_base_slice_0934 :
    gridThreeBaseSlice 702 1470 256 = 38987878287 := by
  decide +kernel

theorem gridThree_slice_upper_0934 :
    gridThreeSlice 702 1470 256 ≤ 38987878287 := by
  have h := gridThreeSlice_le_base 702 1470 256
  rw [gridThree_base_slice_0934] at h
  exact h

theorem gridThree_base_slice_0935 :
    gridThreeBaseSlice 703 703 256 = 42349261036 := by
  decide +kernel

theorem gridThree_slice_upper_0935 :
    gridThreeSlice 703 703 256 ≤ 42349261036 := by
  have h := gridThreeSlice_le_base 703 703 256
  rw [gridThree_base_slice_0935] at h
  exact h

theorem gridThree_base_slice_0936 :
    gridThreeBaseSlice 703 959 256 = 9789107486 := by
  decide +kernel

theorem gridThree_slice_upper_0936 :
    gridThreeSlice 703 959 256 ≤ 9789107486 := by
  have h := gridThreeSlice_le_base 703 959 256
  rw [gridThree_base_slice_0936] at h
  exact h

theorem gridThree_base_slice_0937 :
    gridThreeBaseSlice 703 1215 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0937 :
    gridThreeSlice 703 1215 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 703 1215 256
  rw [gridThree_base_slice_0937] at h
  exact h

theorem gridThree_base_slice_0938 :
    gridThreeBaseSlice 703 1471 256 = 39361176555 := by
  decide +kernel

theorem gridThree_slice_upper_0938 :
    gridThreeSlice 703 1471 256 ≤ 39361176555 := by
  have h := gridThreeSlice_le_base 703 1471 256
  rw [gridThree_base_slice_0938] at h
  exact h

theorem gridThree_base_slice_0939 :
    gridThreeBaseSlice 704 704 256 = 42270546350 := by
  decide +kernel

theorem gridThree_slice_upper_0939 :
    gridThreeSlice 704 704 256 ≤ 42270546350 := by
  have h := gridThreeSlice_le_base 704 704 256
  rw [gridThree_base_slice_0939] at h
  exact h

theorem gridThree_base_slice_0940 :
    gridThreeBaseSlice 704 960 256 = 9629654913 := by
  decide +kernel

theorem gridThree_slice_upper_0940 :
    gridThreeSlice 704 960 256 ≤ 9629654913 := by
  have h := gridThreeSlice_le_base 704 960 256
  rw [gridThree_base_slice_0940] at h
  exact h

theorem gridThree_base_slice_0941 :
    gridThreeBaseSlice 704 1216 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0941 :
    gridThreeSlice 704 1216 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 704 1216 256
  rw [gridThree_base_slice_0941] at h
  exact h

theorem gridThree_base_slice_0942 :
    gridThreeBaseSlice 704 1472 256 = 39329376647 := by
  decide +kernel

theorem gridThree_slice_upper_0942 :
    gridThreeSlice 704 1472 256 ≤ 39329376647 := by
  have h := gridThreeSlice_le_base 704 1472 256
  rw [gridThree_base_slice_0942] at h
  exact h

theorem gridThree_base_slice_0943 :
    gridThreeBaseSlice 705 705 256 = 42192152767 := by
  decide +kernel

theorem gridThree_slice_upper_0943 :
    gridThreeSlice 705 705 256 ≤ 42192152767 := by
  have h := gridThreeSlice_le_base 705 705 256
  rw [gridThree_base_slice_0943] at h
  exact h

theorem gridThree_base_slice_0944 :
    gridThreeBaseSlice 705 961 256 = 9470629621 := by
  decide +kernel

theorem gridThree_slice_upper_0944 :
    gridThreeSlice 705 961 256 ≤ 9470629621 := by
  have h := gridThreeSlice_le_base 705 961 256
  rw [gridThree_base_slice_0944] at h
  exact h

theorem gridThree_base_slice_0945 :
    gridThreeBaseSlice 705 1217 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0945 :
    gridThreeSlice 705 1217 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 705 1217 256
  rw [gridThree_base_slice_0945] at h
  exact h

theorem gridThree_base_slice_0946 :
    gridThreeBaseSlice 705 1473 256 = 39701904425 := by
  decide +kernel

theorem gridThree_slice_upper_0946 :
    gridThreeSlice 705 1473 256 ≤ 39701904425 := by
  have h := gridThreeSlice_le_base 705 1473 256
  rw [gridThree_base_slice_0946] at h
  exact h

theorem gridThree_base_slice_0947 :
    gridThreeBaseSlice 706 706 256 = 42114078703 := by
  decide +kernel

theorem gridThree_slice_upper_0947 :
    gridThreeSlice 706 706 256 ≤ 42114078703 := by
  have h := gridThreeSlice_le_base 706 706 256
  rw [gridThree_base_slice_0947] at h
  exact h

theorem gridThree_base_slice_0948 :
    gridThreeBaseSlice 706 962 256 = 9312029449 := by
  decide +kernel

theorem gridThree_slice_upper_0948 :
    gridThreeSlice 706 962 256 ≤ 9312029449 := by
  have h := gridThreeSlice_le_base 706 962 256
  rw [gridThree_base_slice_0948] at h
  exact h

theorem gridThree_base_slice_0949 :
    gridThreeBaseSlice 706 1218 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0949 :
    gridThreeSlice 706 1218 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 706 1218 256
  rw [gridThree_base_slice_0949] at h
  exact h

theorem gridThree_base_slice_0950 :
    gridThreeBaseSlice 706 1474 256 = 39670008895 := by
  decide +kernel

theorem gridThree_slice_upper_0950 :
    gridThreeSlice 706 1474 256 ≤ 39670008895 := by
  have h := gridThreeSlice_le_base 706 1474 256
  rw [gridThree_base_slice_0950] at h
  exact h

theorem gridThree_base_slice_0951 :
    gridThreeBaseSlice 707 707 256 = 42036322557 := by
  decide +kernel

theorem gridThree_slice_upper_0951 :
    gridThreeSlice 707 707 256 ≤ 42036322557 := by
  have h := gridThreeSlice_le_base 707 707 256
  rw [gridThree_base_slice_0951] at h
  exact h

theorem gridThree_base_slice_0952 :
    gridThreeBaseSlice 707 963 256 = 9153852241 := by
  decide +kernel

theorem gridThree_slice_upper_0952 :
    gridThreeSlice 707 963 256 ≤ 9153852241 := by
  have h := gridThreeSlice_le_base 707 963 256
  rw [gridThree_base_slice_0952] at h
  exact h

theorem gridThree_base_slice_0953 :
    gridThreeBaseSlice 707 1219 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0953 :
    gridThreeSlice 707 1219 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 707 1219 256
  rw [gridThree_base_slice_0953] at h
  exact h

theorem gridThree_base_slice_0954 :
    gridThreeBaseSlice 707 1475 256 = 40041773806 := by
  decide +kernel

theorem gridThree_slice_upper_0954 :
    gridThreeSlice 707 1475 256 ≤ 40041773806 := by
  have h := gridThreeSlice_le_base 707 1475 256
  rw [gridThree_base_slice_0954] at h
  exact h

theorem gridThree_base_slice_0955 :
    gridThreeBaseSlice 708 708 256 = 41958882744 := by
  decide +kernel

theorem gridThree_slice_upper_0955 :
    gridThreeSlice 708 708 256 ≤ 41958882744 := by
  have h := gridThreeSlice_le_base 708 708 256
  rw [gridThree_base_slice_0955] at h
  exact h

theorem gridThree_base_slice_0956 :
    gridThreeBaseSlice 708 964 256 = 8996095852 := by
  decide +kernel

theorem gridThree_slice_upper_0956 :
    gridThreeSlice 708 964 256 ≤ 8996095852 := by
  have h := gridThreeSlice_le_base 708 964 256
  rw [gridThree_base_slice_0956] at h
  exact h

theorem gridThree_base_slice_0957 :
    gridThreeBaseSlice 708 1220 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0957 :
    gridThreeSlice 708 1220 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 708 1220 256
  rw [gridThree_base_slice_0957] at h
  exact h

theorem gridThree_base_slice_0958 :
    gridThreeBaseSlice 708 1476 256 = 40009785600 := by
  decide +kernel

theorem gridThree_slice_upper_0958 :
    gridThreeSlice 708 1476 256 ≤ 40009785600 := by
  have h := gridThreeSlice_le_base 708 1476 256
  rw [gridThree_base_slice_0958] at h
  exact h

theorem gridThree_base_slice_0959 :
    gridThreeBaseSlice 709 709 256 = 41881757696 := by
  decide +kernel

theorem gridThree_slice_upper_0959 :
    gridThreeSlice 709 709 256 ≤ 41881757696 := by
  have h := gridThreeSlice_le_base 709 709 256
  rw [gridThree_base_slice_0959] at h
  exact h

theorem gridThree_base_slice_0960 :
    gridThreeBaseSlice 709 965 256 = 8838758151 := by
  decide +kernel

theorem gridThree_slice_upper_0960 :
    gridThreeSlice 709 965 256 ≤ 8838758151 := by
  have h := gridThreeSlice_le_base 709 965 256
  rw [gridThree_base_slice_0960] at h
  exact h

theorem gridThree_base_slice_0961 :
    gridThreeBaseSlice 709 1221 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0961 :
    gridThreeSlice 709 1221 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 709 1221 256
  rw [gridThree_base_slice_0961] at h
  exact h

theorem gridThree_base_slice_0962 :
    gridThreeBaseSlice 709 1477 256 = 40380795181 := by
  decide +kernel

theorem gridThree_slice_upper_0962 :
    gridThreeSlice 709 1477 256 ≤ 40380795181 := by
  have h := gridThreeSlice_le_base 709 1477 256
  rw [gridThree_base_slice_0962] at h
  exact h

theorem gridThree_base_slice_0963 :
    gridThreeBaseSlice 710 710 256 = 41804945853 := by
  decide +kernel

theorem gridThree_slice_upper_0963 :
    gridThreeSlice 710 710 256 ≤ 41804945853 := by
  have h := gridThreeSlice_le_base 710 710 256
  rw [gridThree_base_slice_0963] at h
  exact h

theorem gridThree_base_slice_0964 :
    gridThreeBaseSlice 710 966 256 = 8681837018 := by
  decide +kernel

theorem gridThree_slice_upper_0964 :
    gridThreeSlice 710 966 256 ≤ 8681837018 := by
  have h := gridThreeSlice_le_base 710 966 256
  rw [gridThree_base_slice_0964] at h
  exact h

theorem gridThree_base_slice_0965 :
    gridThreeBaseSlice 710 1222 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0965 :
    gridThreeSlice 710 1222 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 710 1222 256
  rw [gridThree_base_slice_0965] at h
  exact h

theorem gridThree_base_slice_0966 :
    gridThreeBaseSlice 710 1478 256 = 40348717225 := by
  decide +kernel

theorem gridThree_slice_upper_0966 :
    gridThreeSlice 710 1478 256 ≤ 40348717225 := by
  have h := gridThreeSlice_le_base 710 1478 256
  rw [gridThree_base_slice_0966] at h
  exact h

theorem gridThree_base_slice_0967 :
    gridThreeBaseSlice 711 711 256 = 41728445642 := by
  decide +kernel

theorem gridThree_slice_upper_0967 :
    gridThreeSlice 711 711 256 ≤ 41728445642 := by
  have h := gridThreeSlice_le_base 711 711 256
  rw [gridThree_base_slice_0967] at h
  exact h

theorem gridThree_base_slice_0968 :
    gridThreeBaseSlice 711 967 256 = 8525330341 := by
  decide +kernel

theorem gridThree_slice_upper_0968 :
    gridThreeSlice 711 967 256 ≤ 8525330341 := by
  have h := gridThreeSlice_le_base 711 967 256
  rw [gridThree_base_slice_0968] at h
  exact h

theorem gridThree_base_slice_0969 :
    gridThreeBaseSlice 711 1223 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0969 :
    gridThreeSlice 711 1223 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 711 1223 256
  rw [gridThree_base_slice_0969] at h
  exact h

theorem gridThree_base_slice_0970 :
    gridThreeBaseSlice 711 1479 256 = 40718978960 := by
  decide +kernel

theorem gridThree_slice_upper_0970 :
    gridThreeSlice 711 1479 256 ≤ 40718978960 := by
  have h := gridThreeSlice_le_base 711 1479 256
  rw [gridThree_base_slice_0970] at h
  exact h

theorem gridThree_base_slice_0971 :
    gridThreeBaseSlice 712 712 256 = 41652255542 := by
  decide +kernel

theorem gridThree_slice_upper_0971 :
    gridThreeSlice 712 712 256 ≤ 41652255542 := by
  have h := gridThreeSlice_le_base 712 712 256
  rw [gridThree_base_slice_0971] at h
  exact h

theorem gridThree_base_slice_0972 :
    gridThreeBaseSlice 712 968 256 = 8369236031 := by
  decide +kernel

theorem gridThree_slice_upper_0972 :
    gridThreeSlice 712 968 256 ≤ 8369236031 := by
  have h := gridThreeSlice_le_base 712 968 256
  rw [gridThree_base_slice_0972] at h
  exact h

theorem gridThree_base_slice_0973 :
    gridThreeBaseSlice 712 1224 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0973 :
    gridThreeSlice 712 1224 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 712 1224 256
  rw [gridThree_base_slice_0973] at h
  exact h

theorem gridThree_base_slice_0974 :
    gridThreeBaseSlice 712 1480 256 = 40686814125 := by
  decide +kernel

theorem gridThree_slice_upper_0974 :
    gridThreeSlice 712 1480 256 ≤ 40686814125 := by
  have h := gridThreeSlice_le_base 712 1480 256
  rw [gridThree_base_slice_0974] at h
  exact h

theorem gridThree_base_slice_0975 :
    gridThreeBaseSlice 713 713 256 = 41576374021 := by
  decide +kernel

theorem gridThree_slice_upper_0975 :
    gridThreeSlice 713 713 256 ≤ 41576374021 := by
  have h := gridThreeSlice_le_base 713 713 256
  rw [gridThree_base_slice_0975] at h
  exact h

theorem gridThree_base_slice_0976 :
    gridThreeBaseSlice 713 969 256 = 8213551999 := by
  decide +kernel

theorem gridThree_slice_upper_0976 :
    gridThreeSlice 713 969 256 ≤ 8213551999 := by
  have h := gridThreeSlice_le_base 713 969 256
  rw [gridThree_base_slice_0976] at h
  exact h

theorem gridThree_base_slice_0977 :
    gridThreeBaseSlice 713 1225 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0977 :
    gridThreeSlice 713 1225 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 713 1225 256
  rw [gridThree_base_slice_0977] at h
  exact h

theorem gridThree_base_slice_0978 :
    gridThreeBaseSlice 713 1481 256 = 41056335416 := by
  decide +kernel

theorem gridThree_slice_upper_0978 :
    gridThreeSlice 713 1481 256 ≤ 41056335416 := by
  have h := gridThreeSlice_le_base 713 1481 256
  rw [gridThree_base_slice_0978] at h
  exact h

theorem gridThree_base_slice_0979 :
    gridThreeBaseSlice 714 714 256 = 41500799534 := by
  decide +kernel

theorem gridThree_slice_upper_0979 :
    gridThreeSlice 714 714 256 ≤ 41500799534 := by
  have h := gridThreeSlice_le_base 714 714 256
  rw [gridThree_base_slice_0979] at h
  exact h

theorem gridThree_base_slice_0980 :
    gridThreeBaseSlice 714 970 256 = 8058276172 := by
  decide +kernel

theorem gridThree_slice_upper_0980 :
    gridThreeSlice 714 970 256 ≤ 8058276172 := by
  have h := gridThreeSlice_le_base 714 970 256
  rw [gridThree_base_slice_0980] at h
  exact h

theorem gridThree_base_slice_0981 :
    gridThreeBaseSlice 714 1226 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0981 :
    gridThreeSlice 714 1226 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 714 1226 256
  rw [gridThree_base_slice_0981] at h
  exact h

theorem gridThree_base_slice_0982 :
    gridThreeBaseSlice 714 1482 256 = 41024086564 := by
  decide +kernel

theorem gridThree_slice_upper_0982 :
    gridThreeSlice 714 1482 256 ≤ 41024086564 := by
  have h := gridThreeSlice_le_base 714 1482 256
  rw [gridThree_base_slice_0982] at h
  exact h

theorem gridThree_base_slice_0983 :
    gridThreeBaseSlice 715 715 256 = 41425530592 := by
  decide +kernel

theorem gridThree_slice_upper_0983 :
    gridThreeSlice 715 715 256 ≤ 41425530592 := by
  have h := gridThreeSlice_le_base 715 715 256
  rw [gridThree_base_slice_0983] at h
  exact h

theorem gridThree_base_slice_0984 :
    gridThreeBaseSlice 715 971 256 = 7903406492 := by
  decide +kernel

theorem gridThree_slice_upper_0984 :
    gridThreeSlice 715 971 256 ≤ 7903406492 := by
  have h := gridThreeSlice_le_base 715 971 256
  rw [gridThree_base_slice_0984] at h
  exact h

theorem gridThree_base_slice_0985 :
    gridThreeBaseSlice 715 1227 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0985 :
    gridThreeSlice 715 1227 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 715 1227 256
  rw [gridThree_base_slice_0985] at h
  exact h

theorem gridThree_base_slice_0986 :
    gridThreeBaseSlice 715 1483 256 = 41392874748 := by
  decide +kernel

theorem gridThree_slice_upper_0986 :
    gridThreeSlice 715 1483 256 ≤ 41392874748 := by
  have h := gridThreeSlice_le_base 715 1483 256
  rw [gridThree_base_slice_0986] at h
  exact h

theorem gridThree_base_slice_0987 :
    gridThreeBaseSlice 716 716 256 = 41350565691 := by
  decide +kernel

theorem gridThree_slice_upper_0987 :
    gridThreeSlice 716 716 256 ≤ 41350565691 := by
  have h := gridThreeSlice_le_base 716 716 256
  rw [gridThree_base_slice_0987] at h
  exact h

theorem gridThree_base_slice_0988 :
    gridThreeBaseSlice 716 972 256 = 7748940906 := by
  decide +kernel

theorem gridThree_slice_upper_0988 :
    gridThreeSlice 716 972 256 ≤ 7748940906 := by
  have h := gridThreeSlice_le_base 716 972 256
  rw [gridThree_base_slice_0988] at h
  exact h

theorem gridThree_base_slice_0989 :
    gridThreeBaseSlice 716 1228 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0989 :
    gridThreeSlice 716 1228 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 716 1228 256
  rw [gridThree_base_slice_0989] at h
  exact h

theorem gridThree_base_slice_0990 :
    gridThreeBaseSlice 716 1484 256 = 41360544680 := by
  decide +kernel

theorem gridThree_slice_upper_0990 :
    gridThreeSlice 716 1484 256 ≤ 41360544680 := by
  have h := gridThreeSlice_le_base 716 1484 256
  rw [gridThree_base_slice_0990] at h
  exact h

theorem gridThree_base_slice_0991 :
    gridThreeBaseSlice 717 717 256 = 41275903333 := by
  decide +kernel

theorem gridThree_slice_upper_0991 :
    gridThreeSlice 717 717 256 ≤ 41275903333 := by
  have h := gridThreeSlice_le_base 717 717 256
  rw [gridThree_base_slice_0991] at h
  exact h

theorem gridThree_base_slice_0992 :
    gridThreeBaseSlice 717 973 256 = 7594877381 := by
  decide +kernel

theorem gridThree_slice_upper_0992 :
    gridThreeSlice 717 973 256 ≤ 7594877381 := by
  have h := gridThreeSlice_le_base 717 973 256
  rw [gridThree_base_slice_0992] at h
  exact h

theorem gridThree_base_slice_0993 :
    gridThreeBaseSlice 717 1229 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0993 :
    gridThreeSlice 717 1229 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 717 1229 256
  rw [gridThree_base_slice_0993] at h
  exact h

theorem gridThree_base_slice_0994 :
    gridThreeBaseSlice 717 1485 256 = 41728607043 := by
  decide +kernel

theorem gridThree_slice_upper_0994 :
    gridThreeSlice 717 1485 256 ≤ 41728607043 := by
  have h := gridThreeSlice_le_base 717 1485 256
  rw [gridThree_base_slice_0994] at h
  exact h

theorem gridThree_base_slice_0995 :
    gridThreeBaseSlice 718 718 256 = 41201542036 := by
  decide +kernel

theorem gridThree_slice_upper_0995 :
    gridThreeSlice 718 718 256 ≤ 41201542036 := by
  have h := gridThreeSlice_le_base 718 718 256
  rw [gridThree_base_slice_0995] at h
  exact h

theorem gridThree_base_slice_0996 :
    gridThreeBaseSlice 718 974 256 = 7441213893 := by
  decide +kernel

theorem gridThree_slice_upper_0996 :
    gridThreeSlice 718 974 256 ≤ 7441213893 := by
  have h := gridThreeSlice_le_base 718 974 256
  rw [gridThree_base_slice_0996] at h
  exact h

theorem gridThree_base_slice_0997 :
    gridThreeBaseSlice 718 1230 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_0997 :
    gridThreeSlice 718 1230 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 718 1230 256
  rw [gridThree_base_slice_0997] at h
  exact h

theorem gridThree_base_slice_0998 :
    gridThreeBaseSlice 718 1486 256 = 41696198540 := by
  decide +kernel

theorem gridThree_slice_upper_0998 :
    gridThreeSlice 718 1486 256 ≤ 41696198540 := by
  have h := gridThreeSlice_le_base 718 1486 256
  rw [gridThree_base_slice_0998] at h
  exact h

theorem gridThree_base_slice_0999 :
    gridThreeBaseSlice 719 719 256 = 41127480330 := by
  decide +kernel

theorem gridThree_slice_upper_0999 :
    gridThreeSlice 719 719 256 ≤ 41127480330 := by
  have h := gridThreeSlice_le_base 719 719 256
  rw [gridThree_base_slice_0999] at h
  exact h

theorem gridThree_base_slice_1000 :
    gridThreeBaseSlice 719 975 256 = 7287948421 := by
  decide +kernel

theorem gridThree_slice_upper_1000 :
    gridThreeSlice 719 975 256 ≤ 7287948421 := by
  have h := gridThreeSlice_le_base 719 975 256
  rw [gridThree_base_slice_1000] at h
  exact h

theorem gridThree_base_slice_1001 :
    gridThreeBaseSlice 719 1231 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1001 :
    gridThreeSlice 719 1231 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 719 1231 256
  rw [gridThree_base_slice_1001] at h
  exact h

theorem gridThree_base_slice_1002 :
    gridThreeBaseSlice 719 1487 256 = 42063542264 := by
  decide +kernel

theorem gridThree_slice_upper_1002 :
    gridThreeSlice 719 1487 256 ≤ 42063542264 := by
  have h := gridThreeSlice_le_base 719 1487 256
  rw [gridThree_base_slice_1002] at h
  exact h

theorem gridThree_base_slice_1003 :
    gridThreeBaseSlice 720 720 256 = 41053716737 := by
  decide +kernel

theorem gridThree_slice_upper_1003 :
    gridThreeSlice 720 720 256 ≤ 41053716737 := by
  have h := gridThreeSlice_le_base 720 720 256
  rw [gridThree_base_slice_1003] at h
  exact h

theorem gridThree_base_slice_1004 :
    gridThreeBaseSlice 720 976 256 = 7135078960 := by
  decide +kernel

theorem gridThree_slice_upper_1004 :
    gridThreeSlice 720 976 256 ≤ 7135078960 := by
  have h := gridThreeSlice_le_base 720 976 256
  rw [gridThree_base_slice_1004] at h
  exact h

theorem gridThree_base_slice_1005 :
    gridThreeBaseSlice 720 1232 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1005 :
    gridThreeSlice 720 1232 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 720 1232 256
  rw [gridThree_base_slice_1005] at h
  exact h

theorem gridThree_base_slice_1006 :
    gridThreeBaseSlice 720 1488 256 = 42031058090 := by
  decide +kernel

theorem gridThree_slice_upper_1006 :
    gridThreeSlice 720 1488 256 ≤ 42031058090 := by
  have h := gridThreeSlice_le_base 720 1488 256
  rw [gridThree_base_slice_1006] at h
  exact h

theorem gridThree_base_slice_1007 :
    gridThreeBaseSlice 721 721 256 = 40980249837 := by
  decide +kernel

theorem gridThree_slice_upper_1007 :
    gridThreeSlice 721 721 256 ≤ 40980249837 := by
  have h := gridThreeSlice_le_base 721 721 256
  rw [gridThree_base_slice_1007] at h
  exact h

theorem gridThree_base_slice_1008 :
    gridThreeBaseSlice 721 977 256 = 6982603514 := by
  decide +kernel

theorem gridThree_slice_upper_1008 :
    gridThreeSlice 721 977 256 ≤ 6982603514 := by
  have h := gridThreeSlice_le_base 721 977 256
  rw [gridThree_base_slice_1008] at h
  exact h

theorem gridThree_base_slice_1009 :
    gridThreeBaseSlice 721 1233 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1009 :
    gridThreeSlice 721 1233 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 721 1233 256
  rw [gridThree_base_slice_1009] at h
  exact h

theorem gridThree_base_slice_1010 :
    gridThreeBaseSlice 721 1489 256 = 42397690322 := by
  decide +kernel

theorem gridThree_slice_upper_1010 :
    gridThreeSlice 721 1489 256 ≤ 42397690322 := by
  have h := gridThreeSlice_le_base 721 1489 256
  rw [gridThree_base_slice_1010] at h
  exact h

theorem gridThree_base_slice_1011 :
    gridThreeBaseSlice 722 722 256 = 40907078151 := by
  decide +kernel

theorem gridThree_slice_upper_1011 :
    gridThreeSlice 722 722 256 ≤ 40907078151 := by
  have h := gridThreeSlice_le_base 722 722 256
  rw [gridThree_base_slice_1011] at h
  exact h

theorem gridThree_base_slice_1012 :
    gridThreeBaseSlice 722 978 256 = 6830520112 := by
  decide +kernel

theorem gridThree_slice_upper_1012 :
    gridThreeSlice 722 978 256 ≤ 6830520112 := by
  have h := gridThreeSlice_le_base 722 978 256
  rw [gridThree_base_slice_1012] at h
  exact h

theorem gridThree_base_slice_1013 :
    gridThreeBaseSlice 722 1234 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1013 :
    gridThreeSlice 722 1234 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 722 1234 256
  rw [gridThree_base_slice_1013] at h
  exact h

theorem gridThree_base_slice_1014 :
    gridThreeBaseSlice 722 1490 256 = 42365133184 := by
  decide +kernel

theorem gridThree_slice_upper_1014 :
    gridThreeSlice 722 1490 256 ≤ 42365133184 := by
  have h := gridThreeSlice_le_base 722 1490 256
  rw [gridThree_base_slice_1014] at h
  exact h

theorem gridThree_base_slice_1015 :
    gridThreeBaseSlice 723 723 256 = 40834200264 := by
  decide +kernel

theorem gridThree_slice_upper_1015 :
    gridThreeSlice 723 723 256 ≤ 40834200264 := by
  have h := gridThreeSlice_le_base 723 723 256
  rw [gridThree_base_slice_1015] at h
  exact h

theorem gridThree_base_slice_1016 :
    gridThreeBaseSlice 723 979 256 = 6678826775 := by
  decide +kernel

theorem gridThree_slice_upper_1016 :
    gridThreeSlice 723 979 256 ≤ 6678826775 := by
  have h := gridThreeSlice_le_base 723 979 256
  rw [gridThree_base_slice_1016] at h
  exact h

theorem gridThree_base_slice_1017 :
    gridThreeBaseSlice 723 1235 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1017 :
    gridThreeSlice 723 1235 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 723 1235 256
  rw [gridThree_base_slice_1017] at h
  exact h

theorem gridThree_base_slice_1018 :
    gridThreeBaseSlice 723 1491 256 = 42731061003 := by
  decide +kernel

theorem gridThree_slice_upper_1018 :
    gridThreeSlice 723 1491 256 ≤ 42731061003 := by
  have h := gridThreeSlice_le_base 723 1491 256
  rw [gridThree_base_slice_1018] at h
  exact h

theorem gridThree_base_slice_1019 :
    gridThreeBaseSlice 724 724 256 = 40761614754 := by
  decide +kernel

theorem gridThree_slice_upper_1019 :
    gridThreeSlice 724 724 256 ≤ 40761614754 := by
  have h := gridThreeSlice_le_base 724 724 256
  rw [gridThree_base_slice_1019] at h
  exact h

theorem gridThree_base_slice_1020 :
    gridThreeBaseSlice 724 980 256 = 6527521545 := by
  decide +kernel

theorem gridThree_slice_upper_1020 :
    gridThreeSlice 724 980 256 ≤ 6527521545 := by
  have h := gridThreeSlice_le_base 724 980 256
  rw [gridThree_base_slice_1020] at h
  exact h

theorem gridThree_base_slice_1021 :
    gridThreeBaseSlice 724 1236 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1021 :
    gridThreeSlice 724 1236 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 724 1236 256
  rw [gridThree_base_slice_1021] at h
  exact h

theorem gridThree_base_slice_1022 :
    gridThreeBaseSlice 724 1492 256 = 42698433597 := by
  decide +kernel

theorem gridThree_slice_upper_1022 :
    gridThreeSlice 724 1492 256 ≤ 42698433597 := by
  have h := gridThreeSlice_le_base 724 1492 256
  rw [gridThree_base_slice_1022] at h
  exact h

theorem gridThree_base_slice_1023 :
    gridThreeBaseSlice 725 725 256 = 40689320184 := by
  decide +kernel

theorem gridThree_slice_upper_1023 :
    gridThreeSlice 725 725 256 ≤ 40689320184 := by
  have h := gridThreeSlice_le_base 725 725 256
  rw [gridThree_base_slice_1023] at h
  exact h

end GoldbachChowla.Certificate
