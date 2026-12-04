import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_1792 :
    gridThreeBaseSlice 938 1194 256 = 30174039591 := by
  decide +kernel

theorem gridThree_slice_upper_1792 :
    gridThreeSlice 938 1194 256 ≤ 30174039591 := by
  have h := gridThreeSlice_le_base 938 1194 256
  rw [gridThree_base_slice_1792] at h
  exact h

theorem gridThree_base_slice_1793 :
    gridThreeBaseSlice 938 1450 256 = 45344206976 := by
  decide +kernel

theorem gridThree_slice_upper_1793 :
    gridThreeSlice 938 1450 256 ≤ 45344206976 := by
  have h := gridThreeSlice_le_base 938 1450 256
  rw [gridThree_base_slice_1793] at h
  exact h

theorem gridThree_base_slice_1794 :
    gridThreeBaseSlice 939 939 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1794 :
    gridThreeSlice 939 939 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 939 939 256
  rw [gridThree_base_slice_1794] at h
  exact h

theorem gridThree_base_slice_1795 :
    gridThreeBaseSlice 939 1195 256 = 30869155769 := by
  decide +kernel

theorem gridThree_slice_upper_1795 :
    gridThreeSlice 939 1195 256 ≤ 30869155769 := by
  have h := gridThreeSlice_le_base 939 1195 256
  rw [gridThree_base_slice_1795] at h
  exact h

theorem gridThree_base_slice_1796 :
    gridThreeBaseSlice 939 1451 256 = 44970426576 := by
  decide +kernel

theorem gridThree_slice_upper_1796 :
    gridThreeSlice 939 1451 256 ≤ 44970426576 := by
  have h := gridThreeSlice_le_base 939 1451 256
  rw [gridThree_base_slice_1796] at h
  exact h

theorem gridThree_base_slice_1797 :
    gridThreeBaseSlice 940 940 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1797 :
    gridThreeSlice 940 940 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 940 940 256
  rw [gridThree_base_slice_1797] at h
  exact h

theorem gridThree_base_slice_1798 :
    gridThreeBaseSlice 940 1196 256 = 31563651367 := by
  decide +kernel

theorem gridThree_slice_upper_1798 :
    gridThreeSlice 940 1196 256 ≤ 31563651367 := by
  have h := gridThreeSlice_le_base 940 1196 256
  rw [gridThree_base_slice_1798] at h
  exact h

theorem gridThree_base_slice_1799 :
    gridThreeBaseSlice 940 1452 256 = 44247113304 := by
  decide +kernel

theorem gridThree_slice_upper_1799 :
    gridThreeSlice 940 1452 256 ≤ 44247113304 := by
  have h := gridThreeSlice_le_base 940 1452 256
  rw [gridThree_base_slice_1799] at h
  exact h

theorem gridThree_base_slice_1800 :
    gridThreeBaseSlice 941 941 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1800 :
    gridThreeSlice 941 941 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 941 941 256
  rw [gridThree_base_slice_1800] at h
  exact h

theorem gridThree_base_slice_1801 :
    gridThreeBaseSlice 941 1197 256 = 32257530467 := by
  decide +kernel

theorem gridThree_slice_upper_1801 :
    gridThreeSlice 941 1197 256 ≤ 32257530467 := by
  have h := gridThreeSlice_le_base 941 1197 256
  rw [gridThree_base_slice_1801] at h
  exact h

theorem gridThree_base_slice_1802 :
    gridThreeBaseSlice 941 1453 256 = 43874382106 := by
  decide +kernel

theorem gridThree_slice_upper_1802 :
    gridThreeSlice 941 1453 256 ≤ 43874382106 := by
  have h := gridThreeSlice_le_base 941 1453 256
  rw [gridThree_base_slice_1802] at h
  exact h

theorem gridThree_base_slice_1803 :
    gridThreeBaseSlice 942 942 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1803 :
    gridThreeSlice 942 942 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 942 942 256
  rw [gridThree_base_slice_1803] at h
  exact h

theorem gridThree_base_slice_1804 :
    gridThreeBaseSlice 942 1198 256 = 32950797149 := by
  decide +kernel

theorem gridThree_slice_upper_1804 :
    gridThreeSlice 942 1198 256 ≤ 32950797149 := by
  have h := gridThreeSlice_le_base 942 1198 256
  rw [gridThree_base_slice_1804] at h
  exact h

theorem gridThree_base_slice_1805 :
    gridThreeBaseSlice 942 1454 256 = 43152412037 := by
  decide +kernel

theorem gridThree_slice_upper_1805 :
    gridThreeSlice 942 1454 256 ≤ 43152412037 := by
  have h := gridThreeSlice_le_base 942 1454 256
  rw [gridThree_base_slice_1805] at h
  exact h

theorem gridThree_base_slice_1806 :
    gridThreeBaseSlice 943 943 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1806 :
    gridThreeSlice 943 943 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 943 943 256
  rw [gridThree_base_slice_1806] at h
  exact h

theorem gridThree_base_slice_1807 :
    gridThreeBaseSlice 943 1199 256 = 33643455472 := by
  decide +kernel

theorem gridThree_slice_upper_1807 :
    gridThreeSlice 943 1199 256 ≤ 33643455472 := by
  have h := gridThreeSlice_le_base 943 1199 256
  rw [gridThree_base_slice_1807] at h
  exact h

theorem gridThree_base_slice_1808 :
    gridThreeBaseSlice 943 1455 256 = 42780717011 := by
  decide +kernel

theorem gridThree_slice_upper_1808 :
    gridThreeSlice 943 1455 256 ≤ 42780717011 := by
  have h := gridThreeSlice_le_base 943 1455 256
  rw [gridThree_base_slice_1808] at h
  exact h

theorem gridThree_base_slice_1809 :
    gridThreeBaseSlice 944 944 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1809 :
    gridThreeSlice 944 944 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 944 944 256
  rw [gridThree_base_slice_1809] at h
  exact h

theorem gridThree_base_slice_1810 :
    gridThreeBaseSlice 944 1200 256 = 34335509493 := by
  decide +kernel

theorem gridThree_slice_upper_1810 :
    gridThreeSlice 944 1200 256 ≤ 34335509493 := by
  have h := gridThreeSlice_le_base 944 1200 256
  rw [gridThree_base_slice_1810] at h
  exact h

theorem gridThree_base_slice_1811 :
    gridThreeBaseSlice 944 1456 256 = 42060075064 := by
  decide +kernel

theorem gridThree_slice_upper_1811 :
    gridThreeSlice 944 1456 256 ≤ 42060075064 := by
  have h := gridThreeSlice_le_base 944 1456 256
  rw [gridThree_base_slice_1811] at h
  exact h

theorem gridThree_base_slice_1812 :
    gridThreeBaseSlice 945 945 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1812 :
    gridThreeSlice 945 945 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 945 945 256
  rw [gridThree_base_slice_1812] at h
  exact h

theorem gridThree_base_slice_1813 :
    gridThreeBaseSlice 945 1201 256 = 35026963246 := by
  decide +kernel

theorem gridThree_slice_upper_1813 :
    gridThreeSlice 945 1201 256 ≤ 35026963246 := by
  have h := gridThreeSlice_le_base 945 1201 256
  rw [gridThree_base_slice_1813] at h
  exact h

theorem gridThree_base_slice_1814 :
    gridThreeBaseSlice 945 1457 256 = 41689403261 := by
  decide +kernel

theorem gridThree_slice_upper_1814 :
    gridThreeSlice 945 1457 256 ≤ 41689403261 := by
  have h := gridThreeSlice_le_base 945 1457 256
  rw [gridThree_base_slice_1814] at h
  exact h

theorem gridThree_base_slice_1815 :
    gridThreeBaseSlice 946 946 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1815 :
    gridThreeSlice 946 946 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 946 946 256
  rw [gridThree_base_slice_1815] at h
  exact h

theorem gridThree_base_slice_1816 :
    gridThreeBaseSlice 946 1202 256 = 35717820765 := by
  decide +kernel

theorem gridThree_slice_upper_1816 :
    gridThreeSlice 946 1202 256 ≤ 35717820765 := by
  have h := gridThreeSlice_le_base 946 1202 256
  rw [gridThree_base_slice_1816] at h
  exact h

theorem gridThree_base_slice_1817 :
    gridThreeBaseSlice 946 1458 256 = 40970074403 := by
  decide +kernel

theorem gridThree_slice_upper_1817 :
    gridThreeSlice 946 1458 256 ≤ 40970074403 := by
  have h := gridThreeSlice_le_base 946 1458 256
  rw [gridThree_base_slice_1817] at h
  exact h

theorem gridThree_base_slice_1818 :
    gridThreeBaseSlice 947 947 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1818 :
    gridThreeSlice 947 947 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 947 947 256
  rw [gridThree_base_slice_1818] at h
  exact h

theorem gridThree_base_slice_1819 :
    gridThreeBaseSlice 947 1203 256 = 36408086083 := by
  decide +kernel

theorem gridThree_slice_upper_1819 :
    gridThreeSlice 947 1203 256 ≤ 36408086083 := by
  have h := gridThreeSlice_le_base 947 1203 256
  rw [gridThree_base_slice_1819] at h
  exact h

theorem gridThree_base_slice_1820 :
    gridThreeBaseSlice 947 1459 256 = 40600412956 := by
  decide +kernel

theorem gridThree_slice_upper_1820 :
    gridThreeSlice 947 1459 256 ≤ 40600412956 := by
  have h := gridThreeSlice_le_base 947 1459 256
  rw [gridThree_base_slice_1820] at h
  exact h

theorem gridThree_base_slice_1821 :
    gridThreeBaseSlice 948 948 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1821 :
    gridThreeSlice 948 948 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 948 948 256
  rw [gridThree_base_slice_1821] at h
  exact h

theorem gridThree_base_slice_1822 :
    gridThreeBaseSlice 948 1204 256 = 37097763188 := by
  decide +kernel

theorem gridThree_slice_upper_1822 :
    gridThreeSlice 948 1204 256 ≤ 37097763188 := by
  have h := gridThreeSlice_le_base 948 1204 256
  rw [gridThree_base_slice_1822] at h
  exact h

theorem gridThree_base_slice_1823 :
    gridThreeBaseSlice 948 1460 256 = 39882382272 := by
  decide +kernel

theorem gridThree_slice_upper_1823 :
    gridThreeSlice 948 1460 256 ≤ 39882382272 := by
  have h := gridThreeSlice_le_base 948 1460 256
  rw [gridThree_base_slice_1823] at h
  exact h

theorem gridThree_base_slice_1824 :
    gridThreeBaseSlice 949 949 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1824 :
    gridThreeSlice 949 949 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 949 949 256
  rw [gridThree_base_slice_1824] at h
  exact h

theorem gridThree_base_slice_1825 :
    gridThreeBaseSlice 949 1205 256 = 37786856086 := by
  decide +kernel

theorem gridThree_slice_upper_1825 :
    gridThreeSlice 949 1205 256 ≤ 37786856086 := by
  have h := gridThreeSlice_le_base 949 1205 256
  rw [gridThree_base_slice_1825] at h
  exact h

theorem gridThree_base_slice_1826 :
    gridThreeBaseSlice 949 1461 256 = 39513718364 := by
  decide +kernel

theorem gridThree_slice_upper_1826 :
    gridThreeSlice 949 1461 256 ≤ 39513718364 := by
  have h := gridThreeSlice_le_base 949 1461 256
  rw [gridThree_base_slice_1826] at h
  exact h

theorem gridThree_base_slice_1827 :
    gridThreeBaseSlice 950 950 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1827 :
    gridThreeSlice 950 950 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 950 950 256
  rw [gridThree_base_slice_1827] at h
  exact h

theorem gridThree_base_slice_1828 :
    gridThreeBaseSlice 950 1206 256 = 38475368769 := by
  decide +kernel

theorem gridThree_slice_upper_1828 :
    gridThreeSlice 950 1206 256 ≤ 38475368769 := by
  have h := gridThreeSlice_le_base 950 1206 256
  rw [gridThree_base_slice_1828] at h
  exact h

theorem gridThree_base_slice_1829 :
    gridThreeBaseSlice 950 1462 256 = 38796970996 := by
  decide +kernel

theorem gridThree_slice_upper_1829 :
    gridThreeSlice 950 1462 256 ≤ 38796970996 := by
  have h := gridThreeSlice_le_base 950 1462 256
  rw [gridThree_base_slice_1829] at h
  exact h

theorem gridThree_base_slice_1830 :
    gridThreeBaseSlice 951 951 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1830 :
    gridThreeSlice 951 951 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 951 951 256
  rw [gridThree_base_slice_1830] at h
  exact h

theorem gridThree_base_slice_1831 :
    gridThreeBaseSlice 951 1207 256 = 39163305213 := by
  decide +kernel

theorem gridThree_slice_upper_1831 :
    gridThreeSlice 951 1207 256 ≤ 39163305213 := by
  have h := gridThreeSlice_le_base 951 1207 256
  rw [gridThree_base_slice_1831] at h
  exact h

theorem gridThree_base_slice_1832 :
    gridThreeBaseSlice 951 1463 256 = 38429291918 := by
  decide +kernel

theorem gridThree_slice_upper_1832 :
    gridThreeSlice 951 1463 256 ≤ 38429291918 := by
  have h := gridThreeSlice_le_base 951 1463 256
  rw [gridThree_base_slice_1832] at h
  exact h

theorem gridThree_base_slice_1833 :
    gridThreeBaseSlice 952 952 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1833 :
    gridThreeSlice 952 952 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 952 952 256
  rw [gridThree_base_slice_1833] at h
  exact h

theorem gridThree_base_slice_1834 :
    gridThreeBaseSlice 952 1208 256 = 39850669375 := by
  decide +kernel

theorem gridThree_slice_upper_1834 :
    gridThreeSlice 952 1208 256 ≤ 39850669375 := by
  have h := gridThreeSlice_le_base 952 1208 256
  rw [gridThree_base_slice_1834] at h
  exact h

theorem gridThree_base_slice_1835 :
    gridThreeBaseSlice 952 1464 256 = 37713813099 := by
  decide +kernel

theorem gridThree_slice_upper_1835 :
    gridThreeSlice 952 1464 256 ≤ 37713813099 := by
  have h := gridThreeSlice_le_base 952 1464 256
  rw [gridThree_base_slice_1835] at h
  exact h

theorem gridThree_base_slice_1836 :
    gridThreeBaseSlice 953 953 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1836 :
    gridThreeSlice 953 953 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 953 953 256
  rw [gridThree_base_slice_1836] at h
  exact h

theorem gridThree_base_slice_1837 :
    gridThreeBaseSlice 953 1209 256 = 40537465216 := by
  decide +kernel

theorem gridThree_slice_upper_1837 :
    gridThreeSlice 953 1209 256 ≤ 40537465216 := by
  have h := gridThreeSlice_le_base 953 1209 256
  rw [gridThree_base_slice_1837] at h
  exact h

theorem gridThree_base_slice_1838 :
    gridThreeBaseSlice 953 1465 256 = 37347106178 := by
  decide +kernel

theorem gridThree_slice_upper_1838 :
    gridThreeSlice 953 1465 256 ≤ 37347106178 := by
  have h := gridThreeSlice_le_base 953 1465 256
  rw [gridThree_base_slice_1838] at h
  exact h

theorem gridThree_base_slice_1839 :
    gridThreeBaseSlice 954 954 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1839 :
    gridThreeSlice 954 954 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 954 954 256
  rw [gridThree_base_slice_1839] at h
  exact h

theorem gridThree_base_slice_1840 :
    gridThreeBaseSlice 954 1210 256 = 41223696690 := by
  decide +kernel

theorem gridThree_slice_upper_1840 :
    gridThreeSlice 954 1210 256 ≤ 41223696690 := by
  have h := gridThreeSlice_le_base 954 1210 256
  rw [gridThree_base_slice_1840] at h
  exact h

theorem gridThree_base_slice_1841 :
    gridThreeBaseSlice 954 1466 256 = 36632881227 := by
  decide +kernel

theorem gridThree_slice_upper_1841 :
    gridThreeSlice 954 1466 256 ≤ 36632881227 := by
  have h := gridThreeSlice_le_base 954 1466 256
  rw [gridThree_base_slice_1841] at h
  exact h

theorem gridThree_base_slice_1842 :
    gridThreeBaseSlice 955 955 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1842 :
    gridThreeSlice 955 955 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 955 955 256
  rw [gridThree_base_slice_1842] at h
  exact h

theorem gridThree_base_slice_1843 :
    gridThreeBaseSlice 955 1211 256 = 41909367719 := by
  decide +kernel

theorem gridThree_slice_upper_1843 :
    gridThreeSlice 955 1211 256 ≤ 41909367719 := by
  have h := gridThreeSlice_le_base 955 1211 256
  rw [gridThree_base_slice_1843] at h
  exact h

theorem gridThree_base_slice_1844 :
    gridThreeBaseSlice 955 1467 256 = 36267133875 := by
  decide +kernel

theorem gridThree_slice_upper_1844 :
    gridThreeSlice 955 1467 256 ≤ 36267133875 := by
  have h := gridThreeSlice_le_base 955 1467 256
  rw [gridThree_base_slice_1844] at h
  exact h

theorem gridThree_base_slice_1845 :
    gridThreeBaseSlice 956 956 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1845 :
    gridThreeSlice 956 956 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 956 956 256
  rw [gridThree_base_slice_1845] at h
  exact h

theorem gridThree_base_slice_1846 :
    gridThreeBaseSlice 956 1212 256 = 42594482229 := by
  decide +kernel

theorem gridThree_slice_upper_1846 :
    gridThreeSlice 956 1212 256 ≤ 42594482229 := by
  have h := gridThreeSlice_le_base 956 1212 256
  rw [gridThree_base_slice_1846] at h
  exact h

theorem gridThree_base_slice_1847 :
    gridThreeBaseSlice 956 1468 256 = 35554148181 := by
  decide +kernel

theorem gridThree_slice_upper_1847 :
    gridThreeSlice 956 1468 256 ≤ 35554148181 := by
  have h := gridThreeSlice_le_base 956 1468 256
  rw [gridThree_base_slice_1847] at h
  exact h

theorem gridThree_base_slice_1848 :
    gridThreeBaseSlice 957 957 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1848 :
    gridThreeSlice 957 957 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 957 957 256
  rw [gridThree_base_slice_1848] at h
  exact h

theorem gridThree_base_slice_1849 :
    gridThreeBaseSlice 957 1213 256 = 43279044132 := by
  decide +kernel

theorem gridThree_slice_upper_1849 :
    gridThreeSlice 957 1213 256 ≤ 43279044132 := by
  have h := gridThreeSlice_le_base 957 1213 256
  rw [gridThree_base_slice_1849] at h
  exact h

theorem gridThree_base_slice_1850 :
    gridThreeBaseSlice 957 1469 256 = 35189347874 := by
  decide +kernel

theorem gridThree_slice_upper_1850 :
    gridThreeSlice 957 1469 256 ≤ 35189347874 := by
  have h := gridThreeSlice_le_base 957 1469 256
  rw [gridThree_base_slice_1850] at h
  exact h

theorem gridThree_base_slice_1851 :
    gridThreeBaseSlice 958 958 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1851 :
    gridThreeSlice 958 958 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 958 958 256
  rw [gridThree_base_slice_1851] at h
  exact h

theorem gridThree_base_slice_1852 :
    gridThreeBaseSlice 958 1214 256 = 43963057345 := by
  decide +kernel

theorem gridThree_slice_upper_1852 :
    gridThreeSlice 958 1214 256 ≤ 43963057345 := by
  have h := gridThreeSlice_le_base 958 1214 256
  rw [gridThree_base_slice_1852] at h
  exact h

theorem gridThree_base_slice_1853 :
    gridThreeBaseSlice 958 1470 256 = 34477586914 := by
  decide +kernel

theorem gridThree_slice_upper_1853 :
    gridThreeSlice 958 1470 256 ≤ 34477586914 := by
  have h := gridThreeSlice_le_base 958 1470 256
  rw [gridThree_base_slice_1853] at h
  exact h

theorem gridThree_base_slice_1854 :
    gridThreeBaseSlice 959 959 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1854 :
    gridThreeSlice 959 959 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 959 959 256
  rw [gridThree_base_slice_1854] at h
  exact h

theorem gridThree_base_slice_1855 :
    gridThreeBaseSlice 959 1215 256 = 44646525757 := by
  decide +kernel

theorem gridThree_slice_upper_1855 :
    gridThreeSlice 959 1215 256 ≤ 44646525757 := by
  have h := gridThreeSlice_le_base 959 1215 256
  rw [gridThree_base_slice_1855] at h
  exact h

theorem gridThree_base_slice_1856 :
    gridThreeBaseSlice 959 1471 256 = 34113721200 := by
  decide +kernel

theorem gridThree_slice_upper_1856 :
    gridThreeSlice 959 1471 256 ≤ 34113721200 := by
  have h := gridThreeSlice_le_base 959 1471 256
  rw [gridThree_base_slice_1856] at h
  exact h

theorem gridThree_base_slice_1857 :
    gridThreeBaseSlice 960 960 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1857 :
    gridThreeSlice 960 960 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 960 960 256
  rw [gridThree_base_slice_1857] at h
  exact h

theorem gridThree_base_slice_1858 :
    gridThreeBaseSlice 960 1216 256 = 45329453247 := by
  decide +kernel

theorem gridThree_slice_upper_1858 :
    gridThreeSlice 960 1216 256 ≤ 45329453247 := by
  have h := gridThreeSlice_le_base 960 1216 256
  rw [gridThree_base_slice_1858] at h
  exact h

theorem gridThree_base_slice_1859 :
    gridThreeBaseSlice 960 1472 256 = 33403170515 := by
  decide +kernel

theorem gridThree_slice_upper_1859 :
    gridThreeSlice 960 1472 256 ≤ 33403170515 := by
  have h := gridThreeSlice_le_base 960 1472 256
  rw [gridThree_base_slice_1859] at h
  exact h

theorem gridThree_base_slice_1860 :
    gridThreeBaseSlice 961 961 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1860 :
    gridThreeSlice 961 961 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 961 961 256
  rw [gridThree_base_slice_1860] at h
  exact h

theorem gridThree_base_slice_1861 :
    gridThreeBaseSlice 961 1217 256 = 46011843687 := by
  decide +kernel

theorem gridThree_slice_upper_1861 :
    gridThreeSlice 961 1217 256 ≤ 46011843687 := by
  have h := gridThreeSlice_le_base 961 1217 256
  rw [gridThree_base_slice_1861] at h
  exact h

theorem gridThree_base_slice_1862 :
    gridThreeBaseSlice 961 1473 256 = 33040226994 := by
  decide +kernel

theorem gridThree_slice_upper_1862 :
    gridThreeSlice 961 1473 256 ≤ 33040226994 := by
  have h := gridThreeSlice_le_base 961 1473 256
  rw [gridThree_base_slice_1862] at h
  exact h

theorem gridThree_base_slice_1863 :
    gridThreeBaseSlice 962 962 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1863 :
    gridThreeSlice 962 962 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 962 962 256
  rw [gridThree_base_slice_1863] at h
  exact h

theorem gridThree_base_slice_1864 :
    gridThreeBaseSlice 962 1218 256 = 46693700957 := by
  decide +kernel

theorem gridThree_slice_upper_1864 :
    gridThreeSlice 962 1218 256 ≤ 46693700957 := by
  have h := gridThreeSlice_le_base 962 1218 256
  rw [gridThree_base_slice_1864] at h
  exact h

theorem gridThree_base_slice_1865 :
    gridThreeBaseSlice 962 1474 256 = 32330872212 := by
  decide +kernel

theorem gridThree_slice_upper_1865 :
    gridThreeSlice 962 1474 256 ≤ 32330872212 := by
  have h := gridThreeSlice_le_base 962 1474 256
  rw [gridThree_base_slice_1865] at h
  exact h

theorem gridThree_base_slice_1866 :
    gridThreeBaseSlice 963 963 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1866 :
    gridThreeSlice 963 963 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 963 963 256
  rw [gridThree_base_slice_1866] at h
  exact h

theorem gridThree_base_slice_1867 :
    gridThreeBaseSlice 963 1219 256 = 47375028897 := by
  decide +kernel

theorem gridThree_slice_upper_1867 :
    gridThreeSlice 963 1219 256 ≤ 47375028897 := by
  have h := gridThreeSlice_le_base 963 1219 256
  rw [gridThree_base_slice_1867] at h
  exact h

theorem gridThree_base_slice_1868 :
    gridThreeBaseSlice 963 1475 256 = 31968838575 := by
  decide +kernel

theorem gridThree_slice_upper_1868 :
    gridThreeSlice 963 1475 256 ≤ 31968838575 := by
  have h := gridThreeSlice_le_base 963 1475 256
  rw [gridThree_base_slice_1868] at h
  exact h

theorem gridThree_base_slice_1869 :
    gridThreeBaseSlice 964 964 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1869 :
    gridThreeSlice 964 964 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 964 964 256
  rw [gridThree_base_slice_1869] at h
  exact h

theorem gridThree_base_slice_1870 :
    gridThreeBaseSlice 964 1220 256 = 48055831360 := by
  decide +kernel

theorem gridThree_slice_upper_1870 :
    gridThreeSlice 964 1220 256 ≤ 48055831360 := by
  have h := gridThreeSlice_le_base 964 1220 256
  rw [gridThree_base_slice_1870] at h
  exact h

theorem gridThree_base_slice_1871 :
    gridThreeBaseSlice 964 1476 256 = 31260665389 := by
  decide +kernel

theorem gridThree_slice_upper_1871 :
    gridThreeSlice 964 1476 256 ≤ 31260665389 := by
  have h := gridThreeSlice_le_base 964 1476 256
  rw [gridThree_base_slice_1871] at h
  exact h

theorem gridThree_base_slice_1872 :
    gridThreeBaseSlice 965 965 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1872 :
    gridThreeSlice 965 965 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 965 965 256
  rw [gridThree_base_slice_1872] at h
  exact h

theorem gridThree_base_slice_1873 :
    gridThreeBaseSlice 965 1221 256 = 48736112173 := by
  decide +kernel

theorem gridThree_slice_upper_1873 :
    gridThreeSlice 965 1221 256 ≤ 48736112173 := by
  have h := gridThreeSlice_le_base 965 1221 256
  rw [gridThree_base_slice_1873] at h
  exact h

theorem gridThree_base_slice_1874 :
    gridThreeBaseSlice 965 1477 256 = 30899529365 := by
  decide +kernel

theorem gridThree_slice_upper_1874 :
    gridThreeSlice 965 1477 256 ≤ 30899529365 := by
  have h := gridThreeSlice_le_base 965 1477 256
  rw [gridThree_base_slice_1874] at h
  exact h

theorem gridThree_base_slice_1875 :
    gridThreeBaseSlice 966 966 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1875 :
    gridThreeSlice 966 966 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 966 966 256
  rw [gridThree_base_slice_1875] at h
  exact h

theorem gridThree_base_slice_1876 :
    gridThreeBaseSlice 966 1222 256 = 49415875172 := by
  decide +kernel

theorem gridThree_slice_upper_1876 :
    gridThreeSlice 966 1222 256 ≤ 49415875172 := by
  have h := gridThreeSlice_le_base 966 1222 256
  rw [gridThree_base_slice_1876] at h
  exact h

theorem gridThree_base_slice_1877 :
    gridThreeBaseSlice 966 1478 256 = 30192523553 := by
  decide +kernel

theorem gridThree_slice_upper_1877 :
    gridThreeSlice 966 1478 256 ≤ 30192523553 := by
  have h := gridThreeSlice_le_base 966 1478 256
  rw [gridThree_base_slice_1877] at h
  exact h

theorem gridThree_base_slice_1878 :
    gridThreeBaseSlice 967 967 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1878 :
    gridThreeSlice 967 967 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 967 967 256
  rw [gridThree_base_slice_1878] at h
  exact h

theorem gridThree_base_slice_1879 :
    gridThreeBaseSlice 967 1223 256 = 50095124174 := by
  decide +kernel

theorem gridThree_slice_upper_1879 :
    gridThreeSlice 967 1223 256 ≤ 50095124174 := by
  have h := gridThreeSlice_le_base 967 1223 256
  rw [gridThree_base_slice_1879] at h
  exact h

theorem gridThree_base_slice_1880 :
    gridThreeBaseSlice 967 1479 256 = 29832272932 := by
  decide +kernel

theorem gridThree_slice_upper_1880 :
    gridThreeSlice 967 1479 256 ≤ 29832272932 := by
  have h := gridThreeSlice_le_base 967 1479 256
  rw [gridThree_base_slice_1880] at h
  exact h

theorem gridThree_base_slice_1881 :
    gridThreeBaseSlice 968 968 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1881 :
    gridThreeSlice 968 968 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 968 968 256
  rw [gridThree_base_slice_1881] at h
  exact h

theorem gridThree_base_slice_1882 :
    gridThreeBaseSlice 968 1224 256 = 50773862988 := by
  decide +kernel

theorem gridThree_slice_upper_1882 :
    gridThreeSlice 968 1224 256 ≤ 50773862988 := by
  have h := gridThreeSlice_le_base 968 1224 256
  rw [gridThree_base_slice_1882] at h
  exact h

theorem gridThree_base_slice_1883 :
    gridThreeBaseSlice 968 1480 256 = 29126420335 := by
  decide +kernel

theorem gridThree_slice_upper_1883 :
    gridThreeSlice 968 1480 256 ≤ 29126420335 := by
  have h := gridThreeSlice_le_base 968 1480 256
  rw [gridThree_base_slice_1883] at h
  exact h

theorem gridThree_base_slice_1884 :
    gridThreeBaseSlice 969 969 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1884 :
    gridThreeSlice 969 969 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 969 969 256
  rw [gridThree_base_slice_1884] at h
  exact h

theorem gridThree_base_slice_1885 :
    gridThreeBaseSlice 969 1225 256 = 51452095405 := by
  decide +kernel

theorem gridThree_slice_upper_1885 :
    gridThreeSlice 969 1225 256 ≤ 51452095405 := by
  have h := gridThreeSlice_le_base 969 1225 256
  rw [gridThree_base_slice_1885] at h
  exact h

theorem gridThree_base_slice_1886 :
    gridThreeBaseSlice 969 1481 256 = 28767042979 := by
  decide +kernel

theorem gridThree_slice_upper_1886 :
    gridThreeSlice 969 1481 256 ≤ 28767042979 := by
  have h := gridThreeSlice_le_base 969 1481 256
  rw [gridThree_base_slice_1886] at h
  exact h

theorem gridThree_base_slice_1887 :
    gridThreeBaseSlice 970 970 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1887 :
    gridThreeSlice 970 970 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 970 970 256
  rw [gridThree_base_slice_1887] at h
  exact h

theorem gridThree_base_slice_1888 :
    gridThreeBaseSlice 970 1226 256 = 52129825228 := by
  decide +kernel

theorem gridThree_slice_upper_1888 :
    gridThreeSlice 970 1226 256 ≤ 52129825228 := by
  have h := gridThreeSlice_le_base 970 1226 256
  rw [gridThree_base_slice_1888] at h
  exact h

theorem gridThree_base_slice_1889 :
    gridThreeBaseSlice 970 1482 256 = 28062329515 := by
  decide +kernel

theorem gridThree_slice_upper_1889 :
    gridThreeSlice 970 1482 256 ≤ 28062329515 := by
  have h := gridThreeSlice_le_base 970 1482 256
  rw [gridThree_base_slice_1889] at h
  exact h

theorem gridThree_base_slice_1890 :
    gridThreeBaseSlice 971 971 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1890 :
    gridThreeSlice 971 971 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 971 971 256
  rw [gridThree_base_slice_1890] at h
  exact h

theorem gridThree_base_slice_1891 :
    gridThreeBaseSlice 971 1227 256 = 52807056212 := by
  decide +kernel

theorem gridThree_slice_upper_1891 :
    gridThreeSlice 971 1227 256 ≤ 52807056212 := by
  have h := gridThreeSlice_le_base 971 1227 256
  rw [gridThree_base_slice_1891] at h
  exact h

theorem gridThree_base_slice_1892 :
    gridThreeBaseSlice 971 1483 256 = 27703813356 := by
  decide +kernel

theorem gridThree_slice_upper_1892 :
    gridThreeSlice 971 1483 256 ≤ 27703813356 := by
  have h := gridThreeSlice_le_base 971 1483 256
  rw [gridThree_base_slice_1892] at h
  exact h

theorem gridThree_base_slice_1893 :
    gridThreeBaseSlice 972 972 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1893 :
    gridThreeSlice 972 972 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 972 972 256
  rw [gridThree_base_slice_1893] at h
  exact h

theorem gridThree_base_slice_1894 :
    gridThreeBaseSlice 972 1228 256 = 53483792158 := by
  decide +kernel

theorem gridThree_slice_upper_1894 :
    gridThreeSlice 972 1228 256 ≤ 53483792158 := by
  have h := gridThreeSlice_le_base 972 1228 256
  rw [gridThree_base_slice_1894] at h
  exact h

theorem gridThree_base_slice_1895 :
    gridThreeBaseSlice 972 1484 256 = 27000225004 := by
  decide +kernel

theorem gridThree_slice_upper_1895 :
    gridThreeSlice 972 1484 256 ≤ 27000225004 := by
  have h := gridThreeSlice_le_base 972 1484 256
  rw [gridThree_base_slice_1895] at h
  exact h

theorem gridThree_base_slice_1896 :
    gridThreeBaseSlice 973 973 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1896 :
    gridThreeSlice 973 973 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 973 973 256
  rw [gridThree_base_slice_1896] at h
  exact h

theorem gridThree_base_slice_1897 :
    gridThreeBaseSlice 973 1229 256 = 54160036811 := by
  decide +kernel

theorem gridThree_slice_upper_1897 :
    gridThreeSlice 973 1229 256 ≤ 54160036811 := by
  have h := gridThreeSlice_le_base 973 1229 256
  rw [gridThree_base_slice_1897] at h
  exact h

theorem gridThree_base_slice_1898 :
    gridThreeBaseSlice 973 1485 256 = 26642558011 := by
  decide +kernel

theorem gridThree_slice_upper_1898 :
    gridThreeSlice 973 1485 256 ≤ 26642558011 := by
  have h := gridThreeSlice_le_base 973 1485 256
  rw [gridThree_base_slice_1898] at h
  exact h

theorem gridThree_base_slice_1899 :
    gridThreeBaseSlice 974 974 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1899 :
    gridThreeSlice 974 974 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 974 974 256
  rw [gridThree_base_slice_1899] at h
  exact h

theorem gridThree_base_slice_1900 :
    gridThreeBaseSlice 974 1230 256 = 54835793931 := by
  decide +kernel

theorem gridThree_slice_upper_1900 :
    gridThreeSlice 974 1230 256 ≤ 54835793931 := by
  have h := gridThreeSlice_le_base 974 1230 256
  rw [gridThree_base_slice_1900] at h
  exact h

theorem gridThree_base_slice_1901 :
    gridThreeBaseSlice 974 1486 256 = 25940080833 := by
  decide +kernel

theorem gridThree_slice_upper_1901 :
    gridThreeSlice 974 1486 256 ≤ 25940080833 := by
  have h := gridThreeSlice_le_base 974 1486 256
  rw [gridThree_base_slice_1901] at h
  exact h

theorem gridThree_base_slice_1902 :
    gridThreeBaseSlice 975 975 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1902 :
    gridThreeSlice 975 975 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 975 975 256
  rw [gridThree_base_slice_1902] at h
  exact h

theorem gridThree_base_slice_1903 :
    gridThreeBaseSlice 975 1231 256 = 55511067267 := by
  decide +kernel

theorem gridThree_slice_upper_1903 :
    gridThreeSlice 975 1231 256 ≤ 55511067267 := by
  have h := gridThreeSlice_le_base 975 1231 256
  rw [gridThree_base_slice_1903] at h
  exact h

theorem gridThree_base_slice_1904 :
    gridThreeBaseSlice 975 1487 256 = 25583251054 := by
  decide +kernel

theorem gridThree_slice_upper_1904 :
    gridThreeSlice 975 1487 256 ≤ 25583251054 := by
  have h := gridThreeSlice_le_base 975 1487 256
  rw [gridThree_base_slice_1904] at h
  exact h

theorem gridThree_base_slice_1905 :
    gridThreeBaseSlice 976 976 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1905 :
    gridThreeSlice 976 976 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 976 976 256
  rw [gridThree_base_slice_1905] at h
  exact h

theorem gridThree_base_slice_1906 :
    gridThreeBaseSlice 976 1232 256 = 56185860545 := by
  decide +kernel

theorem gridThree_slice_upper_1906 :
    gridThreeSlice 976 1232 256 ≤ 56185860545 := by
  have h := gridThreeSlice_le_base 976 1232 256
  rw [gridThree_base_slice_1906] at h
  exact h

theorem gridThree_base_slice_1907 :
    gridThreeBaseSlice 976 1488 256 = 24881871158 := by
  decide +kernel

theorem gridThree_slice_upper_1907 :
    gridThreeSlice 976 1488 256 ≤ 24881871158 := by
  have h := gridThreeSlice_le_base 976 1488 256
  rw [gridThree_base_slice_1907] at h
  exact h

theorem gridThree_base_slice_1908 :
    gridThreeBaseSlice 977 977 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1908 :
    gridThreeSlice 977 977 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 977 977 256
  rw [gridThree_base_slice_1908] at h
  exact h

theorem gridThree_base_slice_1909 :
    gridThreeBaseSlice 977 1233 256 = 56860177491 := by
  decide +kernel

theorem gridThree_slice_upper_1909 :
    gridThreeSlice 977 1233 256 ≤ 56860177491 := by
  have h := gridThreeSlice_le_base 977 1233 256
  rw [gridThree_base_slice_1909] at h
  exact h

theorem gridThree_base_slice_1910 :
    gridThreeBaseSlice 977 1489 256 = 24525866688 := by
  decide +kernel

theorem gridThree_slice_upper_1910 :
    gridThreeSlice 977 1489 256 ≤ 24525866688 := by
  have h := gridThreeSlice_le_base 977 1489 256
  rw [gridThree_base_slice_1910] at h
  exact h

theorem gridThree_base_slice_1911 :
    gridThreeBaseSlice 978 978 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1911 :
    gridThreeSlice 978 978 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 978 978 256
  rw [gridThree_base_slice_1911] at h
  exact h

theorem gridThree_base_slice_1912 :
    gridThreeBaseSlice 978 1234 256 = 57534021851 := by
  decide +kernel

theorem gridThree_slice_upper_1912 :
    gridThreeSlice 978 1234 256 ≤ 57534021851 := by
  have h := gridThreeSlice_le_base 978 1234 256
  rw [gridThree_base_slice_1912] at h
  exact h

theorem gridThree_base_slice_1913 :
    gridThreeBaseSlice 978 1490 256 = 23825570257 := by
  decide +kernel

theorem gridThree_slice_upper_1913 :
    gridThreeSlice 978 1490 256 ≤ 23825570257 := by
  have h := gridThreeSlice_le_base 978 1490 256
  rw [gridThree_base_slice_1913] at h
  exact h

theorem gridThree_base_slice_1914 :
    gridThreeBaseSlice 979 979 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1914 :
    gridThreeSlice 979 979 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 979 979 256
  rw [gridThree_base_slice_1914] at h
  exact h

theorem gridThree_base_slice_1915 :
    gridThreeBaseSlice 979 1235 256 = 58207397296 := by
  decide +kernel

theorem gridThree_slice_upper_1915 :
    gridThreeSlice 979 1235 256 ≤ 58207397296 := by
  have h := gridThreeSlice_le_base 979 1235 256
  rw [gridThree_base_slice_1915] at h
  exact h

theorem gridThree_base_slice_1916 :
    gridThreeBaseSlice 979 1491 256 = 23470379247 := by
  decide +kernel

theorem gridThree_slice_upper_1916 :
    gridThreeSlice 979 1491 256 ≤ 23470379247 := by
  have h := gridThreeSlice_le_base 979 1491 256
  rw [gridThree_base_slice_1916] at h
  exact h

theorem gridThree_base_slice_1917 :
    gridThreeBaseSlice 980 980 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1917 :
    gridThreeSlice 980 980 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 980 980 256
  rw [gridThree_base_slice_1917] at h
  exact h

theorem gridThree_base_slice_1918 :
    gridThreeBaseSlice 980 1236 256 = 58880307563 := by
  decide +kernel

theorem gridThree_slice_upper_1918 :
    gridThreeSlice 980 1236 256 ≤ 58880307563 := by
  have h := gridThreeSlice_le_base 980 1236 256
  rw [gridThree_base_slice_1918] at h
  exact h

theorem gridThree_base_slice_1919 :
    gridThreeBaseSlice 980 1492 256 = 22771152549 := by
  decide +kernel

theorem gridThree_slice_upper_1919 :
    gridThreeSlice 980 1492 256 ≤ 22771152549 := by
  have h := gridThreeSlice_le_base 980 1492 256
  rw [gridThree_base_slice_1919] at h
  exact h

theorem gridThree_base_slice_1920 :
    gridThreeBaseSlice 981 981 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1920 :
    gridThreeSlice 981 981 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 981 981 256
  rw [gridThree_base_slice_1920] at h
  exact h

theorem gridThree_base_slice_1921 :
    gridThreeBaseSlice 981 1237 256 = 59552756335 := by
  decide +kernel

theorem gridThree_slice_upper_1921 :
    gridThreeSlice 981 1237 256 ≤ 59552756335 := by
  have h := gridThreeSlice_le_base 981 1237 256
  rw [gridThree_base_slice_1921] at h
  exact h

theorem gridThree_base_slice_1922 :
    gridThreeBaseSlice 981 1493 256 = 22416763196 := by
  decide +kernel

theorem gridThree_slice_upper_1922 :
    gridThreeSlice 981 1493 256 ≤ 22416763196 := by
  have h := gridThreeSlice_le_base 981 1493 256
  rw [gridThree_base_slice_1922] at h
  exact h

theorem gridThree_base_slice_1923 :
    gridThreeBaseSlice 982 982 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1923 :
    gridThreeSlice 982 982 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 982 982 256
  rw [gridThree_base_slice_1923] at h
  exact h

theorem gridThree_base_slice_1924 :
    gridThreeBaseSlice 982 1238 256 = 60224747295 := by
  decide +kernel

theorem gridThree_slice_upper_1924 :
    gridThreeSlice 982 1238 256 ≤ 60224747295 := by
  have h := gridThreeSlice_le_base 982 1238 256
  rw [gridThree_base_slice_1924] at h
  exact h

theorem gridThree_base_slice_1925 :
    gridThreeBaseSlice 982 1494 256 = 21718592543 := by
  decide +kernel

theorem gridThree_slice_upper_1925 :
    gridThreeSlice 982 1494 256 ≤ 21718592543 := by
  have h := gridThreeSlice_le_base 982 1494 256
  rw [gridThree_base_slice_1925] at h
  exact h

theorem gridThree_base_slice_1926 :
    gridThreeBaseSlice 983 983 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1926 :
    gridThreeSlice 983 983 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 983 983 256
  rw [gridThree_base_slice_1926] at h
  exact h

theorem gridThree_base_slice_1927 :
    gridThreeBaseSlice 983 1239 256 = 60896284116 := by
  decide +kernel

theorem gridThree_slice_upper_1927 :
    gridThreeSlice 983 1239 256 ≤ 60896284116 := by
  have h := gridThreeSlice_le_base 983 1239 256
  rw [gridThree_base_slice_1927] at h
  exact h

theorem gridThree_base_slice_1928 :
    gridThreeBaseSlice 983 1495 256 = 21364993114 := by
  decide +kernel

theorem gridThree_slice_upper_1928 :
    gridThreeSlice 983 1495 256 ≤ 21364993114 := by
  have h := gridThreeSlice_le_base 983 1495 256
  rw [gridThree_base_slice_1928] at h
  exact h

theorem gridThree_base_slice_1929 :
    gridThreeBaseSlice 984 984 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1929 :
    gridThreeSlice 984 984 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 984 984 256
  rw [gridThree_base_slice_1929] at h
  exact h

theorem gridThree_base_slice_1930 :
    gridThreeBaseSlice 984 1240 256 = 61567370476 := by
  decide +kernel

theorem gridThree_slice_upper_1930 :
    gridThreeSlice 984 1240 256 ≤ 61567370476 := by
  have h := gridThreeSlice_le_base 984 1240 256
  rw [gridThree_base_slice_1930] at h
  exact h

theorem gridThree_base_slice_1931 :
    gridThreeBaseSlice 984 1496 256 = 20667864882 := by
  decide +kernel

theorem gridThree_slice_upper_1931 :
    gridThreeSlice 984 1496 256 ≤ 20667864882 := by
  have h := gridThreeSlice_le_base 984 1496 256
  rw [gridThree_base_slice_1931] at h
  exact h

theorem gridThree_base_slice_1932 :
    gridThreeBaseSlice 985 985 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1932 :
    gridThreeSlice 985 985 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 985 985 256
  rw [gridThree_base_slice_1932] at h
  exact h

theorem gridThree_base_slice_1933 :
    gridThreeBaseSlice 985 1241 256 = 62238010030 := by
  decide +kernel

theorem gridThree_slice_upper_1933 :
    gridThreeSlice 985 1241 256 ≤ 62238010030 := by
  have h := gridThreeSlice_le_base 985 1241 256
  rw [gridThree_base_slice_1933] at h
  exact h

theorem gridThree_base_slice_1934 :
    gridThreeBaseSlice 985 1497 256 = 20315043695 := by
  decide +kernel

theorem gridThree_slice_upper_1934 :
    gridThreeSlice 985 1497 256 ≤ 20315043695 := by
  have h := gridThreeSlice_le_base 985 1497 256
  rw [gridThree_base_slice_1934] at h
  exact h

theorem gridThree_base_slice_1935 :
    gridThreeBaseSlice 986 986 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1935 :
    gridThreeSlice 986 986 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 986 986 256
  rw [gridThree_base_slice_1935] at h
  exact h

theorem gridThree_base_slice_1936 :
    gridThreeBaseSlice 986 1242 256 = 62908206436 := by
  decide +kernel

theorem gridThree_slice_upper_1936 :
    gridThreeSlice 986 1242 256 ≤ 62908206436 := by
  have h := gridThreeSlice_le_base 986 1242 256
  rw [gridThree_base_slice_1936] at h
  exact h

theorem gridThree_base_slice_1937 :
    gridThreeBaseSlice 986 1498 256 = 19618944323 := by
  decide +kernel

theorem gridThree_slice_upper_1937 :
    gridThreeSlice 986 1498 256 ≤ 19618944323 := by
  have h := gridThreeSlice_le_base 986 1498 256
  rw [gridThree_base_slice_1937] at h
  exact h

theorem gridThree_base_slice_1938 :
    gridThreeBaseSlice 987 987 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1938 :
    gridThreeSlice 987 987 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 987 987 256
  rw [gridThree_base_slice_1938] at h
  exact h

theorem gridThree_base_slice_1939 :
    gridThreeBaseSlice 987 1243 256 = 63577963351 := by
  decide +kernel

theorem gridThree_slice_upper_1939 :
    gridThreeSlice 987 1243 256 ≤ 63577963351 := by
  have h := gridThreeSlice_le_base 987 1243 256
  rw [gridThree_base_slice_1939] at h
  exact h

theorem gridThree_base_slice_1940 :
    gridThreeBaseSlice 987 1499 256 = 19266889735 := by
  decide +kernel

theorem gridThree_slice_upper_1940 :
    gridThreeSlice 987 1499 256 ≤ 19266889735 := by
  have h := gridThreeSlice_le_base 987 1499 256
  rw [gridThree_base_slice_1940] at h
  exact h

theorem gridThree_base_slice_1941 :
    gridThreeBaseSlice 988 988 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1941 :
    gridThreeSlice 988 988 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 988 988 256
  rw [gridThree_base_slice_1941] at h
  exact h

theorem gridThree_base_slice_1942 :
    gridThreeBaseSlice 988 1244 256 = 64247284400 := by
  decide +kernel

theorem gridThree_slice_upper_1942 :
    gridThreeSlice 988 1244 256 ≤ 64247284400 := by
  have h := gridThreeSlice_le_base 988 1244 256
  rw [gridThree_base_slice_1942] at h
  exact h

theorem gridThree_base_slice_1943 :
    gridThreeBaseSlice 988 1500 256 = 18571805732 := by
  decide +kernel

theorem gridThree_slice_upper_1943 :
    gridThreeSlice 988 1500 256 ≤ 18571805732 := by
  have h := gridThreeSlice_le_base 988 1500 256
  rw [gridThree_base_slice_1943] at h
  exact h

theorem gridThree_base_slice_1944 :
    gridThreeBaseSlice 989 989 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1944 :
    gridThreeSlice 989 989 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 989 989 256
  rw [gridThree_base_slice_1944] at h
  exact h

theorem gridThree_base_slice_1945 :
    gridThreeBaseSlice 989 1245 256 = 64916173218 := by
  decide +kernel

theorem gridThree_slice_upper_1945 :
    gridThreeSlice 989 1245 256 ≤ 64916173218 := by
  have h := gridThreeSlice_le_base 989 1245 256
  rw [gridThree_base_slice_1945] at h
  exact h

theorem gridThree_base_slice_1946 :
    gridThreeBaseSlice 989 1501 256 = 18220506171 := by
  decide +kernel

theorem gridThree_slice_upper_1946 :
    gridThreeSlice 989 1501 256 ≤ 18220506171 := by
  have h := gridThreeSlice_le_base 989 1501 256
  rw [gridThree_base_slice_1946] at h
  exact h

theorem gridThree_base_slice_1947 :
    gridThreeBaseSlice 990 990 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1947 :
    gridThreeSlice 990 990 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 990 990 256
  rw [gridThree_base_slice_1947] at h
  exact h

theorem gridThree_base_slice_1948 :
    gridThreeBaseSlice 990 1246 256 = 65584633428 := by
  decide +kernel

theorem gridThree_slice_upper_1948 :
    gridThreeSlice 990 1246 256 ≤ 65584633428 := by
  have h := gridThreeSlice_le_base 990 1246 256
  rw [gridThree_base_slice_1948] at h
  exact h

theorem gridThree_base_slice_1949 :
    gridThreeBaseSlice 990 1502 256 = 17526424090 := by
  decide +kernel

theorem gridThree_slice_upper_1949 :
    gridThreeSlice 990 1502 256 ≤ 17526424090 := by
  have h := gridThreeSlice_le_base 990 1502 256
  rw [gridThree_base_slice_1949] at h
  exact h

theorem gridThree_base_slice_1950 :
    gridThreeBaseSlice 991 991 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1950 :
    gridThreeSlice 991 991 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 991 991 256
  rw [gridThree_base_slice_1950] at h
  exact h

theorem gridThree_base_slice_1951 :
    gridThreeBaseSlice 991 1247 256 = 66252668631 := by
  decide +kernel

theorem gridThree_slice_upper_1951 :
    gridThreeSlice 991 1247 256 ≤ 66252668631 := by
  have h := gridThreeSlice_le_base 991 1247 256
  rw [gridThree_base_slice_1951] at h
  exact h

theorem gridThree_base_slice_1952 :
    gridThreeBaseSlice 991 1503 256 = 17175868017 := by
  decide +kernel

theorem gridThree_slice_upper_1952 :
    gridThreeSlice 991 1503 256 ≤ 17175868017 := by
  have h := gridThreeSlice_le_base 991 1503 256
  rw [gridThree_base_slice_1952] at h
  exact h

theorem gridThree_base_slice_1953 :
    gridThreeBaseSlice 992 992 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1953 :
    gridThreeSlice 992 992 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 992 992 256
  rw [gridThree_base_slice_1953] at h
  exact h

theorem gridThree_base_slice_1954 :
    gridThreeBaseSlice 992 1248 256 = 66920282461 := by
  decide +kernel

theorem gridThree_slice_upper_1954 :
    gridThreeSlice 992 1248 256 ≤ 66920282461 := by
  have h := gridThreeSlice_le_base 992 1248 256
  rw [gridThree_base_slice_1954] at h
  exact h

theorem gridThree_base_slice_1955 :
    gridThreeBaseSlice 992 1504 256 = 16482774481 := by
  decide +kernel

theorem gridThree_slice_upper_1955 :
    gridThreeSlice 992 1504 256 ≤ 16482774481 := by
  have h := gridThreeSlice_le_base 992 1504 256
  rw [gridThree_base_slice_1955] at h
  exact h

theorem gridThree_base_slice_1956 :
    gridThreeBaseSlice 993 993 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1956 :
    gridThreeSlice 993 993 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 993 993 256
  rw [gridThree_base_slice_1956] at h
  exact h

theorem gridThree_base_slice_1957 :
    gridThreeBaseSlice 993 1249 256 = 67587478484 := by
  decide +kernel

theorem gridThree_slice_upper_1957 :
    gridThreeSlice 993 1249 256 ≤ 67587478484 := by
  have h := gridThreeSlice_le_base 993 1249 256
  rw [gridThree_base_slice_1957] at h
  exact h

theorem gridThree_base_slice_1958 :
    gridThreeBaseSlice 993 1505 256 = 16132950416 := by
  decide +kernel

theorem gridThree_slice_upper_1958 :
    gridThreeSlice 993 1505 256 ≤ 16132950416 := by
  have h := gridThreeSlice_le_base 993 1505 256
  rw [gridThree_base_slice_1958] at h
  exact h

theorem gridThree_base_slice_1959 :
    gridThreeBaseSlice 994 994 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1959 :
    gridThreeSlice 994 994 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 994 994 256
  rw [gridThree_base_slice_1959] at h
  exact h

theorem gridThree_base_slice_1960 :
    gridThreeBaseSlice 994 1250 256 = 68254260343 := by
  decide +kernel

theorem gridThree_slice_upper_1960 :
    gridThreeSlice 994 1250 256 ≤ 68254260343 := by
  have h := gridThreeSlice_le_base 994 1250 256
  rw [gridThree_base_slice_1960] at h
  exact h

theorem gridThree_base_slice_1961 :
    gridThreeBaseSlice 994 1506 256 = 15440832102 := by
  decide +kernel

theorem gridThree_slice_upper_1961 :
    gridThreeSlice 994 1506 256 ≤ 15440832102 := by
  have h := gridThreeSlice_le_base 994 1506 256
  rw [gridThree_base_slice_1961] at h
  exact h

theorem gridThree_base_slice_1962 :
    gridThreeBaseSlice 995 995 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1962 :
    gridThreeSlice 995 995 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 995 995 256
  rw [gridThree_base_slice_1962] at h
  exact h

theorem gridThree_base_slice_1963 :
    gridThreeBaseSlice 995 1251 256 = 68920631580 := by
  decide +kernel

theorem gridThree_slice_upper_1963 :
    gridThreeSlice 995 1251 256 ≤ 68920631580 := by
  have h := gridThreeSlice_le_base 995 1251 256
  rw [gridThree_base_slice_1963] at h
  exact h

theorem gridThree_base_slice_1964 :
    gridThreeBaseSlice 995 1507 256 = 15091728607 := by
  decide +kernel

theorem gridThree_slice_upper_1964 :
    gridThreeSlice 995 1507 256 ≤ 15091728607 := by
  have h := gridThreeSlice_le_base 995 1507 256
  rw [gridThree_base_slice_1964] at h
  exact h

theorem gridThree_base_slice_1965 :
    gridThreeBaseSlice 996 996 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1965 :
    gridThreeSlice 996 996 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 996 996 256
  rw [gridThree_base_slice_1965] at h
  exact h

theorem gridThree_base_slice_1966 :
    gridThreeBaseSlice 996 1252 256 = 69586595798 := by
  decide +kernel

theorem gridThree_slice_upper_1966 :
    gridThreeSlice 996 1252 256 ≤ 69586595798 := by
  have h := gridThreeSlice_le_base 996 1252 256
  rw [gridThree_base_slice_1966] at h
  exact h

theorem gridThree_base_slice_1967 :
    gridThreeBaseSlice 996 1508 256 = 14400572258 := by
  decide +kernel

theorem gridThree_slice_upper_1967 :
    gridThreeSlice 996 1508 256 ≤ 14400572258 := by
  have h := gridThreeSlice_le_base 996 1508 256
  rw [gridThree_base_slice_1967] at h
  exact h

theorem gridThree_base_slice_1968 :
    gridThreeBaseSlice 997 997 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1968 :
    gridThreeSlice 997 997 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 997 997 256
  rw [gridThree_base_slice_1968] at h
  exact h

theorem gridThree_base_slice_1969 :
    gridThreeBaseSlice 997 1253 256 = 70252156553 := by
  decide +kernel

theorem gridThree_slice_upper_1969 :
    gridThreeSlice 997 1253 256 ≤ 70252156553 := by
  have h := gridThreeSlice_le_base 997 1253 256
  rw [gridThree_base_slice_1969] at h
  exact h

theorem gridThree_base_slice_1970 :
    gridThreeBaseSlice 997 1509 256 = 14052177941 := by
  decide +kernel

theorem gridThree_slice_upper_1970 :
    gridThreeSlice 997 1509 256 ≤ 14052177941 := by
  have h := gridThreeSlice_le_base 997 1509 256
  rw [gridThree_base_slice_1970] at h
  exact h

theorem gridThree_base_slice_1971 :
    gridThreeBaseSlice 998 998 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1971 :
    gridThreeSlice 998 998 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 998 998 256
  rw [gridThree_base_slice_1971] at h
  exact h

theorem gridThree_base_slice_1972 :
    gridThreeBaseSlice 998 1254 256 = 70917317424 := by
  decide +kernel

theorem gridThree_slice_upper_1972 :
    gridThreeSlice 998 1254 256 ≤ 70917317424 := by
  have h := gridThreeSlice_le_base 998 1254 256
  rw [gridThree_base_slice_1972] at h
  exact h

theorem gridThree_base_slice_1973 :
    gridThreeBaseSlice 998 1510 256 = 13361970338 := by
  decide +kernel

theorem gridThree_slice_upper_1973 :
    gridThreeSlice 998 1510 256 ≤ 13361970338 := by
  have h := gridThreeSlice_le_base 998 1510 256
  rw [gridThree_base_slice_1973] at h
  exact h

theorem gridThree_base_slice_1974 :
    gridThreeBaseSlice 999 999 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1974 :
    gridThreeSlice 999 999 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 999 999 256
  rw [gridThree_base_slice_1974] at h
  exact h

theorem gridThree_base_slice_1975 :
    gridThreeBaseSlice 999 1255 256 = 71582081956 := by
  decide +kernel

theorem gridThree_slice_upper_1975 :
    gridThreeSlice 999 1255 256 ≤ 71582081956 := by
  have h := gridThreeSlice_le_base 999 1255 256
  rw [gridThree_base_slice_1975] at h
  exact h

theorem gridThree_base_slice_1976 :
    gridThreeBaseSlice 999 1511 256 = 13014273863 := by
  decide +kernel

theorem gridThree_slice_upper_1976 :
    gridThreeSlice 999 1511 256 ≤ 13014273863 := by
  have h := gridThreeSlice_le_base 999 1511 256
  rw [gridThree_base_slice_1976] at h
  exact h

theorem gridThree_base_slice_1977 :
    gridThreeBaseSlice 1000 1000 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1977 :
    gridThreeSlice 1000 1000 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1000 1000 256
  rw [gridThree_base_slice_1977] at h
  exact h

theorem gridThree_base_slice_1978 :
    gridThreeBaseSlice 1000 1256 256 = 72246453688 := by
  decide +kernel

theorem gridThree_slice_upper_1978 :
    gridThreeSlice 1000 1256 256 ≤ 72246453688 := by
  have h := gridThreeSlice_le_base 1000 1256 256
  rw [gridThree_base_slice_1978] at h
  exact h

theorem gridThree_base_slice_1979 :
    gridThreeBaseSlice 1000 1512 256 = 12325001859 := by
  decide +kernel

theorem gridThree_slice_upper_1979 :
    gridThreeSlice 1000 1512 256 ≤ 12325001859 := by
  have h := gridThreeSlice_le_base 1000 1512 256
  rw [gridThree_base_slice_1979] at h
  exact h

theorem gridThree_base_slice_1980 :
    gridThreeBaseSlice 1001 1001 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1980 :
    gridThreeSlice 1001 1001 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1001 1001 256
  rw [gridThree_base_slice_1980] at h
  exact h

theorem gridThree_base_slice_1981 :
    gridThreeBaseSlice 1001 1257 256 = 72910436207 := by
  decide +kernel

theorem gridThree_slice_upper_1981 :
    gridThreeSlice 1001 1257 256 ≤ 72910436207 := by
  have h := gridThreeSlice_le_base 1001 1257 256
  rw [gridThree_base_slice_1981] at h
  exact h

theorem gridThree_base_slice_1982 :
    gridThreeBaseSlice 1001 1513 256 = 11977991927 := by
  decide +kernel

theorem gridThree_slice_upper_1982 :
    gridThreeSlice 1001 1513 256 ≤ 11977991927 := by
  have h := gridThreeSlice_le_base 1001 1513 256
  rw [gridThree_base_slice_1982] at h
  exact h

theorem gridThree_base_slice_1983 :
    gridThreeBaseSlice 1002 1002 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1983 :
    gridThreeSlice 1002 1002 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1002 1002 256
  rw [gridThree_base_slice_1983] at h
  exact h

theorem gridThree_base_slice_1984 :
    gridThreeBaseSlice 1002 1258 256 = 73574033009 := by
  decide +kernel

theorem gridThree_slice_upper_1984 :
    gridThreeSlice 1002 1258 256 ≤ 73574033009 := by
  have h := gridThreeSlice_le_base 1002 1258 256
  rw [gridThree_base_slice_1984] at h
  exact h

theorem gridThree_base_slice_1985 :
    gridThreeBaseSlice 1002 1514 256 = 11289642416 := by
  decide +kernel

theorem gridThree_slice_upper_1985 :
    gridThreeSlice 1002 1514 256 ≤ 11289642416 := by
  have h := gridThreeSlice_le_base 1002 1514 256
  rw [gridThree_base_slice_1985] at h
  exact h

theorem gridThree_base_slice_1986 :
    gridThreeBaseSlice 1003 1003 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1986 :
    gridThreeSlice 1003 1003 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1003 1003 256
  rw [gridThree_base_slice_1986] at h
  exact h

theorem gridThree_base_slice_1987 :
    gridThreeBaseSlice 1003 1259 256 = 74237247633 := by
  decide +kernel

theorem gridThree_slice_upper_1987 :
    gridThreeSlice 1003 1259 256 ≤ 74237247633 := by
  have h := gridThreeSlice_le_base 1003 1259 256
  rw [gridThree_base_slice_1987] at h
  exact h

theorem gridThree_base_slice_1988 :
    gridThreeBaseSlice 1003 1515 256 = 10943307768 := by
  decide +kernel

theorem gridThree_slice_upper_1988 :
    gridThreeSlice 1003 1515 256 ≤ 10943307768 := by
  have h := gridThreeSlice_le_base 1003 1515 256
  rw [gridThree_base_slice_1988] at h
  exact h

theorem gridThree_base_slice_1989 :
    gridThreeBaseSlice 1004 1004 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1989 :
    gridThreeSlice 1004 1004 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1004 1004 256
  rw [gridThree_base_slice_1989] at h
  exact h

theorem gridThree_base_slice_1990 :
    gridThreeBaseSlice 1004 1260 256 = 74900083617 := by
  decide +kernel

theorem gridThree_slice_upper_1990 :
    gridThreeSlice 1004 1260 256 ≤ 74900083617 := by
  have h := gridThreeSlice_le_base 1004 1260 256
  rw [gridThree_base_slice_1990] at h
  exact h

theorem gridThree_base_slice_1991 :
    gridThreeBaseSlice 1004 1516 256 = 10255867707 := by
  decide +kernel

theorem gridThree_slice_upper_1991 :
    gridThreeSlice 1004 1516 256 ≤ 10255867707 := by
  have h := gridThreeSlice_le_base 1004 1516 256
  rw [gridThree_base_slice_1991] at h
  exact h

theorem gridThree_base_slice_1992 :
    gridThreeBaseSlice 1005 1005 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1992 :
    gridThreeSlice 1005 1005 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1005 1005 256
  rw [gridThree_base_slice_1992] at h
  exact h

theorem gridThree_base_slice_1993 :
    gridThreeBaseSlice 1005 1261 256 = 75562544461 := by
  decide +kernel

theorem gridThree_slice_upper_1993 :
    gridThreeSlice 1005 1261 256 ≤ 75562544461 := by
  have h := gridThreeSlice_le_base 1005 1261 256
  rw [gridThree_base_slice_1993] at h
  exact h

theorem gridThree_base_slice_1994 :
    gridThreeBaseSlice 1005 1517 256 = 9910197136 := by
  decide +kernel

theorem gridThree_slice_upper_1994 :
    gridThreeSlice 1005 1517 256 ≤ 9910197136 := by
  have h := gridThreeSlice_le_base 1005 1517 256
  rw [gridThree_base_slice_1994] at h
  exact h

theorem gridThree_base_slice_1995 :
    gridThreeBaseSlice 1006 1006 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1995 :
    gridThreeSlice 1006 1006 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1006 1006 256
  rw [gridThree_base_slice_1995] at h
  exact h

theorem gridThree_base_slice_1996 :
    gridThreeBaseSlice 1006 1262 256 = 76224633685 := by
  decide +kernel

theorem gridThree_slice_upper_1996 :
    gridThreeSlice 1006 1262 256 ≤ 76224633685 := by
  have h := gridThreeSlice_le_base 1006 1262 256
  rw [gridThree_base_slice_1996] at h
  exact h

theorem gridThree_base_slice_1997 :
    gridThreeBaseSlice 1006 1518 256 = 9223653522 := by
  decide +kernel

theorem gridThree_slice_upper_1997 :
    gridThreeSlice 1006 1518 256 ≤ 9223653522 := by
  have h := gridThreeSlice_le_base 1006 1518 256
  rw [gridThree_base_slice_1997] at h
  exact h

theorem gridThree_base_slice_1998 :
    gridThreeBaseSlice 1007 1007 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1998 :
    gridThreeSlice 1007 1007 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1007 1007 256
  rw [gridThree_base_slice_1998] at h
  exact h

theorem gridThree_base_slice_1999 :
    gridThreeBaseSlice 1007 1263 256 = 76886354793 := by
  decide +kernel

theorem gridThree_slice_upper_1999 :
    gridThreeSlice 1007 1263 256 ≤ 76886354793 := by
  have h := gridThreeSlice_le_base 1007 1263 256
  rw [gridThree_base_slice_1999] at h
  exact h

theorem gridThree_base_slice_2000 :
    gridThreeBaseSlice 1007 1519 256 = 8878635862 := by
  decide +kernel

theorem gridThree_slice_upper_2000 :
    gridThreeSlice 1007 1519 256 ≤ 8878635862 := by
  have h := gridThreeSlice_le_base 1007 1519 256
  rw [gridThree_base_slice_2000] at h
  exact h

theorem gridThree_base_slice_2001 :
    gridThreeBaseSlice 1008 1008 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2001 :
    gridThreeSlice 1008 1008 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1008 1008 256
  rw [gridThree_base_slice_2001] at h
  exact h

theorem gridThree_base_slice_2002 :
    gridThreeBaseSlice 1008 1264 256 = 77547711278 := by
  decide +kernel

theorem gridThree_slice_upper_2002 :
    gridThreeSlice 1008 1264 256 ≤ 77547711278 := by
  have h := gridThreeSlice_le_base 1008 1264 256
  rw [gridThree_base_slice_2002] at h
  exact h

theorem gridThree_base_slice_2003 :
    gridThreeBaseSlice 1008 1520 256 = 8192975754 := by
  decide +kernel

theorem gridThree_slice_upper_2003 :
    gridThreeSlice 1008 1520 256 ≤ 8192975754 := by
  have h := gridThreeSlice_le_base 1008 1520 256
  rw [gridThree_base_slice_2003] at h
  exact h

theorem gridThree_base_slice_2004 :
    gridThreeBaseSlice 1009 1009 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2004 :
    gridThreeSlice 1009 1009 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1009 1009 256
  rw [gridThree_base_slice_2004] at h
  exact h

theorem gridThree_base_slice_2005 :
    gridThreeBaseSlice 1009 1265 256 = 78208706640 := by
  decide +kernel

theorem gridThree_slice_upper_2005 :
    gridThreeSlice 1009 1265 256 ≤ 78208706640 := by
  have h := gridThreeSlice_le_base 1009 1265 256
  rw [gridThree_base_slice_2005] at h
  exact h

theorem gridThree_base_slice_2006 :
    gridThreeBaseSlice 1009 1521 256 = 7848599884 := by
  decide +kernel

theorem gridThree_slice_upper_2006 :
    gridThreeSlice 1009 1521 256 ≤ 7848599884 := by
  have h := gridThreeSlice_le_base 1009 1521 256
  rw [gridThree_base_slice_2006] at h
  exact h

theorem gridThree_base_slice_2007 :
    gridThreeBaseSlice 1010 1010 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2007 :
    gridThreeSlice 1010 1010 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1010 1010 256
  rw [gridThree_base_slice_2007] at h
  exact h

theorem gridThree_base_slice_2008 :
    gridThreeBaseSlice 1010 1266 256 = 78869344351 := by
  decide +kernel

theorem gridThree_slice_upper_2008 :
    gridThreeSlice 1010 1266 256 ≤ 78869344351 := by
  have h := gridThreeSlice_le_base 1010 1266 256
  rw [gridThree_base_slice_2008] at h
  exact h

theorem gridThree_base_slice_2009 :
    gridThreeBaseSlice 1010 1522 256 = 7163810379 := by
  decide +kernel

theorem gridThree_slice_upper_2009 :
    gridThreeSlice 1010 1522 256 ≤ 7163810379 := by
  have h := gridThreeSlice_le_base 1010 1522 256
  rw [gridThree_base_slice_2009] at h
  exact h

theorem gridThree_base_slice_2010 :
    gridThreeBaseSlice 1011 1011 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2010 :
    gridThreeSlice 1011 1011 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1011 1011 256
  rw [gridThree_base_slice_2010] at h
  exact h

theorem gridThree_base_slice_2011 :
    gridThreeBaseSlice 1011 1267 256 = 79529627894 := by
  decide +kernel

theorem gridThree_slice_upper_2011 :
    gridThreeSlice 1011 1267 256 ≤ 79529627894 := by
  have h := gridThreeSlice_le_base 1011 1267 256
  rw [gridThree_base_slice_2011] at h
  exact h

theorem gridThree_base_slice_2012 :
    gridThreeBaseSlice 1011 1523 256 = 6820065206 := by
  decide +kernel

theorem gridThree_slice_upper_2012 :
    gridThreeSlice 1011 1523 256 ≤ 6820065206 := by
  have h := gridThreeSlice_le_base 1011 1523 256
  rw [gridThree_base_slice_2012] at h
  exact h

theorem gridThree_base_slice_2013 :
    gridThreeBaseSlice 1012 1012 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2013 :
    gridThreeSlice 1012 1012 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1012 1012 256
  rw [gridThree_base_slice_2013] at h
  exact h

theorem gridThree_base_slice_2014 :
    gridThreeBaseSlice 1012 1268 256 = 80189560740 := by
  decide +kernel

theorem gridThree_slice_upper_2014 :
    gridThreeSlice 1012 1268 256 ≤ 80189560740 := by
  have h := gridThreeSlice_le_base 1012 1268 256
  rw [gridThree_base_slice_2014] at h
  exact h

theorem gridThree_base_slice_2015 :
    gridThreeBaseSlice 1012 1524 256 = 6136133457 := by
  decide +kernel

theorem gridThree_slice_upper_2015 :
    gridThreeSlice 1012 1524 256 ≤ 6136133457 := by
  have h := gridThreeSlice_le_base 1012 1524 256
  rw [gridThree_base_slice_2015] at h
  exact h

theorem gridThree_base_slice_2016 :
    gridThreeBaseSlice 1013 1013 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2016 :
    gridThreeSlice 1013 1013 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1013 1013 256
  rw [gridThree_base_slice_2016] at h
  exact h

theorem gridThree_base_slice_2017 :
    gridThreeBaseSlice 1013 1269 256 = 80849146374 := by
  decide +kernel

theorem gridThree_slice_upper_2017 :
    gridThreeSlice 1013 1269 256 ≤ 80849146374 := by
  have h := gridThreeSlice_le_base 1013 1269 256
  rw [gridThree_base_slice_2017] at h
  exact h

theorem gridThree_base_slice_2018 :
    gridThreeBaseSlice 1013 1525 256 = 5793007945 := by
  decide +kernel

theorem gridThree_slice_upper_2018 :
    gridThreeSlice 1013 1525 256 ≤ 5793007945 := by
  have h := gridThreeSlice_le_base 1013 1525 256
  rw [gridThree_base_slice_2018] at h
  exact h

theorem gridThree_base_slice_2019 :
    gridThreeBaseSlice 1014 1014 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2019 :
    gridThreeSlice 1014 1014 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1014 1014 256
  rw [gridThree_base_slice_2019] at h
  exact h

theorem gridThree_base_slice_2020 :
    gridThreeBaseSlice 1014 1270 256 = 81508388226 := by
  decide +kernel

theorem gridThree_slice_upper_2020 :
    gridThreeSlice 1014 1270 256 ≤ 81508388226 := by
  have h := gridThreeSlice_le_base 1014 1270 256
  rw [gridThree_base_slice_2020] at h
  exact h

theorem gridThree_base_slice_2021 :
    gridThreeBaseSlice 1014 1526 256 = 5109921147 := by
  decide +kernel

theorem gridThree_slice_upper_2021 :
    gridThreeSlice 1014 1526 256 ≤ 5109921147 := by
  have h := gridThreeSlice_le_base 1014 1526 256
  rw [gridThree_base_slice_2021] at h
  exact h

theorem gridThree_base_slice_2022 :
    gridThreeBaseSlice 1015 1015 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2022 :
    gridThreeSlice 1015 1015 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1015 1015 256
  rw [gridThree_base_slice_2022] at h
  exact h

theorem gridThree_base_slice_2023 :
    gridThreeBaseSlice 1015 1271 256 = 82167289774 := by
  decide +kernel

theorem gridThree_slice_upper_2023 :
    gridThreeSlice 1015 1271 256 ≤ 82167289774 := by
  have h := gridThreeSlice_le_base 1015 1271 256
  rw [gridThree_base_slice_2023] at h
  exact h

theorem gridThree_base_slice_2024 :
    gridThreeBaseSlice 1015 1527 256 = 4767404283 := by
  decide +kernel

theorem gridThree_slice_upper_2024 :
    gridThreeSlice 1015 1527 256 ≤ 4767404283 := by
  have h := gridThreeSlice_le_base 1015 1527 256
  rw [gridThree_base_slice_2024] at h
  exact h

theorem gridThree_base_slice_2025 :
    gridThreeBaseSlice 1016 1016 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2025 :
    gridThreeSlice 1016 1016 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1016 1016 256
  rw [gridThree_base_slice_2025] at h
  exact h

theorem gridThree_base_slice_2026 :
    gridThreeBaseSlice 1016 1272 256 = 82825854461 := by
  decide +kernel

theorem gridThree_slice_upper_2026 :
    gridThreeSlice 1016 1272 256 ≤ 82825854461 := by
  have h := gridThreeSlice_le_base 1016 1272 256
  rw [gridThree_base_slice_2026] at h
  exact h

theorem gridThree_base_slice_2027 :
    gridThreeBaseSlice 1016 1528 256 = 4085149689 := by
  decide +kernel

theorem gridThree_slice_upper_2027 :
    gridThreeSlice 1016 1528 256 ≤ 4085149689 := by
  have h := gridThreeSlice_le_base 1016 1528 256
  rw [gridThree_base_slice_2027] at h
  exact h

theorem gridThree_base_slice_2028 :
    gridThreeBaseSlice 1017 1017 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2028 :
    gridThreeSlice 1017 1017 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1017 1017 256
  rw [gridThree_base_slice_2028] at h
  exact h

theorem gridThree_base_slice_2029 :
    gridThreeBaseSlice 1017 1273 256 = 83484085726 := by
  decide +kernel

theorem gridThree_slice_upper_2029 :
    gridThreeSlice 1017 1273 256 ≤ 83484085726 := by
  have h := gridThreeSlice_le_base 1017 1273 256
  rw [gridThree_base_slice_2029] at h
  exact h

theorem gridThree_base_slice_2030 :
    gridThreeBaseSlice 1017 1529 256 = 3743230505 := by
  decide +kernel

theorem gridThree_slice_upper_2030 :
    gridThreeSlice 1017 1529 256 ≤ 3743230505 := by
  have h := gridThreeSlice_le_base 1017 1529 256
  rw [gridThree_base_slice_2030] at h
  exact h

theorem gridThree_base_slice_2031 :
    gridThreeBaseSlice 1018 1018 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2031 :
    gridThreeSlice 1018 1018 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1018 1018 256
  rw [gridThree_base_slice_2031] at h
  exact h

theorem gridThree_base_slice_2032 :
    gridThreeBaseSlice 1018 1274 256 = 84141987004 := by
  decide +kernel

theorem gridThree_slice_upper_2032 :
    gridThreeSlice 1018 1274 256 ≤ 84141987004 := by
  have h := gridThreeSlice_le_base 1018 1274 256
  rw [gridThree_base_slice_2032] at h
  exact h

theorem gridThree_base_slice_2033 :
    gridThreeBaseSlice 1018 1530 256 = 3061795401 := by
  decide +kernel

theorem gridThree_slice_upper_2033 :
    gridThreeSlice 1018 1530 256 ≤ 3061795401 := by
  have h := gridThreeSlice_le_base 1018 1530 256
  rw [gridThree_base_slice_2033] at h
  exact h

theorem gridThree_base_slice_2034 :
    gridThreeBaseSlice 1019 1019 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2034 :
    gridThreeSlice 1019 1019 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1019 1019 256
  rw [gridThree_base_slice_2034] at h
  exact h

theorem gridThree_base_slice_2035 :
    gridThreeBaseSlice 1019 1275 256 = 84799561743 := by
  decide +kernel

theorem gridThree_slice_upper_2035 :
    gridThreeSlice 1019 1275 256 ≤ 84799561743 := by
  have h := gridThreeSlice_le_base 1019 1275 256
  rw [gridThree_base_slice_2035] at h
  exact h

theorem gridThree_base_slice_2036 :
    gridThreeBaseSlice 1019 1531 256 = 2720462966 := by
  decide +kernel

theorem gridThree_slice_upper_2036 :
    gridThreeSlice 1019 1531 256 ≤ 2720462966 := by
  have h := gridThreeSlice_le_base 1019 1531 256
  rw [gridThree_base_slice_2036] at h
  exact h

theorem gridThree_base_slice_2037 :
    gridThreeBaseSlice 1020 1020 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2037 :
    gridThreeSlice 1020 1020 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1020 1020 256
  rw [gridThree_base_slice_2037] at h
  exact h

theorem gridThree_base_slice_2038 :
    gridThreeBaseSlice 1020 1276 256 = 85456813352 := by
  decide +kernel

theorem gridThree_slice_upper_2038 :
    gridThreeSlice 1020 1276 256 ≤ 85456813352 := by
  have h := gridThreeSlice_le_base 1020 1276 256
  rw [gridThree_base_slice_2038] at h
  exact h

theorem gridThree_base_slice_2039 :
    gridThreeBaseSlice 1020 1532 256 = 2039834690 := by
  decide +kernel

theorem gridThree_slice_upper_2039 :
    gridThreeSlice 1020 1532 256 ≤ 2039834690 := by
  have h := gridThreeSlice_le_base 1020 1532 256
  rw [gridThree_base_slice_2039] at h
  exact h

theorem gridThree_base_slice_2040 :
    gridThreeBaseSlice 1021 1021 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2040 :
    gridThreeSlice 1021 1021 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1021 1021 256
  rw [gridThree_base_slice_2040] at h
  exact h

theorem gridThree_base_slice_2041 :
    gridThreeBaseSlice 1021 1277 256 = 86113745258 := by
  decide +kernel

theorem gridThree_slice_upper_2041 :
    gridThreeSlice 1021 1277 256 ≤ 86113745258 := by
  have h := gridThreeSlice_le_base 1021 1277 256
  rw [gridThree_base_slice_2041] at h
  exact h

theorem gridThree_base_slice_2042 :
    gridThreeBaseSlice 1021 1533 256 = 1699078106 := by
  decide +kernel

theorem gridThree_slice_upper_2042 :
    gridThreeSlice 1021 1533 256 ≤ 1699078106 := by
  have h := gridThreeSlice_le_base 1021 1533 256
  rw [gridThree_base_slice_2042] at h
  exact h

theorem gridThree_base_slice_2043 :
    gridThreeBaseSlice 1022 1022 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2043 :
    gridThreeSlice 1022 1022 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1022 1022 256
  rw [gridThree_base_slice_2043] at h
  exact h

theorem gridThree_base_slice_2044 :
    gridThreeBaseSlice 1022 1278 256 = 86770360879 := by
  decide +kernel

theorem gridThree_slice_upper_2044 :
    gridThreeSlice 1022 1278 256 ≤ 86770360879 := by
  have h := gridThreeSlice_le_base 1022 1278 256
  rw [gridThree_base_slice_2044] at h
  exact h

theorem gridThree_base_slice_2045 :
    gridThreeBaseSlice 1022 1534 256 = 1019244036 := by
  decide +kernel

theorem gridThree_slice_upper_2045 :
    gridThreeSlice 1022 1534 256 ≤ 1019244036 := by
  have h := gridThreeSlice_le_base 1022 1534 256
  rw [gridThree_base_slice_2045] at h
  exact h

theorem gridThree_base_slice_2046 :
    gridThreeBaseSlice 1023 1023 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_2046 :
    gridThreeSlice 1023 1023 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 1023 1023 256
  rw [gridThree_base_slice_2046] at h
  exact h

theorem gridThree_base_slice_2047 :
    gridThreeBaseSlice 1023 1279 256 = 87426663619 := by
  decide +kernel

theorem gridThree_slice_upper_2047 :
    gridThreeSlice 1023 1279 256 ≤ 87426663619 := by
  have h := gridThreeSlice_le_base 1023 1279 256
  rw [gridThree_base_slice_2047] at h
  exact h

end GoldbachChowla.Certificate
