import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_1536 :
    gridThreeBaseSlice 853 1109 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1536 :
    gridThreeSlice 853 1109 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 853 1109 256
  rw [gridThree_base_slice_1536] at h
  exact h

theorem gridThree_base_slice_1537 :
    gridThreeBaseSlice 853 1365 256 = 62770955747 := by
  decide +kernel

theorem gridThree_slice_upper_1537 :
    gridThreeSlice 853 1365 256 ≤ 62770955747 := by
  have h := gridThreeSlice_le_base 853 1365 256
  rw [gridThree_base_slice_1537] at h
  exact h

theorem gridThree_base_slice_1538 :
    gridThreeBaseSlice 853 1621 256 = 365489482 := by
  decide +kernel

theorem gridThree_slice_upper_1538 :
    gridThreeSlice 853 1621 256 ≤ 365489482 := by
  have h := gridThreeSlice_le_base 853 1621 256
  rw [gridThree_base_slice_1538] at h
  exact h

theorem gridThree_base_slice_1539 :
    gridThreeBaseSlice 854 854 256 = 11609111902 := by
  decide +kernel

theorem gridThree_slice_upper_1539 :
    gridThreeSlice 854 854 256 ≤ 11609111902 := by
  have h := gridThreeSlice_le_base 854 854 256
  rw [gridThree_base_slice_1539] at h
  exact h

theorem gridThree_base_slice_1540 :
    gridThreeBaseSlice 854 1110 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1540 :
    gridThreeSlice 854 1110 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 854 1110 256
  rw [gridThree_base_slice_1540] at h
  exact h

theorem gridThree_base_slice_1541 :
    gridThreeBaseSlice 854 1366 256 = 63103884357 := by
  decide +kernel

theorem gridThree_slice_upper_1541 :
    gridThreeSlice 854 1366 256 ≤ 63103884357 := by
  have h := gridThreeSlice_le_base 854 1366 256
  rw [gridThree_base_slice_1541] at h
  exact h

theorem gridThree_base_slice_1542 :
    gridThreeBaseSlice 855 855 256 = 11326155158 := by
  decide +kernel

theorem gridThree_slice_upper_1542 :
    gridThreeSlice 855 855 256 ≤ 11326155158 := by
  have h := gridThreeSlice_le_base 855 855 256
  rw [gridThree_base_slice_1542] at h
  exact h

theorem gridThree_base_slice_1543 :
    gridThreeBaseSlice 855 1111 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1543 :
    gridThreeSlice 855 1111 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 855 1111 256
  rw [gridThree_base_slice_1543] at h
  exact h

theorem gridThree_base_slice_1544 :
    gridThreeBaseSlice 855 1367 256 = 63436313130 := by
  decide +kernel

theorem gridThree_slice_upper_1544 :
    gridThreeSlice 855 1367 256 ≤ 63436313130 := by
  have h := gridThreeSlice_le_base 855 1367 256
  rw [gridThree_base_slice_1544] at h
  exact h

theorem gridThree_base_slice_1545 :
    gridThreeBaseSlice 856 856 256 = 11043651438 := by
  decide +kernel

theorem gridThree_slice_upper_1545 :
    gridThreeSlice 856 856 256 ≤ 11043651438 := by
  have h := gridThreeSlice_le_base 856 856 256
  rw [gridThree_base_slice_1545] at h
  exact h

theorem gridThree_base_slice_1546 :
    gridThreeBaseSlice 856 1112 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1546 :
    gridThreeSlice 856 1112 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 856 1112 256
  rw [gridThree_base_slice_1546] at h
  exact h

theorem gridThree_base_slice_1547 :
    gridThreeBaseSlice 856 1368 256 = 63403811233 := by
  decide +kernel

theorem gridThree_slice_upper_1547 :
    gridThreeSlice 856 1368 256 ≤ 63403811233 := by
  have h := gridThreeSlice_le_base 856 1368 256
  rw [gridThree_base_slice_1547] at h
  exact h

theorem gridThree_base_slice_1548 :
    gridThreeBaseSlice 857 857 256 = 10761598364 := by
  decide +kernel

theorem gridThree_slice_upper_1548 :
    gridThreeSlice 857 857 256 ≤ 10761598364 := by
  have h := gridThreeSlice_le_base 857 857 256
  rw [gridThree_base_slice_1548] at h
  exact h

theorem gridThree_base_slice_1549 :
    gridThreeBaseSlice 857 1113 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1549 :
    gridThreeSlice 857 1113 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 857 1113 256
  rw [gridThree_base_slice_1549] at h
  exact h

theorem gridThree_base_slice_1550 :
    gridThreeBaseSlice 857 1369 256 = 63735897211 := by
  decide +kernel

theorem gridThree_slice_upper_1550 :
    gridThreeSlice 857 1369 256 ≤ 63735897211 := by
  have h := gridThreeSlice_le_base 857 1369 256
  rw [gridThree_base_slice_1550] at h
  exact h

theorem gridThree_base_slice_1551 :
    gridThreeBaseSlice 858 858 256 = 10479993553 := by
  decide +kernel

theorem gridThree_slice_upper_1551 :
    gridThreeSlice 858 858 256 ≤ 10479993553 := by
  have h := gridThreeSlice_le_base 858 858 256
  rw [gridThree_base_slice_1551] at h
  exact h

theorem gridThree_base_slice_1552 :
    gridThreeBaseSlice 858 1114 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1552 :
    gridThreeSlice 858 1114 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 858 1114 256
  rw [gridThree_base_slice_1552] at h
  exact h

theorem gridThree_base_slice_1553 :
    gridThreeBaseSlice 858 1370 256 = 63703455735 := by
  decide +kernel

theorem gridThree_slice_upper_1553 :
    gridThreeSlice 858 1370 256 ≤ 63703455735 := by
  have h := gridThreeSlice_le_base 858 1370 256
  rw [gridThree_base_slice_1553] at h
  exact h

theorem gridThree_base_slice_1554 :
    gridThreeBaseSlice 859 859 256 = 10198834650 := by
  decide +kernel

theorem gridThree_slice_upper_1554 :
    gridThreeSlice 859 859 256 ≤ 10198834650 := by
  have h := gridThreeSlice_le_base 859 859 256
  rw [gridThree_base_slice_1554] at h
  exact h

theorem gridThree_base_slice_1555 :
    gridThreeBaseSlice 859 1115 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1555 :
    gridThreeSlice 859 1115 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 859 1115 256
  rw [gridThree_base_slice_1555] at h
  exact h

theorem gridThree_base_slice_1556 :
    gridThreeBaseSlice 859 1371 256 = 64035203076 := by
  decide +kernel

theorem gridThree_slice_upper_1556 :
    gridThreeSlice 859 1371 256 ≤ 64035203076 := by
  have h := gridThreeSlice_le_base 859 1371 256
  rw [gridThree_base_slice_1556] at h
  exact h

theorem gridThree_base_slice_1557 :
    gridThreeBaseSlice 860 860 256 = 9918119297 := by
  decide +kernel

theorem gridThree_slice_upper_1557 :
    gridThreeSlice 860 860 256 ≤ 9918119297 := by
  have h := gridThreeSlice_le_base 860 860 256
  rw [gridThree_base_slice_1557] at h
  exact h

theorem gridThree_base_slice_1558 :
    gridThreeBaseSlice 860 1116 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1558 :
    gridThreeSlice 860 1116 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 860 1116 256
  rw [gridThree_base_slice_1558] at h
  exact h

theorem gridThree_base_slice_1559 :
    gridThreeBaseSlice 860 1372 256 = 64002823458 := by
  decide +kernel

theorem gridThree_slice_upper_1559 :
    gridThreeSlice 860 1372 256 ≤ 64002823458 := by
  have h := gridThreeSlice_le_base 860 1372 256
  rw [gridThree_base_slice_1559] at h
  exact h

theorem gridThree_base_slice_1560 :
    gridThreeBaseSlice 861 861 256 = 9637845159 := by
  decide +kernel

theorem gridThree_slice_upper_1560 :
    gridThreeSlice 861 861 256 ≤ 9637845159 := by
  have h := gridThreeSlice_le_base 861 861 256
  rw [gridThree_base_slice_1560] at h
  exact h

theorem gridThree_base_slice_1561 :
    gridThreeBaseSlice 861 1117 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1561 :
    gridThreeSlice 861 1117 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 861 1117 256
  rw [gridThree_base_slice_1561] at h
  exact h

theorem gridThree_base_slice_1562 :
    gridThreeBaseSlice 861 1373 256 = 64334236273 := by
  decide +kernel

theorem gridThree_slice_upper_1562 :
    gridThreeSlice 861 1373 256 ≤ 64334236273 := by
  have h := gridThreeSlice_le_base 861 1373 256
  rw [gridThree_base_slice_1562] at h
  exact h

theorem gridThree_base_slice_1563 :
    gridThreeBaseSlice 862 862 256 = 9358009908 := by
  decide +kernel

theorem gridThree_slice_upper_1563 :
    gridThreeSlice 862 862 256 ≤ 9358009908 := by
  have h := gridThreeSlice_le_base 862 862 256
  rw [gridThree_base_slice_1563] at h
  exact h

theorem gridThree_base_slice_1564 :
    gridThreeBaseSlice 862 1118 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1564 :
    gridThreeSlice 862 1118 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 862 1118 256
  rw [gridThree_base_slice_1564] at h
  exact h

theorem gridThree_base_slice_1565 :
    gridThreeBaseSlice 862 1374 256 = 64301919948 := by
  decide +kernel

theorem gridThree_slice_upper_1565 :
    gridThreeSlice 862 1374 256 ≤ 64301919948 := by
  have h := gridThreeSlice_le_base 862 1374 256
  rw [gridThree_base_slice_1565] at h
  exact h

theorem gridThree_base_slice_1566 :
    gridThreeBaseSlice 863 863 256 = 9078611213 := by
  decide +kernel

theorem gridThree_slice_upper_1566 :
    gridThreeSlice 863 863 256 ≤ 9078611213 := by
  have h := gridThreeSlice_le_base 863 863 256
  rw [gridThree_base_slice_1566] at h
  exact h

theorem gridThree_base_slice_1567 :
    gridThreeBaseSlice 863 1119 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1567 :
    gridThreeSlice 863 1119 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 863 1119 256
  rw [gridThree_base_slice_1567] at h
  exact h

theorem gridThree_base_slice_1568 :
    gridThreeBaseSlice 863 1375 256 = 64633002367 := by
  decide +kernel

theorem gridThree_slice_upper_1568 :
    gridThreeSlice 863 1375 256 ≤ 64633002367 := by
  have h := gridThreeSlice_le_base 863 1375 256
  rw [gridThree_base_slice_1568] at h
  exact h

theorem gridThree_base_slice_1569 :
    gridThreeBaseSlice 864 864 256 = 8799646769 := by
  decide +kernel

theorem gridThree_slice_upper_1569 :
    gridThreeSlice 864 864 256 ≤ 8799646769 := by
  have h := gridThreeSlice_le_base 864 864 256
  rw [gridThree_base_slice_1569] at h
  exact h

theorem gridThree_base_slice_1570 :
    gridThreeBaseSlice 864 1120 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1570 :
    gridThreeSlice 864 1120 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 864 1120 256
  rw [gridThree_base_slice_1570] at h
  exact h

theorem gridThree_base_slice_1571 :
    gridThreeBaseSlice 864 1376 256 = 64600750762 := by
  decide +kernel

theorem gridThree_slice_upper_1571 :
    gridThreeSlice 864 1376 256 ≤ 64600750762 := by
  have h := gridThreeSlice_le_base 864 1376 256
  rw [gridThree_base_slice_1571] at h
  exact h

theorem gridThree_base_slice_1572 :
    gridThreeBaseSlice 865 865 256 = 8521114259 := by
  decide +kernel

theorem gridThree_slice_upper_1572 :
    gridThreeSlice 865 865 256 ≤ 8521114259 := by
  have h := gridThreeSlice_le_base 865 865 256
  rw [gridThree_base_slice_1572] at h
  exact h

theorem gridThree_base_slice_1573 :
    gridThreeBaseSlice 865 1121 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1573 :
    gridThreeSlice 865 1121 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 865 1121 256
  rw [gridThree_base_slice_1573] at h
  exact h

theorem gridThree_base_slice_1574 :
    gridThreeBaseSlice 865 1377 256 = 64931506842 := by
  decide +kernel

theorem gridThree_slice_upper_1574 :
    gridThreeSlice 865 1377 256 ≤ 64931506842 := by
  have h := gridThreeSlice_le_base 865 1377 256
  rw [gridThree_base_slice_1574] at h
  exact h

theorem gridThree_base_slice_1575 :
    gridThreeBaseSlice 866 866 256 = 8243011409 := by
  decide +kernel

theorem gridThree_slice_upper_1575 :
    gridThreeSlice 866 866 256 ≤ 8243011409 := by
  have h := gridThreeSlice_le_base 866 866 256
  rw [gridThree_base_slice_1575] at h
  exact h

theorem gridThree_base_slice_1576 :
    gridThreeBaseSlice 866 1122 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1576 :
    gridThreeSlice 866 1122 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 866 1122 256
  rw [gridThree_base_slice_1576] at h
  exact h

theorem gridThree_base_slice_1577 :
    gridThreeBaseSlice 866 1378 256 = 64899321362 := by
  decide +kernel

theorem gridThree_slice_upper_1577 :
    gridThreeSlice 866 1378 256 ≤ 64899321362 := by
  have h := gridThreeSlice_le_base 866 1378 256
  rw [gridThree_base_slice_1577] at h
  exact h

theorem gridThree_base_slice_1578 :
    gridThreeBaseSlice 867 867 256 = 7965335919 := by
  decide +kernel

theorem gridThree_slice_upper_1578 :
    gridThreeSlice 867 867 256 ≤ 7965335919 := by
  have h := gridThreeSlice_le_base 867 867 256
  rw [gridThree_base_slice_1578] at h
  exact h

theorem gridThree_base_slice_1579 :
    gridThreeBaseSlice 867 1123 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1579 :
    gridThreeSlice 867 1123 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 867 1123 256
  rw [gridThree_base_slice_1579] at h
  exact h

theorem gridThree_base_slice_1580 :
    gridThreeBaseSlice 867 1379 256 = 65229755152 := by
  decide +kernel

theorem gridThree_slice_upper_1580 :
    gridThreeSlice 867 1379 256 ≤ 65229755152 := by
  have h := gridThreeSlice_le_base 867 1379 256
  rw [gridThree_base_slice_1580] at h
  exact h

theorem gridThree_base_slice_1581 :
    gridThreeBaseSlice 868 868 256 = 7688085524 := by
  decide +kernel

theorem gridThree_slice_upper_1581 :
    gridThreeSlice 868 868 256 ≤ 7688085524 := by
  have h := gridThreeSlice_le_base 868 868 256
  rw [gridThree_base_slice_1581] at h
  exact h

theorem gridThree_base_slice_1582 :
    gridThreeBaseSlice 868 1124 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1582 :
    gridThreeSlice 868 1124 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 868 1124 256
  rw [gridThree_base_slice_1582] at h
  exact h

theorem gridThree_base_slice_1583 :
    gridThreeBaseSlice 868 1380 256 = 65197637207 := by
  decide +kernel

theorem gridThree_slice_upper_1583 :
    gridThreeSlice 868 1380 256 ≤ 65197637207 := by
  have h := gridThreeSlice_le_base 868 1380 256
  rw [gridThree_base_slice_1583] at h
  exact h

theorem gridThree_base_slice_1584 :
    gridThreeBaseSlice 869 869 256 = 7411257960 := by
  decide +kernel

theorem gridThree_slice_upper_1584 :
    gridThreeSlice 869 869 256 ≤ 7411257960 := by
  have h := gridThreeSlice_le_base 869 869 256
  rw [gridThree_base_slice_1584] at h
  exact h

theorem gridThree_base_slice_1585 :
    gridThreeBaseSlice 869 1125 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1585 :
    gridThreeSlice 869 1125 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 869 1125 256
  rw [gridThree_base_slice_1585] at h
  exact h

theorem gridThree_base_slice_1586 :
    gridThreeBaseSlice 869 1381 256 = 65527752735 := by
  decide +kernel

theorem gridThree_slice_upper_1586 :
    gridThreeSlice 869 1381 256 ≤ 65527752735 := by
  have h := gridThreeSlice_le_base 869 1381 256
  rw [gridThree_base_slice_1586] at h
  exact h

theorem gridThree_base_slice_1587 :
    gridThreeBaseSlice 870 870 256 = 7134850964 := by
  decide +kernel

theorem gridThree_slice_upper_1587 :
    gridThreeSlice 870 870 256 ≤ 7134850964 := by
  have h := gridThreeSlice_le_base 870 870 256
  rw [gridThree_base_slice_1587] at h
  exact h

theorem gridThree_base_slice_1588 :
    gridThreeBaseSlice 870 1126 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1588 :
    gridThreeSlice 870 1126 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 870 1126 256
  rw [gridThree_base_slice_1588] at h
  exact h

theorem gridThree_base_slice_1589 :
    gridThreeBaseSlice 870 1382 256 = 65495703724 := by
  decide +kernel

theorem gridThree_slice_upper_1589 :
    gridThreeSlice 870 1382 256 ≤ 65495703724 := by
  have h := gridThreeSlice_le_base 870 1382 256
  rw [gridThree_base_slice_1589] at h
  exact h

theorem gridThree_base_slice_1590 :
    gridThreeBaseSlice 871 871 256 = 6858862286 := by
  decide +kernel

theorem gridThree_slice_upper_1590 :
    gridThreeSlice 871 871 256 ≤ 6858862286 := by
  have h := gridThreeSlice_le_base 871 871 256
  rw [gridThree_base_slice_1590] at h
  exact h

theorem gridThree_base_slice_1591 :
    gridThreeBaseSlice 871 1127 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1591 :
    gridThreeSlice 871 1127 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 871 1127 256
  rw [gridThree_base_slice_1591] at h
  exact h

theorem gridThree_base_slice_1592 :
    gridThreeBaseSlice 871 1383 256 = 65825504979 := by
  decide +kernel

theorem gridThree_slice_upper_1592 :
    gridThreeSlice 871 1383 256 ≤ 65825504979 := by
  have h := gridThreeSlice_le_base 871 1383 256
  rw [gridThree_base_slice_1592] at h
  exact h

theorem gridThree_base_slice_1593 :
    gridThreeBaseSlice 872 872 256 = 6583289708 := by
  decide +kernel

theorem gridThree_slice_upper_1593 :
    gridThreeSlice 872 872 256 ≤ 6583289708 := by
  have h := gridThreeSlice_le_base 872 872 256
  rw [gridThree_base_slice_1593] at h
  exact h

theorem gridThree_base_slice_1594 :
    gridThreeBaseSlice 872 1128 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1594 :
    gridThreeSlice 872 1128 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 872 1128 256
  rw [gridThree_base_slice_1594] at h
  exact h

theorem gridThree_base_slice_1595 :
    gridThreeBaseSlice 872 1384 256 = 65793526283 := by
  decide +kernel

theorem gridThree_slice_upper_1595 :
    gridThreeSlice 872 1384 256 ≤ 65793526283 := by
  have h := gridThreeSlice_le_base 872 1384 256
  rw [gridThree_base_slice_1595] at h
  exact h

theorem gridThree_base_slice_1596 :
    gridThreeBaseSlice 873 873 256 = 6308130987 := by
  decide +kernel

theorem gridThree_slice_upper_1596 :
    gridThreeSlice 873 873 256 ≤ 6308130987 := by
  have h := gridThreeSlice_le_base 873 873 256
  rw [gridThree_base_slice_1596] at h
  exact h

theorem gridThree_base_slice_1597 :
    gridThreeBaseSlice 873 1129 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1597 :
    gridThreeSlice 873 1129 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 873 1129 256
  rw [gridThree_base_slice_1597] at h
  exact h

theorem gridThree_base_slice_1598 :
    gridThreeBaseSlice 873 1385 256 = 66123017251 := by
  decide +kernel

theorem gridThree_slice_upper_1598 :
    gridThreeSlice 873 1385 256 ≤ 66123017251 := by
  have h := gridThreeSlice_le_base 873 1385 256
  rw [gridThree_base_slice_1598] at h
  exact h

theorem gridThree_base_slice_1599 :
    gridThreeBaseSlice 874 874 256 = 6033383911 := by
  decide +kernel

theorem gridThree_slice_upper_1599 :
    gridThreeSlice 874 874 256 ≤ 6033383911 := by
  have h := gridThreeSlice_le_base 874 874 256
  rw [gridThree_base_slice_1599] at h
  exact h

theorem gridThree_base_slice_1600 :
    gridThreeBaseSlice 874 1130 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1600 :
    gridThreeSlice 874 1130 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 874 1130 256
  rw [gridThree_base_slice_1600] at h
  exact h

theorem gridThree_base_slice_1601 :
    gridThreeBaseSlice 874 1386 256 = 66091110249 := by
  decide +kernel

theorem gridThree_slice_upper_1601 :
    gridThreeSlice 874 1386 256 ≤ 66091110249 := by
  have h := gridThreeSlice_le_base 874 1386 256
  rw [gridThree_base_slice_1601] at h
  exact h

theorem gridThree_base_slice_1602 :
    gridThreeBaseSlice 875 875 256 = 5759046269 := by
  decide +kernel

theorem gridThree_slice_upper_1602 :
    gridThreeSlice 875 875 256 ≤ 5759046269 := by
  have h := gridThreeSlice_le_base 875 875 256
  rw [gridThree_base_slice_1602] at h
  exact h

theorem gridThree_base_slice_1603 :
    gridThreeBaseSlice 875 1131 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1603 :
    gridThreeSlice 875 1131 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 875 1131 256
  rw [gridThree_base_slice_1603] at h
  exact h

theorem gridThree_base_slice_1604 :
    gridThreeBaseSlice 875 1387 256 = 66420294887 := by
  decide +kernel

theorem gridThree_slice_upper_1604 :
    gridThreeSlice 875 1387 256 ≤ 66420294887 := by
  have h := gridThreeSlice_le_base 875 1387 256
  rw [gridThree_base_slice_1604] at h
  exact h

theorem gridThree_base_slice_1605 :
    gridThreeBaseSlice 876 876 256 = 5485115859 := by
  decide +kernel

theorem gridThree_slice_upper_1605 :
    gridThreeSlice 876 876 256 ≤ 5485115859 := by
  have h := gridThreeSlice_le_base 876 876 256
  rw [gridThree_base_slice_1605] at h
  exact h

theorem gridThree_base_slice_1606 :
    gridThreeBaseSlice 876 1132 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1606 :
    gridThreeSlice 876 1132 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 876 1132 256
  rw [gridThree_base_slice_1606] at h
  exact h

theorem gridThree_base_slice_1607 :
    gridThreeBaseSlice 876 1388 256 = 66388460932 := by
  decide +kernel

theorem gridThree_slice_upper_1607 :
    gridThreeSlice 876 1388 256 ≤ 66388460932 := by
  have h := gridThreeSlice_le_base 876 1388 256
  rw [gridThree_base_slice_1607] at h
  exact h

theorem gridThree_base_slice_1608 :
    gridThreeBaseSlice 877 877 256 = 5211590483 := by
  decide +kernel

theorem gridThree_slice_upper_1608 :
    gridThreeSlice 877 877 256 ≤ 5211590483 := by
  have h := gridThreeSlice_le_base 877 877 256
  rw [gridThree_base_slice_1608] at h
  exact h

theorem gridThree_base_slice_1609 :
    gridThreeBaseSlice 877 1133 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1609 :
    gridThreeSlice 877 1133 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 877 1133 256
  rw [gridThree_base_slice_1609] at h
  exact h

theorem gridThree_base_slice_1610 :
    gridThreeBaseSlice 877 1389 256 = 66717343147 := by
  decide +kernel

theorem gridThree_slice_upper_1610 :
    gridThreeSlice 877 1389 256 ≤ 66717343147 := by
  have h := gridThreeSlice_le_base 877 1389 256
  rw [gridThree_base_slice_1610] at h
  exact h

theorem gridThree_base_slice_1611 :
    gridThreeBaseSlice 878 878 256 = 4938467976 := by
  decide +kernel

theorem gridThree_slice_upper_1611 :
    gridThreeSlice 878 878 256 ≤ 4938467976 := by
  have h := gridThreeSlice_le_base 878 878 256
  rw [gridThree_base_slice_1611] at h
  exact h

theorem gridThree_base_slice_1612 :
    gridThreeBaseSlice 878 1134 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1612 :
    gridThreeSlice 878 1134 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 878 1134 256
  rw [gridThree_base_slice_1612] at h
  exact h

theorem gridThree_base_slice_1613 :
    gridThreeBaseSlice 878 1390 256 = 66685583619 := by
  decide +kernel

theorem gridThree_slice_upper_1613 :
    gridThreeSlice 878 1390 256 ≤ 66685583619 := by
  have h := gridThreeSlice_le_base 878 1390 256
  rw [gridThree_base_slice_1613] at h
  exact h

theorem gridThree_base_slice_1614 :
    gridThreeBaseSlice 879 879 256 = 4665746143 := by
  decide +kernel

theorem gridThree_slice_upper_1614 :
    gridThreeSlice 879 879 256 ≤ 4665746143 := by
  have h := gridThreeSlice_le_base 879 879 256
  rw [gridThree_base_slice_1614] at h
  exact h

theorem gridThree_base_slice_1615 :
    gridThreeBaseSlice 879 1135 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1615 :
    gridThreeSlice 879 1135 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 879 1135 256
  rw [gridThree_base_slice_1615] at h
  exact h

theorem gridThree_base_slice_1616 :
    gridThreeBaseSlice 879 1391 256 = 67014167318 := by
  decide +kernel

theorem gridThree_slice_upper_1616 :
    gridThreeSlice 879 1391 256 ≤ 67014167318 := by
  have h := gridThreeSlice_le_base 879 1391 256
  rw [gridThree_base_slice_1616] at h
  exact h

theorem gridThree_base_slice_1617 :
    gridThreeBaseSlice 880 880 256 = 4393422834 := by
  decide +kernel

theorem gridThree_slice_upper_1617 :
    gridThreeSlice 880 880 256 ≤ 4393422834 := by
  have h := gridThreeSlice_le_base 880 880 256
  rw [gridThree_base_slice_1617] at h
  exact h

theorem gridThree_base_slice_1618 :
    gridThreeBaseSlice 880 1136 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1618 :
    gridThreeSlice 880 1136 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 880 1136 256
  rw [gridThree_base_slice_1618] at h
  exact h

theorem gridThree_base_slice_1619 :
    gridThreeBaseSlice 880 1392 256 = 66982483562 := by
  decide +kernel

theorem gridThree_slice_upper_1619 :
    gridThreeSlice 880 1392 256 ≤ 66982483562 := by
  have h := gridThreeSlice_le_base 880 1392 256
  rw [gridThree_base_slice_1619] at h
  exact h

theorem gridThree_base_slice_1620 :
    gridThreeBaseSlice 881 881 256 = 4121495886 := by
  decide +kernel

theorem gridThree_slice_upper_1620 :
    gridThreeSlice 881 881 256 ≤ 4121495886 := by
  have h := gridThreeSlice_le_base 881 881 256
  rw [gridThree_base_slice_1620] at h
  exact h

theorem gridThree_base_slice_1621 :
    gridThreeBaseSlice 881 1137 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1621 :
    gridThreeSlice 881 1137 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 881 1137 256
  rw [gridThree_base_slice_1621] at h
  exact h

theorem gridThree_base_slice_1622 :
    gridThreeBaseSlice 881 1393 256 = 67310772620 := by
  decide +kernel

theorem gridThree_slice_upper_1622 :
    gridThreeSlice 881 1393 256 ≤ 67310772620 := by
  have h := gridThreeSlice_le_base 881 1393 256
  rw [gridThree_base_slice_1622] at h
  exact h

theorem gridThree_base_slice_1623 :
    gridThreeBaseSlice 882 882 256 = 3849963157 := by
  decide +kernel

theorem gridThree_slice_upper_1623 :
    gridThreeSlice 882 882 256 ≤ 3849963157 := by
  have h := gridThreeSlice_le_base 882 882 256
  rw [gridThree_base_slice_1623] at h
  exact h

theorem gridThree_base_slice_1624 :
    gridThreeBaseSlice 882 1138 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1624 :
    gridThreeSlice 882 1138 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 882 1138 256
  rw [gridThree_base_slice_1624] at h
  exact h

theorem gridThree_base_slice_1625 :
    gridThreeBaseSlice 882 1394 256 = 67279165973 := by
  decide +kernel

theorem gridThree_slice_upper_1625 :
    gridThreeSlice 882 1394 256 ≤ 67279165973 := by
  have h := gridThreeSlice_le_base 882 1394 256
  rw [gridThree_base_slice_1625] at h
  exact h

theorem gridThree_base_slice_1626 :
    gridThreeBaseSlice 883 883 256 = 3578822499 := by
  decide +kernel

theorem gridThree_slice_upper_1626 :
    gridThreeSlice 883 883 256 ≤ 3578822499 := by
  have h := gridThreeSlice_le_base 883 883 256
  rw [gridThree_base_slice_1626] at h
  exact h

theorem gridThree_base_slice_1627 :
    gridThreeBaseSlice 883 1139 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1627 :
    gridThreeSlice 883 1139 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 883 1139 256
  rw [gridThree_base_slice_1627] at h
  exact h

theorem gridThree_base_slice_1628 :
    gridThreeBaseSlice 883 1395 256 = 67607164263 := by
  decide +kernel

theorem gridThree_slice_upper_1628 :
    gridThreeSlice 883 1395 256 ≤ 67607164263 := by
  have h := gridThreeSlice_le_base 883 1395 256
  rw [gridThree_base_slice_1628] at h
  exact h

theorem gridThree_base_slice_1629 :
    gridThreeBaseSlice 884 884 256 = 3308071784 := by
  decide +kernel

theorem gridThree_slice_upper_1629 :
    gridThreeSlice 884 884 256 ≤ 3308071784 := by
  have h := gridThreeSlice_le_base 884 884 256
  rw [gridThree_base_slice_1629] at h
  exact h

theorem gridThree_base_slice_1630 :
    gridThreeBaseSlice 884 1140 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1630 :
    gridThreeSlice 884 1140 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 884 1140 256
  rw [gridThree_base_slice_1630] at h
  exact h

theorem gridThree_base_slice_1631 :
    gridThreeBaseSlice 884 1396 256 = 67575636067 := by
  decide +kernel

theorem gridThree_slice_upper_1631 :
    gridThreeSlice 884 1396 256 ≤ 67575636067 := by
  have h := gridThreeSlice_le_base 884 1396 256
  rw [gridThree_base_slice_1631] at h
  exact h

theorem gridThree_base_slice_1632 :
    gridThreeBaseSlice 885 885 256 = 3037708890 := by
  decide +kernel

theorem gridThree_slice_upper_1632 :
    gridThreeSlice 885 885 256 ≤ 3037708890 := by
  have h := gridThreeSlice_le_base 885 885 256
  rw [gridThree_base_slice_1632] at h
  exact h

theorem gridThree_base_slice_1633 :
    gridThreeBaseSlice 885 1141 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1633 :
    gridThreeSlice 885 1141 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 885 1141 256
  rw [gridThree_base_slice_1633] at h
  exact h

theorem gridThree_base_slice_1634 :
    gridThreeBaseSlice 885 1397 256 = 67903347405 := by
  decide +kernel

theorem gridThree_slice_upper_1634 :
    gridThreeSlice 885 1397 256 ≤ 67903347405 := by
  have h := gridThreeSlice_le_base 885 1397 256
  rw [gridThree_base_slice_1634] at h
  exact h

theorem gridThree_base_slice_1635 :
    gridThreeBaseSlice 886 886 256 = 2767731708 := by
  decide +kernel

theorem gridThree_slice_upper_1635 :
    gridThreeSlice 886 886 256 ≤ 2767731708 := by
  have h := gridThreeSlice_le_base 886 886 256
  rw [gridThree_base_slice_1635] at h
  exact h

theorem gridThree_base_slice_1636 :
    gridThreeBaseSlice 886 1142 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1636 :
    gridThreeSlice 886 1142 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 886 1142 256
  rw [gridThree_base_slice_1636] at h
  exact h

theorem gridThree_base_slice_1637 :
    gridThreeBaseSlice 886 1398 256 = 67871898986 := by
  decide +kernel

theorem gridThree_slice_upper_1637 :
    gridThreeSlice 886 1398 256 ≤ 67871898986 := by
  have h := gridThreeSlice_le_base 886 1398 256
  rw [gridThree_base_slice_1637] at h
  exact h

theorem gridThree_base_slice_1638 :
    gridThreeBaseSlice 887 887 256 = 2498138123 := by
  decide +kernel

theorem gridThree_slice_upper_1638 :
    gridThreeSlice 887 887 256 ≤ 2498138123 := by
  have h := gridThreeSlice_le_base 887 887 256
  rw [gridThree_base_slice_1638] at h
  exact h

theorem gridThree_base_slice_1639 :
    gridThreeBaseSlice 887 1143 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1639 :
    gridThreeSlice 887 1143 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 887 1143 256
  rw [gridThree_base_slice_1639] at h
  exact h

theorem gridThree_base_slice_1640 :
    gridThreeBaseSlice 887 1399 256 = 68199327178 := by
  decide +kernel

theorem gridThree_slice_upper_1640 :
    gridThreeSlice 887 1399 256 ≤ 68199327178 := by
  have h := gridThreeSlice_le_base 887 1399 256
  rw [gridThree_base_slice_1640] at h
  exact h

theorem gridThree_base_slice_1641 :
    gridThreeBaseSlice 888 888 256 = 2228926046 := by
  decide +kernel

theorem gridThree_slice_upper_1641 :
    gridThreeSlice 888 888 256 ≤ 2228926046 := by
  have h := gridThreeSlice_le_base 888 888 256
  rw [gridThree_base_slice_1641] at h
  exact h

theorem gridThree_base_slice_1642 :
    gridThreeBaseSlice 888 1144 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1642 :
    gridThreeSlice 888 1144 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 888 1144 256
  rw [gridThree_base_slice_1642] at h
  exact h

theorem gridThree_base_slice_1643 :
    gridThreeBaseSlice 888 1400 256 = 68167959859 := by
  decide +kernel

theorem gridThree_slice_upper_1643 :
    gridThreeSlice 888 1400 256 ≤ 68167959859 := by
  have h := gridThreeSlice_le_base 888 1400 256
  rw [gridThree_base_slice_1643] at h
  exact h

theorem gridThree_base_slice_1644 :
    gridThreeBaseSlice 889 889 256 = 1960093382 := by
  decide +kernel

theorem gridThree_slice_upper_1644 :
    gridThreeSlice 889 889 256 ≤ 1960093382 := by
  have h := gridThreeSlice_le_base 889 889 256
  rw [gridThree_base_slice_1644] at h
  exact h

theorem gridThree_base_slice_1645 :
    gridThreeBaseSlice 889 1145 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1645 :
    gridThreeSlice 889 1145 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 889 1145 256
  rw [gridThree_base_slice_1645] at h
  exact h

theorem gridThree_base_slice_1646 :
    gridThreeBaseSlice 889 1401 256 = 68495108700 := by
  decide +kernel

theorem gridThree_slice_upper_1646 :
    gridThreeSlice 889 1401 256 ≤ 68495108700 := by
  have h := gridThreeSlice_le_base 889 1401 256
  rw [gridThree_base_slice_1646] at h
  exact h

theorem gridThree_base_slice_1647 :
    gridThreeBaseSlice 890 890 256 = 1691638050 := by
  decide +kernel

theorem gridThree_slice_upper_1647 :
    gridThreeSlice 890 890 256 ≤ 1691638050 := by
  have h := gridThreeSlice_le_base 890 890 256
  rw [gridThree_base_slice_1647] at h
  exact h

theorem gridThree_base_slice_1648 :
    gridThreeBaseSlice 890 1146 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1648 :
    gridThreeSlice 890 1146 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 890 1146 256
  rw [gridThree_base_slice_1648] at h
  exact h

theorem gridThree_base_slice_1649 :
    gridThreeBaseSlice 890 1402 256 = 68463823798 := by
  decide +kernel

theorem gridThree_slice_upper_1649 :
    gridThreeSlice 890 1402 256 ≤ 68463823798 := by
  have h := gridThreeSlice_le_base 890 1402 256
  rw [gridThree_base_slice_1649] at h
  exact h

theorem gridThree_base_slice_1650 :
    gridThreeBaseSlice 891 891 256 = 1423557984 := by
  decide +kernel

theorem gridThree_slice_upper_1650 :
    gridThreeSlice 891 891 256 ≤ 1423557984 := by
  have h := gridThreeSlice_le_base 891 891 256
  rw [gridThree_base_slice_1650] at h
  exact h

theorem gridThree_base_slice_1651 :
    gridThreeBaseSlice 891 1147 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1651 :
    gridThreeSlice 891 1147 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 891 1147 256
  rw [gridThree_base_slice_1651] at h
  exact h

theorem gridThree_base_slice_1652 :
    gridThreeBaseSlice 891 1403 256 = 68790697052 := by
  decide +kernel

theorem gridThree_slice_upper_1652 :
    gridThreeSlice 891 1403 256 ≤ 68790697052 := by
  have h := gridThreeSlice_le_base 891 1403 256
  rw [gridThree_base_slice_1652] at h
  exact h

theorem gridThree_base_slice_1653 :
    gridThreeBaseSlice 892 892 256 = 1155851113 := by
  decide +kernel

theorem gridThree_slice_upper_1653 :
    gridThreeSlice 892 892 256 ≤ 1155851113 := by
  have h := gridThreeSlice_le_base 892 892 256
  rw [gridThree_base_slice_1653] at h
  exact h

theorem gridThree_base_slice_1654 :
    gridThreeBaseSlice 892 1148 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1654 :
    gridThreeSlice 892 1148 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 892 1148 256
  rw [gridThree_base_slice_1654] at h
  exact h

theorem gridThree_base_slice_1655 :
    gridThreeBaseSlice 892 1404 256 = 68759495852 := by
  decide +kernel

theorem gridThree_slice_upper_1655 :
    gridThreeSlice 892 1404 256 ≤ 68759495852 := by
  have h := gridThreeSlice_le_base 892 1404 256
  rw [gridThree_base_slice_1655] at h
  exact h

theorem gridThree_base_slice_1656 :
    gridThreeBaseSlice 893 893 256 = 888515381 := by
  decide +kernel

theorem gridThree_slice_upper_1656 :
    gridThreeSlice 893 893 256 ≤ 888515381 := by
  have h := gridThreeSlice_le_base 893 893 256
  rw [gridThree_base_slice_1656] at h
  exact h

theorem gridThree_base_slice_1657 :
    gridThreeBaseSlice 893 1149 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1657 :
    gridThreeSlice 893 1149 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 893 1149 256
  rw [gridThree_base_slice_1657] at h
  exact h

theorem gridThree_base_slice_1658 :
    gridThreeBaseSlice 893 1405 256 = 69086097266 := by
  decide +kernel

theorem gridThree_slice_upper_1658 :
    gridThreeSlice 893 1405 256 ≤ 69086097266 := by
  have h := gridThreeSlice_le_base 893 1405 256
  rw [gridThree_base_slice_1658] at h
  exact h

theorem gridThree_base_slice_1659 :
    gridThreeBaseSlice 894 894 256 = 621548739 := by
  decide +kernel

theorem gridThree_slice_upper_1659 :
    gridThreeSlice 894 894 256 ≤ 621548739 := by
  have h := gridThreeSlice_le_base 894 894 256
  rw [gridThree_base_slice_1659] at h
  exact h

theorem gridThree_base_slice_1660 :
    gridThreeBaseSlice 894 1150 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1660 :
    gridThreeSlice 894 1150 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 894 1150 256
  rw [gridThree_base_slice_1660] at h
  exact h

theorem gridThree_base_slice_1661 :
    gridThreeBaseSlice 894 1406 256 = 69054981077 := by
  decide +kernel

theorem gridThree_slice_upper_1661 :
    gridThreeSlice 894 1406 256 ≤ 69054981077 := by
  have h := gridThreeSlice_le_base 894 1406 256
  rw [gridThree_base_slice_1661] at h
  exact h

theorem gridThree_base_slice_1662 :
    gridThreeBaseSlice 895 895 256 = 354949147 := by
  decide +kernel

theorem gridThree_slice_upper_1662 :
    gridThreeSlice 895 895 256 ≤ 354949147 := by
  have h := gridThreeSlice_le_base 895 895 256
  rw [gridThree_base_slice_1662] at h
  exact h

theorem gridThree_base_slice_1663 :
    gridThreeBaseSlice 895 1151 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1663 :
    gridThreeSlice 895 1151 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 895 1151 256
  rw [gridThree_base_slice_1663] at h
  exact h

theorem gridThree_base_slice_1664 :
    gridThreeBaseSlice 895 1407 256 = 69381314359 := by
  decide +kernel

theorem gridThree_slice_upper_1664 :
    gridThreeSlice 895 1407 256 ≤ 69381314359 := by
  have h := gridThreeSlice_le_base 895 1407 256
  rw [gridThree_base_slice_1664] at h
  exact h

theorem gridThree_base_slice_1665 :
    gridThreeBaseSlice 896 896 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1665 :
    gridThreeSlice 896 896 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 896 896 256
  rw [gridThree_base_slice_1665] at h
  exact h

theorem gridThree_base_slice_1666 :
    gridThreeBaseSlice 896 1152 256 = 362820862 := by
  decide +kernel

theorem gridThree_slice_upper_1666 :
    gridThreeSlice 896 1152 256 ≤ 362820862 := by
  have h := gridThreeSlice_le_base 896 1152 256
  rw [gridThree_base_slice_1666] at h
  exact h

theorem gridThree_base_slice_1667 :
    gridThreeBaseSlice 896 1408 256 = 68987463620 := by
  decide +kernel

theorem gridThree_slice_upper_1667 :
    gridThreeSlice 896 1408 256 ≤ 68987463620 := by
  have h := gridThreeSlice_le_base 896 1408 256
  rw [gridThree_base_slice_1667] at h
  exact h

theorem gridThree_base_slice_1668 :
    gridThreeBaseSlice 897 897 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1668 :
    gridThreeSlice 897 897 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 897 897 256
  rw [gridThree_base_slice_1668] at h
  exact h

theorem gridThree_base_slice_1669 :
    gridThreeBaseSlice 897 1153 256 = 1087856846 := by
  decide +kernel

theorem gridThree_slice_upper_1669 :
    gridThreeSlice 897 1153 256 ≤ 1087856846 := by
  have h := gridThreeSlice_le_base 897 1153 256
  rw [gridThree_base_slice_1669] at h
  exact h

theorem gridThree_base_slice_1670 :
    gridThreeBaseSlice 897 1409 256 = 68588496500 := by
  decide +kernel

theorem gridThree_slice_upper_1670 :
    gridThreeSlice 897 1409 256 ≤ 68588496500 := by
  have h := gridThreeSlice_le_base 897 1409 256
  rw [gridThree_base_slice_1670] at h
  exact h

theorem gridThree_base_slice_1671 :
    gridThreeBaseSlice 898 898 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1671 :
    gridThreeSlice 898 898 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 898 898 256
  rw [gridThree_base_slice_1671] at h
  exact h

theorem gridThree_base_slice_1672 :
    gridThreeBaseSlice 898 1154 256 = 1812089062 := by
  decide +kernel

theorem gridThree_slice_upper_1672 :
    gridThreeSlice 898 1154 256 ≤ 1812089062 := by
  have h := gridThreeSlice_le_base 898 1154 256
  rw [gridThree_base_slice_1672] at h
  exact h

theorem gridThree_base_slice_1673 :
    gridThreeBaseSlice 898 1410 256 = 67833321981 := by
  decide +kernel

theorem gridThree_slice_upper_1673 :
    gridThreeSlice 898 1410 256 ≤ 67833321981 := by
  have h := gridThreeSlice_le_base 898 1410 256
  rw [gridThree_base_slice_1673] at h
  exact h

theorem gridThree_base_slice_1674 :
    gridThreeBaseSlice 899 899 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1674 :
    gridThreeSlice 899 899 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 899 899 256
  rw [gridThree_base_slice_1674] at h
  exact h

theorem gridThree_base_slice_1675 :
    gridThreeBaseSlice 899 1155 256 = 2535522162 := by
  decide +kernel

theorem gridThree_slice_upper_1675 :
    gridThreeSlice 899 1155 256 ≤ 2535522162 := by
  have h := gridThreeSlice_le_base 899 1155 256
  rw [gridThree_base_slice_1675] at h
  exact h

theorem gridThree_base_slice_1676 :
    gridThreeBaseSlice 899 1411 256 = 67435696999 := by
  decide +kernel

theorem gridThree_slice_upper_1676 :
    gridThreeSlice 899 1411 256 ≤ 67435696999 := by
  have h := gridThreeSlice_le_base 899 1411 256
  rw [gridThree_base_slice_1676] at h
  exact h

theorem gridThree_base_slice_1677 :
    gridThreeBaseSlice 900 900 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1677 :
    gridThreeSlice 900 900 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 900 900 256
  rw [gridThree_base_slice_1677] at h
  exact h

theorem gridThree_base_slice_1678 :
    gridThreeBaseSlice 900 1156 256 = 3258160783 := by
  decide +kernel

theorem gridThree_slice_upper_1678 :
    gridThreeSlice 900 1156 256 ≤ 3258160783 := by
  have h := gridThreeSlice_le_base 900 1156 256
  rw [gridThree_base_slice_1678] at h
  exact h

theorem gridThree_base_slice_1679 :
    gridThreeBaseSlice 900 1412 256 = 66682204941 := by
  decide +kernel

theorem gridThree_slice_upper_1679 :
    gridThreeSlice 900 1412 256 ≤ 66682204941 := by
  have h := gridThreeSlice_le_base 900 1412 256
  rw [gridThree_base_slice_1679] at h
  exact h

theorem gridThree_base_slice_1680 :
    gridThreeBaseSlice 901 901 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1680 :
    gridThreeSlice 901 901 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 901 901 256
  rw [gridThree_base_slice_1680] at h
  exact h

theorem gridThree_base_slice_1681 :
    gridThreeBaseSlice 901 1157 256 = 3980009543 := by
  decide +kernel

theorem gridThree_slice_upper_1681 :
    gridThreeSlice 901 1157 256 ≤ 3980009543 := by
  have h := gridThreeSlice_le_base 901 1157 256
  rw [gridThree_base_slice_1681] at h
  exact h

theorem gridThree_base_slice_1682 :
    gridThreeBaseSlice 901 1413 256 = 66285907205 := by
  decide +kernel

theorem gridThree_slice_upper_1682 :
    gridThreeSlice 901 1413 256 ≤ 66285907205 := by
  have h := gridThreeSlice_le_base 901 1413 256
  rw [gridThree_base_slice_1682] at h
  exact h

theorem gridThree_base_slice_1683 :
    gridThreeBaseSlice 902 902 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1683 :
    gridThreeSlice 902 902 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 902 902 256
  rw [gridThree_base_slice_1683] at h
  exact h

theorem gridThree_base_slice_1684 :
    gridThreeBaseSlice 902 1158 256 = 4701073050 := by
  decide +kernel

theorem gridThree_slice_upper_1684 :
    gridThreeSlice 902 1158 256 ≤ 4701073050 := by
  have h := gridThreeSlice_le_base 902 1158 256
  rw [gridThree_base_slice_1684] at h
  exact h

theorem gridThree_base_slice_1685 :
    gridThreeBaseSlice 902 1414 256 = 65534080400 := by
  decide +kernel

theorem gridThree_slice_upper_1685 :
    gridThreeSlice 902 1414 256 ≤ 65534080400 := by
  have h := gridThreeSlice_le_base 902 1414 256
  rw [gridThree_base_slice_1685] at h
  exact h

theorem gridThree_base_slice_1686 :
    gridThreeBaseSlice 903 903 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1686 :
    gridThreeSlice 903 903 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 903 903 256
  rw [gridThree_base_slice_1686] at h
  exact h

theorem gridThree_base_slice_1687 :
    gridThreeBaseSlice 903 1159 256 = 5421355892 := by
  decide +kernel

theorem gridThree_slice_upper_1687 :
    gridThreeSlice 903 1159 256 ≤ 5421355892 := by
  have h := gridThreeSlice_le_base 903 1159 256
  rw [gridThree_base_slice_1687] at h
  exact h

theorem gridThree_base_slice_1688 :
    gridThreeBaseSlice 903 1415 256 = 65139095132 := by
  decide +kernel

theorem gridThree_slice_upper_1688 :
    gridThreeSlice 903 1415 256 ≤ 65139095132 := by
  have h := gridThreeSlice_le_base 903 1415 256
  rw [gridThree_base_slice_1688] at h
  exact h

theorem gridThree_base_slice_1689 :
    gridThreeBaseSlice 904 904 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1689 :
    gridThreeSlice 904 904 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 904 904 256
  rw [gridThree_base_slice_1689] at h
  exact h

theorem gridThree_base_slice_1690 :
    gridThreeBaseSlice 904 1160 256 = 6140862648 := by
  decide +kernel

theorem gridThree_slice_upper_1690 :
    gridThreeSlice 904 1160 256 ≤ 6140862648 := by
  have h := gridThreeSlice_le_base 904 1160 256
  rw [gridThree_base_slice_1690] at h
  exact h

theorem gridThree_base_slice_1691 :
    gridThreeBaseSlice 904 1416 256 = 64388916471 := by
  decide +kernel

theorem gridThree_slice_upper_1691 :
    gridThreeSlice 904 1416 256 ≤ 64388916471 := by
  have h := gridThreeSlice_le_base 904 1416 256
  rw [gridThree_base_slice_1691] at h
  exact h

theorem gridThree_base_slice_1692 :
    gridThreeBaseSlice 905 905 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1692 :
    gridThreeSlice 905 905 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 905 905 256
  rw [gridThree_base_slice_1692] at h
  exact h

theorem gridThree_base_slice_1693 :
    gridThreeBaseSlice 905 1161 256 = 6859597869 := by
  decide +kernel

theorem gridThree_slice_upper_1693 :
    gridThreeSlice 905 1161 256 ≤ 6859597869 := by
  have h := gridThreeSlice_le_base 905 1161 256
  rw [gridThree_base_slice_1693] at h
  exact h

theorem gridThree_base_slice_1694 :
    gridThreeBaseSlice 905 1417 256 = 63995228993 := by
  decide +kernel

theorem gridThree_slice_upper_1694 :
    gridThreeSlice 905 1417 256 ≤ 63995228993 := by
  have h := gridThreeSlice_le_base 905 1417 256
  rw [gridThree_base_slice_1694] at h
  exact h

theorem gridThree_base_slice_1695 :
    gridThreeBaseSlice 906 906 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1695 :
    gridThreeSlice 906 906 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 906 906 256
  rw [gridThree_base_slice_1695] at h
  exact h

theorem gridThree_base_slice_1696 :
    gridThreeBaseSlice 906 1162 256 = 7577566110 := by
  decide +kernel

theorem gridThree_slice_upper_1696 :
    gridThreeSlice 906 1162 256 ≤ 7577566110 := by
  have h := gridThreeSlice_le_base 906 1162 256
  rw [gridThree_base_slice_1696] at h
  exact h

theorem gridThree_base_slice_1697 :
    gridThreeBaseSlice 906 1418 256 = 63246681495 := by
  decide +kernel

theorem gridThree_slice_upper_1697 :
    gridThreeSlice 906 1418 256 ≤ 63246681495 := by
  have h := gridThreeSlice_le_base 906 1418 256
  rw [gridThree_base_slice_1697] at h
  exact h

theorem gridThree_base_slice_1698 :
    gridThreeBaseSlice 907 907 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1698 :
    gridThreeSlice 907 907 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 907 907 256
  rw [gridThree_base_slice_1698] at h
  exact h

theorem gridThree_base_slice_1699 :
    gridThreeBaseSlice 907 1163 256 = 8294771896 := by
  decide +kernel

theorem gridThree_slice_upper_1699 :
    gridThreeSlice 907 1163 256 ≤ 8294771896 := by
  have h := gridThreeSlice_le_base 907 1163 256
  rw [gridThree_base_slice_1699] at h
  exact h

theorem gridThree_base_slice_1700 :
    gridThreeBaseSlice 907 1419 256 = 62854277225 := by
  decide +kernel

theorem gridThree_slice_upper_1700 :
    gridThreeSlice 907 1419 256 ≤ 62854277225 := by
  have h := gridThreeSlice_le_base 907 1419 256
  rw [gridThree_base_slice_1700] at h
  exact h

theorem gridThree_base_slice_1701 :
    gridThreeBaseSlice 908 908 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1701 :
    gridThreeSlice 908 908 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 908 908 256
  rw [gridThree_base_slice_1701] at h
  exact h

theorem gridThree_base_slice_1702 :
    gridThreeBaseSlice 908 1164 256 = 9011219739 := by
  decide +kernel

theorem gridThree_slice_upper_1702 :
    gridThreeSlice 908 1164 256 ≤ 9011219739 := by
  have h := gridThreeSlice_le_base 908 1164 256
  rw [gridThree_base_slice_1702] at h
  exact h

theorem gridThree_base_slice_1703 :
    gridThreeBaseSlice 908 1420 256 = 62107344020 := by
  decide +kernel

theorem gridThree_slice_upper_1703 :
    gridThreeSlice 908 1420 256 ≤ 62107344020 := by
  have h := gridThreeSlice_le_base 908 1420 256
  rw [gridThree_base_slice_1703] at h
  exact h

theorem gridThree_base_slice_1704 :
    gridThreeBaseSlice 909 909 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1704 :
    gridThreeSlice 909 909 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 909 909 256
  rw [gridThree_base_slice_1704] at h
  exact h

theorem gridThree_base_slice_1705 :
    gridThreeBaseSlice 909 1165 256 = 9726914153 := by
  decide +kernel

theorem gridThree_slice_upper_1705 :
    gridThreeSlice 909 1165 256 ≤ 9726914153 := by
  have h := gridThreeSlice_le_base 909 1165 256
  rw [gridThree_base_slice_1705] at h
  exact h

theorem gridThree_base_slice_1706 :
    gridThreeBaseSlice 909 1421 256 = 61716208476 := by
  decide +kernel

theorem gridThree_slice_upper_1706 :
    gridThreeSlice 909 1421 256 ≤ 61716208476 := by
  have h := gridThreeSlice_le_base 909 1421 256
  rw [gridThree_base_slice_1706] at h
  exact h

theorem gridThree_base_slice_1707 :
    gridThreeBaseSlice 910 910 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1707 :
    gridThreeSlice 910 910 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 910 910 256
  rw [gridThree_base_slice_1707] at h
  exact h

theorem gridThree_base_slice_1708 :
    gridThreeBaseSlice 910 1166 256 = 10441859611 := by
  decide +kernel

theorem gridThree_slice_upper_1708 :
    gridThreeSlice 910 1166 256 ≤ 10441859611 := by
  have h := gridThreeSlice_le_base 910 1166 256
  rw [gridThree_base_slice_1708] at h
  exact h

theorem gridThree_base_slice_1709 :
    gridThreeBaseSlice 910 1422 256 = 60970872796 := by
  decide +kernel

theorem gridThree_slice_upper_1709 :
    gridThreeSlice 910 1422 256 ≤ 60970872796 := by
  have h := gridThreeSlice_le_base 910 1422 256
  rw [gridThree_base_slice_1709] at h
  exact h

theorem gridThree_base_slice_1710 :
    gridThreeBaseSlice 911 911 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1710 :
    gridThreeSlice 911 911 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 911 911 256
  rw [gridThree_base_slice_1710] at h
  exact h

theorem gridThree_base_slice_1711 :
    gridThreeBaseSlice 911 1167 256 = 11156060596 := by
  decide +kernel

theorem gridThree_slice_upper_1711 :
    gridThreeSlice 911 1167 256 ≤ 11156060596 := by
  have h := gridThreeSlice_le_base 911 1167 256
  rw [gridThree_base_slice_1711] at h
  exact h

theorem gridThree_base_slice_1712 :
    gridThreeBaseSlice 911 1423 256 = 60580991589 := by
  decide +kernel

theorem gridThree_slice_upper_1712 :
    gridThreeSlice 911 1423 256 ≤ 60580991589 := by
  have h := gridThreeSlice_le_base 911 1423 256
  rw [gridThree_base_slice_1712] at h
  exact h

theorem gridThree_base_slice_1713 :
    gridThreeBaseSlice 912 912 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1713 :
    gridThreeSlice 912 912 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 912 912 256
  rw [gridThree_base_slice_1713] at h
  exact h

theorem gridThree_base_slice_1714 :
    gridThreeBaseSlice 912 1168 256 = 11869521554 := by
  decide +kernel

theorem gridThree_slice_upper_1714 :
    gridThreeSlice 912 1168 256 ≤ 11869521554 := by
  have h := gridThreeSlice_le_base 912 1168 256
  rw [gridThree_base_slice_1714] at h
  exact h

theorem gridThree_base_slice_1715 :
    gridThreeBaseSlice 912 1424 256 = 59837236783 := by
  decide +kernel

theorem gridThree_slice_upper_1715 :
    gridThreeSlice 912 1424 256 ≤ 59837236783 := by
  have h := gridThreeSlice_le_base 912 1424 256
  rw [gridThree_base_slice_1715] at h
  exact h

theorem gridThree_base_slice_1716 :
    gridThreeBaseSlice 913 913 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1716 :
    gridThreeSlice 913 913 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 913 913 256
  rw [gridThree_base_slice_1716] at h
  exact h

theorem gridThree_base_slice_1717 :
    gridThreeBaseSlice 913 1169 256 = 12582246941 := by
  decide +kernel

theorem gridThree_slice_upper_1717 :
    gridThreeSlice 913 1169 256 ≤ 12582246941 := by
  have h := gridThreeSlice_le_base 913 1169 256
  rw [gridThree_base_slice_1717] at h
  exact h

theorem gridThree_base_slice_1718 :
    gridThreeBaseSlice 913 1425 256 = 59448595612 := by
  decide +kernel

theorem gridThree_slice_upper_1718 :
    gridThreeSlice 913 1425 256 ≤ 59448595612 := by
  have h := gridThreeSlice_le_base 913 1425 256
  rw [gridThree_base_slice_1718] at h
  exact h

theorem gridThree_base_slice_1719 :
    gridThreeBaseSlice 914 914 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1719 :
    gridThreeSlice 914 914 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 914 914 256
  rw [gridThree_base_slice_1719] at h
  exact h

theorem gridThree_base_slice_1720 :
    gridThreeBaseSlice 914 1170 256 = 13294241178 := by
  decide +kernel

theorem gridThree_slice_upper_1720 :
    gridThreeSlice 914 1170 256 ≤ 13294241178 := by
  have h := gridThreeSlice_le_base 914 1170 256
  rw [gridThree_base_slice_1720] at h
  exact h

theorem gridThree_base_slice_1721 :
    gridThreeBaseSlice 914 1426 256 = 58706405153 := by
  decide +kernel

theorem gridThree_slice_upper_1721 :
    gridThreeSlice 914 1426 256 ≤ 58706405153 := by
  have h := gridThreeSlice_le_base 914 1426 256
  rw [gridThree_base_slice_1721] at h
  exact h

theorem gridThree_base_slice_1722 :
    gridThreeBaseSlice 915 915 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1722 :
    gridThreeSlice 915 915 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 915 915 256
  rw [gridThree_base_slice_1722] at h
  exact h

theorem gridThree_base_slice_1723 :
    gridThreeBaseSlice 915 1171 256 = 14005508682 := by
  decide +kernel

theorem gridThree_slice_upper_1723 :
    gridThreeSlice 915 1171 256 ≤ 14005508682 := by
  have h := gridThreeSlice_le_base 915 1171 256
  rw [gridThree_base_slice_1723] at h
  exact h

theorem gridThree_base_slice_1724 :
    gridThreeBaseSlice 915 1427 256 = 58318989824 := by
  decide +kernel

theorem gridThree_slice_upper_1724 :
    gridThreeSlice 915 1427 256 ≤ 58318989824 := by
  have h := gridThreeSlice_le_base 915 1427 256
  rw [gridThree_base_slice_1724] at h
  exact h

theorem gridThree_base_slice_1725 :
    gridThreeBaseSlice 916 916 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1725 :
    gridThreeSlice 916 916 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 916 916 256
  rw [gridThree_base_slice_1725] at h
  exact h

theorem gridThree_base_slice_1726 :
    gridThreeBaseSlice 916 1172 256 = 14716053867 := by
  decide +kernel

theorem gridThree_slice_upper_1726 :
    gridThreeSlice 916 1172 256 ≤ 14716053867 := by
  have h := gridThreeSlice_le_base 916 1172 256
  rw [gridThree_base_slice_1726] at h
  exact h

theorem gridThree_base_slice_1727 :
    gridThreeBaseSlice 916 1428 256 = 57578347255 := by
  decide +kernel

theorem gridThree_slice_upper_1727 :
    gridThreeSlice 916 1428 256 ≤ 57578347255 := by
  have h := gridThreeSlice_le_base 916 1428 256
  rw [gridThree_base_slice_1727] at h
  exact h

theorem gridThree_base_slice_1728 :
    gridThreeBaseSlice 917 917 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1728 :
    gridThreeSlice 917 917 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 917 917 256
  rw [gridThree_base_slice_1728] at h
  exact h

theorem gridThree_base_slice_1729 :
    gridThreeBaseSlice 917 1173 256 = 15425881102 := by
  decide +kernel

theorem gridThree_slice_upper_1729 :
    gridThreeSlice 917 1173 256 ≤ 15425881102 := by
  have h := gridThreeSlice_le_base 917 1173 256
  rw [gridThree_base_slice_1729] at h
  exact h

theorem gridThree_base_slice_1730 :
    gridThreeBaseSlice 917 1429 256 = 57192143658 := by
  decide +kernel

theorem gridThree_slice_upper_1730 :
    gridThreeSlice 917 1429 256 ≤ 57192143658 := by
  have h := gridThreeSlice_le_base 917 1429 256
  rw [gridThree_base_slice_1730] at h
  exact h

theorem gridThree_base_slice_1731 :
    gridThreeBaseSlice 918 918 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1731 :
    gridThreeSlice 918 918 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 918 918 256
  rw [gridThree_base_slice_1731] at h
  exact h

theorem gridThree_base_slice_1732 :
    gridThreeBaseSlice 918 1174 256 = 16134994779 := by
  decide +kernel

theorem gridThree_slice_upper_1732 :
    gridThreeSlice 918 1174 256 ≤ 16134994779 := by
  have h := gridThreeSlice_le_base 918 1174 256
  rw [gridThree_base_slice_1732] at h
  exact h

theorem gridThree_base_slice_1733 :
    gridThreeBaseSlice 918 1430 256 = 56453032661 := by
  decide +kernel

theorem gridThree_slice_upper_1733 :
    gridThreeSlice 918 1430 256 ≤ 56453032661 := by
  have h := gridThreeSlice_le_base 918 1430 256
  rw [gridThree_base_slice_1733] at h
  exact h

theorem gridThree_base_slice_1734 :
    gridThreeBaseSlice 919 919 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1734 :
    gridThreeSlice 919 919 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 919 919 256
  rw [gridThree_base_slice_1734] at h
  exact h

theorem gridThree_base_slice_1735 :
    gridThreeBaseSlice 919 1175 256 = 16843399242 := by
  decide +kernel

theorem gridThree_slice_upper_1735 :
    gridThreeSlice 919 1175 256 ≤ 16843399242 := by
  have h := gridThreeSlice_le_base 919 1175 256
  rw [gridThree_base_slice_1735] at h
  exact h

theorem gridThree_base_slice_1736 :
    gridThreeBaseSlice 919 1431 256 = 56068026787 := by
  decide +kernel

theorem gridThree_slice_upper_1736 :
    gridThreeSlice 919 1431 256 ≤ 56068026787 := by
  have h := gridThreeSlice_le_base 919 1431 256
  rw [gridThree_base_slice_1736] at h
  exact h

theorem gridThree_base_slice_1737 :
    gridThreeBaseSlice 920 920 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1737 :
    gridThreeSlice 920 920 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 920 920 256
  rw [gridThree_base_slice_1737] at h
  exact h

theorem gridThree_base_slice_1738 :
    gridThreeBaseSlice 920 1176 256 = 17551098857 := by
  decide +kernel

theorem gridThree_slice_upper_1738 :
    gridThreeSlice 920 1176 256 ≤ 17551098857 := by
  have h := gridThreeSlice_le_base 920 1176 256
  rw [gridThree_base_slice_1738] at h
  exact h

theorem gridThree_base_slice_1739 :
    gridThreeBaseSlice 920 1432 256 = 55330431124 := by
  decide +kernel

theorem gridThree_slice_upper_1739 :
    gridThreeSlice 920 1432 256 ≤ 55330431124 := by
  have h := gridThreeSlice_le_base 920 1432 256
  rw [gridThree_base_slice_1739] at h
  exact h

theorem gridThree_base_slice_1740 :
    gridThreeBaseSlice 921 921 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1740 :
    gridThreeSlice 921 921 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 921 921 256
  rw [gridThree_base_slice_1740] at h
  exact h

theorem gridThree_base_slice_1741 :
    gridThreeBaseSlice 921 1177 256 = 18258097942 := by
  decide +kernel

theorem gridThree_slice_upper_1741 :
    gridThreeSlice 921 1177 256 ≤ 18258097942 := by
  have h := gridThreeSlice_le_base 921 1177 256
  rw [gridThree_base_slice_1741] at h
  exact h

theorem gridThree_base_slice_1742 :
    gridThreeBaseSlice 921 1433 256 = 54946609042 := by
  decide +kernel

theorem gridThree_slice_upper_1742 :
    gridThreeSlice 921 1433 256 ≤ 54946609042 := by
  have h := gridThreeSlice_le_base 921 1433 256
  rw [gridThree_base_slice_1742] at h
  exact h

theorem gridThree_base_slice_1743 :
    gridThreeBaseSlice 922 922 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1743 :
    gridThreeSlice 922 922 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 922 922 256
  rw [gridThree_base_slice_1743] at h
  exact h

theorem gridThree_base_slice_1744 :
    gridThreeBaseSlice 922 1178 256 = 18964400830 := by
  decide +kernel

theorem gridThree_slice_upper_1744 :
    gridThreeSlice 922 1178 256 ≤ 18964400830 := by
  have h := gridThreeSlice_le_base 922 1178 256
  rw [gridThree_base_slice_1744] at h
  exact h

theorem gridThree_base_slice_1745 :
    gridThreeBaseSlice 922 1434 256 = 54210512584 := by
  decide +kernel

theorem gridThree_slice_upper_1745 :
    gridThreeSlice 922 1434 256 ≤ 54210512584 := by
  have h := gridThreeSlice_le_base 922 1434 256
  rw [gridThree_base_slice_1745] at h
  exact h

theorem gridThree_base_slice_1746 :
    gridThreeBaseSlice 923 923 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1746 :
    gridThreeSlice 923 923 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 923 923 256
  rw [gridThree_base_slice_1746] at h
  exact h

theorem gridThree_base_slice_1747 :
    gridThreeBaseSlice 923 1179 256 = 19670011825 := by
  decide +kernel

theorem gridThree_slice_upper_1747 :
    gridThreeSlice 923 1179 256 ≤ 19670011825 := by
  have h := gridThreeSlice_le_base 923 1179 256
  rw [gridThree_base_slice_1747] at h
  exact h

theorem gridThree_base_slice_1748 :
    gridThreeBaseSlice 923 1435 256 = 53827860462 := by
  decide +kernel

theorem gridThree_slice_upper_1748 :
    gridThreeSlice 923 1435 256 ≤ 53827860462 := by
  have h := gridThreeSlice_le_base 923 1435 256
  rw [gridThree_base_slice_1748] at h
  exact h

theorem gridThree_base_slice_1749 :
    gridThreeBaseSlice 924 924 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1749 :
    gridThreeSlice 924 924 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 924 924 256
  rw [gridThree_base_slice_1749] at h
  exact h

theorem gridThree_base_slice_1750 :
    gridThreeBaseSlice 924 1180 256 = 20374935218 := by
  decide +kernel

theorem gridThree_slice_upper_1750 :
    gridThreeSlice 924 1180 256 ≤ 20374935218 := by
  have h := gridThreeSlice_le_base 924 1180 256
  rw [gridThree_base_slice_1750] at h
  exact h

theorem gridThree_base_slice_1751 :
    gridThreeBaseSlice 924 1436 256 = 53093247186 := by
  decide +kernel

theorem gridThree_slice_upper_1751 :
    gridThreeSlice 924 1436 256 ≤ 53093247186 := by
  have h := gridThreeSlice_le_base 924 1436 256
  rw [gridThree_base_slice_1751] at h
  exact h

theorem gridThree_base_slice_1752 :
    gridThreeBaseSlice 925 925 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1752 :
    gridThreeSlice 925 925 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 925 925 256
  rw [gridThree_base_slice_1752] at h
  exact h

theorem gridThree_base_slice_1753 :
    gridThreeBaseSlice 925 1181 256 = 21079175293 := by
  decide +kernel

theorem gridThree_slice_upper_1753 :
    gridThreeSlice 925 1181 256 ≤ 21079175293 := by
  have h := gridThreeSlice_le_base 925 1181 256
  rw [gridThree_base_slice_1753] at h
  exact h

theorem gridThree_base_slice_1754 :
    gridThreeBaseSlice 925 1437 256 = 52711751271 := by
  decide +kernel

theorem gridThree_slice_upper_1754 :
    gridThreeSlice 925 1437 256 ≤ 52711751271 := by
  have h := gridThreeSlice_le_base 925 1437 256
  rw [gridThree_base_slice_1754] at h
  exact h

theorem gridThree_base_slice_1755 :
    gridThreeBaseSlice 926 926 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1755 :
    gridThreeSlice 926 926 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 926 926 256
  rw [gridThree_base_slice_1755] at h
  exact h

theorem gridThree_base_slice_1756 :
    gridThreeBaseSlice 926 1182 256 = 21782736316 := by
  decide +kernel

theorem gridThree_slice_upper_1756 :
    gridThreeSlice 926 1182 256 ≤ 21782736316 := by
  have h := gridThreeSlice_le_base 926 1182 256
  rw [gridThree_base_slice_1756] at h
  exact h

theorem gridThree_base_slice_1757 :
    gridThreeBaseSlice 926 1438 256 = 51978605249 := by
  decide +kernel

theorem gridThree_slice_upper_1757 :
    gridThreeSlice 926 1438 256 ≤ 51978605249 := by
  have h := gridThreeSlice_le_base 926 1438 256
  rw [gridThree_base_slice_1757] at h
  exact h

theorem gridThree_base_slice_1758 :
    gridThreeBaseSlice 927 927 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1758 :
    gridThreeSlice 927 927 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 927 927 256
  rw [gridThree_base_slice_1758] at h
  exact h

theorem gridThree_base_slice_1759 :
    gridThreeBaseSlice 927 1183 256 = 22485622554 := by
  decide +kernel

theorem gridThree_slice_upper_1759 :
    gridThreeSlice 927 1183 256 ≤ 22485622554 := by
  have h := gridThreeSlice_le_base 927 1183 256
  rw [gridThree_base_slice_1759] at h
  exact h

theorem gridThree_base_slice_1760 :
    gridThreeBaseSlice 927 1439 256 = 51598251878 := by
  decide +kernel

theorem gridThree_slice_upper_1760 :
    gridThreeSlice 927 1439 256 ≤ 51598251878 := by
  have h := gridThreeSlice_le_base 927 1439 256
  rw [gridThree_base_slice_1760] at h
  exact h

theorem gridThree_base_slice_1761 :
    gridThreeBaseSlice 928 928 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1761 :
    gridThreeSlice 928 928 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 928 928 256
  rw [gridThree_base_slice_1761] at h
  exact h

theorem gridThree_base_slice_1762 :
    gridThreeBaseSlice 928 1184 256 = 23187838237 := by
  decide +kernel

theorem gridThree_slice_upper_1762 :
    gridThreeSlice 928 1184 256 ≤ 23187838237 := by
  have h := gridThreeSlice_le_base 928 1184 256
  rw [gridThree_base_slice_1762] at h
  exact h

theorem gridThree_base_slice_1763 :
    gridThreeBaseSlice 928 1440 256 = 50866557264 := by
  decide +kernel

theorem gridThree_slice_upper_1763 :
    gridThreeSlice 928 1440 256 ≤ 50866557264 := by
  have h := gridThreeSlice_le_base 928 1440 256
  rw [gridThree_base_slice_1763] at h
  exact h

theorem gridThree_base_slice_1764 :
    gridThreeBaseSlice 929 929 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1764 :
    gridThreeSlice 929 929 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 929 929 256
  rw [gridThree_base_slice_1764] at h
  exact h

theorem gridThree_base_slice_1765 :
    gridThreeBaseSlice 929 1185 256 = 23889387607 := by
  decide +kernel

theorem gridThree_slice_upper_1765 :
    gridThreeSlice 929 1185 256 ≤ 23889387607 := by
  have h := gridThreeSlice_le_base 929 1185 256
  rw [gridThree_base_slice_1765] at h
  exact h

theorem gridThree_base_slice_1766 :
    gridThreeBaseSlice 929 1441 256 = 50487332864 := by
  decide +kernel

theorem gridThree_slice_upper_1766 :
    gridThreeSlice 929 1441 256 ≤ 50487332864 := by
  have h := gridThreeSlice_le_base 929 1441 256
  rw [gridThree_base_slice_1766] at h
  exact h

theorem gridThree_base_slice_1767 :
    gridThreeBaseSlice 930 930 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1767 :
    gridThreeSlice 930 930 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 930 930 256
  rw [gridThree_base_slice_1767] at h
  exact h

theorem gridThree_base_slice_1768 :
    gridThreeBaseSlice 930 1186 256 = 24590274881 := by
  decide +kernel

theorem gridThree_slice_upper_1768 :
    gridThreeSlice 930 1186 256 ≤ 24590274881 := by
  have h := gridThreeSlice_le_base 930 1186 256
  rw [gridThree_base_slice_1768] at h
  exact h

theorem gridThree_base_slice_1769 :
    gridThreeBaseSlice 930 1442 256 = 49757073934 := by
  decide +kernel

theorem gridThree_slice_upper_1769 :
    gridThreeSlice 930 1442 256 ≤ 49757073934 := by
  have h := gridThreeSlice_le_base 930 1442 256
  rw [gridThree_base_slice_1769] at h
  exact h

theorem gridThree_base_slice_1770 :
    gridThreeBaseSlice 931 931 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1770 :
    gridThreeSlice 931 931 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 931 931 256
  rw [gridThree_base_slice_1770] at h
  exact h

theorem gridThree_base_slice_1771 :
    gridThreeBaseSlice 931 1187 256 = 25290504247 := by
  decide +kernel

theorem gridThree_slice_upper_1771 :
    gridThreeSlice 931 1187 256 ≤ 25290504247 := by
  have h := gridThreeSlice_le_base 931 1187 256
  rw [gridThree_base_slice_1771] at h
  exact h

theorem gridThree_base_slice_1772 :
    gridThreeBaseSlice 931 1443 256 = 49378964997 := by
  decide +kernel

theorem gridThree_slice_upper_1772 :
    gridThreeSlice 931 1443 256 ≤ 49378964997 := by
  have h := gridThreeSlice_le_base 931 1443 256
  rw [gridThree_base_slice_1772] at h
  exact h

theorem gridThree_base_slice_1773 :
    gridThreeBaseSlice 932 932 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1773 :
    gridThreeSlice 932 932 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 932 932 256
  rw [gridThree_base_slice_1773] at h
  exact h

theorem gridThree_base_slice_1774 :
    gridThreeBaseSlice 932 1188 256 = 25990079928 := by
  decide +kernel

theorem gridThree_slice_upper_1774 :
    gridThreeSlice 932 1188 256 ≤ 25990079928 := by
  have h := gridThreeSlice_le_base 932 1188 256
  rw [gridThree_base_slice_1774] at h
  exact h

theorem gridThree_base_slice_1775 :
    gridThreeBaseSlice 932 1444 256 = 48650126124 := by
  decide +kernel

theorem gridThree_slice_upper_1775 :
    gridThreeSlice 932 1444 256 ≤ 48650126124 := by
  have h := gridThreeSlice_le_base 932 1444 256
  rw [gridThree_base_slice_1775] at h
  exact h

theorem gridThree_base_slice_1776 :
    gridThreeBaseSlice 933 933 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1776 :
    gridThreeSlice 933 933 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 933 933 256
  rw [gridThree_base_slice_1776] at h
  exact h

theorem gridThree_base_slice_1777 :
    gridThreeBaseSlice 933 1189 256 = 26689006079 := by
  decide +kernel

theorem gridThree_slice_upper_1777 :
    gridThreeSlice 933 1189 256 ≤ 26689006079 := by
  have h := gridThreeSlice_le_base 933 1189 256
  rw [gridThree_base_slice_1777] at h
  exact h

theorem gridThree_base_slice_1778 :
    gridThreeBaseSlice 933 1445 256 = 48273119236 := by
  decide +kernel

theorem gridThree_slice_upper_1778 :
    gridThreeSlice 933 1445 256 ≤ 48273119236 := by
  have h := gridThreeSlice_le_base 933 1445 256
  rw [gridThree_base_slice_1778] at h
  exact h

theorem gridThree_base_slice_1779 :
    gridThreeBaseSlice 934 934 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1779 :
    gridThreeSlice 934 934 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 934 934 256
  rw [gridThree_base_slice_1779] at h
  exact h

theorem gridThree_base_slice_1780 :
    gridThreeBaseSlice 934 1190 256 = 27387286888 := by
  decide +kernel

theorem gridThree_slice_upper_1780 :
    gridThreeSlice 934 1190 256 ≤ 27387286888 := by
  have h := gridThreeSlice_le_base 934 1190 256
  rw [gridThree_base_slice_1780] at h
  exact h

theorem gridThree_base_slice_1781 :
    gridThreeBaseSlice 934 1446 256 = 47545684850 := by
  decide +kernel

theorem gridThree_slice_upper_1781 :
    gridThreeSlice 934 1446 256 ≤ 47545684850 := by
  have h := gridThreeSlice_le_base 934 1446 256
  rw [gridThree_base_slice_1781] at h
  exact h

theorem gridThree_base_slice_1782 :
    gridThreeBaseSlice 935 935 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1782 :
    gridThreeSlice 935 935 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 935 935 256
  rw [gridThree_base_slice_1782] at h
  exact h

theorem gridThree_base_slice_1783 :
    gridThreeBaseSlice 935 1191 256 = 28084926506 := by
  decide +kernel

theorem gridThree_slice_upper_1783 :
    gridThreeSlice 935 1191 256 ≤ 28084926506 := by
  have h := gridThreeSlice_le_base 935 1191 256
  rw [gridThree_base_slice_1783] at h
  exact h

theorem gridThree_base_slice_1784 :
    gridThreeBaseSlice 935 1447 256 = 47169766689 := by
  decide +kernel

theorem gridThree_slice_upper_1784 :
    gridThreeSlice 935 1447 256 ≤ 47169766689 := by
  have h := gridThreeSlice_le_base 935 1447 256
  rw [gridThree_base_slice_1784] at h
  exact h

theorem gridThree_base_slice_1785 :
    gridThreeBaseSlice 936 936 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1785 :
    gridThreeSlice 936 936 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 936 936 256
  rw [gridThree_base_slice_1785] at h
  exact h

theorem gridThree_base_slice_1786 :
    gridThreeBaseSlice 936 1192 256 = 28781929073 := by
  decide +kernel

theorem gridThree_slice_upper_1786 :
    gridThreeSlice 936 1192 256 ≤ 28781929073 := by
  have h := gridThreeSlice_le_base 936 1192 256
  rw [gridThree_base_slice_1786] at h
  exact h

theorem gridThree_base_slice_1787 :
    gridThreeBaseSlice 936 1448 256 = 46443721344 := by
  decide +kernel

theorem gridThree_slice_upper_1787 :
    gridThreeSlice 936 1448 256 ≤ 46443721344 := by
  have h := gridThreeSlice_le_base 936 1448 256
  rw [gridThree_base_slice_1787] at h
  exact h

theorem gridThree_base_slice_1788 :
    gridThreeBaseSlice 937 937 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1788 :
    gridThreeSlice 937 937 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 937 937 256
  rw [gridThree_base_slice_1788] at h
  exact h

theorem gridThree_base_slice_1789 :
    gridThreeBaseSlice 937 1193 256 = 29478298723 := by
  decide +kernel

theorem gridThree_slice_upper_1789 :
    gridThreeSlice 937 1193 256 ≤ 29478298723 := by
  have h := gridThreeSlice_le_base 937 1193 256
  rw [gridThree_base_slice_1789] at h
  exact h

theorem gridThree_base_slice_1790 :
    gridThreeBaseSlice 937 1449 256 = 46068878647 := by
  decide +kernel

theorem gridThree_slice_upper_1790 :
    gridThreeSlice 937 1449 256 ≤ 46068878647 := by
  have h := gridThreeSlice_le_base 937 1449 256
  rw [gridThree_base_slice_1790] at h
  exact h

theorem gridThree_base_slice_1791 :
    gridThreeBaseSlice 938 938 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1791 :
    gridThreeSlice 938 938 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 938 938 256
  rw [gridThree_base_slice_1791] at h
  exact h

end GoldbachChowla.Certificate
