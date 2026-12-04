import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_1280 :
    gridThreeBaseSlice 789 1045 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1280 :
    gridThreeSlice 789 1045 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 789 1045 256
  rw [gridThree_base_slice_1280] at h
  exact h

theorem gridThree_base_slice_1281 :
    gridThreeBaseSlice 789 1301 256 = 16433303234 := by
  decide +kernel

theorem gridThree_slice_upper_1281 :
    gridThreeSlice 789 1301 256 ≤ 16433303234 := by
  have h := gridThreeSlice_le_base 789 1301 256
  rw [gridThree_base_slice_1281] at h
  exact h

theorem gridThree_base_slice_1282 :
    gridThreeBaseSlice 789 1557 256 = 36921833589 := by
  decide +kernel

theorem gridThree_slice_upper_1282 :
    gridThreeSlice 789 1557 256 ≤ 36921833589 := by
  have h := gridThreeSlice_le_base 789 1557 256
  rw [gridThree_base_slice_1282] at h
  exact h

theorem gridThree_base_slice_1283 :
    gridThreeBaseSlice 790 790 256 = 30778212513 := by
  decide +kernel

theorem gridThree_slice_upper_1283 :
    gridThreeSlice 790 790 256 ≤ 30778212513 := by
  have h := gridThreeSlice_le_base 790 790 256
  rw [gridThree_base_slice_1283] at h
  exact h

theorem gridThree_base_slice_1284 :
    gridThreeBaseSlice 790 1046 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1284 :
    gridThreeSlice 790 1046 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 790 1046 256
  rw [gridThree_base_slice_1284] at h
  exact h

theorem gridThree_base_slice_1285 :
    gridThreeBaseSlice 790 1302 256 = 17185678232 := by
  decide +kernel

theorem gridThree_slice_upper_1285 :
    gridThreeSlice 790 1302 256 ≤ 17185678232 := by
  have h := gridThreeSlice_le_base 790 1302 256
  rw [gridThree_base_slice_1285] at h
  exact h

theorem gridThree_base_slice_1286 :
    gridThreeBaseSlice 790 1558 256 = 36135847114 := by
  decide +kernel

theorem gridThree_slice_upper_1286 :
    gridThreeSlice 790 1558 256 ≤ 36135847114 := by
  have h := gridThreeSlice_le_base 790 1558 256
  rw [gridThree_base_slice_1286] at h
  exact h

theorem gridThree_base_slice_1287 :
    gridThreeBaseSlice 791 791 256 = 30460783930 := by
  decide +kernel

theorem gridThree_slice_upper_1287 :
    gridThreeSlice 791 791 256 ≤ 30460783930 := by
  have h := gridThreeSlice_le_base 791 791 256
  rw [gridThree_base_slice_1287] at h
  exact h

theorem gridThree_base_slice_1288 :
    gridThreeBaseSlice 791 1047 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1288 :
    gridThreeSlice 791 1047 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 791 1047 256
  rw [gridThree_base_slice_1288] at h
  exact h

theorem gridThree_base_slice_1289 :
    gridThreeBaseSlice 791 1303 256 = 17937037450 := by
  decide +kernel

theorem gridThree_slice_upper_1289 :
    gridThreeSlice 791 1303 256 ≤ 17937037450 := by
  have h := gridThreeSlice_le_base 791 1303 256
  rw [gridThree_base_slice_1289] at h
  exact h

theorem gridThree_base_slice_1290 :
    gridThreeBaseSlice 791 1559 256 = 35730258512 := by
  decide +kernel

theorem gridThree_slice_upper_1290 :
    gridThreeSlice 791 1559 256 ≤ 35730258512 := by
  have h := gridThreeSlice_le_base 791 1559 256
  rw [gridThree_base_slice_1290] at h
  exact h

theorem gridThree_base_slice_1291 :
    gridThreeBaseSlice 792 792 256 = 30143985532 := by
  decide +kernel

theorem gridThree_slice_upper_1291 :
    gridThreeSlice 792 792 256 ≤ 30143985532 := by
  have h := gridThreeSlice_le_base 792 792 256
  rw [gridThree_base_slice_1291] at h
  exact h

theorem gridThree_base_slice_1292 :
    gridThreeBaseSlice 792 1048 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1292 :
    gridThreeSlice 792 1048 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 792 1048 256
  rw [gridThree_base_slice_1292] at h
  exact h

theorem gridThree_base_slice_1293 :
    gridThreeBaseSlice 792 1304 256 = 18687386831 := by
  decide +kernel

theorem gridThree_slice_upper_1293 :
    gridThreeSlice 792 1304 256 ≤ 18687386831 := by
  have h := gridThreeSlice_le_base 792 1304 256
  rw [gridThree_base_slice_1293] at h
  exact h

theorem gridThree_base_slice_1294 :
    gridThreeBaseSlice 792 1560 256 = 34946303735 := by
  decide +kernel

theorem gridThree_slice_upper_1294 :
    gridThreeSlice 792 1560 256 ≤ 34946303735 := by
  have h := gridThreeSlice_le_base 792 1560 256
  rw [gridThree_base_slice_1294] at h
  exact h

theorem gridThree_base_slice_1295 :
    gridThreeBaseSlice 793 793 256 = 29827814123 := by
  decide +kernel

theorem gridThree_slice_upper_1295 :
    gridThreeSlice 793 793 256 ≤ 29827814123 := by
  have h := gridThreeSlice_le_base 793 793 256
  rw [gridThree_base_slice_1295] at h
  exact h

theorem gridThree_base_slice_1296 :
    gridThreeBaseSlice 793 1049 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1296 :
    gridThreeSlice 793 1049 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 793 1049 256
  rw [gridThree_base_slice_1296] at h
  exact h

theorem gridThree_base_slice_1297 :
    gridThreeBaseSlice 793 1305 256 = 19436732287 := by
  decide +kernel

theorem gridThree_slice_upper_1297 :
    gridThreeSlice 793 1305 256 ≤ 19436732287 := by
  have h := gridThreeSlice_le_base 793 1305 256
  rw [gridThree_base_slice_1297] at h
  exact h

theorem gridThree_base_slice_1298 :
    gridThreeBaseSlice 793 1561 256 = 34542236821 := by
  decide +kernel

theorem gridThree_slice_upper_1298 :
    gridThreeSlice 793 1561 256 ≤ 34542236821 := by
  have h := gridThreeSlice_le_base 793 1561 256
  rw [gridThree_base_slice_1298] at h
  exact h

theorem gridThree_base_slice_1299 :
    gridThreeBaseSlice 794 794 256 = 29512266502 := by
  decide +kernel

theorem gridThree_slice_upper_1299 :
    gridThreeSlice 794 794 256 ≤ 29512266502 := by
  have h := gridThreeSlice_le_base 794 794 256
  rw [gridThree_base_slice_1299] at h
  exact h

theorem gridThree_base_slice_1300 :
    gridThreeBaseSlice 794 1050 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1300 :
    gridThreeSlice 794 1050 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 794 1050 256
  rw [gridThree_base_slice_1300] at h
  exact h

theorem gridThree_base_slice_1301 :
    gridThreeBaseSlice 794 1306 256 = 20185079708 := by
  decide +kernel

theorem gridThree_slice_upper_1301 :
    gridThreeSlice 794 1306 256 ≤ 20185079708 := by
  have h := gridThreeSlice_le_base 794 1306 256
  rw [gridThree_base_slice_1301] at h
  exact h

theorem gridThree_base_slice_1302 :
    gridThreeBaseSlice 794 1562 256 = 33760291925 := by
  decide +kernel

theorem gridThree_slice_upper_1302 :
    gridThreeSlice 794 1562 256 ≤ 33760291925 := by
  have h := gridThreeSlice_le_base 794 1562 256
  rw [gridThree_base_slice_1302] at h
  exact h

theorem gridThree_base_slice_1303 :
    gridThreeBaseSlice 795 795 256 = 29197339529 := by
  decide +kernel

theorem gridThree_slice_upper_1303 :
    gridThreeSlice 795 795 256 ≤ 29197339529 := by
  have h := gridThreeSlice_le_base 795 795 256
  rw [gridThree_base_slice_1303] at h
  exact h

theorem gridThree_base_slice_1304 :
    gridThreeBaseSlice 795 1051 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1304 :
    gridThreeSlice 795 1051 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 795 1051 256
  rw [gridThree_base_slice_1304] at h
  exact h

theorem gridThree_base_slice_1305 :
    gridThreeBaseSlice 795 1307 256 = 20932434970 := by
  decide +kernel

theorem gridThree_slice_upper_1305 :
    gridThreeSlice 795 1307 256 ≤ 20932434970 := by
  have h := gridThreeSlice_le_base 795 1307 256
  rw [gridThree_base_slice_1305] at h
  exact h

theorem gridThree_base_slice_1306 :
    gridThreeBaseSlice 795 1563 256 = 33357728349 := by
  decide +kernel

theorem gridThree_slice_upper_1306 :
    gridThreeSlice 795 1563 256 ≤ 33357728349 := by
  have h := gridThreeSlice_le_base 795 1563 256
  rw [gridThree_base_slice_1306] at h
  exact h

theorem gridThree_base_slice_1307 :
    gridThreeBaseSlice 796 796 256 = 28883030021 := by
  decide +kernel

theorem gridThree_slice_upper_1307 :
    gridThreeSlice 796 796 256 ≤ 28883030021 := by
  have h := gridThreeSlice_le_base 796 796 256
  rw [gridThree_base_slice_1307] at h
  exact h

theorem gridThree_base_slice_1308 :
    gridThreeBaseSlice 796 1052 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1308 :
    gridThreeSlice 796 1052 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 796 1052 256
  rw [gridThree_base_slice_1308] at h
  exact h

theorem gridThree_base_slice_1309 :
    gridThreeBaseSlice 796 1308 256 = 21678803922 := by
  decide +kernel

theorem gridThree_slice_upper_1309 :
    gridThreeSlice 796 1308 256 ≤ 21678803922 := by
  have h := gridThreeSlice_le_base 796 1308 256
  rw [gridThree_base_slice_1309] at h
  exact h

theorem gridThree_base_slice_1310 :
    gridThreeBaseSlice 796 1564 256 = 32577771742 := by
  decide +kernel

theorem gridThree_slice_upper_1310 :
    gridThreeSlice 796 1564 256 ≤ 32577771742 := by
  have h := gridThreeSlice_le_base 796 1564 256
  rw [gridThree_base_slice_1310] at h
  exact h

theorem gridThree_base_slice_1311 :
    gridThreeBaseSlice 797 797 256 = 28569334852 := by
  decide +kernel

theorem gridThree_slice_upper_1311 :
    gridThreeSlice 797 797 256 ≤ 28569334852 := by
  have h := gridThreeSlice_le_base 797 797 256
  rw [gridThree_base_slice_1311] at h
  exact h

theorem gridThree_base_slice_1312 :
    gridThreeBaseSlice 797 1053 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1312 :
    gridThreeSlice 797 1053 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 797 1053 256
  rw [gridThree_base_slice_1312] at h
  exact h

theorem gridThree_base_slice_1313 :
    gridThreeBaseSlice 797 1309 256 = 22424192375 := by
  decide +kernel

theorem gridThree_slice_upper_1313 :
    gridThreeSlice 797 1309 256 ≤ 22424192375 := by
  have h := gridThreeSlice_le_base 797 1309 256
  rw [gridThree_base_slice_1313] at h
  exact h

theorem gridThree_base_slice_1314 :
    gridThreeBaseSlice 797 1565 256 = 32176693279 := by
  decide +kernel

theorem gridThree_slice_upper_1314 :
    gridThreeSlice 797 1565 256 ≤ 32176693279 := by
  have h := gridThreeSlice_le_base 797 1565 256
  rw [gridThree_base_slice_1314] at h
  exact h

theorem gridThree_base_slice_1315 :
    gridThreeBaseSlice 798 798 256 = 28256250902 := by
  decide +kernel

theorem gridThree_slice_upper_1315 :
    gridThreeSlice 798 798 256 ≤ 28256250902 := by
  have h := gridThreeSlice_le_base 798 798 256
  rw [gridThree_base_slice_1315] at h
  exact h

theorem gridThree_base_slice_1316 :
    gridThreeBaseSlice 798 1054 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1316 :
    gridThreeSlice 798 1054 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 798 1054 256
  rw [gridThree_base_slice_1316] at h
  exact h

theorem gridThree_base_slice_1317 :
    gridThreeBaseSlice 798 1310 256 = 23168606134 := by
  decide +kernel

theorem gridThree_slice_upper_1317 :
    gridThreeSlice 798 1310 256 ≤ 23168606134 := by
  have h := gridThreeSlice_le_base 798 1310 256
  rw [gridThree_base_slice_1317] at h
  exact h

theorem gridThree_base_slice_1318 :
    gridThreeBaseSlice 798 1566 256 = 31398703507 := by
  decide +kernel

theorem gridThree_slice_upper_1318 :
    gridThreeSlice 798 1566 256 ≤ 31398703507 := by
  have h := gridThreeSlice_le_base 798 1566 256
  rw [gridThree_base_slice_1318] at h
  exact h

theorem gridThree_base_slice_1319 :
    gridThreeBaseSlice 799 799 256 = 27943775059 := by
  decide +kernel

theorem gridThree_slice_upper_1319 :
    gridThreeSlice 799 799 256 ≤ 27943775059 := by
  have h := gridThreeSlice_le_base 799 799 256
  rw [gridThree_base_slice_1319] at h
  exact h

theorem gridThree_base_slice_1320 :
    gridThreeBaseSlice 799 1055 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1320 :
    gridThreeSlice 799 1055 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 799 1055 256
  rw [gridThree_base_slice_1320] at h
  exact h

theorem gridThree_base_slice_1321 :
    gridThreeBaseSlice 799 1311 256 = 23912050983 := by
  decide +kernel

theorem gridThree_slice_upper_1321 :
    gridThreeSlice 799 1311 256 ≤ 23912050983 := by
  have h := gridThreeSlice_le_base 799 1311 256
  rw [gridThree_base_slice_1321] at h
  exact h

theorem gridThree_base_slice_1322 :
    gridThreeBaseSlice 799 1567 256 = 30999092106 := by
  decide +kernel

theorem gridThree_slice_upper_1322 :
    gridThreeSlice 799 1567 256 ≤ 30999092106 := by
  have h := gridThreeSlice_le_base 799 1567 256
  rw [gridThree_base_slice_1322] at h
  exact h

theorem gridThree_base_slice_1323 :
    gridThreeBaseSlice 800 800 256 = 27631904232 := by
  decide +kernel

theorem gridThree_slice_upper_1323 :
    gridThreeSlice 800 800 256 ≤ 27631904232 := by
  have h := gridThreeSlice_le_base 800 800 256
  rw [gridThree_base_slice_1323] at h
  exact h

theorem gridThree_base_slice_1324 :
    gridThreeBaseSlice 800 1056 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1324 :
    gridThreeSlice 800 1056 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 800 1056 256
  rw [gridThree_base_slice_1324] at h
  exact h

theorem gridThree_base_slice_1325 :
    gridThreeBaseSlice 800 1312 256 = 24654532663 := by
  decide +kernel

theorem gridThree_slice_upper_1325 :
    gridThreeSlice 800 1312 256 ≤ 24654532663 := by
  have h := gridThreeSlice_le_base 800 1312 256
  rw [gridThree_base_slice_1325] at h
  exact h

theorem gridThree_base_slice_1326 :
    gridThreeBaseSlice 800 1568 256 = 30223047890 := by
  decide +kernel

theorem gridThree_slice_upper_1326 :
    gridThreeSlice 800 1568 256 ≤ 30223047890 := by
  have h := gridThreeSlice_le_base 800 1568 256
  rw [gridThree_base_slice_1326] at h
  exact h

theorem gridThree_base_slice_1327 :
    gridThreeBaseSlice 801 801 256 = 27320635333 := by
  decide +kernel

theorem gridThree_slice_upper_1327 :
    gridThreeSlice 801 801 256 ≤ 27320635333 := by
  have h := gridThreeSlice_le_base 801 801 256
  rw [gridThree_base_slice_1327] at h
  exact h

theorem gridThree_base_slice_1328 :
    gridThreeBaseSlice 801 1057 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1328 :
    gridThreeSlice 801 1057 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 801 1057 256
  rw [gridThree_base_slice_1328] at h
  exact h

theorem gridThree_base_slice_1329 :
    gridThreeBaseSlice 801 1313 256 = 25396056910 := by
  decide +kernel

theorem gridThree_slice_upper_1329 :
    gridThreeSlice 801 1313 256 ≤ 25396056910 := by
  have h := gridThreeSlice_le_base 801 1313 256
  rw [gridThree_base_slice_1329] at h
  exact h

theorem gridThree_base_slice_1330 :
    gridThreeBaseSlice 801 1569 256 = 29824885633 := by
  decide +kernel

theorem gridThree_slice_upper_1330 :
    gridThreeSlice 801 1569 256 ≤ 29824885633 := by
  have h := gridThreeSlice_le_base 801 1569 256
  rw [gridThree_base_slice_1330] at h
  exact h

theorem gridThree_base_slice_1331 :
    gridThreeBaseSlice 802 802 256 = 27009965307 := by
  decide +kernel

theorem gridThree_slice_upper_1331 :
    gridThreeSlice 802 802 256 ≤ 27009965307 := by
  have h := gridThreeSlice_le_base 802 802 256
  rw [gridThree_base_slice_1331] at h
  exact h

theorem gridThree_base_slice_1332 :
    gridThreeBaseSlice 802 1058 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1332 :
    gridThreeSlice 802 1058 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 802 1058 256
  rw [gridThree_base_slice_1332] at h
  exact h

theorem gridThree_base_slice_1333 :
    gridThreeBaseSlice 802 1314 256 = 26136629431 := by
  decide +kernel

theorem gridThree_slice_upper_1333 :
    gridThreeSlice 802 1314 256 ≤ 26136629431 := by
  have h := gridThreeSlice_le_base 802 1314 256
  rw [gridThree_base_slice_1333] at h
  exact h

theorem gridThree_base_slice_1334 :
    gridThreeBaseSlice 802 1570 256 = 29050765874 := by
  decide +kernel

theorem gridThree_slice_upper_1334 :
    gridThreeSlice 802 1570 256 ≤ 29050765874 := by
  have h := gridThreeSlice_le_base 802 1570 256
  rw [gridThree_base_slice_1334] at h
  exact h

theorem gridThree_base_slice_1335 :
    gridThreeBaseSlice 803 803 256 = 26699891107 := by
  decide +kernel

theorem gridThree_slice_upper_1335 :
    gridThreeSlice 803 803 256 ≤ 26699891107 := by
  have h := gridThreeSlice_le_base 803 803 256
  rw [gridThree_base_slice_1335] at h
  exact h

theorem gridThree_base_slice_1336 :
    gridThreeBaseSlice 803 1059 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1336 :
    gridThreeSlice 803 1059 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 803 1059 256
  rw [gridThree_base_slice_1336] at h
  exact h

theorem gridThree_base_slice_1337 :
    gridThreeBaseSlice 803 1315 256 = 26876255914 := by
  decide +kernel

theorem gridThree_slice_upper_1337 :
    gridThreeSlice 803 1315 256 ≤ 26876255914 := by
  have h := gridThreeSlice_le_base 803 1315 256
  rw [gridThree_base_slice_1337] at h
  exact h

theorem gridThree_base_slice_1338 :
    gridThreeBaseSlice 803 1571 256 = 28654034979 := by
  decide +kernel

theorem gridThree_slice_upper_1338 :
    gridThreeSlice 803 1571 256 ≤ 28654034979 := by
  have h := gridThreeSlice_le_base 803 1571 256
  rw [gridThree_base_slice_1338] at h
  exact h

theorem gridThree_base_slice_1339 :
    gridThreeBaseSlice 804 804 256 = 26390409699 := by
  decide +kernel

theorem gridThree_slice_upper_1339 :
    gridThreeSlice 804 804 256 ≤ 26390409699 := by
  have h := gridThreeSlice_le_base 804 804 256
  rw [gridThree_base_slice_1339] at h
  exact h

theorem gridThree_base_slice_1340 :
    gridThreeBaseSlice 804 1060 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1340 :
    gridThreeSlice 804 1060 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 804 1060 256
  rw [gridThree_base_slice_1340] at h
  exact h

theorem gridThree_base_slice_1341 :
    gridThreeBaseSlice 804 1316 256 = 27614942014 := by
  decide +kernel

theorem gridThree_slice_upper_1341 :
    gridThreeSlice 804 1316 256 ≤ 27614942014 := by
  have h := gridThreeSlice_le_base 804 1316 256
  rw [gridThree_base_slice_1341] at h
  exact h

theorem gridThree_base_slice_1342 :
    gridThreeBaseSlice 804 1572 256 = 27881818725 := by
  decide +kernel

theorem gridThree_slice_upper_1342 :
    gridThreeSlice 804 1572 256 ≤ 27881818725 := by
  have h := gridThreeSlice_le_base 804 1572 256
  rw [gridThree_base_slice_1342] at h
  exact h

theorem gridThree_base_slice_1343 :
    gridThreeBaseSlice 805 805 256 = 26081518053 := by
  decide +kernel

theorem gridThree_slice_upper_1343 :
    gridThreeSlice 805 805 256 ≤ 26081518053 := by
  have h := gridThreeSlice_le_base 805 805 256
  rw [gridThree_base_slice_1343] at h
  exact h

theorem gridThree_base_slice_1344 :
    gridThreeBaseSlice 805 1061 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1344 :
    gridThreeSlice 805 1061 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 805 1061 256
  rw [gridThree_base_slice_1344] at h
  exact h

theorem gridThree_base_slice_1345 :
    gridThreeBaseSlice 805 1317 256 = 28352693380 := by
  decide +kernel

theorem gridThree_slice_upper_1345 :
    gridThreeSlice 805 1317 256 ≤ 28352693380 := by
  have h := gridThreeSlice_le_base 805 1317 256
  rw [gridThree_base_slice_1345] at h
  exact h

theorem gridThree_base_slice_1346 :
    gridThreeBaseSlice 805 1573 256 = 27486501565 := by
  decide +kernel

theorem gridThree_slice_upper_1346 :
    gridThreeSlice 805 1573 256 ≤ 27486501565 := by
  have h := gridThreeSlice_le_base 805 1573 256
  rw [gridThree_base_slice_1346] at h
  exact h

theorem gridThree_base_slice_1347 :
    gridThreeBaseSlice 806 806 256 = 25773213187 := by
  decide +kernel

theorem gridThree_slice_upper_1347 :
    gridThreeSlice 806 806 256 ≤ 25773213187 := by
  have h := gridThreeSlice_le_base 806 806 256
  rw [gridThree_base_slice_1347] at h
  exact h

theorem gridThree_base_slice_1348 :
    gridThreeBaseSlice 806 1062 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1348 :
    gridThreeSlice 806 1062 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 806 1062 256
  rw [gridThree_base_slice_1348] at h
  exact h

theorem gridThree_base_slice_1349 :
    gridThreeBaseSlice 806 1318 256 = 29089515632 := by
  decide +kernel

theorem gridThree_slice_upper_1349 :
    gridThreeSlice 806 1318 256 ≤ 29089515632 := by
  have h := gridThreeSlice_le_base 806 1318 256
  rw [gridThree_base_slice_1349] at h
  exact h

theorem gridThree_base_slice_1350 :
    gridThreeBaseSlice 806 1574 256 = 26716168024 := by
  decide +kernel

theorem gridThree_slice_upper_1350 :
    gridThreeSlice 806 1574 256 ≤ 26716168024 := by
  have h := gridThreeSlice_le_base 806 1574 256
  rw [gridThree_base_slice_1350] at h
  exact h

theorem gridThree_base_slice_1351 :
    gridThreeBaseSlice 807 807 256 = 25465492086 := by
  decide +kernel

theorem gridThree_slice_upper_1351 :
    gridThreeSlice 807 807 256 ≤ 25465492086 := by
  have h := gridThreeSlice_le_base 807 807 256
  rw [gridThree_base_slice_1351] at h
  exact h

theorem gridThree_base_slice_1352 :
    gridThreeBaseSlice 807 1063 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1352 :
    gridThreeSlice 807 1063 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 807 1063 256
  rw [gridThree_base_slice_1352] at h
  exact h

theorem gridThree_base_slice_1353 :
    gridThreeBaseSlice 807 1319 256 = 29825414360 := by
  decide +kernel

theorem gridThree_slice_upper_1353 :
    gridThreeSlice 807 1319 256 ≤ 29825414360 := by
  have h := gridThreeSlice_le_base 807 1319 256
  rw [gridThree_base_slice_1353] at h
  exact h

theorem gridThree_base_slice_1354 :
    gridThreeBaseSlice 807 1575 256 = 26322247113 := by
  decide +kernel

theorem gridThree_slice_upper_1354 :
    gridThreeSlice 807 1575 256 ≤ 26322247113 := by
  have h := gridThreeSlice_le_base 807 1575 256
  rw [gridThree_base_slice_1354] at h
  exact h

theorem gridThree_base_slice_1355 :
    gridThreeBaseSlice 808 808 256 = 25158351795 := by
  decide +kernel

theorem gridThree_slice_upper_1355 :
    gridThreeSlice 808 808 256 ≤ 25158351795 := by
  have h := gridThreeSlice_le_base 808 808 256
  rw [gridThree_base_slice_1355] at h
  exact h

theorem gridThree_base_slice_1356 :
    gridThreeBaseSlice 808 1064 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1356 :
    gridThreeSlice 808 1064 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 808 1064 256
  rw [gridThree_base_slice_1356] at h
  exact h

theorem gridThree_base_slice_1357 :
    gridThreeBaseSlice 808 1320 256 = 30560395140 := by
  decide +kernel

theorem gridThree_slice_upper_1357 :
    gridThreeSlice 808 1320 256 ≤ 30560395140 := by
  have h := gridThreeSlice_le_base 808 1320 256
  rw [gridThree_base_slice_1357] at h
  exact h

theorem gridThree_base_slice_1358 :
    gridThreeBaseSlice 808 1576 256 = 25553775669 := by
  decide +kernel

theorem gridThree_slice_upper_1358 :
    gridThreeSlice 808 1576 256 ≤ 25553775669 := by
  have h := gridThreeSlice_le_base 808 1576 256
  rw [gridThree_base_slice_1358] at h
  exact h

theorem gridThree_base_slice_1359 :
    gridThreeBaseSlice 809 809 256 = 24851789337 := by
  decide +kernel

theorem gridThree_slice_upper_1359 :
    gridThreeSlice 809 809 256 ≤ 24851789337 := by
  have h := gridThreeSlice_le_base 809 809 256
  rw [gridThree_base_slice_1359] at h
  exact h

theorem gridThree_base_slice_1360 :
    gridThreeBaseSlice 809 1065 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1360 :
    gridThreeSlice 809 1065 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 809 1065 256
  rw [gridThree_base_slice_1360] at h
  exact h

theorem gridThree_base_slice_1361 :
    gridThreeBaseSlice 809 1321 256 = 31294463531 := by
  decide +kernel

theorem gridThree_slice_upper_1361 :
    gridThreeSlice 809 1321 256 ≤ 31294463531 := by
  have h := gridThreeSlice_le_base 809 1321 256
  rw [gridThree_base_slice_1361] at h
  exact h

theorem gridThree_base_slice_1362 :
    gridThreeBaseSlice 809 1577 256 = 25161233625 := by
  decide +kernel

theorem gridThree_slice_upper_1362 :
    gridThreeSlice 809 1577 256 ≤ 25161233625 := by
  have h := gridThreeSlice_le_base 809 1577 256
  rw [gridThree_base_slice_1362] at h
  exact h

theorem gridThree_base_slice_1363 :
    gridThreeBaseSlice 810 810 256 = 24545801778 := by
  decide +kernel

theorem gridThree_slice_upper_1363 :
    gridThreeSlice 810 810 256 ≤ 24545801778 := by
  have h := gridThreeSlice_le_base 810 810 256
  rw [gridThree_base_slice_1363] at h
  exact h

theorem gridThree_base_slice_1364 :
    gridThreeBaseSlice 810 1066 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1364 :
    gridThreeSlice 810 1066 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 810 1066 256
  rw [gridThree_base_slice_1364] at h
  exact h

theorem gridThree_base_slice_1365 :
    gridThreeBaseSlice 810 1322 256 = 32027625070 := by
  decide +kernel

theorem gridThree_slice_upper_1365 :
    gridThreeSlice 810 1322 256 ≤ 32027625070 := by
  have h := gridThreeSlice_le_base 810 1322 256
  rw [gridThree_base_slice_1365] at h
  exact h

theorem gridThree_base_slice_1366 :
    gridThreeBaseSlice 810 1578 256 = 24394603824 := by
  decide +kernel

theorem gridThree_slice_upper_1366 :
    gridThreeSlice 810 1578 256 ≤ 24394603824 := by
  have h := gridThreeSlice_le_base 810 1578 256
  rw [gridThree_base_slice_1366] at h
  exact h

theorem gridThree_base_slice_1367 :
    gridThreeBaseSlice 811 811 256 = 24240386174 := by
  decide +kernel

theorem gridThree_slice_upper_1367 :
    gridThreeSlice 811 811 256 ≤ 24240386174 := by
  have h := gridThreeSlice_le_base 811 811 256
  rw [gridThree_base_slice_1367] at h
  exact h

theorem gridThree_base_slice_1368 :
    gridThreeBaseSlice 811 1067 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1368 :
    gridThreeSlice 811 1067 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 811 1067 256
  rw [gridThree_base_slice_1368] at h
  exact h

theorem gridThree_base_slice_1369 :
    gridThreeBaseSlice 811 1323 256 = 32759885263 := by
  decide +kernel

theorem gridThree_slice_upper_1369 :
    gridThreeSlice 811 1323 256 ≤ 32759885263 := by
  have h := gridThreeSlice_le_base 811 1323 256
  rw [gridThree_base_slice_1369] at h
  exact h

theorem gridThree_base_slice_1370 :
    gridThreeBaseSlice 811 1579 256 = 24003423441 := by
  decide +kernel

theorem gridThree_slice_upper_1370 :
    gridThreeSlice 811 1579 256 ≤ 24003423441 := by
  have h := gridThreeSlice_le_base 811 1579 256
  rw [gridThree_base_slice_1370] at h
  exact h

theorem gridThree_base_slice_1371 :
    gridThreeBaseSlice 812 812 256 = 23935539608 := by
  decide +kernel

theorem gridThree_slice_upper_1371 :
    gridThreeSlice 812 812 256 ≤ 23935539608 := by
  have h := gridThreeSlice_le_base 812 812 256
  rw [gridThree_base_slice_1371] at h
  exact h

theorem gridThree_base_slice_1372 :
    gridThreeBaseSlice 812 1068 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1372 :
    gridThreeSlice 812 1068 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 812 1068 256
  rw [gridThree_base_slice_1372] at h
  exact h

theorem gridThree_base_slice_1373 :
    gridThreeBaseSlice 812 1324 256 = 33491249603 := by
  decide +kernel

theorem gridThree_slice_upper_1373 :
    gridThreeSlice 812 1324 256 ≤ 33491249603 := by
  have h := gridThreeSlice_le_base 812 1324 256
  rw [gridThree_base_slice_1373] at h
  exact h

theorem gridThree_base_slice_1374 :
    gridThreeBaseSlice 812 1580 256 = 23238614948 := by
  decide +kernel

theorem gridThree_slice_upper_1374 :
    gridThreeSlice 812 1580 256 ≤ 23238614948 := by
  have h := gridThreeSlice_le_base 812 1580 256
  rw [gridThree_base_slice_1374] at h
  exact h

theorem gridThree_base_slice_1375 :
    gridThreeBaseSlice 813 813 256 = 23631259190 := by
  decide +kernel

theorem gridThree_slice_upper_1375 :
    gridThreeSlice 813 813 256 ≤ 23631259190 := by
  have h := gridThreeSlice_le_base 813 813 256
  rw [gridThree_base_slice_1375] at h
  exact h

theorem gridThree_base_slice_1376 :
    gridThreeBaseSlice 813 1069 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1376 :
    gridThreeSlice 813 1069 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 813 1069 256
  rw [gridThree_base_slice_1376] at h
  exact h

theorem gridThree_base_slice_1377 :
    gridThreeBaseSlice 813 1325 256 = 34221723550 := by
  decide +kernel

theorem gridThree_slice_upper_1377 :
    gridThreeSlice 813 1325 256 ≤ 34221723550 := by
  have h := gridThreeSlice_le_base 813 1325 256
  rw [gridThree_base_slice_1377] at h
  exact h

theorem gridThree_base_slice_1378 :
    gridThreeBaseSlice 813 1581 256 = 22848779132 := by
  decide +kernel

theorem gridThree_slice_upper_1378 :
    gridThreeSlice 813 1581 256 ≤ 22848779132 := by
  have h := gridThreeSlice_le_base 813 1581 256
  rw [gridThree_base_slice_1378] at h
  exact h

theorem gridThree_base_slice_1379 :
    gridThreeBaseSlice 814 814 256 = 23327541990 := by
  decide +kernel

theorem gridThree_slice_upper_1379 :
    gridThreeSlice 814 814 256 ≤ 23327541990 := by
  have h := gridThreeSlice_le_base 814 814 256
  rw [gridThree_base_slice_1379] at h
  exact h

theorem gridThree_base_slice_1380 :
    gridThreeBaseSlice 814 1070 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1380 :
    gridThreeSlice 814 1070 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 814 1070 256
  rw [gridThree_base_slice_1380] at h
  exact h

theorem gridThree_base_slice_1381 :
    gridThreeBaseSlice 814 1326 256 = 34951312569 := by
  decide +kernel

theorem gridThree_slice_upper_1381 :
    gridThreeSlice 814 1326 256 ≤ 34951312569 := by
  have h := gridThreeSlice_le_base 814 1326 256
  rw [gridThree_base_slice_1381] at h
  exact h

theorem gridThree_base_slice_1382 :
    gridThreeBaseSlice 814 1582 256 = 22085771796 := by
  decide +kernel

theorem gridThree_slice_upper_1382 :
    gridThreeSlice 814 1582 256 ≤ 22085771796 := by
  have h := gridThreeSlice_le_base 814 1582 256
  rw [gridThree_base_slice_1382] at h
  exact h

theorem gridThree_base_slice_1383 :
    gridThreeBaseSlice 815 815 256 = 23024385165 := by
  decide +kernel

theorem gridThree_slice_upper_1383 :
    gridThreeSlice 815 815 256 ≤ 23024385165 := by
  have h := gridThreeSlice_le_base 815 815 256
  rw [gridThree_base_slice_1383] at h
  exact h

theorem gridThree_base_slice_1384 :
    gridThreeBaseSlice 815 1071 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1384 :
    gridThreeSlice 815 1071 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 815 1071 256
  rw [gridThree_base_slice_1384] at h
  exact h

theorem gridThree_base_slice_1385 :
    gridThreeBaseSlice 815 1327 256 = 35680022084 := by
  decide +kernel

theorem gridThree_slice_upper_1385 :
    gridThreeSlice 815 1327 256 ≤ 35680022084 := by
  have h := gridThreeSlice_le_base 815 1327 256
  rw [gridThree_base_slice_1385] at h
  exact h

theorem gridThree_base_slice_1386 :
    gridThreeBaseSlice 815 1583 256 = 21697263578 := by
  decide +kernel

theorem gridThree_slice_upper_1386 :
    gridThreeSlice 815 1583 256 ≤ 21697263578 := by
  have h := gridThreeSlice_le_base 815 1583 256
  rw [gridThree_base_slice_1386] at h
  exact h

theorem gridThree_base_slice_1387 :
    gridThreeBaseSlice 816 816 256 = 22721785848 := by
  decide +kernel

theorem gridThree_slice_upper_1387 :
    gridThreeSlice 816 816 256 ≤ 22721785848 := by
  have h := gridThreeSlice_le_base 816 816 256
  rw [gridThree_base_slice_1387] at h
  exact h

theorem gridThree_base_slice_1388 :
    gridThreeBaseSlice 816 1072 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1388 :
    gridThreeSlice 816 1072 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 816 1072 256
  rw [gridThree_base_slice_1388] at h
  exact h

theorem gridThree_base_slice_1389 :
    gridThreeBaseSlice 816 1328 256 = 36407857494 := by
  decide +kernel

theorem gridThree_slice_upper_1389 :
    gridThreeSlice 816 1328 256 ≤ 36407857494 := by
  have h := gridThreeSlice_le_base 816 1328 256
  rw [gridThree_base_slice_1389] at h
  exact h

theorem gridThree_base_slice_1390 :
    gridThreeBaseSlice 816 1584 256 = 20936037402 := by
  decide +kernel

theorem gridThree_slice_upper_1390 :
    gridThreeSlice 816 1584 256 ≤ 20936037402 := by
  have h := gridThreeSlice_le_base 816 1584 256
  rw [gridThree_base_slice_1390] at h
  exact h

theorem gridThree_base_slice_1391 :
    gridThreeBaseSlice 817 817 256 = 22419741163 := by
  decide +kernel

theorem gridThree_slice_upper_1391 :
    gridThreeSlice 817 817 256 ≤ 22419741163 := by
  have h := gridThreeSlice_le_base 817 817 256
  rw [gridThree_base_slice_1391] at h
  exact h

theorem gridThree_base_slice_1392 :
    gridThreeBaseSlice 817 1073 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1392 :
    gridThreeSlice 817 1073 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 817 1073 256
  rw [gridThree_base_slice_1392] at h
  exact h

theorem gridThree_base_slice_1393 :
    gridThreeBaseSlice 817 1329 256 = 37134824192 := by
  decide +kernel

theorem gridThree_slice_upper_1393 :
    gridThreeSlice 817 1329 256 ≤ 37134824192 := by
  have h := gridThreeSlice_le_base 817 1329 256
  rw [gridThree_base_slice_1393] at h
  exact h

theorem gridThree_base_slice_1394 :
    gridThreeBaseSlice 817 1585 256 = 20548839951 := by
  decide +kernel

theorem gridThree_slice_upper_1394 :
    gridThreeSlice 817 1585 256 ≤ 20548839951 := by
  have h := gridThreeSlice_le_base 817 1585 256
  rw [gridThree_base_slice_1394] at h
  exact h

theorem gridThree_base_slice_1395 :
    gridThreeBaseSlice 818 818 256 = 22118248300 := by
  decide +kernel

theorem gridThree_slice_upper_1395 :
    gridThreeSlice 818 818 256 ≤ 22118248300 := by
  have h := gridThreeSlice_le_base 818 818 256
  rw [gridThree_base_slice_1395] at h
  exact h

theorem gridThree_base_slice_1396 :
    gridThreeBaseSlice 818 1074 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1396 :
    gridThreeSlice 818 1074 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 818 1074 256
  rw [gridThree_base_slice_1396] at h
  exact h

theorem gridThree_base_slice_1397 :
    gridThreeBaseSlice 818 1330 256 = 37860927563 := by
  decide +kernel

theorem gridThree_slice_upper_1397 :
    gridThreeSlice 818 1330 256 ≤ 37860927563 := by
  have h := gridThreeSlice_le_base 818 1330 256
  rw [gridThree_base_slice_1397] at h
  exact h

theorem gridThree_base_slice_1398 :
    gridThreeBaseSlice 818 1586 256 = 19789375055 := by
  decide +kernel

theorem gridThree_slice_upper_1398 :
    gridThreeSlice 818 1586 256 ≤ 19789375055 := by
  have h := gridThreeSlice_le_base 818 1586 256
  rw [gridThree_base_slice_1398] at h
  exact h

theorem gridThree_base_slice_1399 :
    gridThreeBaseSlice 819 819 256 = 21817304429 := by
  decide +kernel

theorem gridThree_slice_upper_1399 :
    gridThreeSlice 819 819 256 ≤ 21817304429 := by
  have h := gridThreeSlice_le_base 819 819 256
  rw [gridThree_base_slice_1399] at h
  exact h

theorem gridThree_base_slice_1400 :
    gridThreeBaseSlice 819 1075 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1400 :
    gridThreeSlice 819 1075 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 819 1075 256
  rw [gridThree_base_slice_1400] at h
  exact h

theorem gridThree_base_slice_1401 :
    gridThreeBaseSlice 819 1331 256 = 38586172932 := by
  decide +kernel

theorem gridThree_slice_upper_1401 :
    gridThreeSlice 819 1331 256 ≤ 38586172932 := by
  have h := gridThreeSlice_le_base 819 1331 256
  rw [gridThree_base_slice_1401] at h
  exact h

theorem gridThree_base_slice_1402 :
    gridThreeBaseSlice 819 1587 256 = 19403471668 := by
  decide +kernel

theorem gridThree_slice_upper_1402 :
    gridThreeSlice 819 1587 256 ≤ 19403471668 := by
  have h := gridThreeSlice_le_base 819 1587 256
  rw [gridThree_base_slice_1402] at h
  exact h

theorem gridThree_base_slice_1403 :
    gridThreeBaseSlice 820 820 256 = 21516906718 := by
  decide +kernel

theorem gridThree_slice_upper_1403 :
    gridThreeSlice 820 820 256 ≤ 21516906718 := by
  have h := gridThreeSlice_le_base 820 820 256
  rw [gridThree_base_slice_1403] at h
  exact h

theorem gridThree_base_slice_1404 :
    gridThreeBaseSlice 820 1076 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1404 :
    gridThreeSlice 820 1076 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 820 1076 256
  rw [gridThree_base_slice_1404] at h
  exact h

theorem gridThree_base_slice_1405 :
    gridThreeBaseSlice 820 1332 256 = 39310565637 := by
  decide +kernel

theorem gridThree_slice_upper_1405 :
    gridThreeSlice 820 1332 256 ≤ 39310565637 := by
  have h := gridThreeSlice_le_base 820 1332 256
  rw [gridThree_base_slice_1405] at h
  exact h

theorem gridThree_base_slice_1406 :
    gridThreeBaseSlice 820 1588 256 = 18645748344 := by
  decide +kernel

theorem gridThree_slice_upper_1406 :
    gridThreeSlice 820 1588 256 ≤ 18645748344 := by
  have h := gridThreeSlice_le_base 820 1588 256
  rw [gridThree_base_slice_1406] at h
  exact h

theorem gridThree_base_slice_1407 :
    gridThreeBaseSlice 821 821 256 = 21217052395 := by
  decide +kernel

theorem gridThree_slice_upper_1407 :
    gridThreeSlice 821 821 256 ≤ 21217052395 := by
  have h := gridThreeSlice_le_base 821 821 256
  rw [gridThree_base_slice_1407] at h
  exact h

theorem gridThree_base_slice_1408 :
    gridThreeBaseSlice 821 1077 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1408 :
    gridThreeSlice 821 1077 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 821 1077 256
  rw [gridThree_base_slice_1408] at h
  exact h

theorem gridThree_base_slice_1409 :
    gridThreeBaseSlice 821 1333 256 = 40034110985 := by
  decide +kernel

theorem gridThree_slice_upper_1409 :
    gridThreeSlice 821 1333 256 ≤ 40034110985 := by
  have h := gridThreeSlice_le_base 821 1333 256
  rw [gridThree_base_slice_1409] at h
  exact h

theorem gridThree_base_slice_1410 :
    gridThreeBaseSlice 821 1589 256 = 18261122431 := by
  decide +kernel

theorem gridThree_slice_upper_1410 :
    gridThreeSlice 821 1589 256 ≤ 18261122431 := by
  have h := gridThreeSlice_le_base 821 1589 256
  rw [gridThree_base_slice_1410] at h
  exact h

theorem gridThree_base_slice_1411 :
    gridThreeBaseSlice 822 822 256 = 20917738650 := by
  decide +kernel

theorem gridThree_slice_upper_1411 :
    gridThreeSlice 822 822 256 ≤ 20917738650 := by
  have h := gridThreeSlice_le_base 822 822 256
  rw [gridThree_base_slice_1411] at h
  exact h

theorem gridThree_base_slice_1412 :
    gridThreeBaseSlice 822 1078 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1412 :
    gridThreeSlice 822 1078 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 822 1078 256
  rw [gridThree_base_slice_1412] at h
  exact h

theorem gridThree_base_slice_1413 :
    gridThreeBaseSlice 822 1334 256 = 40756814272 := by
  decide +kernel

theorem gridThree_slice_upper_1413 :
    gridThreeSlice 822 1334 256 ≤ 40756814272 := by
  have h := gridThreeSlice_le_base 822 1334 256
  rw [gridThree_base_slice_1413] at h
  exact h

theorem gridThree_base_slice_1414 :
    gridThreeBaseSlice 822 1590 256 = 17505121105 := by
  decide +kernel

theorem gridThree_slice_upper_1414 :
    gridThreeSlice 822 1590 256 ≤ 17505121105 := by
  have h := gridThreeSlice_le_base 822 1590 256
  rw [gridThree_base_slice_1414] at h
  exact h

theorem gridThree_base_slice_1415 :
    gridThreeBaseSlice 823 823 256 = 20618962729 := by
  decide +kernel

theorem gridThree_slice_upper_1415 :
    gridThreeSlice 823 823 256 ≤ 20618962729 := by
  have h := gridThreeSlice_le_base 823 823 256
  rw [gridThree_base_slice_1415] at h
  exact h

theorem gridThree_base_slice_1416 :
    gridThreeBaseSlice 823 1079 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1416 :
    gridThreeSlice 823 1079 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 823 1079 256
  rw [gridThree_base_slice_1416] at h
  exact h

theorem gridThree_base_slice_1417 :
    gridThreeBaseSlice 823 1335 256 = 41478680761 := by
  decide +kernel

theorem gridThree_slice_upper_1417 :
    gridThreeSlice 823 1335 256 ≤ 41478680761 := by
  have h := gridThreeSlice_le_base 823 1335 256
  rw [gridThree_base_slice_1417] at h
  exact h

theorem gridThree_base_slice_1418 :
    gridThreeBaseSlice 823 1591 256 = 17121756207 := by
  decide +kernel

theorem gridThree_slice_upper_1418 :
    gridThreeSlice 823 1591 256 ≤ 17121756207 := by
  have h := gridThreeSlice_le_base 823 1591 256
  rw [gridThree_base_slice_1418] at h
  exact h

theorem gridThree_base_slice_1419 :
    gridThreeBaseSlice 824 824 256 = 20320721867 := by
  decide +kernel

theorem gridThree_slice_upper_1419 :
    gridThreeSlice 824 824 256 ≤ 20320721867 := by
  have h := gridThreeSlice_le_base 824 824 256
  rw [gridThree_base_slice_1419] at h
  exact h

theorem gridThree_base_slice_1420 :
    gridThreeBaseSlice 824 1080 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1420 :
    gridThreeSlice 824 1080 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 824 1080 256
  rw [gridThree_base_slice_1420] at h
  exact h

theorem gridThree_base_slice_1421 :
    gridThreeBaseSlice 824 1336 256 = 42199715715 := by
  decide +kernel

theorem gridThree_slice_upper_1421 :
    gridThreeSlice 824 1336 256 ≤ 42199715715 := by
  have h := gridThreeSlice_le_base 824 1336 256
  rw [gridThree_base_slice_1421] at h
  exact h

theorem gridThree_base_slice_1422 :
    gridThreeBaseSlice 824 1592 256 = 16367457453 := by
  decide +kernel

theorem gridThree_slice_upper_1422 :
    gridThreeSlice 824 1592 256 ≤ 16367457453 := by
  have h := gridThreeSlice_le_base 824 1592 256
  rw [gridThree_base_slice_1422] at h
  exact h

theorem gridThree_base_slice_1423 :
    gridThreeBaseSlice 825 825 256 = 20023013325 := by
  decide +kernel

theorem gridThree_slice_upper_1423 :
    gridThreeSlice 825 825 256 ≤ 20023013325 := by
  have h := gridThreeSlice_le_base 825 825 256
  rw [gridThree_base_slice_1423] at h
  exact h

theorem gridThree_base_slice_1424 :
    gridThreeBaseSlice 825 1081 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1424 :
    gridThreeSlice 825 1081 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 825 1081 256
  rw [gridThree_base_slice_1424] at h
  exact h

theorem gridThree_base_slice_1425 :
    gridThreeBaseSlice 825 1337 256 = 42919924342 := by
  decide +kernel

theorem gridThree_slice_upper_1425 :
    gridThreeSlice 825 1337 256 ≤ 42919924342 := by
  have h := gridThreeSlice_le_base 825 1337 256
  rw [gridThree_base_slice_1425] at h
  exact h

theorem gridThree_base_slice_1426 :
    gridThreeBaseSlice 825 1593 256 = 15985337228 := by
  decide +kernel

theorem gridThree_slice_upper_1426 :
    gridThreeSlice 825 1593 256 ≤ 15985337228 := by
  have h := gridThreeSlice_le_base 825 1593 256
  rw [gridThree_base_slice_1426] at h
  exact h

theorem gridThree_base_slice_1427 :
    gridThreeBaseSlice 826 826 256 = 19725834357 := by
  decide +kernel

theorem gridThree_slice_upper_1427 :
    gridThreeSlice 826 826 256 ≤ 19725834357 := by
  have h := gridThreeSlice_le_base 826 826 256
  rw [gridThree_base_slice_1427] at h
  exact h

theorem gridThree_base_slice_1428 :
    gridThreeBaseSlice 826 1082 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1428 :
    gridThreeSlice 826 1082 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 826 1082 256
  rw [gridThree_base_slice_1428] at h
  exact h

theorem gridThree_base_slice_1429 :
    gridThreeBaseSlice 826 1338 256 = 43639311878 := by
  decide +kernel

theorem gridThree_slice_upper_1429 :
    gridThreeSlice 826 1338 256 ≤ 43639311878 := by
  have h := gridThreeSlice_le_base 826 1338 256
  rw [gridThree_base_slice_1429] at h
  exact h

theorem gridThree_base_slice_1430 :
    gridThreeBaseSlice 826 1594 256 = 15232721747 := by
  decide +kernel

theorem gridThree_slice_upper_1430 :
    gridThreeSlice 826 1594 256 ≤ 15232721747 := by
  have h := gridThreeSlice_le_base 826 1594 256
  rw [gridThree_base_slice_1430] at h
  exact h

theorem gridThree_base_slice_1431 :
    gridThreeBaseSlice 827 827 256 = 19429182251 := by
  decide +kernel

theorem gridThree_slice_upper_1431 :
    gridThreeSlice 827 827 256 ≤ 19429182251 := by
  have h := gridThreeSlice_le_base 827 827 256
  rw [gridThree_base_slice_1431] at h
  exact h

theorem gridThree_base_slice_1432 :
    gridThreeBaseSlice 827 1083 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1432 :
    gridThreeSlice 827 1083 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 827 1083 256
  rw [gridThree_base_slice_1432] at h
  exact h

theorem gridThree_base_slice_1433 :
    gridThreeBaseSlice 827 1339 256 = 44357883510 := by
  decide +kernel

theorem gridThree_slice_upper_1433 :
    gridThreeSlice 827 1339 256 ≤ 44357883510 := by
  have h := gridThreeSlice_le_base 827 1339 256
  rw [gridThree_base_slice_1433] at h
  exact h

theorem gridThree_base_slice_1434 :
    gridThreeBaseSlice 827 1595 256 = 14851829980 := by
  decide +kernel

theorem gridThree_slice_upper_1434 :
    gridThreeSlice 827 1595 256 ≤ 14851829980 := by
  have h := gridThreeSlice_le_base 827 1595 256
  rw [gridThree_base_slice_1434] at h
  exact h

theorem gridThree_base_slice_1435 :
    gridThreeBaseSlice 828 828 256 = 19133054272 := by
  decide +kernel

theorem gridThree_slice_upper_1435 :
    gridThreeSlice 828 828 256 ≤ 19133054272 := by
  have h := gridThreeSlice_le_base 828 828 256
  rw [gridThree_base_slice_1435] at h
  exact h

theorem gridThree_base_slice_1436 :
    gridThreeBaseSlice 828 1084 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1436 :
    gridThreeSlice 828 1084 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 828 1084 256
  rw [gridThree_base_slice_1436] at h
  exact h

theorem gridThree_base_slice_1437 :
    gridThreeBaseSlice 828 1340 256 = 45075644416 := by
  decide +kernel

theorem gridThree_slice_upper_1437 :
    gridThreeSlice 828 1340 256 ≤ 45075644416 := by
  have h := gridThreeSlice_le_base 828 1340 256
  rw [gridThree_base_slice_1437] at h
  exact h

theorem gridThree_base_slice_1438 :
    gridThreeBaseSlice 828 1596 256 = 14100878616 := by
  decide +kernel

theorem gridThree_slice_upper_1438 :
    gridThreeSlice 828 1596 256 ≤ 14100878616 := by
  have h := gridThreeSlice_le_base 828 1596 256
  rw [gridThree_base_slice_1438] at h
  exact h

theorem gridThree_base_slice_1439 :
    gridThreeBaseSlice 829 829 256 = 18837447758 := by
  decide +kernel

theorem gridThree_slice_upper_1439 :
    gridThreeSlice 829 829 256 ≤ 18837447758 := by
  have h := gridThreeSlice_le_base 829 829 256
  rw [gridThree_base_slice_1439] at h
  exact h

theorem gridThree_base_slice_1440 :
    gridThreeBaseSlice 829 1085 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1440 :
    gridThreeSlice 829 1085 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 829 1085 256
  rw [gridThree_base_slice_1440] at h
  exact h

theorem gridThree_base_slice_1441 :
    gridThreeBaseSlice 829 1341 256 = 45792599748 := by
  decide +kernel

theorem gridThree_slice_upper_1441 :
    gridThreeSlice 829 1341 256 ≤ 45792599748 := by
  have h := gridThreeSlice_le_base 829 1341 256
  rw [gridThree_base_slice_1441] at h
  exact h

theorem gridThree_base_slice_1442 :
    gridThreeBaseSlice 829 1597 256 = 13721199196 := by
  decide +kernel

theorem gridThree_slice_upper_1442 :
    gridThreeSlice 829 1597 256 ≤ 13721199196 := by
  have h := gridThreeSlice_le_base 829 1597 256
  rw [gridThree_base_slice_1442] at h
  exact h

theorem gridThree_base_slice_1443 :
    gridThreeBaseSlice 830 830 256 = 18542360006 := by
  decide +kernel

theorem gridThree_slice_upper_1443 :
    gridThreeSlice 830 830 256 ≤ 18542360006 := by
  have h := gridThreeSlice_le_base 830 830 256
  rw [gridThree_base_slice_1443] at h
  exact h

theorem gridThree_base_slice_1444 :
    gridThreeBaseSlice 830 1086 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1444 :
    gridThreeSlice 830 1086 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 830 1086 256
  rw [gridThree_base_slice_1444] at h
  exact h

theorem gridThree_base_slice_1445 :
    gridThreeBaseSlice 830 1342 256 = 46508754645 := by
  decide +kernel

theorem gridThree_slice_upper_1445 :
    gridThreeSlice 830 1342 256 ≤ 46508754645 := by
  have h := gridThreeSlice_le_base 830 1342 256
  rw [gridThree_base_slice_1445] at h
  exact h

theorem gridThree_base_slice_1446 :
    gridThreeBaseSlice 830 1598 256 = 12971892944 := by
  decide +kernel

theorem gridThree_slice_upper_1446 :
    gridThreeSlice 830 1598 256 ≤ 12971892944 := by
  have h := gridThreeSlice_le_base 830 1598 256
  rw [gridThree_base_slice_1446] at h
  exact h

theorem gridThree_base_slice_1447 :
    gridThreeBaseSlice 831 831 256 = 18247788351 := by
  decide +kernel

theorem gridThree_slice_upper_1447 :
    gridThreeSlice 831 831 256 ≤ 18247788351 := by
  have h := gridThreeSlice_le_base 831 831 256
  rw [gridThree_base_slice_1447] at h
  exact h

theorem gridThree_base_slice_1448 :
    gridThreeBaseSlice 831 1087 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1448 :
    gridThreeSlice 831 1087 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 831 1087 256
  rw [gridThree_base_slice_1448] at h
  exact h

theorem gridThree_base_slice_1449 :
    gridThreeBaseSlice 831 1343 256 = 47224114234 := by
  decide +kernel

theorem gridThree_slice_upper_1449 :
    gridThreeSlice 831 1343 256 ≤ 47224114234 := by
  have h := gridThreeSlice_le_base 831 1343 256
  rw [gridThree_base_slice_1449] at h
  exact h

theorem gridThree_base_slice_1450 :
    gridThreeBaseSlice 831 1599 256 = 12593409870 := by
  decide +kernel

theorem gridThree_slice_upper_1450 :
    gridThreeSlice 831 1599 256 ≤ 12593409870 := by
  have h := gridThreeSlice_le_base 831 1599 256
  rw [gridThree_base_slice_1450] at h
  exact h

theorem gridThree_base_slice_1451 :
    gridThreeBaseSlice 832 832 256 = 17953730125 := by
  decide +kernel

theorem gridThree_slice_upper_1451 :
    gridThreeSlice 832 832 256 ≤ 17953730125 := by
  have h := gridThreeSlice_le_base 832 832 256
  rw [gridThree_base_slice_1451] at h
  exact h

theorem gridThree_base_slice_1452 :
    gridThreeBaseSlice 832 1088 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1452 :
    gridThreeSlice 832 1088 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 832 1088 256
  rw [gridThree_base_slice_1452] at h
  exact h

theorem gridThree_base_slice_1453 :
    gridThreeBaseSlice 832 1344 256 = 47938683623 := by
  decide +kernel

theorem gridThree_slice_upper_1453 :
    gridThreeSlice 832 1344 256 ≤ 47938683623 := by
  have h := gridThreeSlice_le_base 832 1344 256
  rw [gridThree_base_slice_1453] at h
  exact h

theorem gridThree_base_slice_1454 :
    gridThreeBaseSlice 832 1600 256 = 11845729836 := by
  decide +kernel

theorem gridThree_slice_upper_1454 :
    gridThreeSlice 832 1600 256 ≤ 11845729836 := by
  have h := gridThreeSlice_le_base 832 1600 256
  rw [gridThree_base_slice_1454] at h
  exact h

theorem gridThree_base_slice_1455 :
    gridThreeBaseSlice 833 833 256 = 17660182681 := by
  decide +kernel

theorem gridThree_slice_upper_1455 :
    gridThreeSlice 833 833 256 ≤ 17660182681 := by
  have h := gridThreeSlice_le_base 833 833 256
  rw [gridThree_base_slice_1455] at h
  exact h

theorem gridThree_base_slice_1456 :
    gridThreeBaseSlice 833 1089 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1456 :
    gridThreeSlice 833 1089 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 833 1089 256
  rw [gridThree_base_slice_1456] at h
  exact h

theorem gridThree_base_slice_1457 :
    gridThreeBaseSlice 833 1345 256 = 48652467875 := by
  decide +kernel

theorem gridThree_slice_upper_1457 :
    gridThreeSlice 833 1345 256 ≤ 48652467875 := by
  have h := gridThreeSlice_le_base 833 1345 256
  rw [gridThree_base_slice_1457] at h
  exact h

theorem gridThree_base_slice_1458 :
    gridThreeBaseSlice 833 1601 256 = 11468427242 := by
  decide +kernel

theorem gridThree_slice_upper_1458 :
    gridThreeSlice 833 1601 256 ≤ 11468427242 := by
  have h := gridThreeSlice_le_base 833 1601 256
  rw [gridThree_base_slice_1458] at h
  exact h

theorem gridThree_base_slice_1459 :
    gridThreeBaseSlice 834 834 256 = 17367143396 := by
  decide +kernel

theorem gridThree_slice_upper_1459 :
    gridThreeSlice 834 834 256 ≤ 17367143396 := by
  have h := gridThreeSlice_le_base 834 834 256
  rw [gridThree_base_slice_1459] at h
  exact h

theorem gridThree_base_slice_1460 :
    gridThreeBaseSlice 834 1090 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1460 :
    gridThreeSlice 834 1090 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 834 1090 256
  rw [gridThree_base_slice_1460] at h
  exact h

theorem gridThree_base_slice_1461 :
    gridThreeBaseSlice 834 1346 256 = 49365472084 := by
  decide +kernel

theorem gridThree_slice_upper_1461 :
    gridThreeSlice 834 1346 256 ≤ 49365472084 := by
  have h := gridThreeSlice_le_base 834 1346 256
  rw [gridThree_base_slice_1461] at h
  exact h

theorem gridThree_base_slice_1462 :
    gridThreeBaseSlice 834 1602 256 = 10722354666 := by
  decide +kernel

theorem gridThree_slice_upper_1462 :
    gridThreeSlice 834 1602 256 ≤ 10722354666 := by
  have h := gridThreeSlice_le_base 834 1602 256
  rw [gridThree_base_slice_1462] at h
  exact h

theorem gridThree_base_slice_1463 :
    gridThreeBaseSlice 835 835 256 = 17074609627 := by
  decide +kernel

theorem gridThree_slice_upper_1463 :
    gridThreeSlice 835 835 256 ≤ 17074609627 := by
  have h := gridThreeSlice_le_base 835 835 256
  rw [gridThree_base_slice_1463] at h
  exact h

theorem gridThree_base_slice_1464 :
    gridThreeBaseSlice 835 1091 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1464 :
    gridThreeSlice 835 1091 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 835 1091 256
  rw [gridThree_base_slice_1464] at h
  exact h

theorem gridThree_base_slice_1465 :
    gridThreeBaseSlice 835 1347 256 = 50077701284 := by
  decide +kernel

theorem gridThree_slice_upper_1465 :
    gridThreeSlice 835 1347 256 ≤ 50077701284 := by
  have h := gridThreeSlice_le_base 835 1347 256
  rw [gridThree_base_slice_1465] at h
  exact h

theorem gridThree_base_slice_1466 :
    gridThreeBaseSlice 835 1603 256 = 10346216782 := by
  decide +kernel

theorem gridThree_slice_upper_1466 :
    gridThreeSlice 835 1603 256 ≤ 10346216782 := by
  have h := gridThreeSlice_le_base 835 1603 256
  rw [gridThree_base_slice_1466] at h
  exact h

theorem gridThree_base_slice_1467 :
    gridThreeBaseSlice 836 836 256 = 16782578778 := by
  decide +kernel

theorem gridThree_slice_upper_1467 :
    gridThreeSlice 836 836 256 ≤ 16782578778 := by
  have h := gridThreeSlice_le_base 836 836 256
  rw [gridThree_base_slice_1467] at h
  exact h

theorem gridThree_base_slice_1468 :
    gridThreeBaseSlice 836 1092 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1468 :
    gridThreeSlice 836 1092 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 836 1092 256
  rw [gridThree_base_slice_1468] at h
  exact h

theorem gridThree_base_slice_1469 :
    gridThreeBaseSlice 836 1348 256 = 50789160503 := by
  decide +kernel

theorem gridThree_slice_upper_1469 :
    gridThreeSlice 836 1348 256 ≤ 50789160503 := by
  have h := gridThreeSlice_le_base 836 1348 256
  rw [gridThree_base_slice_1469] at h
  exact h

theorem gridThree_base_slice_1470 :
    gridThreeBaseSlice 836 1604 256 = 9601733053 := by
  decide +kernel

theorem gridThree_slice_upper_1470 :
    gridThreeSlice 836 1604 256 ≤ 9601733053 := by
  have h := gridThreeSlice_le_base 836 1604 256
  rw [gridThree_base_slice_1470] at h
  exact h

theorem gridThree_base_slice_1471 :
    gridThreeBaseSlice 837 837 256 = 16491048236 := by
  decide +kernel

theorem gridThree_slice_upper_1471 :
    gridThreeSlice 837 837 256 ≤ 16491048236 := by
  have h := gridThreeSlice_le_base 837 837 256
  rw [gridThree_base_slice_1471] at h
  exact h

theorem gridThree_base_slice_1472 :
    gridThreeBaseSlice 837 1093 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1472 :
    gridThreeSlice 837 1093 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 837 1093 256
  rw [gridThree_base_slice_1472] at h
  exact h

theorem gridThree_base_slice_1473 :
    gridThreeBaseSlice 837 1349 256 = 51499854772 := by
  decide +kernel

theorem gridThree_slice_upper_1473 :
    gridThreeSlice 837 1349 256 ≤ 51499854772 := by
  have h := gridThreeSlice_le_base 837 1349 256
  rw [gridThree_base_slice_1473] at h
  exact h

theorem gridThree_base_slice_1474 :
    gridThreeBaseSlice 837 1605 256 = 9226744215 := by
  decide +kernel

theorem gridThree_slice_upper_1474 :
    gridThreeSlice 837 1605 256 ≤ 9226744215 := by
  have h := gridThreeSlice_le_base 837 1605 256
  rw [gridThree_base_slice_1474] at h
  exact h

theorem gridThree_base_slice_1475 :
    gridThreeBaseSlice 838 838 256 = 16200015420 := by
  decide +kernel

theorem gridThree_slice_upper_1475 :
    gridThreeSlice 838 838 256 ≤ 16200015420 := by
  have h := gridThreeSlice_le_base 838 838 256
  rw [gridThree_base_slice_1475] at h
  exact h

theorem gridThree_base_slice_1476 :
    gridThreeBaseSlice 838 1094 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1476 :
    gridThreeSlice 838 1094 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 838 1094 256
  rw [gridThree_base_slice_1476] at h
  exact h

theorem gridThree_base_slice_1477 :
    gridThreeBaseSlice 838 1350 256 = 52209789081 := by
  decide +kernel

theorem gridThree_slice_upper_1477 :
    gridThreeSlice 838 1350 256 ≤ 52209789081 := by
  have h := gridThreeSlice_le_base 838 1350 256
  rw [gridThree_base_slice_1477] at h
  exact h

theorem gridThree_base_slice_1478 :
    gridThreeBaseSlice 838 1606 256 = 8483830827 := by
  decide +kernel

theorem gridThree_slice_upper_1478 :
    gridThreeSlice 838 1606 256 ≤ 8483830827 := by
  have h := gridThreeSlice_le_base 838 1606 256
  rw [gridThree_base_slice_1478] at h
  exact h

theorem gridThree_base_slice_1479 :
    gridThreeBaseSlice 839 839 256 = 15909477739 := by
  decide +kernel

theorem gridThree_slice_upper_1479 :
    gridThreeSlice 839 839 256 ≤ 15909477739 := by
  have h := gridThreeSlice_le_base 839 839 256
  rw [gridThree_base_slice_1479] at h
  exact h

theorem gridThree_base_slice_1480 :
    gridThreeBaseSlice 839 1095 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1480 :
    gridThreeSlice 839 1095 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 839 1095 256
  rw [gridThree_base_slice_1480] at h
  exact h

theorem gridThree_base_slice_1481 :
    gridThreeBaseSlice 839 1351 256 = 52918968405 := by
  decide +kernel

theorem gridThree_slice_upper_1481 :
    gridThreeSlice 839 1351 256 ≤ 52918968405 := by
  have h := gridThreeSlice_le_base 839 1351 256
  rw [gridThree_base_slice_1481] at h
  exact h

theorem gridThree_base_slice_1482 :
    gridThreeBaseSlice 839 1607 256 = 8109975491 := by
  decide +kernel

theorem gridThree_slice_upper_1482 :
    gridThreeSlice 839 1607 256 ≤ 8109975491 := by
  have h := gridThreeSlice_le_base 839 1607 256
  rw [gridThree_base_slice_1482] at h
  exact h

theorem gridThree_base_slice_1483 :
    gridThreeBaseSlice 840 840 256 = 15619432645 := by
  decide +kernel

theorem gridThree_slice_upper_1483 :
    gridThreeSlice 840 840 256 ≤ 15619432645 := by
  have h := gridThreeSlice_le_base 840 840 256
  rw [gridThree_base_slice_1483] at h
  exact h

theorem gridThree_base_slice_1484 :
    gridThreeBaseSlice 840 1096 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1484 :
    gridThreeSlice 840 1096 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 840 1096 256
  rw [gridThree_base_slice_1484] at h
  exact h

theorem gridThree_base_slice_1485 :
    gridThreeBaseSlice 840 1352 256 = 53627397715 := by
  decide +kernel

theorem gridThree_slice_upper_1485 :
    gridThreeSlice 840 1352 256 ≤ 53627397715 := by
  have h := gridThreeSlice_le_base 840 1352 256
  rw [gridThree_base_slice_1485] at h
  exact h

theorem gridThree_base_slice_1486 :
    gridThreeBaseSlice 840 1608 256 = 7368614069 := by
  decide +kernel

theorem gridThree_slice_upper_1486 :
    gridThreeSlice 840 1608 256 ≤ 7368614069 := by
  have h := gridThreeSlice_le_base 840 1608 256
  rw [gridThree_base_slice_1486] at h
  exact h

theorem gridThree_base_slice_1487 :
    gridThreeBaseSlice 841 841 256 = 15329877583 := by
  decide +kernel

theorem gridThree_slice_upper_1487 :
    gridThreeSlice 841 841 256 ≤ 15329877583 := by
  have h := gridThreeSlice_le_base 841 841 256
  rw [gridThree_base_slice_1487] at h
  exact h

theorem gridThree_base_slice_1488 :
    gridThreeBaseSlice 841 1097 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1488 :
    gridThreeSlice 841 1097 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 841 1097 256
  rw [gridThree_base_slice_1488] at h
  exact h

theorem gridThree_base_slice_1489 :
    gridThreeBaseSlice 841 1353 256 = 54335081963 := by
  decide +kernel

theorem gridThree_slice_upper_1489 :
    gridThreeSlice 841 1353 256 ≤ 54335081963 := by
  have h := gridThreeSlice_le_base 841 1353 256
  rw [gridThree_base_slice_1489] at h
  exact h

theorem gridThree_base_slice_1490 :
    gridThreeBaseSlice 841 1609 256 = 6995876788 := by
  decide +kernel

theorem gridThree_slice_upper_1490 :
    gridThreeSlice 841 1609 256 ≤ 6995876788 := by
  have h := gridThreeSlice_le_base 841 1609 256
  rw [gridThree_base_slice_1490] at h
  exact h

theorem gridThree_base_slice_1491 :
    gridThreeBaseSlice 842 842 256 = 15040809993 := by
  decide +kernel

theorem gridThree_slice_upper_1491 :
    gridThreeSlice 842 842 256 ≤ 15040809993 := by
  have h := gridThreeSlice_le_base 842 842 256
  rw [gridThree_base_slice_1491] at h
  exact h

theorem gridThree_base_slice_1492 :
    gridThreeBaseSlice 842 1098 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1492 :
    gridThreeSlice 842 1098 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 842 1098 256
  rw [gridThree_base_slice_1492] at h
  exact h

theorem gridThree_base_slice_1493 :
    gridThreeBaseSlice 842 1354 256 = 55042026060 := by
  decide +kernel

theorem gridThree_slice_upper_1493 :
    gridThreeSlice 842 1354 256 ≤ 55042026060 := by
  have h := gridThreeSlice_le_base 842 1354 256
  rw [gridThree_base_slice_1493] at h
  exact h

theorem gridThree_base_slice_1494 :
    gridThreeBaseSlice 842 1610 256 = 6256049083 := by
  decide +kernel

theorem gridThree_slice_upper_1494 :
    gridThreeSlice 842 1610 256 ≤ 6256049083 := by
  have h := gridThreeSlice_le_base 842 1610 256
  rw [gridThree_base_slice_1494] at h
  exact h

theorem gridThree_base_slice_1495 :
    gridThreeBaseSlice 843 843 256 = 14752227357 := by
  decide +kernel

theorem gridThree_slice_upper_1495 :
    gridThreeSlice 843 843 256 ≤ 14752227357 := by
  have h := gridThreeSlice_le_base 843 843 256
  rw [gridThree_base_slice_1495] at h
  exact h

theorem gridThree_base_slice_1496 :
    gridThreeBaseSlice 843 1099 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1496 :
    gridThreeSlice 843 1099 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 843 1099 256
  rw [gridThree_base_slice_1496] at h
  exact h

theorem gridThree_base_slice_1497 :
    gridThreeBaseSlice 843 1355 256 = 55748234939 := by
  decide +kernel

theorem gridThree_slice_upper_1497 :
    gridThreeSlice 843 1355 256 ≤ 55748234939 := by
  have h := gridThreeSlice_le_base 843 1355 256
  rw [gridThree_base_slice_1497] at h
  exact h

theorem gridThree_base_slice_1498 :
    gridThreeBaseSlice 843 1611 256 = 5884414520 := by
  decide +kernel

theorem gridThree_slice_upper_1498 :
    gridThreeSlice 843 1611 256 ≤ 5884414520 := by
  have h := gridThreeSlice_le_base 843 1611 256
  rw [gridThree_base_slice_1498] at h
  exact h

theorem gridThree_base_slice_1499 :
    gridThreeBaseSlice 844 844 256 = 14464127143 := by
  decide +kernel

theorem gridThree_slice_upper_1499 :
    gridThreeSlice 844 844 256 ≤ 14464127143 := by
  have h := gridThreeSlice_le_base 844 844 256
  rw [gridThree_base_slice_1499] at h
  exact h

theorem gridThree_base_slice_1500 :
    gridThreeBaseSlice 844 1100 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1500 :
    gridThreeSlice 844 1100 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 844 1100 256
  rw [gridThree_base_slice_1500] at h
  exact h

theorem gridThree_base_slice_1501 :
    gridThreeBaseSlice 844 1356 256 = 56453713489 := by
  decide +kernel

theorem gridThree_slice_upper_1501 :
    gridThreeSlice 844 1356 256 ≤ 56453713489 := by
  have h := gridThreeSlice_le_base 844 1356 256
  rw [gridThree_base_slice_1501] at h
  exact h

theorem gridThree_base_slice_1502 :
    gridThreeBaseSlice 844 1612 256 = 5146102407 := by
  decide +kernel

theorem gridThree_slice_upper_1502 :
    gridThreeSlice 844 1612 256 ≤ 5146102407 := by
  have h := gridThreeSlice_le_base 844 1612 256
  rw [gridThree_base_slice_1502] at h
  exact h

theorem gridThree_base_slice_1503 :
    gridThreeBaseSlice 845 845 256 = 14176506856 := by
  decide +kernel

theorem gridThree_slice_upper_1503 :
    gridThreeSlice 845 845 256 ≤ 14176506856 := by
  have h := gridThreeSlice_le_base 845 845 256
  rw [gridThree_base_slice_1503] at h
  exact h

theorem gridThree_base_slice_1504 :
    gridThreeBaseSlice 845 1101 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1504 :
    gridThreeSlice 845 1101 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 845 1101 256
  rw [gridThree_base_slice_1504] at h
  exact h

theorem gridThree_base_slice_1505 :
    gridThreeBaseSlice 845 1357 256 = 57158466587 := by
  decide +kernel

theorem gridThree_slice_upper_1505 :
    gridThreeSlice 845 1357 256 ≤ 57158466587 := by
  have h := gridThreeSlice_le_base 845 1357 256
  rw [gridThree_base_slice_1505] at h
  exact h

theorem gridThree_base_slice_1506 :
    gridThreeBaseSlice 845 1613 256 = 4775555318 := by
  decide +kernel

theorem gridThree_slice_upper_1506 :
    gridThreeSlice 845 1613 256 ≤ 4775555318 := by
  have h := gridThreeSlice_le_base 845 1613 256
  rw [gridThree_base_slice_1506] at h
  exact h

theorem gridThree_base_slice_1507 :
    gridThreeBaseSlice 846 846 256 = 13889363988 := by
  decide +kernel

theorem gridThree_slice_upper_1507 :
    gridThreeSlice 846 846 256 ≤ 13889363988 := by
  have h := gridThreeSlice_le_base 846 846 256
  rw [gridThree_base_slice_1507] at h
  exact h

theorem gridThree_base_slice_1508 :
    gridThreeBaseSlice 846 1102 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1508 :
    gridThreeSlice 846 1102 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 846 1102 256
  rw [gridThree_base_slice_1508] at h
  exact h

theorem gridThree_base_slice_1509 :
    gridThreeBaseSlice 846 1358 256 = 57862499110 := by
  decide +kernel

theorem gridThree_slice_upper_1509 :
    gridThreeSlice 846 1358 256 ≤ 57862499110 := by
  have h := gridThreeSlice_le_base 846 1358 256
  rw [gridThree_base_slice_1509] at h
  exact h

theorem gridThree_base_slice_1510 :
    gridThreeBaseSlice 846 1614 256 = 4038740784 := by
  decide +kernel

theorem gridThree_slice_upper_1510 :
    gridThreeSlice 846 1614 256 ≤ 4038740784 := by
  have h := gridThreeSlice_le_base 846 1614 256
  rw [gridThree_base_slice_1510] at h
  exact h

theorem gridThree_base_slice_1511 :
    gridThreeBaseSlice 847 847 256 = 13602696056 := by
  decide +kernel

theorem gridThree_slice_upper_1511 :
    gridThreeSlice 847 847 256 ≤ 13602696056 := by
  have h := gridThreeSlice_le_base 847 847 256
  rw [gridThree_base_slice_1511] at h
  exact h

theorem gridThree_base_slice_1512 :
    gridThreeBaseSlice 847 1103 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1512 :
    gridThreeSlice 847 1103 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 847 1103 256
  rw [gridThree_base_slice_1512] at h
  exact h

theorem gridThree_base_slice_1513 :
    gridThreeBaseSlice 847 1359 256 = 58565815897 := by
  decide +kernel

theorem gridThree_slice_upper_1513 :
    gridThreeSlice 847 1359 256 ≤ 58565815897 := by
  have h := gridThreeSlice_le_base 847 1359 256
  rw [gridThree_base_slice_1513] at h
  exact h

theorem gridThree_base_slice_1514 :
    gridThreeBaseSlice 847 1615 256 = 3669266036 := by
  decide +kernel

theorem gridThree_slice_upper_1514 :
    gridThreeSlice 847 1615 256 ≤ 3669266036 := by
  have h := gridThreeSlice_le_base 847 1615 256
  rw [gridThree_base_slice_1514] at h
  exact h

theorem gridThree_base_slice_1515 :
    gridThreeBaseSlice 848 848 256 = 13316500572 := by
  decide +kernel

theorem gridThree_slice_upper_1515 :
    gridThreeSlice 848 848 256 ≤ 13316500572 := by
  have h := gridThreeSlice_le_base 848 848 256
  rw [gridThree_base_slice_1515] at h
  exact h

theorem gridThree_base_slice_1516 :
    gridThreeBaseSlice 848 1104 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1516 :
    gridThreeSlice 848 1104 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 848 1104 256
  rw [gridThree_base_slice_1516] at h
  exact h

theorem gridThree_base_slice_1517 :
    gridThreeBaseSlice 848 1360 256 = 59268421778 := by
  decide +kernel

theorem gridThree_slice_upper_1517 :
    gridThreeSlice 848 1360 256 ≤ 59268421778 := by
  have h := gridThreeSlice_le_base 848 1360 256
  rw [gridThree_base_slice_1517] at h
  exact h

theorem gridThree_base_slice_1518 :
    gridThreeBaseSlice 848 1616 256 = 2933931194 := by
  decide +kernel

theorem gridThree_slice_upper_1518 :
    gridThreeSlice 848 1616 256 ≤ 2933931194 := by
  have h := gridThreeSlice_le_base 848 1616 256
  rw [gridThree_base_slice_1518] at h
  exact h

theorem gridThree_base_slice_1519 :
    gridThreeBaseSlice 849 849 256 = 13030775080 := by
  decide +kernel

theorem gridThree_slice_upper_1519 :
    gridThreeSlice 849 849 256 ≤ 13030775080 := by
  have h := gridThreeSlice_le_base 849 849 256
  rw [gridThree_base_slice_1519] at h
  exact h

theorem gridThree_base_slice_1520 :
    gridThreeBaseSlice 849 1105 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1520 :
    gridThreeSlice 849 1105 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 849 1105 256
  rw [gridThree_base_slice_1520] at h
  exact h

theorem gridThree_base_slice_1521 :
    gridThreeBaseSlice 849 1361 256 = 59970321582 := by
  decide +kernel

theorem gridThree_slice_upper_1521 :
    gridThreeSlice 849 1361 256 ≤ 59970321582 := by
  have h := gridThreeSlice_le_base 849 1361 256
  rw [gridThree_base_slice_1521] at h
  exact h

theorem gridThree_base_slice_1522 :
    gridThreeBaseSlice 849 1617 256 = 2565513745 := by
  decide +kernel

theorem gridThree_slice_upper_1522 :
    gridThreeSlice 849 1617 256 ≤ 2565513745 := by
  have h := gridThreeSlice_le_base 849 1617 256
  rw [gridThree_base_slice_1522] at h
  exact h

theorem gridThree_base_slice_1523 :
    gridThreeBaseSlice 850 850 256 = 12745517126 := by
  decide +kernel

theorem gridThree_slice_upper_1523 :
    gridThreeSlice 850 850 256 ≤ 12745517126 := by
  have h := gridThreeSlice_le_base 850 850 256
  rw [gridThree_base_slice_1523] at h
  exact h

theorem gridThree_base_slice_1524 :
    gridThreeBaseSlice 850 1106 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1524 :
    gridThreeSlice 850 1106 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 850 1106 256
  rw [gridThree_base_slice_1524] at h
  exact h

theorem gridThree_base_slice_1525 :
    gridThreeBaseSlice 850 1362 256 = 60671520094 := by
  decide +kernel

theorem gridThree_slice_upper_1525 :
    gridThreeSlice 850 1362 256 ≤ 60671520094 := by
  have h := gridThreeSlice_le_base 850 1362 256
  rw [gridThree_base_slice_1525] at h
  exact h

theorem gridThree_base_slice_1526 :
    gridThreeBaseSlice 850 1618 256 = 1831640819 := by
  decide +kernel

theorem gridThree_slice_upper_1526 :
    gridThreeSlice 850 1618 256 ≤ 1831640819 := by
  have h := gridThreeSlice_le_base 850 1618 256
  rw [gridThree_base_slice_1526] at h
  exact h

theorem gridThree_base_slice_1527 :
    gridThreeBaseSlice 851 851 256 = 12460724258 := by
  decide +kernel

theorem gridThree_slice_upper_1527 :
    gridThreeSlice 851 851 256 ≤ 12460724258 := by
  have h := gridThreeSlice_le_base 851 851 256
  rw [gridThree_base_slice_1527] at h
  exact h

theorem gridThree_base_slice_1528 :
    gridThreeBaseSlice 851 1107 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1528 :
    gridThreeSlice 851 1107 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 851 1107 256
  rw [gridThree_base_slice_1528] at h
  exact h

theorem gridThree_base_slice_1529 :
    gridThreeBaseSlice 851 1363 256 = 61372022123 := by
  decide +kernel

theorem gridThree_slice_upper_1529 :
    gridThreeSlice 851 1363 256 ≤ 61372022123 := by
  have h := gridThreeSlice_le_base 851 1363 256
  rw [gridThree_base_slice_1529] at h
  exact h

theorem gridThree_base_slice_1530 :
    gridThreeBaseSlice 851 1619 256 = 1464265729 := by
  decide +kernel

theorem gridThree_slice_upper_1530 :
    gridThreeSlice 851 1619 256 ≤ 1464265729 := by
  have h := gridThreeSlice_le_base 851 1619 256
  rw [gridThree_base_slice_1530] at h
  exact h

theorem gridThree_base_slice_1531 :
    gridThreeBaseSlice 852 852 256 = 12176394049 := by
  decide +kernel

theorem gridThree_slice_upper_1531 :
    gridThreeSlice 852 852 256 ≤ 12176394049 := by
  have h := gridThreeSlice_le_base 852 852 256
  rw [gridThree_base_slice_1531] at h
  exact h

theorem gridThree_base_slice_1532 :
    gridThreeBaseSlice 852 1108 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1532 :
    gridThreeSlice 852 1108 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 852 1108 256
  rw [gridThree_base_slice_1532] at h
  exact h

theorem gridThree_base_slice_1533 :
    gridThreeBaseSlice 852 1364 256 = 62071832415 := by
  decide +kernel

theorem gridThree_slice_upper_1533 :
    gridThreeSlice 852 1364 256 ≤ 62071832415 := by
  have h := gridThreeSlice_le_base 852 1364 256
  rw [gridThree_base_slice_1533] at h
  exact h

theorem gridThree_base_slice_1534 :
    gridThreeBaseSlice 852 1620 256 = 731837059 := by
  decide +kernel

theorem gridThree_slice_upper_1534 :
    gridThreeSlice 852 1620 256 ≤ 731837059 := by
  have h := gridThreeSlice_le_base 852 1620 256
  rw [gridThree_base_slice_1534] at h
  exact h

theorem gridThree_base_slice_1535 :
    gridThreeBaseSlice 853 853 256 = 11892524064 := by
  decide +kernel

theorem gridThree_slice_upper_1535 :
    gridThreeSlice 853 853 256 ≤ 11892524064 := by
  have h := gridThreeSlice_le_base 853 853 256
  rw [gridThree_base_slice_1535] at h
  exact h

end GoldbachChowla.Certificate
