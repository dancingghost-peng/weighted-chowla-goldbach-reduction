import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_2048 :
    gridThreeBaseSlice 1023 1535 256 = 679052442 := by
  decide +kernel

theorem gridThree_slice_upper_2048 :
    gridThreeSlice 1023 1535 256 ≤ 679052442 := by
  have h := gridThreeSlice_le_base 1023 1535 256
  rw [gridThree_base_slice_2048] at h
  exact h

theorem gridThree_base_slice_2049 :
    gridThreeBaseSlice 1024 1024 256 = 349239902 := by
  decide +kernel

theorem gridThree_slice_upper_2049 :
    gridThreeSlice 1024 1024 256 ≤ 349239902 := by
  have h := gridThreeSlice_le_base 1024 1024 256
  rw [gridThree_base_slice_2049] at h
  exact h

theorem gridThree_base_slice_2050 :
    gridThreeBaseSlice 1024 1280 256 = 87733416983 := by
  decide +kernel

theorem gridThree_slice_upper_2050 :
    gridThreeSlice 1024 1280 256 ≤ 87733416983 := by
  have h := gridThreeSlice_le_base 1024 1280 256
  rw [gridThree_base_slice_2050] at h
  exact h

theorem gridThree_base_slice_2051 :
    gridThreeBaseSlice 1025 1025 256 = 1047282627 := by
  decide +kernel

theorem gridThree_slice_upper_2051 :
    gridThreeSlice 1025 1025 256 ≤ 1047282627 := by
  have h := gridThreeSlice_le_base 1025 1025 256
  rw [gridThree_base_slice_2051] at h
  exact h

theorem gridThree_base_slice_2052 :
    gridThreeBaseSlice 1025 1281 256 = 87351424013 := by
  decide +kernel

theorem gridThree_slice_upper_2052 :
    gridThreeSlice 1025 1281 256 ≤ 87351424013 := by
  have h := gridThreeSlice_le_base 1025 1281 256
  rw [gridThree_base_slice_2052] at h
  exact h

theorem gridThree_base_slice_2053 :
    gridThreeBaseSlice 1026 1026 256 = 1744745654 := by
  decide +kernel

theorem gridThree_slice_upper_2053 :
    gridThreeSlice 1026 1026 256 ≤ 1744745654 := by
  have h := gridThreeSlice_le_base 1026 1026 256
  rw [gridThree_base_slice_2053] at h
  exact h

theorem gridThree_base_slice_2054 :
    gridThreeBaseSlice 1026 1282 256 = 86631062153 := by
  decide +kernel

theorem gridThree_slice_upper_2054 :
    gridThreeSlice 1026 1282 256 ≤ 86631062153 := by
  have h := gridThreeSlice_le_base 1026 1282 256
  rw [gridThree_base_slice_2054] at h
  exact h

theorem gridThree_base_slice_2055 :
    gridThreeBaseSlice 1027 1027 256 = 2441632670 := by
  decide +kernel

theorem gridThree_slice_upper_2055 :
    gridThreeSlice 1027 1027 256 ≤ 2441632670 := by
  have h := gridThreeSlice_le_base 1027 1027 256
  rw [gridThree_base_slice_2055] at h
  exact h

theorem gridThree_base_slice_2056 :
    gridThreeBaseSlice 1027 1283 256 = 86250166294 := by
  decide +kernel

theorem gridThree_slice_upper_2056 :
    gridThreeSlice 1027 1283 256 ≤ 86250166294 := by
  have h := gridThreeSlice_le_base 1027 1283 256
  rw [gridThree_base_slice_2056] at h
  exact h

theorem gridThree_base_slice_2057 :
    gridThreeBaseSlice 1028 1028 256 = 3137947345 := by
  decide +kernel

theorem gridThree_slice_upper_2057 :
    gridThreeSlice 1028 1028 256 ≤ 3137947345 := by
  have h := gridThreeSlice_le_base 1028 1028 256
  rw [gridThree_base_slice_2057] at h
  exact h

theorem gridThree_base_slice_2058 :
    gridThreeBaseSlice 1028 1284 256 = 85531114181 := by
  decide +kernel

theorem gridThree_slice_upper_2058 :
    gridThreeSlice 1028 1284 256 ≤ 85531114181 := by
  have h := gridThreeSlice_le_base 1028 1284 256
  rw [gridThree_base_slice_2058] at h
  exact h

theorem gridThree_base_slice_2059 :
    gridThreeBaseSlice 1029 1029 256 = 3833693344 := by
  decide +kernel

theorem gridThree_slice_upper_2059 :
    gridThreeSlice 1029 1029 256 ≤ 3833693344 := by
  have h := gridThreeSlice_le_base 1029 1029 256
  rw [gridThree_base_slice_2059] at h
  exact h

theorem gridThree_base_slice_2060 :
    gridThreeBaseSlice 1029 1285 256 = 85151303508 := by
  decide +kernel

theorem gridThree_slice_upper_2060 :
    gridThreeSlice 1029 1285 256 ≤ 85151303508 := by
  have h := gridThreeSlice_le_base 1029 1285 256
  rw [gridThree_base_slice_2060] at h
  exact h

theorem gridThree_base_slice_2061 :
    gridThreeBaseSlice 1030 1030 256 = 4528874322 := by
  decide +kernel

theorem gridThree_slice_upper_2061 :
    gridThreeSlice 1030 1030 256 ≤ 4528874322 := by
  have h := gridThreeSlice_le_base 1030 1030 256
  rw [gridThree_base_slice_2061] at h
  exact h

theorem gridThree_base_slice_2062 :
    gridThreeBaseSlice 1030 1286 256 = 84433547552 := by
  decide +kernel

theorem gridThree_slice_upper_2062 :
    gridThreeSlice 1030 1286 256 ≤ 84433547552 := by
  have h := gridThreeSlice_le_base 1030 1286 256
  rw [gridThree_base_slice_2062] at h
  exact h

theorem gridThree_base_slice_2063 :
    gridThreeBaseSlice 1031 1031 256 = 5223493920 := by
  decide +kernel

theorem gridThree_slice_upper_2063 :
    gridThreeSlice 1031 1031 256 ≤ 5223493920 := by
  have h := gridThreeSlice_le_base 1031 1031 256
  rw [gridThree_base_slice_2063] at h
  exact h

theorem gridThree_base_slice_2064 :
    gridThreeBaseSlice 1031 1287 256 = 84054810219 := by
  decide +kernel

theorem gridThree_slice_upper_2064 :
    gridThreeSlice 1031 1287 256 ≤ 84054810219 := by
  have h := gridThreeSlice_le_base 1031 1287 256
  rw [gridThree_base_slice_2064] at h
  exact h

theorem gridThree_base_slice_2065 :
    gridThreeBaseSlice 1032 1032 256 = 5917555782 := by
  decide +kernel

theorem gridThree_slice_upper_2065 :
    gridThreeSlice 1032 1032 256 ≤ 5917555782 := by
  have h := gridThreeSlice_le_base 1032 1032 256
  rw [gridThree_base_slice_2065] at h
  exact h

theorem gridThree_base_slice_2066 :
    gridThreeBaseSlice 1032 1288 256 = 83338336879 := by
  decide +kernel

theorem gridThree_slice_upper_2066 :
    gridThreeSlice 1032 1288 256 ≤ 83338336879 := by
  have h := gridThreeSlice_le_base 1032 1288 256
  rw [gridThree_base_slice_2066] at h
  exact h

theorem gridThree_base_slice_2067 :
    gridThreeBaseSlice 1033 1033 256 = 6611063532 := by
  decide +kernel

theorem gridThree_slice_upper_2067 :
    gridThreeSlice 1033 1033 256 ≤ 6611063532 := by
  have h := gridThreeSlice_le_base 1033 1033 256
  rw [gridThree_base_slice_2067] at h
  exact h

theorem gridThree_base_slice_2068 :
    gridThreeBaseSlice 1033 1289 256 = 82960661091 := by
  decide +kernel

theorem gridThree_slice_upper_2068 :
    gridThreeSlice 1033 1289 256 ≤ 82960661091 := by
  have h := gridThreeSlice_le_base 1033 1289 256
  rw [gridThree_base_slice_2068] at h
  exact h

theorem gridThree_base_slice_2069 :
    gridThreeBaseSlice 1034 1034 256 = 7304020789 := by
  decide +kernel

theorem gridThree_slice_upper_2069 :
    gridThreeSlice 1034 1034 256 ≤ 7304020789 := by
  have h := gridThreeSlice_le_base 1034 1034 256
  rw [gridThree_base_slice_2069] at h
  exact h

theorem gridThree_base_slice_2070 :
    gridThreeBaseSlice 1034 1290 256 = 82245456919 := by
  decide +kernel

theorem gridThree_slice_upper_2070 :
    gridThreeSlice 1034 1290 256 ≤ 82245456919 := by
  have h := gridThreeSlice_le_base 1034 1290 256
  rw [gridThree_base_slice_2070] at h
  exact h

theorem gridThree_base_slice_2071 :
    gridThreeBaseSlice 1035 1035 256 = 7996431161 := by
  decide +kernel

theorem gridThree_slice_upper_2071 :
    gridThreeSlice 1035 1035 256 ≤ 7996431161 := by
  have h := gridThreeSlice_le_base 1035 1035 256
  rw [gridThree_base_slice_2071] at h
  exact h

theorem gridThree_base_slice_2072 :
    gridThreeBaseSlice 1035 1291 256 = 81868830967 := by
  decide +kernel

theorem gridThree_slice_upper_2072 :
    gridThreeSlice 1035 1291 256 ≤ 81868830967 := by
  have h := gridThreeSlice_le_base 1035 1291 256
  rw [gridThree_base_slice_2072] at h
  exact h

theorem gridThree_base_slice_2073 :
    gridThreeBaseSlice 1036 1036 256 = 8688298257 := by
  decide +kernel

theorem gridThree_slice_upper_2073 :
    gridThreeSlice 1036 1036 256 ≤ 8688298257 := by
  have h := gridThreeSlice_le_base 1036 1036 256
  rw [gridThree_base_slice_2073] at h
  exact h

theorem gridThree_base_slice_2074 :
    gridThreeBaseSlice 1036 1292 256 = 81154882595 := by
  decide +kernel

theorem gridThree_slice_upper_2074 :
    gridThreeSlice 1036 1292 256 ≤ 81154882595 := by
  have h := gridThreeSlice_le_base 1036 1292 256
  rw [gridThree_base_slice_2074] at h
  exact h

theorem gridThree_base_slice_2075 :
    gridThreeBaseSlice 1037 1037 256 = 9379625656 := by
  decide +kernel

theorem gridThree_slice_upper_2075 :
    gridThreeSlice 1037 1037 256 ≤ 9379625656 := by
  have h := gridThreeSlice_le_base 1037 1037 256
  rw [gridThree_base_slice_2075] at h
  exact h

theorem gridThree_base_slice_2076 :
    gridThreeBaseSlice 1037 1293 256 = 80779294787 := by
  decide +kernel

theorem gridThree_slice_upper_2076 :
    gridThreeSlice 1037 1293 256 ≤ 80779294787 := by
  have h := gridThreeSlice_le_base 1037 1293 256
  rw [gridThree_base_slice_2076] at h
  exact h

theorem gridThree_base_slice_2077 :
    gridThreeBaseSlice 1038 1038 256 = 10070416958 := by
  decide +kernel

theorem gridThree_slice_upper_2077 :
    gridThreeSlice 1038 1038 256 ≤ 10070416958 := by
  have h := gridThreeSlice_le_base 1038 1038 256
  rw [gridThree_base_slice_2077] at h
  exact h

theorem gridThree_base_slice_2078 :
    gridThreeBaseSlice 1038 1294 256 = 80066588893 := by
  decide +kernel

theorem gridThree_slice_upper_2078 :
    gridThreeSlice 1038 1294 256 ≤ 80066588893 := by
  have h := gridThreeSlice_le_base 1038 1294 256
  rw [gridThree_base_slice_2078] at h
  exact h

theorem gridThree_base_slice_2079 :
    gridThreeBaseSlice 1039 1039 256 = 10760675728 := by
  decide +kernel

theorem gridThree_slice_upper_2079 :
    gridThreeSlice 1039 1039 256 ≤ 10760675728 := by
  have h := gridThreeSlice_le_base 1039 1039 256
  rw [gridThree_base_slice_2079] at h
  exact h

theorem gridThree_base_slice_2080 :
    gridThreeBaseSlice 1039 1295 256 = 79692027643 := by
  decide +kernel

theorem gridThree_slice_upper_2080 :
    gridThreeSlice 1039 1295 256 ≤ 79692027643 := by
  have h := gridThreeSlice_le_base 1039 1295 256
  rw [gridThree_base_slice_2080] at h
  exact h

theorem gridThree_base_slice_2081 :
    gridThreeBaseSlice 1040 1040 256 = 11450405538 := by
  decide +kernel

theorem gridThree_slice_upper_2081 :
    gridThreeSlice 1040 1040 256 ≤ 11450405538 := by
  have h := gridThreeSlice_le_base 1040 1040 256
  rw [gridThree_base_slice_2081] at h
  exact h

theorem gridThree_base_slice_2082 :
    gridThreeBaseSlice 1040 1296 256 = 78980550988 := by
  decide +kernel

theorem gridThree_slice_upper_2082 :
    gridThreeSlice 1040 1296 256 ≤ 78980550988 := by
  have h := gridThreeSlice_le_base 1040 1296 256
  rw [gridThree_base_slice_2082] at h
  exact h

theorem gridThree_base_slice_2083 :
    gridThreeBaseSlice 1041 1041 256 = 12139609942 := by
  decide +kernel

theorem gridThree_slice_upper_2083 :
    gridThreeSlice 1041 1041 256 ≤ 12139609942 := by
  have h := gridThreeSlice_le_base 1041 1041 256
  rw [gridThree_base_slice_2083] at h
  exact h

theorem gridThree_base_slice_2084 :
    gridThreeBaseSlice 1041 1297 256 = 78607004749 := by
  decide +kernel

theorem gridThree_slice_upper_2084 :
    gridThreeSlice 1041 1297 256 ≤ 78607004749 := by
  have h := gridThreeSlice_le_base 1041 1297 256
  rw [gridThree_base_slice_2084] at h
  exact h

theorem gridThree_base_slice_2085 :
    gridThreeBaseSlice 1042 1042 256 = 12828292493 := by
  decide +kernel

theorem gridThree_slice_upper_2085 :
    gridThreeSlice 1042 1042 256 ≤ 12828292493 := by
  have h := gridThreeSlice_le_base 1042 1042 256
  rw [gridThree_base_slice_2085] at h
  exact h

theorem gridThree_base_slice_2086 :
    gridThreeBaseSlice 1042 1298 256 = 77896744153 := by
  decide +kernel

theorem gridThree_slice_upper_2086 :
    gridThreeSlice 1042 1298 256 ≤ 77896744153 := by
  have h := gridThreeSlice_le_base 1042 1298 256
  rw [gridThree_base_slice_2086] at h
  exact h

theorem gridThree_base_slice_2087 :
    gridThreeBaseSlice 1043 1043 256 = 13516456736 := by
  decide +kernel

theorem gridThree_slice_upper_2087 :
    gridThreeSlice 1043 1043 256 ≤ 13516456736 := by
  have h := gridThreeSlice_le_base 1043 1043 256
  rw [gridThree_base_slice_2087] at h
  exact h

theorem gridThree_base_slice_2088 :
    gridThreeBaseSlice 1043 1299 256 = 77524201450 := by
  decide +kernel

theorem gridThree_slice_upper_2088 :
    gridThreeSlice 1043 1299 256 ≤ 77524201450 := by
  have h := gridThreeSlice_le_base 1043 1299 256
  rw [gridThree_base_slice_2088] at h
  exact h

theorem gridThree_base_slice_2089 :
    gridThreeBaseSlice 1044 1044 256 = 14204106198 := by
  decide +kernel

theorem gridThree_slice_upper_2089 :
    gridThreeSlice 1044 1044 256 ≤ 14204106198 := by
  have h := gridThreeSlice_le_base 1044 1044 256
  rw [gridThree_base_slice_2089] at h
  exact h

theorem gridThree_base_slice_2090 :
    gridThreeBaseSlice 1044 1300 256 = 76815143796 := by
  decide +kernel

theorem gridThree_slice_upper_2090 :
    gridThreeSlice 1044 1300 256 ≤ 76815143796 := by
  have h := gridThreeSlice_le_base 1044 1300 256
  rw [gridThree_base_slice_2090] at h
  exact h

theorem gridThree_base_slice_2091 :
    gridThreeBaseSlice 1045 1045 256 = 14891244410 := by
  decide +kernel

theorem gridThree_slice_upper_2091 :
    gridThreeSlice 1045 1045 256 ≤ 14891244410 := by
  have h := gridThreeSlice_le_base 1045 1045 256
  rw [gridThree_base_slice_2091] at h
  exact h

theorem gridThree_base_slice_2092 :
    gridThreeBaseSlice 1045 1301 256 = 76443593207 := by
  decide +kernel

theorem gridThree_slice_upper_2092 :
    gridThreeSlice 1045 1301 256 ≤ 76443593207 := by
  have h := gridThreeSlice_le_base 1045 1301 256
  rw [gridThree_base_slice_2092] at h
  exact h

theorem gridThree_base_slice_2093 :
    gridThreeBaseSlice 1046 1046 256 = 15577874886 := by
  decide +kernel

theorem gridThree_slice_upper_2093 :
    gridThreeSlice 1046 1046 256 ≤ 15577874886 := by
  have h := gridThreeSlice_le_base 1046 1046 256
  rw [gridThree_base_slice_2093] at h
  exact h

theorem gridThree_base_slice_2094 :
    gridThreeBaseSlice 1046 1302 256 = 75735725459 := by
  decide +kernel

theorem gridThree_slice_upper_2094 :
    gridThreeSlice 1046 1302 256 ≤ 75735725459 := by
  have h := gridThreeSlice_le_base 1046 1302 256
  rw [gridThree_base_slice_2094] at h
  exact h

theorem gridThree_base_slice_2095 :
    gridThreeBaseSlice 1047 1047 256 = 16264001138 := by
  decide +kernel

theorem gridThree_slice_upper_2095 :
    gridThreeSlice 1047 1047 256 ≤ 16264001138 := by
  have h := gridThreeSlice_le_base 1047 1047 256
  rw [gridThree_base_slice_2095] at h
  exact h

theorem gridThree_base_slice_2096 :
    gridThreeBaseSlice 1047 1303 256 = 75365155607 := by
  decide +kernel

theorem gridThree_slice_upper_2096 :
    gridThreeSlice 1047 1303 256 ≤ 75365155607 := by
  have h := gridThreeSlice_le_base 1047 1303 256
  rw [gridThree_base_slice_2096] at h
  exact h

theorem gridThree_base_slice_2097 :
    gridThreeBaseSlice 1048 1048 256 = 16949626666 := by
  decide +kernel

theorem gridThree_slice_upper_2097 :
    gridThreeSlice 1048 1048 256 ≤ 16949626666 := by
  have h := gridThreeSlice_le_base 1048 1048 256
  rw [gridThree_base_slice_2097] at h
  exact h

theorem gridThree_base_slice_2098 :
    gridThreeBaseSlice 1048 1304 256 = 74658464779 := by
  decide +kernel

theorem gridThree_slice_upper_2098 :
    gridThreeSlice 1048 1304 256 ≤ 74658464779 := by
  have h := gridThreeSlice_le_base 1048 1304 256
  rw [gridThree_base_slice_2098] at h
  exact h

theorem gridThree_base_slice_2099 :
    gridThreeBaseSlice 1049 1049 256 = 17634754963 := by
  decide +kernel

theorem gridThree_slice_upper_2099 :
    gridThreeSlice 1049 1049 256 ≤ 17634754963 := by
  have h := gridThreeSlice_le_base 1049 1049 256
  rw [gridThree_base_slice_2099] at h
  exact h

theorem gridThree_base_slice_2100 :
    gridThreeBaseSlice 1049 1305 256 = 74288864355 := by
  decide +kernel

theorem gridThree_slice_upper_2100 :
    gridThreeSlice 1049 1305 256 ≤ 74288864355 := by
  have h := gridThreeSlice_le_base 1049 1305 256
  rw [gridThree_base_slice_2100] at h
  exact h

theorem gridThree_base_slice_2101 :
    gridThreeBaseSlice 1050 1050 256 = 18319389520 := by
  decide +kernel

theorem gridThree_slice_upper_2101 :
    gridThreeSlice 1050 1050 256 ≤ 18319389520 := by
  have h := gridThreeSlice_le_base 1050 1050 256
  rw [gridThree_base_slice_2101] at h
  exact h

theorem gridThree_base_slice_2102 :
    gridThreeBaseSlice 1050 1306 256 = 73583337539 := by
  decide +kernel

theorem gridThree_slice_upper_2102 :
    gridThreeSlice 1050 1306 256 ≤ 73583337539 := by
  have h := gridThreeSlice_le_base 1050 1306 256
  rw [gridThree_base_slice_2102] at h
  exact h

theorem gridThree_base_slice_2103 :
    gridThreeBaseSlice 1051 1051 256 = 19003533804 := by
  decide +kernel

theorem gridThree_slice_upper_2103 :
    gridThreeSlice 1051 1051 256 ≤ 19003533804 := by
  have h := gridThreeSlice_le_base 1051 1051 256
  rw [gridThree_base_slice_2103] at h
  exact h

theorem gridThree_base_slice_2104 :
    gridThreeBaseSlice 1051 1307 256 = 73214695306 := by
  decide +kernel

theorem gridThree_slice_upper_2104 :
    gridThreeSlice 1051 1307 256 ≤ 73214695306 := by
  have h := gridThreeSlice_le_base 1051 1307 256
  rw [gridThree_base_slice_2104] at h
  exact h

theorem gridThree_base_slice_2105 :
    gridThreeBaseSlice 1052 1052 256 = 19687191297 := by
  decide +kernel

theorem gridThree_slice_upper_2105 :
    gridThreeSlice 1052 1052 256 ≤ 19687191297 := by
  have h := gridThreeSlice_le_base 1052 1052 256
  rw [gridThree_base_slice_2105] at h
  exact h

theorem gridThree_base_slice_2106 :
    gridThreeBaseSlice 1052 1308 256 = 72510319627 := by
  decide +kernel

theorem gridThree_slice_upper_2106 :
    gridThreeSlice 1052 1308 256 ≤ 72510319627 := by
  have h := gridThreeSlice_le_base 1052 1308 256
  rw [gridThree_base_slice_2106] at h
  exact h

theorem gridThree_base_slice_2107 :
    gridThreeBaseSlice 1053 1053 256 = 20370365452 := by
  decide +kernel

theorem gridThree_slice_upper_2107 :
    gridThreeSlice 1053 1053 256 ≤ 20370365452 := by
  have h := gridThreeSlice_le_base 1053 1053 256
  rw [gridThree_base_slice_2107] at h
  exact h

theorem gridThree_base_slice_2108 :
    gridThreeBaseSlice 1053 1309 256 = 72142624395 := by
  decide +kernel

theorem gridThree_slice_upper_2108 :
    gridThreeSlice 1053 1309 256 ≤ 72142624395 := by
  have h := gridThreeSlice_le_base 1053 1309 256
  rw [gridThree_base_slice_2108] at h
  exact h

theorem gridThree_base_slice_2109 :
    gridThreeBaseSlice 1054 1054 256 = 21053059736 := by
  decide +kernel

theorem gridThree_slice_upper_2109 :
    gridThreeSlice 1054 1054 256 ≤ 21053059736 := by
  have h := gridThreeSlice_le_base 1054 1054 256
  rw [gridThree_base_slice_2109] at h
  exact h

theorem gridThree_base_slice_2110 :
    gridThreeBaseSlice 1054 1310 256 = 71439387075 := by
  decide +kernel

theorem gridThree_slice_upper_2110 :
    gridThreeSlice 1054 1310 256 ≤ 71439387075 := by
  have h := gridThreeSlice_le_base 1054 1310 256
  rw [gridThree_base_slice_2110] at h
  exact h

theorem gridThree_base_slice_2111 :
    gridThreeBaseSlice 1055 1055 256 = 21735277581 := by
  decide +kernel

theorem gridThree_slice_upper_2111 :
    gridThreeSlice 1055 1055 256 ≤ 21735277581 := by
  have h := gridThreeSlice_le_base 1055 1055 256
  rw [gridThree_base_slice_2111] at h
  exact h

theorem gridThree_base_slice_2112 :
    gridThreeBaseSlice 1055 1311 256 = 71072627690 := by
  decide +kernel

theorem gridThree_slice_upper_2112 :
    gridThreeSlice 1055 1311 256 ≤ 71072627690 := by
  have h := gridThreeSlice_le_base 1055 1311 256
  rw [gridThree_base_slice_2112] at h
  exact h

theorem gridThree_base_slice_2113 :
    gridThreeBaseSlice 1056 1056 256 = 22417022442 := by
  decide +kernel

theorem gridThree_slice_upper_2113 :
    gridThreeSlice 1056 1056 256 ≤ 22417022442 := by
  have h := gridThreeSlice_le_base 1056 1056 256
  rw [gridThree_base_slice_2113] at h
  exact h

theorem gridThree_base_slice_2114 :
    gridThreeBaseSlice 1056 1312 256 = 70370515983 := by
  decide +kernel

theorem gridThree_slice_upper_2114 :
    gridThreeSlice 1056 1312 256 ≤ 70370515983 := by
  have h := gridThreeSlice_le_base 1056 1312 256
  rw [gridThree_base_slice_2114] at h
  exact h

theorem gridThree_base_slice_2115 :
    gridThreeBaseSlice 1057 1057 256 = 23098297739 := by
  decide +kernel

theorem gridThree_slice_upper_2115 :
    gridThreeSlice 1057 1057 256 ≤ 23098297739 := by
  have h := gridThreeSlice_le_base 1057 1057 256
  rw [gridThree_base_slice_2115] at h
  exact h

theorem gridThree_base_slice_2116 :
    gridThreeBaseSlice 1057 1313 256 = 70004681349 := by
  decide +kernel

theorem gridThree_slice_upper_2116 :
    gridThreeSlice 1057 1313 256 ≤ 70004681349 := by
  have h := gridThreeSlice_le_base 1057 1313 256
  rw [gridThree_base_slice_2116] at h
  exact h

theorem gridThree_base_slice_2117 :
    gridThreeBaseSlice 1058 1058 256 = 23779106910 := by
  decide +kernel

theorem gridThree_slice_upper_2117 :
    gridThreeSlice 1058 1058 256 ≤ 23779106910 := by
  have h := gridThreeSlice_le_base 1058 1058 256
  rw [gridThree_base_slice_2117] at h
  exact h

theorem gridThree_base_slice_2118 :
    gridThreeBaseSlice 1058 1314 256 = 69303682615 := by
  decide +kernel

theorem gridThree_slice_upper_2118 :
    gridThreeSlice 1058 1314 256 ≤ 69303682615 := by
  have h := gridThreeSlice_le_base 1058 1314 256
  rw [gridThree_base_slice_2118] at h
  exact h

theorem gridThree_base_slice_2119 :
    gridThreeBaseSlice 1059 1059 256 = 24459453348 := by
  decide +kernel

theorem gridThree_slice_upper_2119 :
    gridThreeSlice 1059 1059 256 ≤ 24459453348 := by
  have h := gridThreeSlice_le_base 1059 1059 256
  rw [gridThree_base_slice_2119] at h
  exact h

theorem gridThree_base_slice_2120 :
    gridThreeBaseSlice 1059 1315 256 = 68938761693 := by
  decide +kernel

theorem gridThree_slice_upper_2120 :
    gridThreeSlice 1059 1315 256 ≤ 68938761693 := by
  have h := gridThreeSlice_le_base 1059 1315 256
  rw [gridThree_base_slice_2120] at h
  exact h

theorem gridThree_base_slice_2121 :
    gridThreeBaseSlice 1060 1060 256 = 25139340493 := by
  decide +kernel

theorem gridThree_slice_upper_2121 :
    gridThreeSlice 1060 1060 256 ≤ 25139340493 := by
  have h := gridThreeSlice_le_base 1060 1060 256
  rw [gridThree_base_slice_2121] at h
  exact h

theorem gridThree_base_slice_2122 :
    gridThreeBaseSlice 1060 1316 256 = 68238863297 := by
  decide +kernel

theorem gridThree_slice_upper_2122 :
    gridThreeSlice 1060 1316 256 ≤ 68238863297 := by
  have h := gridThreeSlice_le_base 1060 1316 256
  rw [gridThree_base_slice_2122] at h
  exact h

theorem gridThree_base_slice_2123 :
    gridThreeBaseSlice 1061 1061 256 = 25818771740 := by
  decide +kernel

theorem gridThree_slice_upper_2123 :
    gridThreeSlice 1061 1061 256 ≤ 25818771740 := by
  have h := gridThreeSlice_le_base 1061 1061 256
  rw [gridThree_base_slice_2123] at h
  exact h

theorem gridThree_base_slice_2124 :
    gridThreeBaseSlice 1061 1317 256 = 67874845118 := by
  decide +kernel

theorem gridThree_slice_upper_2124 :
    gridThreeSlice 1061 1317 256 ≤ 67874845118 := by
  have h := gridThreeSlice_le_base 1061 1317 256
  rw [gridThree_base_slice_2124] at h
  exact h

theorem gridThree_base_slice_2125 :
    gridThreeBaseSlice 1062 1062 256 = 26497750479 := by
  decide +kernel

theorem gridThree_slice_upper_2125 :
    gridThreeSlice 1062 1062 256 ≤ 26497750479 := by
  have h := gridThreeSlice_le_base 1062 1062 256
  rw [gridThree_base_slice_2125] at h
  exact h

theorem gridThree_base_slice_2126 :
    gridThreeBaseSlice 1062 1318 256 = 67176034504 := by
  decide +kernel

theorem gridThree_slice_upper_2126 :
    gridThreeSlice 1062 1318 256 ≤ 67176034504 := by
  have h := gridThreeSlice_le_base 1062 1318 256
  rw [gridThree_base_slice_2126] at h
  exact h

theorem gridThree_base_slice_2127 :
    gridThreeBaseSlice 1063 1063 256 = 27176280102 := by
  decide +kernel

theorem gridThree_slice_upper_2127 :
    gridThreeSlice 1063 1063 256 ≤ 27176280102 := by
  have h := gridThreeSlice_le_base 1063 1063 256
  rw [gridThree_base_slice_2127] at h
  exact h

theorem gridThree_base_slice_2128 :
    gridThreeBaseSlice 1063 1319 256 = 66812908128 := by
  decide +kernel

theorem gridThree_slice_upper_2128 :
    gridThreeSlice 1063 1319 256 ≤ 66812908128 := by
  have h := gridThreeSlice_le_base 1063 1319 256
  rw [gridThree_base_slice_2128] at h
  exact h

theorem gridThree_base_slice_2129 :
    gridThreeBaseSlice 1064 1064 256 = 27854363990 := by
  decide +kernel

theorem gridThree_slice_upper_2129 :
    gridThreeSlice 1064 1064 256 ≤ 27854363990 := by
  have h := gridThreeSlice_le_base 1064 1064 256
  rw [gridThree_base_slice_2129] at h
  exact h

theorem gridThree_base_slice_2130 :
    gridThreeBaseSlice 1064 1320 256 = 66115172810 := by
  decide +kernel

theorem gridThree_slice_upper_2130 :
    gridThreeSlice 1064 1320 256 ≤ 66115172810 := by
  have h := gridThreeSlice_le_base 1064 1320 256
  rw [gridThree_base_slice_2130] at h
  exact h

theorem gridThree_base_slice_2131 :
    gridThreeBaseSlice 1065 1065 256 = 28532005523 := by
  decide +kernel

theorem gridThree_slice_upper_2131 :
    gridThreeSlice 1065 1065 256 ≤ 28532005523 := by
  have h := gridThreeSlice_le_base 1065 1065 256
  rw [gridThree_base_slice_2131] at h
  exact h

theorem gridThree_base_slice_2132 :
    gridThreeBaseSlice 1065 1321 256 = 65752927346 := by
  decide +kernel

theorem gridThree_slice_upper_2132 :
    gridThreeSlice 1065 1321 256 ≤ 65752927346 := by
  have h := gridThreeSlice_le_base 1065 1321 256
  rw [gridThree_base_slice_2132] at h
  exact h

theorem gridThree_base_slice_2133 :
    gridThreeBaseSlice 1066 1066 256 = 29209208065 := by
  decide +kernel

theorem gridThree_slice_upper_2133 :
    gridThreeSlice 1066 1066 256 ≤ 29209208065 := by
  have h := gridThreeSlice_le_base 1066 1066 256
  rw [gridThree_base_slice_2133] at h
  exact h

theorem gridThree_base_slice_2134 :
    gridThreeBaseSlice 1066 1322 256 = 65056254887 := by
  decide +kernel

theorem gridThree_slice_upper_2134 :
    gridThreeSlice 1066 1322 256 ≤ 65056254887 := by
  have h := gridThreeSlice_le_base 1066 1322 256
  rw [gridThree_base_slice_2134] at h
  exact h

theorem gridThree_base_slice_2135 :
    gridThreeBaseSlice 1067 1067 256 = 29885974980 := by
  decide +kernel

theorem gridThree_slice_upper_2135 :
    gridThreeSlice 1067 1067 256 ≤ 29885974980 := by
  have h := gridThreeSlice_le_base 1067 1067 256
  rw [gridThree_base_slice_2135] at h
  exact h

theorem gridThree_base_slice_2136 :
    gridThreeBaseSlice 1067 1323 256 = 64694879504 := by
  decide +kernel

theorem gridThree_slice_upper_2136 :
    gridThreeSlice 1067 1323 256 ≤ 64694879504 := by
  have h := gridThreeSlice_le_base 1067 1323 256
  rw [gridThree_base_slice_2136] at h
  exact h

theorem gridThree_base_slice_2137 :
    gridThreeBaseSlice 1068 1068 256 = 30562309622 := by
  decide +kernel

theorem gridThree_slice_upper_2137 :
    gridThreeSlice 1068 1068 256 ≤ 30562309622 := by
  have h := gridThreeSlice_le_base 1068 1068 256
  rw [gridThree_base_slice_2137] at h
  exact h

theorem gridThree_base_slice_2138 :
    gridThreeBaseSlice 1068 1324 256 = 63999257512 := by
  decide +kernel

theorem gridThree_slice_upper_2138 :
    gridThreeSlice 1068 1324 256 ≤ 63999257512 := by
  have h := gridThreeSlice_le_base 1068 1324 256
  rw [gridThree_base_slice_2138] at h
  exact h

theorem gridThree_base_slice_2139 :
    gridThreeBaseSlice 1069 1069 256 = 31238215334 := by
  decide +kernel

theorem gridThree_slice_upper_2139 :
    gridThreeSlice 1069 1069 256 ≤ 31238215334 := by
  have h := gridThreeSlice_le_base 1069 1069 256
  rw [gridThree_base_slice_2139] at h
  exact h

theorem gridThree_base_slice_2140 :
    gridThreeBaseSlice 1069 1325 256 = 63638741436 := by
  decide +kernel

theorem gridThree_slice_upper_2140 :
    gridThreeSlice 1069 1325 256 ≤ 63638741436 := by
  have h := gridThreeSlice_le_base 1069 1325 256
  rw [gridThree_base_slice_2140] at h
  exact h

theorem gridThree_base_slice_2141 :
    gridThreeBaseSlice 1070 1070 256 = 31913695471 := by
  decide +kernel

theorem gridThree_slice_upper_2141 :
    gridThreeSlice 1070 1070 256 ≤ 31913695471 := by
  have h := gridThreeSlice_le_base 1070 1070 256
  rw [gridThree_base_slice_2141] at h
  exact h

theorem gridThree_base_slice_2142 :
    gridThreeBaseSlice 1070 1326 256 = 62944157570 := by
  decide +kernel

theorem gridThree_slice_upper_2142 :
    gridThreeSlice 1070 1326 256 ≤ 62944157570 := by
  have h := gridThreeSlice_le_base 1070 1326 256
  rw [gridThree_base_slice_2142] at h
  exact h

theorem gridThree_base_slice_2143 :
    gridThreeBaseSlice 1071 1071 256 = 32588753361 := by
  decide +kernel

theorem gridThree_slice_upper_2143 :
    gridThreeSlice 1071 1071 256 ≤ 32588753361 := by
  have h := gridThreeSlice_le_base 1071 1071 256
  rw [gridThree_base_slice_2143] at h
  exact h

theorem gridThree_base_slice_2144 :
    gridThreeBaseSlice 1071 1327 256 = 62584490066 := by
  decide +kernel

theorem gridThree_slice_upper_2144 :
    gridThreeSlice 1071 1327 256 ≤ 62584490066 := by
  have h := gridThreeSlice_le_base 1071 1327 256
  rw [gridThree_base_slice_2144] at h
  exact h

theorem gridThree_base_slice_2145 :
    gridThreeBaseSlice 1072 1072 256 = 33263392329 := by
  decide +kernel

theorem gridThree_slice_upper_2145 :
    gridThreeSlice 1072 1072 256 ≤ 33263392329 := by
  have h := gridThreeSlice_le_base 1072 1072 256
  rw [gridThree_base_slice_2145] at h
  exact h

theorem gridThree_base_slice_2146 :
    gridThreeBaseSlice 1072 1328 256 = 61890932062 := by
  decide +kernel

theorem gridThree_slice_upper_2146 :
    gridThreeSlice 1072 1328 256 ≤ 61890932062 := by
  have h := gridThreeSlice_le_base 1072 1328 256
  rw [gridThree_base_slice_2146] at h
  exact h

theorem gridThree_base_slice_2147 :
    gridThreeBaseSlice 1073 1073 256 = 33937615690 := by
  decide +kernel

theorem gridThree_slice_upper_2147 :
    gridThreeSlice 1073 1073 256 ≤ 33937615690 := by
  have h := gridThreeSlice_le_base 1073 1073 256
  rw [gridThree_base_slice_2147] at h
  exact h

theorem gridThree_base_slice_2148 :
    gridThreeBaseSlice 1073 1329 256 = 61532102423 := by
  decide +kernel

theorem gridThree_slice_upper_2148 :
    gridThreeSlice 1073 1329 256 ≤ 61532102423 := by
  have h := gridThreeSlice_le_base 1073 1329 256
  rw [gridThree_base_slice_2148] at h
  exact h

theorem gridThree_base_slice_2149 :
    gridThreeBaseSlice 1074 1074 256 = 34611426773 := by
  decide +kernel

theorem gridThree_slice_upper_2149 :
    gridThreeSlice 1074 1074 256 ≤ 34611426773 := by
  have h := gridThreeSlice_le_base 1074 1074 256
  rw [gridThree_base_slice_2149] at h
  exact h

theorem gridThree_base_slice_2150 :
    gridThreeBaseSlice 1074 1330 256 = 60839558054 := by
  decide +kernel

theorem gridThree_slice_upper_2150 :
    gridThreeSlice 1074 1330 256 ≤ 60839558054 := by
  have h := gridThreeSlice_le_base 1074 1330 256
  rw [gridThree_base_slice_2150] at h
  exact h

theorem gridThree_base_slice_2151 :
    gridThreeBaseSlice 1075 1075 256 = 35284828896 := by
  decide +kernel

theorem gridThree_slice_upper_2151 :
    gridThreeSlice 1075 1075 256 ≤ 35284828896 := by
  have h := gridThreeSlice_le_base 1075 1075 256
  rw [gridThree_base_slice_2151] at h
  exact h

theorem gridThree_base_slice_2152 :
    gridThreeBaseSlice 1075 1331 256 = 60481555640 := by
  decide +kernel

theorem gridThree_slice_upper_2152 :
    gridThreeSlice 1075 1331 256 ≤ 60481555640 := by
  have h := gridThreeSlice_le_base 1075 1331 256
  rw [gridThree_base_slice_2152] at h
  exact h

theorem gridThree_base_slice_2153 :
    gridThreeBaseSlice 1076 1076 256 = 35957825334 := by
  decide +kernel

theorem gridThree_slice_upper_2153 :
    gridThreeSlice 1076 1076 256 ≤ 35957825334 := by
  have h := gridThreeSlice_le_base 1076 1076 256
  rw [gridThree_base_slice_2153] at h
  exact h

theorem gridThree_base_slice_2154 :
    gridThreeBaseSlice 1076 1332 256 = 59790012742 := by
  decide +kernel

theorem gridThree_slice_upper_2154 :
    gridThreeSlice 1076 1332 256 ≤ 59790012742 := by
  have h := gridThreeSlice_le_base 1076 1332 256
  rw [gridThree_base_slice_2154] at h
  exact h

theorem gridThree_base_slice_2155 :
    gridThreeBaseSlice 1077 1077 256 = 36630419408 := by
  decide +kernel

theorem gridThree_slice_upper_2155 :
    gridThreeSlice 1077 1077 256 ≤ 36630419408 := by
  have h := gridThreeSlice_le_base 1077 1077 256
  rw [gridThree_base_slice_2155] at h
  exact h

theorem gridThree_base_slice_2156 :
    gridThreeBaseSlice 1077 1333 256 = 59432826964 := by
  decide +kernel

theorem gridThree_slice_upper_2156 :
    gridThreeSlice 1077 1333 256 ≤ 59432826964 := by
  have h := gridThreeSlice_le_base 1077 1333 256
  rw [gridThree_base_slice_2156] at h
  exact h

theorem gridThree_base_slice_2157 :
    gridThreeBaseSlice 1078 1078 256 = 37302614391 := by
  decide +kernel

theorem gridThree_slice_upper_2157 :
    gridThreeSlice 1078 1078 256 ≤ 37302614391 := by
  have h := gridThreeSlice_le_base 1078 1078 256
  rw [gridThree_base_slice_2157] at h
  exact h

theorem gridThree_base_slice_2158 :
    gridThreeBaseSlice 1078 1334 256 = 58742273409 := by
  decide +kernel

theorem gridThree_slice_upper_2158 :
    gridThreeSlice 1078 1334 256 ≤ 58742273409 := by
  have h := gridThreeSlice_le_base 1078 1334 256
  rw [gridThree_base_slice_2158] at h
  exact h

theorem gridThree_base_slice_2159 :
    gridThreeBaseSlice 1079 1079 256 = 37974413584 := by
  decide +kernel

theorem gridThree_slice_upper_2159 :
    gridThreeSlice 1079 1079 256 ≤ 37974413584 := by
  have h := gridThreeSlice_le_base 1079 1079 256
  rw [gridThree_base_slice_2159] at h
  exact h

theorem gridThree_base_slice_2160 :
    gridThreeBaseSlice 1079 1335 256 = 58385893697 := by
  decide +kernel

theorem gridThree_slice_upper_2160 :
    gridThreeSlice 1079 1335 256 ≤ 58385893697 := by
  have h := gridThreeSlice_le_base 1079 1335 256
  rw [gridThree_base_slice_2160] at h
  exact h

theorem gridThree_base_slice_2161 :
    gridThreeBaseSlice 1080 1080 256 = 38645820255 := by
  decide +kernel

theorem gridThree_slice_upper_2161 :
    gridThreeSlice 1080 1080 256 ≤ 38645820255 := by
  have h := gridThreeSlice_le_base 1080 1080 256
  rw [gridThree_base_slice_2161] at h
  exact h

theorem gridThree_base_slice_2162 :
    gridThreeBaseSlice 1080 1336 256 = 57696317421 := by
  decide +kernel

theorem gridThree_slice_upper_2162 :
    gridThreeSlice 1080 1336 256 ≤ 57696317421 := by
  have h := gridThreeSlice_le_base 1080 1336 256
  rw [gridThree_base_slice_2162] at h
  exact h

theorem gridThree_base_slice_2163 :
    gridThreeBaseSlice 1081 1081 256 = 39316837675 := by
  decide +kernel

theorem gridThree_slice_upper_2163 :
    gridThreeSlice 1081 1081 256 ≤ 39316837675 := by
  have h := gridThreeSlice_le_base 1081 1081 256
  rw [gridThree_base_slice_2163] at h
  exact h

theorem gridThree_base_slice_2164 :
    gridThreeBaseSlice 1081 1337 256 = 57340733276 := by
  decide +kernel

theorem gridThree_slice_upper_2164 :
    gridThreeSlice 1081 1337 256 ≤ 57340733276 := by
  have h := gridThreeSlice_le_base 1081 1337 256
  rw [gridThree_base_slice_2164] at h
  exact h

theorem gridThree_base_slice_2165 :
    gridThreeBaseSlice 1082 1082 256 = 39987469124 := by
  decide +kernel

theorem gridThree_slice_upper_2165 :
    gridThreeSlice 1082 1082 256 ≤ 39987469124 := by
  have h := gridThreeSlice_le_base 1082 1082 256
  rw [gridThree_base_slice_2165] at h
  exact h

theorem gridThree_base_slice_2166 :
    gridThreeBaseSlice 1082 1338 256 = 56652122253 := by
  decide +kernel

theorem gridThree_slice_upper_2166 :
    gridThreeSlice 1082 1338 256 ≤ 56652122253 := by
  have h := gridThreeSlice_le_base 1082 1338 256
  rw [gridThree_base_slice_2166] at h
  exact h

theorem gridThree_base_slice_2167 :
    gridThreeBaseSlice 1083 1083 256 = 40657717845 := by
  decide +kernel

theorem gridThree_slice_upper_2167 :
    gridThreeSlice 1083 1083 256 ≤ 40657717845 := by
  have h := gridThreeSlice_le_base 1083 1083 256
  rw [gridThree_base_slice_2167] at h
  exact h

theorem gridThree_base_slice_2168 :
    gridThreeBaseSlice 1083 1339 256 = 56297323207 := by
  decide +kernel

theorem gridThree_slice_upper_2168 :
    gridThreeSlice 1083 1339 256 ≤ 56297323207 := by
  have h := gridThreeSlice_le_base 1083 1339 256
  rw [gridThree_base_slice_2168] at h
  exact h

theorem gridThree_base_slice_2169 :
    gridThreeBaseSlice 1084 1084 256 = 41327587089 := by
  decide +kernel

theorem gridThree_slice_upper_2169 :
    gridThreeSlice 1084 1084 256 ≤ 41327587089 := by
  have h := gridThreeSlice_le_base 1084 1084 256
  rw [gridThree_base_slice_2169] at h
  exact h

theorem gridThree_base_slice_2170 :
    gridThreeBaseSlice 1084 1340 256 = 55609665470 := by
  decide +kernel

theorem gridThree_slice_upper_2170 :
    gridThreeSlice 1084 1340 256 ≤ 55609665470 := by
  have h := gridThreeSlice_le_base 1084 1340 256
  rw [gridThree_base_slice_2170] at h
  exact h

theorem gridThree_base_slice_2171 :
    gridThreeBaseSlice 1085 1085 256 = 41997080125 := by
  decide +kernel

theorem gridThree_slice_upper_2171 :
    gridThreeSlice 1085 1085 256 ≤ 41997080125 := by
  have h := gridThreeSlice_le_base 1085 1085 256
  rw [gridThree_base_slice_2171] at h
  exact h

theorem gridThree_base_slice_2172 :
    gridThreeBaseSlice 1085 1341 256 = 55255641089 := by
  decide +kernel

theorem gridThree_slice_upper_2172 :
    gridThreeSlice 1085 1341 256 ≤ 55255641089 := by
  have h := gridThreeSlice_le_base 1085 1341 256
  rw [gridThree_base_slice_2172] at h
  exact h

theorem gridThree_base_slice_2173 :
    gridThreeBaseSlice 1086 1086 256 = 42666200190 := by
  decide +kernel

theorem gridThree_slice_upper_2173 :
    gridThreeSlice 1086 1086 256 ≤ 42666200190 := by
  have h := gridThreeSlice_le_base 1086 1086 256
  rw [gridThree_base_slice_2173] at h
  exact h

theorem gridThree_base_slice_2174 :
    gridThreeBaseSlice 1086 1342 256 = 54568924709 := by
  decide +kernel

theorem gridThree_slice_upper_2174 :
    gridThreeSlice 1086 1342 256 ≤ 54568924709 := by
  have h := gridThreeSlice_le_base 1086 1342 256
  rw [gridThree_base_slice_2174] at h
  exact h

theorem gridThree_base_slice_2175 :
    gridThreeBaseSlice 1087 1087 256 = 43334950521 := by
  decide +kernel

theorem gridThree_slice_upper_2175 :
    gridThreeSlice 1087 1087 256 ≤ 43334950521 := by
  have h := gridThreeSlice_le_base 1087 1087 256
  rw [gridThree_base_slice_2175] at h
  exact h

theorem gridThree_base_slice_2176 :
    gridThreeBaseSlice 1087 1343 256 = 54215664628 := by
  decide +kernel

theorem gridThree_slice_upper_2176 :
    gridThreeSlice 1087 1343 256 ≤ 54215664628 := by
  have h := gridThreeSlice_le_base 1087 1343 256
  rw [gridThree_base_slice_2176] at h
  exact h

theorem gridThree_base_slice_2177 :
    gridThreeBaseSlice 1088 1088 256 = 44003334344 := by
  decide +kernel

theorem gridThree_slice_upper_2177 :
    gridThreeSlice 1088 1088 256 ≤ 44003334344 := by
  have h := gridThreeSlice_le_base 1088 1088 256
  rw [gridThree_base_slice_2177] at h
  exact h

theorem gridThree_base_slice_2178 :
    gridThreeBaseSlice 1088 1344 256 = 53529877724 := by
  decide +kernel

theorem gridThree_slice_upper_2178 :
    gridThreeSlice 1088 1344 256 ≤ 53529877724 := by
  have h := gridThreeSlice_le_base 1088 1344 256
  rw [gridThree_base_slice_2178] at h
  exact h

theorem gridThree_base_slice_2179 :
    gridThreeBaseSlice 1089 1089 256 = 44671354879 := by
  decide +kernel

theorem gridThree_slice_upper_2179 :
    gridThreeSlice 1089 1089 256 ≤ 44671354879 := by
  have h := gridThreeSlice_le_base 1089 1089 256
  rw [gridThree_base_slice_2179] at h
  exact h

theorem gridThree_base_slice_2180 :
    gridThreeBaseSlice 1089 1345 256 = 53177371580 := by
  decide +kernel

theorem gridThree_slice_upper_2180 :
    gridThreeSlice 1089 1345 256 ≤ 53177371580 := by
  have h := gridThreeSlice_le_base 1089 1345 256
  rw [gridThree_base_slice_2180] at h
  exact h

theorem gridThree_base_slice_2181 :
    gridThreeBaseSlice 1090 1090 256 = 45339015361 := by
  decide +kernel

theorem gridThree_slice_upper_2181 :
    gridThreeSlice 1090 1090 256 ≤ 45339015361 := by
  have h := gridThreeSlice_le_base 1090 1090 256
  rw [gridThree_base_slice_2181] at h
  exact h

theorem gridThree_base_slice_2182 :
    gridThreeBaseSlice 1090 1346 256 = 52492502338 := by
  decide +kernel

theorem gridThree_slice_upper_2182 :
    gridThreeSlice 1090 1346 256 ≤ 52492502338 := by
  have h := gridThreeSlice_le_base 1090 1346 256
  rw [gridThree_base_slice_2182] at h
  exact h

theorem gridThree_base_slice_2183 :
    gridThreeBaseSlice 1091 1091 256 = 46006319003 := by
  decide +kernel

theorem gridThree_slice_upper_2183 :
    gridThreeSlice 1091 1091 256 ≤ 46006319003 := by
  have h := gridThreeSlice_le_base 1091 1091 256
  rw [gridThree_base_slice_2183] at h
  exact h

theorem gridThree_base_slice_2184 :
    gridThreeBaseSlice 1091 1347 256 = 52140739837 := by
  decide +kernel

theorem gridThree_slice_upper_2184 :
    gridThreeSlice 1091 1347 256 ≤ 52140739837 := by
  have h := gridThreeSlice_le_base 1091 1347 256
  rw [gridThree_base_slice_2184] at h
  exact h

theorem gridThree_base_slice_2185 :
    gridThreeBaseSlice 1092 1092 256 = 46673269004 := by
  decide +kernel

theorem gridThree_slice_upper_2185 :
    gridThreeSlice 1092 1092 256 ≤ 46673269004 := by
  have h := gridThreeSlice_le_base 1092 1092 256
  rw [gridThree_base_slice_2185] at h
  exact h

theorem gridThree_base_slice_2186 :
    gridThreeBaseSlice 1092 1348 256 = 51456776467 := by
  decide +kernel

theorem gridThree_slice_upper_2186 :
    gridThreeSlice 1092 1348 256 ≤ 51456776467 := by
  have h := gridThreeSlice_le_base 1092 1348 256
  rw [gridThree_base_slice_2186] at h
  exact h

theorem gridThree_base_slice_2187 :
    gridThreeBaseSlice 1093 1093 256 = 47339868587 := by
  decide +kernel

theorem gridThree_slice_upper_2187 :
    gridThreeSlice 1093 1093 256 ≤ 47339868587 := by
  have h := gridThreeSlice_le_base 1093 1093 256
  rw [gridThree_base_slice_2187] at h
  exact h

theorem gridThree_base_slice_2188 :
    gridThreeBaseSlice 1093 1349 256 = 51105747335 := by
  decide +kernel

theorem gridThree_slice_upper_2188 :
    gridThreeSlice 1093 1349 256 ≤ 51105747335 := by
  have h := gridThreeSlice_le_base 1093 1349 256
  rw [gridThree_base_slice_2188] at h
  exact h

theorem gridThree_base_slice_2189 :
    gridThreeBaseSlice 1094 1094 256 = 48006120937 := by
  decide +kernel

theorem gridThree_slice_upper_2189 :
    gridThreeSlice 1094 1094 256 ≤ 48006120937 := by
  have h := gridThreeSlice_le_base 1094 1094 256
  rw [gridThree_base_slice_2189] at h
  exact h

theorem gridThree_base_slice_2190 :
    gridThreeBaseSlice 1094 1350 256 = 50422678088 := by
  decide +kernel

theorem gridThree_slice_upper_2190 :
    gridThreeSlice 1094 1350 256 ≤ 50422678088 := by
  have h := gridThreeSlice_le_base 1094 1350 256
  rw [gridThree_base_slice_2190] at h
  exact h

theorem gridThree_base_slice_2191 :
    gridThreeBaseSlice 1095 1095 256 = 48672029244 := by
  decide +kernel

theorem gridThree_slice_upper_2191 :
    gridThreeSlice 1095 1095 256 ≤ 48672029244 := by
  have h := gridThreeSlice_le_base 1095 1095 256
  rw [gridThree_base_slice_2191] at h
  exact h

theorem gridThree_base_slice_2192 :
    gridThreeBaseSlice 1095 1351 256 = 50072372126 := by
  decide +kernel

theorem gridThree_slice_upper_2192 :
    gridThreeSlice 1095 1351 256 ≤ 50072372126 := by
  have h := gridThreeSlice_le_base 1095 1351 256
  rw [gridThree_base_slice_2192] at h
  exact h

theorem gridThree_base_slice_2193 :
    gridThreeBaseSlice 1096 1096 256 = 49337596707 := by
  decide +kernel

theorem gridThree_slice_upper_2193 :
    gridThreeSlice 1096 1096 256 ≤ 49337596707 := by
  have h := gridThreeSlice_le_base 1096 1096 256
  rw [gridThree_base_slice_2193] at h
  exact h

theorem gridThree_base_slice_2194 :
    gridThreeBaseSlice 1096 1352 256 = 49390185319 := by
  decide +kernel

theorem gridThree_slice_upper_2194 :
    gridThreeSlice 1096 1352 256 ≤ 49390185319 := by
  have h := gridThreeSlice_le_base 1096 1352 256
  rw [gridThree_base_slice_2194] at h
  exact h

theorem gridThree_base_slice_2195 :
    gridThreeBaseSlice 1097 1097 256 = 50002826500 := by
  decide +kernel

theorem gridThree_slice_upper_2195 :
    gridThreeSlice 1097 1097 256 ≤ 50002826500 := by
  have h := gridThreeSlice_le_base 1097 1097 256
  rw [gridThree_base_slice_2195] at h
  exact h

theorem gridThree_base_slice_2196 :
    gridThreeBaseSlice 1097 1353 256 = 49040592292 := by
  decide +kernel

theorem gridThree_slice_upper_2196 :
    gridThreeSlice 1097 1353 256 ≤ 49040592292 := by
  have h := gridThreeSlice_le_base 1097 1353 256
  rw [gridThree_base_slice_2196] at h
  exact h

theorem gridThree_base_slice_2197 :
    gridThreeBaseSlice 1098 1098 256 = 50667721821 := by
  decide +kernel

theorem gridThree_slice_upper_2197 :
    gridThreeSlice 1098 1098 256 ≤ 50667721821 := by
  have h := gridThreeSlice_le_base 1098 1098 256
  rw [gridThree_base_slice_2197] at h
  exact h

theorem gridThree_base_slice_2198 :
    gridThreeBaseSlice 1098 1354 256 = 48359276273 := by
  decide +kernel

theorem gridThree_slice_upper_2198 :
    gridThreeSlice 1098 1354 256 ≤ 48359276273 := by
  have h := gridThreeSlice_le_base 1098 1354 256
  rw [gridThree_base_slice_2198] at h
  exact h

theorem gridThree_base_slice_2199 :
    gridThreeBaseSlice 1099 1099 256 = 51332285827 := by
  decide +kernel

theorem gridThree_slice_upper_2199 :
    gridThreeSlice 1099 1099 256 ≤ 51332285827 := by
  have h := gridThreeSlice_le_base 1099 1099 256
  rw [gridThree_base_slice_2199] at h
  exact h

theorem gridThree_base_slice_2200 :
    gridThreeBaseSlice 1099 1355 256 = 48010386060 := by
  decide +kernel

theorem gridThree_slice_upper_2200 :
    gridThreeSlice 1099 1355 256 ≤ 48010386060 := by
  have h := gridThreeSlice_le_base 1099 1355 256
  rw [gridThree_base_slice_2200] at h
  exact h

theorem gridThree_base_slice_2201 :
    gridThreeBaseSlice 1100 1100 256 = 51996521689 := by
  decide +kernel

theorem gridThree_slice_upper_2201 :
    gridThreeSlice 1100 1100 256 ≤ 51996521689 := by
  have h := gridThreeSlice_le_base 1100 1100 256
  rw [gridThree_base_slice_2201] at h
  exact h

theorem gridThree_base_slice_2202 :
    gridThreeBaseSlice 1100 1356 256 = 47329929206 := by
  decide +kernel

theorem gridThree_slice_upper_2202 :
    gridThreeSlice 1100 1356 256 ≤ 47329929206 := by
  have h := gridThreeSlice_le_base 1100 1356 256
  rw [gridThree_base_slice_2202] at h
  exact h

theorem gridThree_base_slice_2203 :
    gridThreeBaseSlice 1101 1101 256 = 52660432570 := by
  decide +kernel

theorem gridThree_slice_upper_2203 :
    gridThreeSlice 1101 1101 256 ≤ 52660432570 := by
  have h := gridThreeSlice_le_base 1101 1101 256
  rw [gridThree_base_slice_2203] at h
  exact h

theorem gridThree_base_slice_2204 :
    gridThreeBaseSlice 1101 1357 256 = 46981731697 := by
  decide +kernel

theorem gridThree_slice_upper_2204 :
    gridThreeSlice 1101 1357 256 ≤ 46981731697 := by
  have h := gridThreeSlice_le_base 1101 1357 256
  rw [gridThree_base_slice_2204] at h
  exact h

theorem gridThree_base_slice_2205 :
    gridThreeBaseSlice 1102 1102 256 = 53324021622 := by
  decide +kernel

theorem gridThree_slice_upper_2205 :
    gridThreeSlice 1102 1102 256 ≤ 53324021622 := by
  have h := gridThreeSlice_le_base 1102 1102 256
  rw [gridThree_base_slice_2205] at h
  exact h

theorem gridThree_base_slice_2206 :
    gridThreeBaseSlice 1102 1358 256 = 46302122443 := by
  decide +kernel

theorem gridThree_slice_upper_2206 :
    gridThreeSlice 1102 1358 256 ≤ 46302122443 := by
  have h := gridThreeSlice_le_base 1102 1358 256
  rw [gridThree_base_slice_2206] at h
  exact h

theorem gridThree_base_slice_2207 :
    gridThreeBaseSlice 1103 1103 256 = 53987292020 := by
  decide +kernel

theorem gridThree_slice_upper_2207 :
    gridThreeSlice 1103 1103 256 ≤ 53987292020 := by
  have h := gridThreeSlice_le_base 1103 1103 256
  rw [gridThree_base_slice_2207] at h
  exact h

theorem gridThree_base_slice_2208 :
    gridThreeBaseSlice 1103 1359 256 = 45954607545 := by
  decide +kernel

theorem gridThree_slice_upper_2208 :
    gridThreeSlice 1103 1359 256 ≤ 45954607545 := by
  have h := gridThreeSlice_le_base 1103 1359 256
  rw [gridThree_base_slice_2208] at h
  exact h

theorem gridThree_base_slice_2209 :
    gridThreeBaseSlice 1104 1104 256 = 54650246891 := by
  decide +kernel

theorem gridThree_slice_upper_2209 :
    gridThreeSlice 1104 1104 256 ≤ 54650246891 := by
  have h := gridThreeSlice_le_base 1104 1104 256
  rw [gridThree_base_slice_2209] at h
  exact h

theorem gridThree_base_slice_2210 :
    gridThreeBaseSlice 1104 1360 256 = 45275834370 := by
  decide +kernel

theorem gridThree_slice_upper_2210 :
    gridThreeSlice 1104 1360 256 ≤ 45275834370 := by
  have h := gridThreeSlice_le_base 1104 1360 256
  rw [gridThree_base_slice_2210] at h
  exact h

theorem gridThree_base_slice_2211 :
    gridThreeBaseSlice 1105 1105 256 = 55312889393 := by
  decide +kernel

theorem gridThree_slice_upper_2211 :
    gridThreeSlice 1105 1105 256 ≤ 55312889393 := by
  have h := gridThreeSlice_le_base 1105 1105 256
  rw [gridThree_base_slice_2211] at h
  exact h

theorem gridThree_base_slice_2212 :
    gridThreeBaseSlice 1105 1361 256 = 44928992040 := by
  decide +kernel

theorem gridThree_slice_upper_2212 :
    gridThreeSlice 1105 1361 256 ≤ 44928992040 := by
  have h := gridThreeSlice_le_base 1105 1361 256
  rw [gridThree_base_slice_2212] at h
  exact h

theorem gridThree_base_slice_2213 :
    gridThreeBaseSlice 1106 1106 256 = 55975222650 := by
  decide +kernel

theorem gridThree_slice_upper_2213 :
    gridThreeSlice 1106 1106 256 ≤ 55975222650 := by
  have h := gridThreeSlice_le_base 1106 1106 256
  rw [gridThree_base_slice_2213] at h
  exact h

theorem gridThree_base_slice_2214 :
    gridThreeBaseSlice 1106 1362 256 = 44251043444 := by
  decide +kernel

theorem gridThree_slice_upper_2214 :
    gridThreeSlice 1106 1362 256 ≤ 44251043444 := by
  have h := gridThreeSlice_le_base 1106 1362 256
  rw [gridThree_base_slice_2214] at h
  exact h

theorem gridThree_base_slice_2215 :
    gridThreeBaseSlice 1107 1107 256 = 56637249819 := by
  decide +kernel

theorem gridThree_slice_upper_2215 :
    gridThreeSlice 1107 1107 256 ≤ 56637249819 := by
  have h := gridThreeSlice_le_base 1107 1107 256
  rw [gridThree_base_slice_2215] at h
  exact h

theorem gridThree_base_slice_2216 :
    gridThreeBaseSlice 1107 1363 256 = 43904863680 := by
  decide +kernel

theorem gridThree_slice_upper_2216 :
    gridThreeSlice 1107 1363 256 ≤ 43904863680 := by
  have h := gridThreeSlice_le_base 1107 1363 256
  rw [gridThree_base_slice_2216] at h
  exact h

theorem gridThree_base_slice_2217 :
    gridThreeBaseSlice 1108 1108 256 = 57298974020 := by
  decide +kernel

theorem gridThree_slice_upper_2217 :
    gridThreeSlice 1108 1108 256 ≤ 57298974020 := by
  have h := gridThreeSlice_le_base 1108 1108 256
  rw [gridThree_base_slice_2217] at h
  exact h

theorem gridThree_base_slice_2218 :
    gridThreeBaseSlice 1108 1364 256 = 43227728226 := by
  decide +kernel

theorem gridThree_slice_upper_2218 :
    gridThreeSlice 1108 1364 256 ≤ 43227728226 := by
  have h := gridThreeSlice_le_base 1108 1364 256
  rw [gridThree_base_slice_2218] at h
  exact h

theorem gridThree_base_slice_2219 :
    gridThreeBaseSlice 1109 1109 256 = 57960398373 := by
  decide +kernel

theorem gridThree_slice_upper_2219 :
    gridThreeSlice 1109 1109 256 ≤ 57960398373 := by
  have h := gridThreeSlice_le_base 1109 1109 256
  rw [gridThree_base_slice_2219] at h
  exact h

theorem gridThree_base_slice_2220 :
    gridThreeBaseSlice 1109 1365 256 = 42882201034 := by
  decide +kernel

theorem gridThree_slice_upper_2220 :
    gridThreeSlice 1109 1365 256 ≤ 42882201034 := by
  have h := gridThreeSlice_le_base 1109 1365 256
  rw [gridThree_base_slice_2220] at h
  exact h

theorem gridThree_base_slice_2221 :
    gridThreeBaseSlice 1110 1110 256 = 58621526012 := by
  decide +kernel

theorem gridThree_slice_upper_2221 :
    gridThreeSlice 1110 1110 256 ≤ 58621526012 := by
  have h := gridThreeSlice_le_base 1110 1110 256
  rw [gridThree_base_slice_2221] at h
  exact h

theorem gridThree_base_slice_2222 :
    gridThreeBaseSlice 1110 1366 256 = 42205867299 := by
  decide +kernel

theorem gridThree_slice_upper_2222 :
    gridThreeSlice 1110 1366 256 ≤ 42205867299 := by
  have h := gridThreeSlice_le_base 1110 1366 256
  rw [gridThree_base_slice_2222] at h
  exact h

theorem gridThree_base_slice_2223 :
    gridThreeBaseSlice 1111 1111 256 = 59282360039 := by
  decide +kernel

theorem gridThree_slice_upper_2223 :
    gridThreeSlice 1111 1111 256 ≤ 59282360039 := by
  have h := gridThreeSlice_le_base 1111 1111 256
  rw [gridThree_base_slice_2223] at h
  exact h

theorem gridThree_base_slice_2224 :
    gridThreeBaseSlice 1111 1367 256 = 41860982750 := by
  decide +kernel

theorem gridThree_slice_upper_2224 :
    gridThreeSlice 1111 1367 256 ≤ 41860982750 := by
  have h := gridThreeSlice_le_base 1111 1367 256
  rw [gridThree_base_slice_2224] at h
  exact h

theorem gridThree_base_slice_2225 :
    gridThreeBaseSlice 1112 1112 256 = 59942903586 := by
  decide +kernel

theorem gridThree_slice_upper_2225 :
    gridThreeSlice 1112 1112 256 ≤ 59942903586 := by
  have h := gridThreeSlice_le_base 1112 1112 256
  rw [gridThree_base_slice_2225] at h
  exact h

theorem gridThree_base_slice_2226 :
    gridThreeBaseSlice 1112 1368 256 = 41185439357 := by
  decide +kernel

theorem gridThree_slice_upper_2226 :
    gridThreeSlice 1112 1368 256 ≤ 41185439357 := by
  have h := gridThreeSlice_le_base 1112 1368 256
  rw [gridThree_base_slice_2226] at h
  exact h

theorem gridThree_base_slice_2227 :
    gridThreeBaseSlice 1113 1113 256 = 60603159740 := by
  decide +kernel

theorem gridThree_slice_upper_2227 :
    gridThreeSlice 1113 1113 256 ≤ 60603159740 := by
  have h := gridThreeSlice_le_base 1113 1113 256
  rw [gridThree_base_slice_2227] at h
  exact h

theorem gridThree_base_slice_2228 :
    gridThreeBaseSlice 1113 1369 256 = 40841187538 := by
  decide +kernel

theorem gridThree_slice_upper_2228 :
    gridThreeSlice 1113 1369 256 ≤ 40841187538 := by
  have h := gridThreeSlice_le_base 1113 1369 256
  rw [gridThree_base_slice_2228] at h
  exact h

theorem gridThree_base_slice_2229 :
    gridThreeBaseSlice 1114 1114 256 = 61263131617 := by
  decide +kernel

theorem gridThree_slice_upper_2229 :
    gridThreeSlice 1114 1114 256 ≤ 61263131617 := by
  have h := gridThreeSlice_le_base 1114 1114 256
  rw [gridThree_base_slice_2229] at h
  exact h

theorem gridThree_base_slice_2230 :
    gridThreeBaseSlice 1114 1370 256 = 40166423159 := by
  decide +kernel

theorem gridThree_slice_upper_2230 :
    gridThreeSlice 1114 1370 256 ≤ 40166423159 := by
  have h := gridThreeSlice_le_base 1114 1370 256
  rw [gridThree_base_slice_2230] at h
  exact h

theorem gridThree_base_slice_2231 :
    gridThreeBaseSlice 1115 1115 256 = 61922822327 := by
  decide +kernel

theorem gridThree_slice_upper_2231 :
    gridThreeSlice 1115 1115 256 ≤ 61922822327 := by
  have h := gridThreeSlice_le_base 1115 1115 256
  rw [gridThree_base_slice_2231] at h
  exact h

theorem gridThree_base_slice_2232 :
    gridThreeBaseSlice 1115 1371 256 = 39822794171 := by
  decide +kernel

theorem gridThree_slice_upper_2232 :
    gridThreeSlice 1115 1371 256 ≤ 39822794171 := by
  have h := gridThreeSlice_le_base 1115 1371 256
  rw [gridThree_base_slice_2232] at h
  exact h

theorem gridThree_base_slice_2233 :
    gridThreeBaseSlice 1116 1116 256 = 62582234944 := by
  decide +kernel

theorem gridThree_slice_upper_2233 :
    gridThreeSlice 1116 1116 256 ≤ 62582234944 := by
  have h := gridThreeSlice_le_base 1116 1116 256
  rw [gridThree_base_slice_2233] at h
  exact h

theorem gridThree_base_slice_2234 :
    gridThreeBaseSlice 1116 1372 256 = 39148797504 := by
  decide +kernel

theorem gridThree_slice_upper_2234 :
    gridThreeSlice 1116 1372 256 ≤ 39148797504 := by
  have h := gridThreeSlice_le_base 1116 1372 256
  rw [gridThree_base_slice_2234] at h
  exact h

theorem gridThree_base_slice_2235 :
    gridThreeBaseSlice 1117 1117 256 = 63241372576 := by
  decide +kernel

theorem gridThree_slice_upper_2235 :
    gridThreeSlice 1117 1117 256 ≤ 63241372576 := by
  have h := gridThreeSlice_le_base 1117 1117 256
  rw [gridThree_base_slice_2235] at h
  exact h

theorem gridThree_base_slice_2236 :
    gridThreeBaseSlice 1117 1373 256 = 38805781500 := by
  decide +kernel

theorem gridThree_slice_upper_2236 :
    gridThreeSlice 1117 1373 256 ≤ 38805781500 := by
  have h := gridThreeSlice_le_base 1117 1373 256
  rw [gridThree_base_slice_2236] at h
  exact h

theorem gridThree_base_slice_2237 :
    gridThreeBaseSlice 1118 1118 256 = 63900238303 := by
  decide +kernel

theorem gridThree_slice_upper_2237 :
    gridThreeSlice 1118 1118 256 ≤ 63900238303 := by
  have h := gridThreeSlice_le_base 1118 1118 256
  rw [gridThree_base_slice_2237] at h
  exact h

theorem gridThree_base_slice_2238 :
    gridThreeBaseSlice 1118 1374 256 = 38132541294 := by
  decide +kernel

theorem gridThree_slice_upper_2238 :
    gridThreeSlice 1118 1374 256 ≤ 38132541294 := by
  have h := gridThreeSlice_le_base 1118 1374 256
  rw [gridThree_base_slice_2238] at h
  exact h

theorem gridThree_base_slice_2239 :
    gridThreeBaseSlice 1119 1119 256 = 64558835208 := by
  decide +kernel

theorem gridThree_slice_upper_2239 :
    gridThreeSlice 1119 1119 256 ≤ 64558835208 := by
  have h := gridThreeSlice_le_base 1119 1119 256
  rw [gridThree_base_slice_2239] at h
  exact h

theorem gridThree_base_slice_2240 :
    gridThreeBaseSlice 1119 1375 256 = 37790128450 := by
  decide +kernel

theorem gridThree_slice_upper_2240 :
    gridThreeSlice 1119 1375 256 ≤ 37790128450 := by
  have h := gridThreeSlice_le_base 1119 1375 256
  rw [gridThree_base_slice_2240] at h
  exact h

theorem gridThree_base_slice_2241 :
    gridThreeBaseSlice 1120 1120 256 = 65217166389 := by
  decide +kernel

theorem gridThree_slice_upper_2241 :
    gridThreeSlice 1120 1120 256 ≤ 65217166389 := by
  have h := gridThreeSlice_le_base 1120 1120 256
  rw [gridThree_base_slice_2241] at h
  exact h

theorem gridThree_base_slice_2242 :
    gridThreeBaseSlice 1120 1376 256 = 37117633460 := by
  decide +kernel

theorem gridThree_slice_upper_2242 :
    gridThreeSlice 1120 1376 256 ≤ 37117633460 := by
  have h := gridThreeSlice_le_base 1120 1376 256
  rw [gridThree_base_slice_2242] at h
  exact h

theorem gridThree_base_slice_2243 :
    gridThreeBaseSlice 1121 1121 256 = 65875234895 := by
  decide +kernel

theorem gridThree_slice_upper_2243 :
    gridThreeSlice 1121 1121 256 ≤ 65875234895 := by
  have h := gridThreeSlice_le_base 1121 1121 256
  rw [gridThree_base_slice_2243] at h
  exact h

theorem gridThree_base_slice_2244 :
    gridThreeBaseSlice 1121 1377 256 = 36775813988 := by
  decide +kernel

theorem gridThree_slice_upper_2244 :
    gridThreeSlice 1121 1377 256 ≤ 36775813988 := by
  have h := gridThreeSlice_le_base 1121 1377 256
  rw [gridThree_base_slice_2244] at h
  exact h

theorem gridThree_base_slice_2245 :
    gridThreeBaseSlice 1122 1122 256 = 66533043818 := by
  decide +kernel

theorem gridThree_slice_upper_2245 :
    gridThreeSlice 1122 1122 256 ≤ 66533043818 := by
  have h := gridThreeSlice_le_base 1122 1122 256
  rw [gridThree_base_slice_2245] at h
  exact h

theorem gridThree_base_slice_2246 :
    gridThreeBaseSlice 1122 1378 256 = 36104053014 := by
  decide +kernel

theorem gridThree_slice_upper_2246 :
    gridThreeSlice 1122 1378 256 ≤ 36104053014 := by
  have h := gridThreeSlice_le_base 1122 1378 256
  rw [gridThree_base_slice_2246] at h
  exact h

theorem gridThree_base_slice_2247 :
    gridThreeBaseSlice 1123 1123 256 = 67190596212 := by
  decide +kernel

theorem gridThree_slice_upper_2247 :
    gridThreeSlice 1123 1123 256 ≤ 67190596212 := by
  have h := gridThreeSlice_le_base 1123 1123 256
  rw [gridThree_base_slice_2247] at h
  exact h

theorem gridThree_base_slice_2248 :
    gridThreeBaseSlice 1123 1379 256 = 35762817145 := by
  decide +kernel

theorem gridThree_slice_upper_2248 :
    gridThreeSlice 1123 1379 256 ≤ 35762817145 := by
  have h := gridThreeSlice_le_base 1123 1379 256
  rw [gridThree_base_slice_2248] at h
  exact h

theorem gridThree_base_slice_2249 :
    gridThreeBaseSlice 1124 1124 256 = 67847895153 := by
  decide +kernel

theorem gridThree_slice_upper_2249 :
    gridThreeSlice 1124 1124 256 ≤ 67847895153 := by
  have h := gridThreeSlice_le_base 1124 1124 256
  rw [gridThree_base_slice_2249] at h
  exact h

theorem gridThree_base_slice_2250 :
    gridThreeBaseSlice 1124 1380 256 = 35091779024 := by
  decide +kernel

theorem gridThree_slice_upper_2250 :
    gridThreeSlice 1124 1380 256 ≤ 35091779024 := by
  have h := gridThreeSlice_le_base 1124 1380 256
  rw [gridThree_base_slice_2250] at h
  exact h

theorem gridThree_base_slice_2251 :
    gridThreeBaseSlice 1125 1125 256 = 68504943704 := by
  decide +kernel

theorem gridThree_slice_upper_2251 :
    gridThreeSlice 1125 1125 256 ≤ 68504943704 := by
  have h := gridThreeSlice_le_base 1125 1125 256
  rw [gridThree_base_slice_2251] at h
  exact h

theorem gridThree_base_slice_2252 :
    gridThreeBaseSlice 1125 1381 256 = 34751117026 := by
  decide +kernel

theorem gridThree_slice_upper_2252 :
    gridThreeSlice 1125 1381 256 ≤ 34751117026 := by
  have h := gridThreeSlice_le_base 1125 1381 256
  rw [gridThree_base_slice_2252] at h
  exact h

theorem gridThree_base_slice_2253 :
    gridThreeBaseSlice 1126 1126 256 = 69161744912 := by
  decide +kernel

theorem gridThree_slice_upper_2253 :
    gridThreeSlice 1126 1126 256 ≤ 69161744912 := by
  have h := gridThreeSlice_le_base 1126 1126 256
  rw [gridThree_base_slice_2253] at h
  exact h

theorem gridThree_base_slice_2254 :
    gridThreeBaseSlice 1126 1382 256 = 34080790629 := by
  decide +kernel

theorem gridThree_slice_upper_2254 :
    gridThreeSlice 1126 1382 256 ≤ 34080790629 := by
  have h := gridThreeSlice_le_base 1126 1382 256
  rw [gridThree_base_slice_2254] at h
  exact h

theorem gridThree_base_slice_2255 :
    gridThreeBaseSlice 1127 1127 256 = 69818301844 := by
  decide +kernel

theorem gridThree_slice_upper_2255 :
    gridThreeSlice 1127 1127 256 ≤ 69818301844 := by
  have h := gridThreeSlice_le_base 1127 1127 256
  rw [gridThree_base_slice_2255] at h
  exact h

theorem gridThree_base_slice_2256 :
    gridThreeBaseSlice 1127 1383 256 = 33740692789 := by
  decide +kernel

theorem gridThree_slice_upper_2256 :
    gridThreeSlice 1127 1383 256 ≤ 33740692789 := by
  have h := gridThreeSlice_le_base 1127 1383 256
  rw [gridThree_base_slice_2256] at h
  exact h

theorem gridThree_base_slice_2257 :
    gridThreeBaseSlice 1128 1128 256 = 70474617532 := by
  decide +kernel

theorem gridThree_slice_upper_2257 :
    gridThreeSlice 1128 1128 256 ≤ 70474617532 := by
  have h := gridThreeSlice_le_base 1128 1128 256
  rw [gridThree_base_slice_2257] at h
  exact h

theorem gridThree_base_slice_2258 :
    gridThreeBaseSlice 1128 1384 256 = 33071067009 := by
  decide +kernel

theorem gridThree_slice_upper_2258 :
    gridThreeSlice 1128 1384 256 ≤ 33071067009 := by
  have h := gridThreeSlice_le_base 1128 1384 256
  rw [gridThree_base_slice_2258] at h
  exact h

theorem gridThree_base_slice_2259 :
    gridThreeBaseSlice 1129 1129 256 = 71130695027 := by
  decide +kernel

theorem gridThree_slice_upper_2259 :
    gridThreeSlice 1129 1129 256 ≤ 71130695027 := by
  have h := gridThreeSlice_le_base 1129 1129 256
  rw [gridThree_base_slice_2259] at h
  exact h

theorem gridThree_base_slice_2260 :
    gridThreeBaseSlice 1129 1385 256 = 32731523638 := by
  decide +kernel

theorem gridThree_slice_upper_2260 :
    gridThreeSlice 1129 1385 256 ≤ 32731523638 := by
  have h := gridThreeSlice_le_base 1129 1385 256
  rw [gridThree_base_slice_2260] at h
  exact h

theorem gridThree_base_slice_2261 :
    gridThreeBaseSlice 1130 1130 256 = 71786537387 := by
  decide +kernel

theorem gridThree_slice_upper_2261 :
    gridThreeSlice 1130 1130 256 ≤ 71786537387 := by
  have h := gridThreeSlice_le_base 1130 1130 256
  rw [gridThree_base_slice_2261] at h
  exact h

theorem gridThree_base_slice_2262 :
    gridThreeBaseSlice 1130 1386 256 = 32062587416 := by
  decide +kernel

theorem gridThree_slice_upper_2262 :
    gridThreeSlice 1130 1386 256 ≤ 32062587416 := by
  have h := gridThreeSlice_le_base 1130 1386 256
  rw [gridThree_base_slice_2262] at h
  exact h

theorem gridThree_base_slice_2263 :
    gridThreeBaseSlice 1131 1131 256 = 72442147647 := by
  decide +kernel

theorem gridThree_slice_upper_2263 :
    gridThreeSlice 1131 1131 256 ≤ 72442147647 := by
  have h := gridThreeSlice_le_base 1131 1131 256
  rw [gridThree_base_slice_2263] at h
  exact h

theorem gridThree_base_slice_2264 :
    gridThreeBaseSlice 1131 1387 256 = 31723588851 := by
  decide +kernel

theorem gridThree_slice_upper_2264 :
    gridThreeSlice 1131 1387 256 ≤ 31723588851 := by
  have h := gridThreeSlice_le_base 1131 1387 256
  rw [gridThree_base_slice_2264] at h
  exact h

theorem gridThree_base_slice_2265 :
    gridThreeBaseSlice 1132 1132 256 = 73097528831 := by
  decide +kernel

theorem gridThree_slice_upper_2265 :
    gridThreeSlice 1132 1132 256 ≤ 73097528831 := by
  have h := gridThreeSlice_le_base 1132 1132 256
  rw [gridThree_base_slice_2265] at h
  exact h

theorem gridThree_base_slice_2266 :
    gridThreeBaseSlice 1132 1388 256 = 31055331144 := by
  decide +kernel

theorem gridThree_slice_upper_2266 :
    gridThreeSlice 1132 1388 256 ≤ 31055331144 := by
  have h := gridThreeSlice_le_base 1132 1388 256
  rw [gridThree_base_slice_2266] at h
  exact h

theorem gridThree_base_slice_2267 :
    gridThreeBaseSlice 1133 1133 256 = 73752683985 := by
  decide +kernel

theorem gridThree_slice_upper_2267 :
    gridThreeSlice 1133 1133 256 ≤ 73752683985 := by
  have h := gridThreeSlice_le_base 1133 1133 256
  rw [gridThree_base_slice_2267] at h
  exact h

theorem gridThree_base_slice_2268 :
    gridThreeBaseSlice 1133 1389 256 = 30716867749 := by
  decide +kernel

theorem gridThree_slice_upper_2268 :
    gridThreeSlice 1133 1389 256 ≤ 30716867749 := by
  have h := gridThreeSlice_le_base 1133 1389 256
  rw [gridThree_base_slice_2268] at h
  exact h

theorem gridThree_base_slice_2269 :
    gridThreeBaseSlice 1134 1134 256 = 74407616131 := by
  decide +kernel

theorem gridThree_slice_upper_2269 :
    gridThreeSlice 1134 1134 256 ≤ 74407616131 := by
  have h := gridThreeSlice_le_base 1134 1134 256
  rw [gridThree_base_slice_2269] at h
  exact h

theorem gridThree_base_slice_2270 :
    gridThreeBaseSlice 1134 1390 256 = 30049277553 := by
  decide +kernel

theorem gridThree_slice_upper_2270 :
    gridThreeSlice 1134 1390 256 ≤ 30049277553 := by
  have h := gridThreeSlice_le_base 1134 1390 256
  rw [gridThree_base_slice_2270] at h
  exact h

theorem gridThree_base_slice_2271 :
    gridThreeBaseSlice 1135 1135 256 = 75062328311 := by
  decide +kernel

theorem gridThree_slice_upper_2271 :
    gridThreeSlice 1135 1135 256 ≤ 75062328311 := by
  have h := gridThreeSlice_le_base 1135 1135 256
  rw [gridThree_base_slice_2271] at h
  exact h

theorem gridThree_base_slice_2272 :
    gridThreeBaseSlice 1135 1391 256 = 29711339723 := by
  decide +kernel

theorem gridThree_slice_upper_2272 :
    gridThreeSlice 1135 1391 256 ≤ 29711339723 := by
  have h := gridThreeSlice_le_base 1135 1391 256
  rw [gridThree_base_slice_2272] at h
  exact h

theorem gridThree_base_slice_2273 :
    gridThreeBaseSlice 1136 1136 256 = 75716823536 := by
  decide +kernel

theorem gridThree_slice_upper_2273 :
    gridThreeSlice 1136 1136 256 ≤ 75716823536 := by
  have h := gridThreeSlice_le_base 1136 1136 256
  rw [gridThree_base_slice_2273] at h
  exact h

theorem gridThree_base_slice_2274 :
    gridThreeBaseSlice 1136 1392 256 = 29044406044 := by
  decide +kernel

theorem gridThree_slice_upper_2274 :
    gridThreeSlice 1136 1392 256 ≤ 29044406044 := by
  have h := gridThreeSlice_le_base 1136 1392 256
  rw [gridThree_base_slice_2274] at h
  exact h

theorem gridThree_base_slice_2275 :
    gridThreeBaseSlice 1137 1137 256 = 76371104828 := by
  decide +kernel

theorem gridThree_slice_upper_2275 :
    gridThreeSlice 1137 1137 256 ≤ 76371104828 := by
  have h := gridThreeSlice_le_base 1137 1137 256
  rw [gridThree_base_slice_2275] at h
  exact h

theorem gridThree_base_slice_2276 :
    gridThreeBaseSlice 1137 1393 256 = 28706984189 := by
  decide +kernel

theorem gridThree_slice_upper_2276 :
    gridThreeSlice 1137 1393 256 ≤ 28706984189 := by
  have h := gridThreeSlice_le_base 1137 1393 256
  rw [gridThree_base_slice_2276] at h
  exact h

theorem gridThree_base_slice_2277 :
    gridThreeBaseSlice 1138 1138 256 = 77025175197 := by
  decide +kernel

theorem gridThree_slice_upper_2277 :
    gridThreeSlice 1138 1138 256 ≤ 77025175197 := by
  have h := gridThreeSlice_le_base 1138 1138 256
  rw [gridThree_base_slice_2277] at h
  exact h

theorem gridThree_base_slice_2278 :
    gridThreeBaseSlice 1138 1394 256 = 28040696081 := by
  decide +kernel

theorem gridThree_slice_upper_2278 :
    gridThreeSlice 1138 1394 256 ≤ 28040696081 := by
  have h := gridThreeSlice_le_base 1138 1394 256
  rw [gridThree_base_slice_2278] at h
  exact h

theorem gridThree_base_slice_2279 :
    gridThreeBaseSlice 1139 1139 256 = 77679037667 := by
  decide +kernel

theorem gridThree_slice_upper_2279 :
    gridThreeSlice 1139 1139 256 ≤ 77679037667 := by
  have h := gridThreeSlice_le_base 1139 1139 256
  rw [gridThree_base_slice_2279] at h
  exact h

theorem gridThree_base_slice_2280 :
    gridThreeBaseSlice 1139 1395 256 = 27703780635 := by
  decide +kernel

theorem gridThree_slice_upper_2280 :
    gridThreeSlice 1139 1395 256 ≤ 27703780635 := by
  have h := gridThreeSlice_le_base 1139 1395 256
  rw [gridThree_base_slice_2280] at h
  exact h

theorem gridThree_base_slice_2281 :
    gridThreeBaseSlice 1140 1140 256 = 78332695257 := by
  decide +kernel

theorem gridThree_slice_upper_2281 :
    gridThreeSlice 1140 1140 256 ≤ 78332695257 := by
  have h := gridThreeSlice_le_base 1140 1140 256
  rw [gridThree_base_slice_2281] at h
  exact h

theorem gridThree_base_slice_2282 :
    gridThreeBaseSlice 1140 1396 256 = 27038127168 := by
  decide +kernel

theorem gridThree_slice_upper_2282 :
    gridThreeSlice 1140 1396 256 ≤ 27038127168 := by
  have h := gridThreeSlice_le_base 1140 1396 256
  rw [gridThree_base_slice_2282] at h
  exact h

theorem gridThree_base_slice_2283 :
    gridThreeBaseSlice 1141 1141 256 = 78986150975 := by
  decide +kernel

theorem gridThree_slice_upper_2283 :
    gridThreeSlice 1141 1141 256 ≤ 78986150975 := by
  have h := gridThreeSlice_le_base 1141 1141 256
  rw [gridThree_base_slice_2283] at h
  exact h

theorem gridThree_base_slice_2284 :
    gridThreeBaseSlice 1141 1397 256 = 26701708584 := by
  decide +kernel

theorem gridThree_slice_upper_2284 :
    gridThreeSlice 1141 1397 256 ≤ 26701708584 := by
  have h := gridThreeSlice_le_base 1141 1397 256
  rw [gridThree_base_slice_2284] at h
  exact h

theorem gridThree_base_slice_2285 :
    gridThreeBaseSlice 1142 1142 256 = 79639407813 := by
  decide +kernel

theorem gridThree_slice_upper_2285 :
    gridThreeSlice 1142 1142 256 ≤ 79639407813 := by
  have h := gridThreeSlice_le_base 1142 1142 256
  rw [gridThree_base_slice_2285] at h
  exact h

theorem gridThree_base_slice_2286 :
    gridThreeBaseSlice 1142 1398 256 = 26036678856 := by
  decide +kernel

theorem gridThree_slice_upper_2286 :
    gridThreeSlice 1142 1398 256 ≤ 26036678856 := by
  have h := gridThreeSlice_le_base 1142 1398 256
  rw [gridThree_base_slice_2286] at h
  exact h

theorem gridThree_base_slice_2287 :
    gridThreeBaseSlice 1143 1143 256 = 80292468781 := by
  decide +kernel

theorem gridThree_slice_upper_2287 :
    gridThreeSlice 1143 1143 256 ≤ 80292468781 := by
  have h := gridThreeSlice_le_base 1143 1143 256
  rw [gridThree_base_slice_2287] at h
  exact h

theorem gridThree_base_slice_2288 :
    gridThreeBaseSlice 1143 1399 256 = 25700747625 := by
  decide +kernel

theorem gridThree_slice_upper_2288 :
    gridThreeSlice 1143 1399 256 ≤ 25700747625 := by
  have h := gridThreeSlice_le_base 1143 1399 256
  rw [gridThree_base_slice_2288] at h
  exact h

theorem gridThree_base_slice_2289 :
    gridThreeBaseSlice 1144 1144 256 = 80945336884 := by
  decide +kernel

theorem gridThree_slice_upper_2289 :
    gridThreeSlice 1144 1144 256 ≤ 80945336884 := by
  have h := gridThreeSlice_le_base 1144 1144 256
  rw [gridThree_base_slice_2289] at h
  exact h

theorem gridThree_base_slice_2290 :
    gridThreeBaseSlice 1144 1400 256 = 25036330757 := by
  decide +kernel

theorem gridThree_slice_upper_2290 :
    gridThreeSlice 1144 1400 256 ≤ 25036330757 := by
  have h := gridThreeSlice_le_base 1144 1400 256
  rw [gridThree_base_slice_2290] at h
  exact h

theorem gridThree_base_slice_2291 :
    gridThreeBaseSlice 1145 1145 256 = 81598015108 := by
  decide +kernel

theorem gridThree_slice_upper_2291 :
    gridThreeSlice 1145 1145 256 ≤ 81598015108 := by
  have h := gridThreeSlice_le_base 1145 1145 256
  rw [gridThree_base_slice_2291] at h
  exact h

theorem gridThree_base_slice_2292 :
    gridThreeBaseSlice 1145 1401 256 = 24700877371 := by
  decide +kernel

theorem gridThree_slice_upper_2292 :
    gridThreeSlice 1145 1401 256 ≤ 24700877371 := by
  have h := gridThreeSlice_le_base 1145 1401 256
  rw [gridThree_base_slice_2292] at h
  exact h

theorem gridThree_base_slice_2293 :
    gridThreeBaseSlice 1146 1146 256 = 82250506472 := by
  decide +kernel

theorem gridThree_slice_upper_2293 :
    gridThreeSlice 1146 1146 256 ≤ 82250506472 := by
  have h := gridThreeSlice_le_base 1146 1146 256
  rw [gridThree_base_slice_2293] at h
  exact h

theorem gridThree_base_slice_2294 :
    gridThreeBaseSlice 1146 1402 256 = 24037062520 := by
  decide +kernel

theorem gridThree_slice_upper_2294 :
    gridThreeSlice 1146 1402 256 ≤ 24037062520 := by
  have h := gridThreeSlice_le_base 1146 1402 256
  rw [gridThree_base_slice_2294] at h
  exact h

theorem gridThree_base_slice_2295 :
    gridThreeBaseSlice 1147 1147 256 = 82902813957 := by
  decide +kernel

theorem gridThree_slice_upper_2295 :
    gridThreeSlice 1147 1147 256 ≤ 82902813957 := by
  have h := gridThreeSlice_le_base 1147 1147 256
  rw [gridThree_base_slice_2295] at h
  exact h

theorem gridThree_base_slice_2296 :
    gridThreeBaseSlice 1147 1403 256 = 23702077486 := by
  decide +kernel

theorem gridThree_slice_upper_2296 :
    gridThreeSlice 1147 1403 256 ≤ 23702077486 := by
  have h := gridThreeSlice_le_base 1147 1403 256
  rw [gridThree_base_slice_2296] at h
  exact h

theorem gridThree_base_slice_2297 :
    gridThreeBaseSlice 1148 1148 256 = 83554940533 := by
  decide +kernel

theorem gridThree_slice_upper_2297 :
    gridThreeSlice 1148 1148 256 ≤ 83554940533 := by
  have h := gridThreeSlice_le_base 1148 1148 256
  rw [gridThree_base_slice_2297] at h
  exact h

theorem gridThree_base_slice_2298 :
    gridThreeBaseSlice 1148 1404 256 = 23038853828 := by
  decide +kernel

theorem gridThree_slice_upper_2298 :
    gridThreeSlice 1148 1404 256 ≤ 23038853828 := by
  have h := gridThreeSlice_le_base 1148 1404 256
  rw [gridThree_base_slice_2298] at h
  exact h

theorem gridThree_base_slice_2299 :
    gridThreeBaseSlice 1149 1149 256 = 84206889219 := by
  decide +kernel

theorem gridThree_slice_upper_2299 :
    gridThreeSlice 1149 1149 256 ≤ 84206889219 := by
  have h := gridThreeSlice_le_base 1149 1149 256
  rw [gridThree_base_slice_2299] at h
  exact h

theorem gridThree_base_slice_2300 :
    gridThreeBaseSlice 1149 1405 256 = 22704327693 := by
  decide +kernel

theorem gridThree_slice_upper_2300 :
    gridThreeSlice 1149 1405 256 ≤ 22704327693 := by
  have h := gridThreeSlice_le_base 1149 1405 256
  rw [gridThree_base_slice_2300] at h
  exact h

theorem gridThree_base_slice_2301 :
    gridThreeBaseSlice 1150 1150 256 = 84858662974 := by
  decide +kernel

theorem gridThree_slice_upper_2301 :
    gridThreeSlice 1150 1150 256 ≤ 84858662974 := by
  have h := gridThreeSlice_le_base 1150 1150 256
  rw [gridThree_base_slice_2301] at h
  exact h

theorem gridThree_base_slice_2302 :
    gridThreeBaseSlice 1150 1406 256 = 22041684420 := by
  decide +kernel

theorem gridThree_slice_upper_2302 :
    gridThreeSlice 1150 1406 256 ≤ 22041684420 := by
  have h := gridThreeSlice_le_base 1150 1406 256
  rw [gridThree_base_slice_2302] at h
  exact h

theorem gridThree_base_slice_2303 :
    gridThreeBaseSlice 1151 1151 256 = 85510264807 := by
  decide +kernel

theorem gridThree_slice_upper_2303 :
    gridThreeSlice 1151 1151 256 ≤ 85510264807 := by
  have h := gridThreeSlice_le_base 1151 1151 256
  rw [gridThree_base_slice_2303] at h
  exact h

end GoldbachChowla.Certificate
