import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_1024 :
    gridThreeBaseSlice 725 981 256 = 6376602470 := by
  decide +kernel

theorem gridThree_slice_upper_1024 :
    gridThreeSlice 725 981 256 ≤ 6376602470 := by
  have h := gridThreeSlice_le_base 725 981 256
  rw [gridThree_base_slice_1024] at h
  exact h

theorem gridThree_base_slice_1025 :
    gridThreeBaseSlice 725 1237 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1025 :
    gridThreeSlice 725 1237 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 725 1237 256
  rw [gridThree_base_slice_1025] at h
  exact h

theorem gridThree_base_slice_1026 :
    gridThreeBaseSlice 725 1493 256 = 43063663990 := by
  decide +kernel

theorem gridThree_slice_upper_1026 :
    gridThreeSlice 725 1493 256 ≤ 43063663990 := by
  have h := gridThreeSlice_le_base 725 1493 256
  rw [gridThree_base_slice_1026] at h
  exact h

theorem gridThree_base_slice_1027 :
    gridThreeBaseSlice 726 726 256 = 40617315166 := by
  decide +kernel

theorem gridThree_slice_upper_1027 :
    gridThreeSlice 726 726 256 ≤ 40617315166 := by
  have h := gridThreeSlice_le_base 726 726 256
  rw [gridThree_base_slice_1027] at h
  exact h

theorem gridThree_base_slice_1028 :
    gridThreeBaseSlice 726 982 256 = 6226067618 := by
  decide +kernel

theorem gridThree_slice_upper_1028 :
    gridThreeSlice 726 982 256 ≤ 6226067618 := by
  have h := gridThreeSlice_le_base 726 982 256
  rw [gridThree_base_slice_1028] at h
  exact h

theorem gridThree_base_slice_1029 :
    gridThreeBaseSlice 726 1238 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1029 :
    gridThreeSlice 726 1238 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 726 1238 256
  rw [gridThree_base_slice_1029] at h
  exact h

theorem gridThree_base_slice_1030 :
    gridThreeBaseSlice 726 1494 256 = 43030968985 := by
  decide +kernel

theorem gridThree_slice_upper_1030 :
    gridThreeSlice 726 1494 256 ≤ 43030968985 := by
  have h := gridThreeSlice_le_base 726 1494 256
  rw [gridThree_base_slice_1030] at h
  exact h

theorem gridThree_base_slice_1031 :
    gridThreeBaseSlice 727 727 256 = 40545598304 := by
  decide +kernel

theorem gridThree_slice_upper_1031 :
    gridThreeSlice 727 727 256 ≤ 40545598304 := by
  have h := gridThreeSlice_le_base 727 727 256
  rw [gridThree_base_slice_1031] at h
  exact h

theorem gridThree_base_slice_1032 :
    gridThreeBaseSlice 727 983 256 = 6075915058 := by
  decide +kernel

theorem gridThree_slice_upper_1032 :
    gridThreeSlice 727 983 256 ≤ 6075915058 := by
  have h := gridThreeSlice_le_base 727 983 256
  rw [gridThree_base_slice_1032] at h
  exact h

theorem gridThree_base_slice_1033 :
    gridThreeBaseSlice 727 1239 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1033 :
    gridThreeSlice 727 1239 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 727 1239 256
  rw [gridThree_base_slice_1033] at h
  exact h

theorem gridThree_base_slice_1034 :
    gridThreeBaseSlice 727 1495 256 = 43395508902 := by
  decide +kernel

theorem gridThree_slice_upper_1034 :
    gridThreeSlice 727 1495 256 ≤ 43395508902 := by
  have h := gridThreeSlice_le_base 727 1495 256
  rw [gridThree_base_slice_1034] at h
  exact h

theorem gridThree_base_slice_1035 :
    gridThreeBaseSlice 728 728 256 = 40474168191 := by
  decide +kernel

theorem gridThree_slice_upper_1035 :
    gridThreeSlice 728 728 256 ≤ 40474168191 := by
  have h := gridThreeSlice_le_base 728 728 256
  rw [gridThree_base_slice_1035] at h
  exact h

theorem gridThree_base_slice_1036 :
    gridThreeBaseSlice 728 984 256 = 5926142867 := by
  decide +kernel

theorem gridThree_slice_upper_1036 :
    gridThreeSlice 728 984 256 ≤ 5926142867 := by
  have h := gridThreeSlice_le_base 728 984 256
  rw [gridThree_base_slice_1036] at h
  exact h

theorem gridThree_base_slice_1037 :
    gridThreeBaseSlice 728 1240 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1037 :
    gridThreeSlice 728 1240 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 728 1240 256
  rw [gridThree_base_slice_1037] at h
  exact h

theorem gridThree_base_slice_1038 :
    gridThreeBaseSlice 728 1496 256 = 43362748915 := by
  decide +kernel

theorem gridThree_slice_upper_1038 :
    gridThreeSlice 728 1496 256 ≤ 43362748915 := by
  have h := gridThreeSlice_le_base 728 1496 256
  rw [gridThree_base_slice_1038] at h
  exact h

theorem gridThree_base_slice_1039 :
    gridThreeBaseSlice 729 729 256 = 40403023457 := by
  decide +kernel

theorem gridThree_slice_upper_1039 :
    gridThreeSlice 729 729 256 ≤ 40403023457 := by
  have h := gridThreeSlice_le_base 729 729 256
  rw [gridThree_base_slice_1039] at h
  exact h

theorem gridThree_base_slice_1040 :
    gridThreeBaseSlice 729 985 256 = 5776749152 := by
  decide +kernel

theorem gridThree_slice_upper_1040 :
    gridThreeSlice 729 985 256 ≤ 5776749152 := by
  have h := gridThreeSlice_le_base 729 985 256
  rw [gridThree_base_slice_1040] at h
  exact h

theorem gridThree_base_slice_1041 :
    gridThreeBaseSlice 729 1241 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1041 :
    gridThreeSlice 729 1241 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 729 1241 256
  rw [gridThree_base_slice_1041] at h
  exact h

theorem gridThree_base_slice_1042 :
    gridThreeBaseSlice 729 1497 256 = 43726605237 := by
  decide +kernel

theorem gridThree_slice_upper_1042 :
    gridThreeSlice 729 1497 256 ≤ 43726605237 := by
  have h := gridThreeSlice_le_base 729 1497 256
  rw [gridThree_base_slice_1042] at h
  exact h

theorem gridThree_base_slice_1043 :
    gridThreeBaseSlice 730 730 256 = 40332162746 := by
  decide +kernel

theorem gridThree_slice_upper_1043 :
    gridThreeSlice 730 730 256 ≤ 40332162746 := by
  have h := gridThreeSlice_le_base 730 730 256
  rw [gridThree_base_slice_1043] at h
  exact h

theorem gridThree_base_slice_1044 :
    gridThreeBaseSlice 730 986 256 = 5627731998 := by
  decide +kernel

theorem gridThree_slice_upper_1044 :
    gridThreeSlice 730 986 256 ≤ 5627731998 := by
  have h := gridThreeSlice_le_base 730 986 256
  rw [gridThree_base_slice_1044] at h
  exact h

theorem gridThree_base_slice_1045 :
    gridThreeBaseSlice 730 1242 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1045 :
    gridThreeSlice 730 1242 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 730 1242 256
  rw [gridThree_base_slice_1045] at h
  exact h

theorem gridThree_base_slice_1046 :
    gridThreeBaseSlice 730 1498 256 = 43693782870 := by
  decide +kernel

theorem gridThree_slice_upper_1046 :
    gridThreeSlice 730 1498 256 ≤ 43693782870 := by
  have h := gridThreeSlice_le_base 730 1498 256
  rw [gridThree_base_slice_1046] at h
  exact h

theorem gridThree_base_slice_1047 :
    gridThreeBaseSlice 731 731 256 = 40261584680 := by
  decide +kernel

theorem gridThree_slice_upper_1047 :
    gridThreeSlice 731 731 256 ≤ 40261584680 := by
  have h := gridThreeSlice_le_base 731 731 256
  rw [gridThree_base_slice_1047] at h
  exact h

theorem gridThree_base_slice_1048 :
    gridThreeBaseSlice 731 987 256 = 5479089535 := by
  decide +kernel

theorem gridThree_slice_upper_1048 :
    gridThreeSlice 731 987 256 ≤ 5479089535 := by
  have h := gridThreeSlice_le_base 731 987 256
  rw [gridThree_base_slice_1048] at h
  exact h

theorem gridThree_base_slice_1049 :
    gridThreeBaseSlice 731 1243 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1049 :
    gridThreeSlice 731 1243 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 731 1243 256
  rw [gridThree_base_slice_1049] at h
  exact h

theorem gridThree_base_slice_1050 :
    gridThreeBaseSlice 731 1499 256 = 44056962417 := by
  decide +kernel

theorem gridThree_slice_upper_1050 :
    gridThreeSlice 731 1499 256 ≤ 44056962417 := by
  have h := gridThreeSlice_le_base 731 1499 256
  rw [gridThree_base_slice_1050] at h
  exact h

theorem gridThree_base_slice_1051 :
    gridThreeBaseSlice 732 732 256 = 40191287915 := by
  decide +kernel

theorem gridThree_slice_upper_1051 :
    gridThreeSlice 732 732 256 ≤ 40191287915 := by
  have h := gridThreeSlice_le_base 732 732 256
  rw [gridThree_base_slice_1051] at h
  exact h

theorem gridThree_base_slice_1052 :
    gridThreeBaseSlice 732 988 256 = 5330819879 := by
  decide +kernel

theorem gridThree_slice_upper_1052 :
    gridThreeSlice 732 988 256 ≤ 5330819879 := by
  have h := gridThreeSlice_le_base 732 988 256
  rw [gridThree_base_slice_1052] at h
  exact h

theorem gridThree_base_slice_1053 :
    gridThreeBaseSlice 732 1244 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1053 :
    gridThreeSlice 732 1244 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 732 1244 256
  rw [gridThree_base_slice_1053] at h
  exact h

theorem gridThree_base_slice_1054 :
    gridThreeBaseSlice 732 1500 256 = 44024080240 := by
  decide +kernel

theorem gridThree_slice_upper_1054 :
    gridThreeSlice 732 1500 256 ≤ 44024080240 := by
  have h := gridThreeSlice_le_base 732 1500 256
  rw [gridThree_base_slice_1054] at h
  exact h

theorem gridThree_base_slice_1055 :
    gridThreeBaseSlice 733 733 256 = 40121271087 := by
  decide +kernel

theorem gridThree_slice_upper_1055 :
    gridThreeSlice 733 733 256 ≤ 40121271087 := by
  have h := gridThreeSlice_le_base 733 733 256
  rw [gridThree_base_slice_1055] at h
  exact h

theorem gridThree_base_slice_1056 :
    gridThreeBaseSlice 733 989 256 = 5182921165 := by
  decide +kernel

theorem gridThree_slice_upper_1056 :
    gridThreeSlice 733 989 256 ≤ 5182921165 := by
  have h := gridThreeSlice_le_base 733 989 256
  rw [gridThree_base_slice_1056] at h
  exact h

theorem gridThree_base_slice_1057 :
    gridThreeBaseSlice 733 1245 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1057 :
    gridThreeSlice 733 1245 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 733 1245 256
  rw [gridThree_base_slice_1057] at h
  exact h

theorem gridThree_base_slice_1058 :
    gridThreeBaseSlice 733 1501 256 = 44386589779 := by
  decide +kernel

theorem gridThree_slice_upper_1058 :
    gridThreeSlice 733 1501 256 ≤ 44386589779 := by
  have h := gridThreeSlice_le_base 733 1501 256
  rw [gridThree_base_slice_1058] at h
  exact h

theorem gridThree_base_slice_1059 :
    gridThreeBaseSlice 734 734 256 = 40051532885 := by
  decide +kernel

theorem gridThree_slice_upper_1059 :
    gridThreeSlice 734 734 256 ≤ 40051532885 := by
  have h := gridThreeSlice_le_base 734 734 256
  rw [gridThree_base_slice_1059] at h
  exact h

theorem gridThree_base_slice_1060 :
    gridThreeBaseSlice 734 990 256 = 5035391534 := by
  decide +kernel

theorem gridThree_slice_upper_1060 :
    gridThreeSlice 734 990 256 ≤ 5035391534 := by
  have h := gridThreeSlice_le_base 734 990 256
  rw [gridThree_base_slice_1060] at h
  exact h

theorem gridThree_base_slice_1061 :
    gridThreeBaseSlice 734 1246 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1061 :
    gridThreeSlice 734 1246 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 734 1246 256
  rw [gridThree_base_slice_1061] at h
  exact h

theorem gridThree_base_slice_1062 :
    gridThreeBaseSlice 734 1502 256 = 44353650336 := by
  decide +kernel

theorem gridThree_slice_upper_1062 :
    gridThreeSlice 734 1502 256 ≤ 44353650336 := by
  have h := gridThreeSlice_le_base 734 1502 256
  rw [gridThree_base_slice_1062] at h
  exact h

theorem gridThree_base_slice_1063 :
    gridThreeBaseSlice 735 735 256 = 39982071964 := by
  decide +kernel

theorem gridThree_slice_upper_1063 :
    gridThreeSlice 735 735 256 ≤ 39982071964 := by
  have h := gridThreeSlice_le_base 735 735 256
  rw [gridThree_base_slice_1063] at h
  exact h

theorem gridThree_base_slice_1064 :
    gridThreeBaseSlice 735 991 256 = 4888229150 := by
  decide +kernel

theorem gridThree_slice_upper_1064 :
    gridThreeSlice 735 991 256 ≤ 4888229150 := by
  have h := gridThreeSlice_le_base 735 991 256
  rw [gridThree_base_slice_1064] at h
  exact h

theorem gridThree_base_slice_1065 :
    gridThreeBaseSlice 735 1247 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1065 :
    gridThreeSlice 735 1247 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 735 1247 256
  rw [gridThree_base_slice_1065] at h
  exact h

theorem gridThree_base_slice_1066 :
    gridThreeBaseSlice 735 1503 256 = 44715496555 := by
  decide +kernel

theorem gridThree_slice_upper_1066 :
    gridThreeSlice 735 1503 256 ≤ 44715496555 := by
  have h := gridThreeSlice_le_base 735 1503 256
  rw [gridThree_base_slice_1066] at h
  exact h

theorem gridThree_base_slice_1067 :
    gridThreeBaseSlice 736 736 256 = 39912887028 := by
  decide +kernel

theorem gridThree_slice_upper_1067 :
    gridThreeSlice 736 736 256 ≤ 39912887028 := by
  have h := gridThreeSlice_le_base 736 736 256
  rw [gridThree_base_slice_1067] at h
  exact h

theorem gridThree_base_slice_1068 :
    gridThreeBaseSlice 736 992 256 = 4741432168 := by
  decide +kernel

theorem gridThree_slice_upper_1068 :
    gridThreeSlice 736 992 256 ≤ 4741432168 := by
  have h := gridThreeSlice_le_base 736 992 256
  rw [gridThree_base_slice_1068] at h
  exact h

theorem gridThree_base_slice_1069 :
    gridThreeBaseSlice 736 1248 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1069 :
    gridThreeSlice 736 1248 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 736 1248 256
  rw [gridThree_base_slice_1069] at h
  exact h

theorem gridThree_base_slice_1070 :
    gridThreeBaseSlice 736 1504 256 = 44682502367 := by
  decide +kernel

theorem gridThree_slice_upper_1070 :
    gridThreeSlice 736 1504 256 ≤ 44682502367 := by
  have h := gridThreeSlice_le_base 736 1504 256
  rw [gridThree_base_slice_1070] at h
  exact h

theorem gridThree_base_slice_1071 :
    gridThreeBaseSlice 737 737 256 = 39843976747 := by
  decide +kernel

theorem gridThree_slice_upper_1071 :
    gridThreeSlice 737 737 256 ≤ 39843976747 := by
  have h := gridThreeSlice_le_base 737 737 256
  rw [gridThree_base_slice_1071] at h
  exact h

theorem gridThree_base_slice_1072 :
    gridThreeBaseSlice 737 993 256 = 4594998771 := by
  decide +kernel

theorem gridThree_slice_upper_1072 :
    gridThreeSlice 737 993 256 ≤ 4594998771 := by
  have h := gridThreeSlice_le_base 737 993 256
  rw [gridThree_base_slice_1072] at h
  exact h

theorem gridThree_base_slice_1073 :
    gridThreeBaseSlice 737 1249 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1073 :
    gridThreeSlice 737 1249 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 737 1249 256
  rw [gridThree_base_slice_1073] at h
  exact h

theorem gridThree_base_slice_1074 :
    gridThreeBaseSlice 737 1505 256 = 45043691889 := by
  decide +kernel

theorem gridThree_slice_upper_1074 :
    gridThreeSlice 737 1505 256 ≤ 45043691889 := by
  have h := gridThreeSlice_le_base 737 1505 256
  rw [gridThree_base_slice_1074] at h
  exact h

theorem gridThree_base_slice_1075 :
    gridThreeBaseSlice 738 738 256 = 39775339820 := by
  decide +kernel

theorem gridThree_slice_upper_1075 :
    gridThreeSlice 738 738 256 ≤ 39775339820 := by
  have h := gridThreeSlice_le_base 738 738 256
  rw [gridThree_base_slice_1075] at h
  exact h

theorem gridThree_base_slice_1076 :
    gridThreeBaseSlice 738 994 256 = 4448927137 := by
  decide +kernel

theorem gridThree_slice_upper_1076 :
    gridThreeSlice 738 994 256 ≤ 4448927137 := by
  have h := gridThreeSlice_le_base 738 994 256
  rw [gridThree_base_slice_1076] at h
  exact h

theorem gridThree_base_slice_1077 :
    gridThreeBaseSlice 738 1250 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1077 :
    gridThreeSlice 738 1250 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 738 1250 256
  rw [gridThree_base_slice_1077] at h
  exact h

theorem gridThree_base_slice_1078 :
    gridThreeBaseSlice 738 1506 256 = 45010645444 := by
  decide +kernel

theorem gridThree_slice_upper_1078 :
    gridThreeSlice 738 1506 256 ≤ 45010645444 := by
  have h := gridThreeSlice_le_base 738 1506 256
  rw [gridThree_base_slice_1078] at h
  exact h

theorem gridThree_base_slice_1079 :
    gridThreeBaseSlice 739 739 256 = 39706974954 := by
  decide +kernel

theorem gridThree_slice_upper_1079 :
    gridThreeSlice 739 739 256 ≤ 39706974954 := by
  have h := gridThreeSlice_le_base 739 739 256
  rw [gridThree_base_slice_1079] at h
  exact h

theorem gridThree_base_slice_1080 :
    gridThreeBaseSlice 739 995 256 = 4303215460 := by
  decide +kernel

theorem gridThree_slice_upper_1080 :
    gridThreeSlice 739 995 256 ≤ 4303215460 := by
  have h := gridThreeSlice_le_base 739 995 256
  rw [gridThree_base_slice_1080] at h
  exact h

theorem gridThree_base_slice_1081 :
    gridThreeBaseSlice 739 1251 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1081 :
    gridThreeSlice 739 1251 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 739 1251 256
  rw [gridThree_base_slice_1081] at h
  exact h

theorem gridThree_base_slice_1082 :
    gridThreeBaseSlice 739 1507 256 = 45371184858 := by
  decide +kernel

theorem gridThree_slice_upper_1082 :
    gridThreeSlice 739 1507 256 ≤ 45371184858 := by
  have h := gridThreeSlice_le_base 739 1507 256
  rw [gridThree_base_slice_1082] at h
  exact h

theorem gridThree_base_slice_1083 :
    gridThreeBaseSlice 740 740 256 = 39638880881 := by
  decide +kernel

theorem gridThree_slice_upper_1083 :
    gridThreeSlice 740 740 256 ≤ 39638880881 := by
  have h := gridThreeSlice_le_base 740 740 256
  rw [gridThree_base_slice_1083] at h
  exact h

theorem gridThree_base_slice_1084 :
    gridThreeBaseSlice 740 996 256 = 4157861942 := by
  decide +kernel

theorem gridThree_slice_upper_1084 :
    gridThreeSlice 740 996 256 ≤ 4157861942 := by
  have h := gridThreeSlice_le_base 740 996 256
  rw [gridThree_base_slice_1084] at h
  exact h

theorem gridThree_base_slice_1085 :
    gridThreeBaseSlice 740 1252 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1085 :
    gridThreeSlice 740 1252 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 740 1252 256
  rw [gridThree_base_slice_1085] at h
  exact h

theorem gridThree_base_slice_1086 :
    gridThreeBaseSlice 740 1508 256 = 45338088624 := by
  decide +kernel

theorem gridThree_slice_upper_1086 :
    gridThreeSlice 740 1508 256 ≤ 45338088624 := by
  have h := gridThreeSlice_le_base 740 1508 256
  rw [gridThree_base_slice_1086] at h
  exact h

theorem gridThree_base_slice_1087 :
    gridThreeBaseSlice 741 741 256 = 39571056297 := by
  decide +kernel

theorem gridThree_slice_upper_1087 :
    gridThreeSlice 741 741 256 ≤ 39571056297 := by
  have h := gridThreeSlice_le_base 741 741 256
  rw [gridThree_base_slice_1087] at h
  exact h

theorem gridThree_base_slice_1088 :
    gridThreeBaseSlice 741 997 256 = 4012864804 := by
  decide +kernel

theorem gridThree_slice_upper_1088 :
    gridThreeSlice 741 997 256 ≤ 4012864804 := by
  have h := gridThreeSlice_le_base 741 997 256
  rw [gridThree_base_slice_1088] at h
  exact h

theorem gridThree_base_slice_1089 :
    gridThreeBaseSlice 741 1253 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1089 :
    gridThreeSlice 741 1253 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 741 1253 256
  rw [gridThree_base_slice_1089] at h
  exact h

theorem gridThree_base_slice_1090 :
    gridThreeBaseSlice 741 1509 256 = 45697984456 := by
  decide +kernel

theorem gridThree_slice_upper_1090 :
    gridThreeSlice 741 1509 256 ≤ 45697984456 := by
  have h := gridThreeSlice_le_base 741 1509 256
  rw [gridThree_base_slice_1090] at h
  exact h

theorem gridThree_base_slice_1091 :
    gridThreeBaseSlice 742 742 256 = 39503499965 := by
  decide +kernel

theorem gridThree_slice_upper_1091 :
    gridThreeSlice 742 742 256 ≤ 39503499965 := by
  have h := gridThreeSlice_le_base 742 742 256
  rw [gridThree_base_slice_1091] at h
  exact h

theorem gridThree_base_slice_1092 :
    gridThreeBaseSlice 742 998 256 = 3868222260 := by
  decide +kernel

theorem gridThree_slice_upper_1092 :
    gridThreeSlice 742 998 256 ≤ 3868222260 := by
  have h := gridThreeSlice_le_base 742 998 256
  rw [gridThree_base_slice_1092] at h
  exact h

theorem gridThree_base_slice_1093 :
    gridThreeBaseSlice 742 1254 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1093 :
    gridThreeSlice 742 1254 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 742 1254 256
  rw [gridThree_base_slice_1093] at h
  exact h

theorem gridThree_base_slice_1094 :
    gridThreeBaseSlice 742 1510 256 = 45664840847 := by
  decide +kernel

theorem gridThree_slice_upper_1094 :
    gridThreeSlice 742 1510 256 ≤ 45664840847 := by
  have h := gridThreeSlice_le_base 742 1510 256
  rw [gridThree_base_slice_1094] at h
  exact h

theorem gridThree_base_slice_1095 :
    gridThreeBaseSlice 743 743 256 = 39436210608 := by
  decide +kernel

theorem gridThree_slice_upper_1095 :
    gridThreeSlice 743 743 256 ≤ 39436210608 := by
  have h := gridThreeSlice_le_base 743 743 256
  rw [gridThree_base_slice_1095] at h
  exact h

theorem gridThree_base_slice_1096 :
    gridThreeBaseSlice 743 999 256 = 3723932551 := by
  decide +kernel

theorem gridThree_slice_upper_1096 :
    gridThreeSlice 743 999 256 ≤ 3723932551 := by
  have h := gridThreeSlice_le_base 743 999 256
  rw [gridThree_base_slice_1096] at h
  exact h

theorem gridThree_base_slice_1097 :
    gridThreeBaseSlice 743 1255 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1097 :
    gridThreeSlice 743 1255 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 743 1255 256
  rw [gridThree_base_slice_1097] at h
  exact h

theorem gridThree_base_slice_1098 :
    gridThreeBaseSlice 743 1511 256 = 46024099562 := by
  decide +kernel

theorem gridThree_slice_upper_1098 :
    gridThreeSlice 743 1511 256 ≤ 46024099562 := by
  have h := gridThreeSlice_le_base 743 1511 256
  rw [gridThree_base_slice_1098] at h
  exact h

theorem gridThree_base_slice_1099 :
    gridThreeBaseSlice 744 744 256 = 39369186965 := by
  decide +kernel

theorem gridThree_slice_upper_1099 :
    gridThreeSlice 744 744 256 ≤ 39369186965 := by
  have h := gridThreeSlice_le_base 744 744 256
  rw [gridThree_base_slice_1099] at h
  exact h

theorem gridThree_base_slice_1100 :
    gridThreeBaseSlice 744 1000 256 = 3579993912 := by
  decide +kernel

theorem gridThree_slice_upper_1100 :
    gridThreeSlice 744 1000 256 ≤ 3579993912 := by
  have h := gridThreeSlice_le_base 744 1000 256
  rw [gridThree_base_slice_1100] at h
  exact h

theorem gridThree_base_slice_1101 :
    gridThreeBaseSlice 744 1256 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1101 :
    gridThreeSlice 744 1256 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 744 1256 256
  rw [gridThree_base_slice_1101] at h
  exact h

theorem gridThree_base_slice_1102 :
    gridThreeBaseSlice 744 1512 256 = 45990910999 := by
  decide +kernel

theorem gridThree_slice_upper_1102 :
    gridThreeSlice 744 1512 256 ≤ 45990910999 := by
  have h := gridThreeSlice_le_base 744 1512 256
  rw [gridThree_base_slice_1102] at h
  exact h

theorem gridThree_base_slice_1103 :
    gridThreeBaseSlice 745 745 256 = 39302427800 := by
  decide +kernel

theorem gridThree_slice_upper_1103 :
    gridThreeSlice 745 745 256 ≤ 39302427800 := by
  have h := gridThreeSlice_le_base 745 745 256
  rw [gridThree_base_slice_1103] at h
  exact h

theorem gridThree_base_slice_1104 :
    gridThreeBaseSlice 745 1001 256 = 3436404594 := by
  decide +kernel

theorem gridThree_slice_upper_1104 :
    gridThreeSlice 745 1001 256 ≤ 3436404594 := by
  have h := gridThreeSlice_le_base 745 1001 256
  rw [gridThree_base_slice_1104] at h
  exact h

theorem gridThree_base_slice_1105 :
    gridThreeBaseSlice 745 1257 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1105 :
    gridThreeSlice 745 1257 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 745 1257 256
  rw [gridThree_base_slice_1105] at h
  exact h

theorem gridThree_base_slice_1106 :
    gridThreeBaseSlice 745 1513 256 = 46349538992 := by
  decide +kernel

theorem gridThree_slice_upper_1106 :
    gridThreeSlice 745 1513 256 ≤ 46349538992 := by
  have h := gridThreeSlice_le_base 745 1513 256
  rw [gridThree_base_slice_1106] at h
  exact h

theorem gridThree_base_slice_1107 :
    gridThreeBaseSlice 746 746 256 = 39235931874 := by
  decide +kernel

theorem gridThree_slice_upper_1107 :
    gridThreeSlice 746 746 256 ≤ 39235931874 := by
  have h := gridThreeSlice_le_base 746 746 256
  rw [gridThree_base_slice_1107] at h
  exact h

theorem gridThree_base_slice_1108 :
    gridThreeBaseSlice 746 1002 256 = 3293162862 := by
  decide +kernel

theorem gridThree_slice_upper_1108 :
    gridThreeSlice 746 1002 256 ≤ 3293162862 := by
  have h := gridThreeSlice_le_base 746 1002 256
  rw [gridThree_base_slice_1108] at h
  exact h

theorem gridThree_base_slice_1109 :
    gridThreeBaseSlice 746 1258 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1109 :
    gridThreeSlice 746 1258 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 746 1258 256
  rw [gridThree_base_slice_1109] at h
  exact h

theorem gridThree_base_slice_1110 :
    gridThreeBaseSlice 746 1514 256 = 46316307867 := by
  decide +kernel

theorem gridThree_slice_upper_1110 :
    gridThreeSlice 746 1514 256 ≤ 46316307867 := by
  have h := gridThreeSlice_le_base 746 1514 256
  rw [gridThree_base_slice_1110] at h
  exact h

theorem gridThree_base_slice_1111 :
    gridThreeBaseSlice 747 747 256 = 39169697967 := by
  decide +kernel

theorem gridThree_slice_upper_1111 :
    gridThreeSlice 747 747 256 ≤ 39169697967 := by
  have h := gridThreeSlice_le_base 747 747 256
  rw [gridThree_base_slice_1111] at h
  exact h

theorem gridThree_base_slice_1112 :
    gridThreeBaseSlice 747 1003 256 = 3150266980 := by
  decide +kernel

theorem gridThree_slice_upper_1112 :
    gridThreeSlice 747 1003 256 ≤ 3150266980 := by
  have h := gridThreeSlice_le_base 747 1003 256
  rw [gridThree_base_slice_1112] at h
  exact h

theorem gridThree_base_slice_1113 :
    gridThreeBaseSlice 747 1259 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1113 :
    gridThreeSlice 747 1259 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 747 1259 256
  rw [gridThree_base_slice_1113] at h
  exact h

theorem gridThree_base_slice_1114 :
    gridThreeBaseSlice 747 1515 256 = 46674311498 := by
  decide +kernel

theorem gridThree_slice_upper_1114 :
    gridThreeSlice 747 1515 256 ≤ 46674311498 := by
  have h := gridThreeSlice_le_base 747 1515 256
  rw [gridThree_base_slice_1114] at h
  exact h

theorem gridThree_base_slice_1115 :
    gridThreeBaseSlice 748 748 256 = 39103724854 := by
  decide +kernel

theorem gridThree_slice_upper_1115 :
    gridThreeSlice 748 748 256 ≤ 39103724854 := by
  have h := gridThreeSlice_le_base 748 748 256
  rw [gridThree_base_slice_1115] at h
  exact h

theorem gridThree_base_slice_1116 :
    gridThreeBaseSlice 748 1004 256 = 3007715230 := by
  decide +kernel

theorem gridThree_slice_upper_1116 :
    gridThreeSlice 748 1004 256 ≤ 3007715230 := by
  have h := gridThreeSlice_le_base 748 1004 256
  rw [gridThree_base_slice_1116] at h
  exact h

theorem gridThree_base_slice_1117 :
    gridThreeBaseSlice 748 1260 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1117 :
    gridThreeSlice 748 1260 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 748 1260 256
  rw [gridThree_base_slice_1117] at h
  exact h

theorem gridThree_base_slice_1118 :
    gridThreeBaseSlice 748 1516 256 = 46641040167 := by
  decide +kernel

theorem gridThree_slice_upper_1118 :
    gridThreeSlice 748 1516 256 ≤ 46641040167 := by
  have h := gridThreeSlice_le_base 748 1516 256
  rw [gridThree_base_slice_1118] at h
  exact h

theorem gridThree_base_slice_1119 :
    gridThreeBaseSlice 749 749 256 = 39038011314 := by
  decide +kernel

theorem gridThree_slice_upper_1119 :
    gridThreeSlice 749 749 256 ≤ 39038011314 := by
  have h := gridThreeSlice_le_base 749 749 256
  rw [gridThree_base_slice_1119] at h
  exact h

theorem gridThree_base_slice_1120 :
    gridThreeBaseSlice 749 1005 256 = 2865505899 := by
  decide +kernel

theorem gridThree_slice_upper_1120 :
    gridThreeSlice 749 1005 256 ≤ 2865505899 := by
  have h := gridThreeSlice_le_base 749 1005 256
  rw [gridThree_base_slice_1120] at h
  exact h

theorem gridThree_base_slice_1121 :
    gridThreeBaseSlice 749 1261 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1121 :
    gridThreeSlice 749 1261 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 749 1261 256
  rw [gridThree_base_slice_1121] at h
  exact h

theorem gridThree_base_slice_1122 :
    gridThreeBaseSlice 749 1517 256 = 46998425719 := by
  decide +kernel

theorem gridThree_slice_upper_1122 :
    gridThreeSlice 749 1517 256 ≤ 46998425719 := by
  have h := gridThreeSlice_le_base 749 1517 256
  rw [gridThree_base_slice_1122] at h
  exact h

theorem gridThree_base_slice_1123 :
    gridThreeBaseSlice 750 750 256 = 38972556145 := by
  decide +kernel

theorem gridThree_slice_upper_1123 :
    gridThreeSlice 750 750 256 ≤ 38972556145 := by
  have h := gridThreeSlice_le_base 750 750 256
  rw [gridThree_base_slice_1123] at h
  exact h

theorem gridThree_base_slice_1124 :
    gridThreeBaseSlice 750 1006 256 = 2723637287 := by
  decide +kernel

theorem gridThree_slice_upper_1124 :
    gridThreeSlice 750 1006 256 ≤ 2723637287 := by
  have h := gridThreeSlice_le_base 750 1006 256
  rw [gridThree_base_slice_1124] at h
  exact h

theorem gridThree_base_slice_1125 :
    gridThreeBaseSlice 750 1262 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1125 :
    gridThreeSlice 750 1262 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 750 1262 256
  rw [gridThree_base_slice_1125] at h
  exact h

theorem gridThree_base_slice_1126 :
    gridThreeBaseSlice 750 1518 256 = 46965116509 := by
  decide +kernel

theorem gridThree_slice_upper_1126 :
    gridThreeSlice 750 1518 256 ≤ 46965116509 := by
  have h := gridThreeSlice_le_base 750 1518 256
  rw [gridThree_base_slice_1126] at h
  exact h

theorem gridThree_base_slice_1127 :
    gridThreeBaseSlice 751 751 256 = 38907358158 := by
  decide +kernel

theorem gridThree_slice_upper_1127 :
    gridThreeSlice 751 751 256 ≤ 38907358158 := by
  have h := gridThreeSlice_le_base 751 751 256
  rw [gridThree_base_slice_1127] at h
  exact h

theorem gridThree_base_slice_1128 :
    gridThreeBaseSlice 751 1007 256 = 2582107695 := by
  decide +kernel

theorem gridThree_slice_upper_1128 :
    gridThreeSlice 751 1007 256 ≤ 2582107695 := by
  have h := gridThreeSlice_le_base 751 1007 256
  rw [gridThree_base_slice_1128] at h
  exact h

theorem gridThree_base_slice_1129 :
    gridThreeBaseSlice 751 1263 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1129 :
    gridThreeSlice 751 1263 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 751 1263 256
  rw [gridThree_base_slice_1129] at h
  exact h

theorem gridThree_base_slice_1130 :
    gridThreeBaseSlice 751 1519 256 = 47321890241 := by
  decide +kernel

theorem gridThree_slice_upper_1130 :
    gridThreeSlice 751 1519 256 ≤ 47321890241 := by
  have h := gridThreeSlice_le_base 751 1519 256
  rw [gridThree_base_slice_1130] at h
  exact h

theorem gridThree_base_slice_1131 :
    gridThreeBaseSlice 752 752 256 = 38842416152 := by
  decide +kernel

theorem gridThree_slice_upper_1131 :
    gridThreeSlice 752 752 256 ≤ 38842416152 := by
  have h := gridThreeSlice_le_base 752 752 256
  rw [gridThree_base_slice_1131] at h
  exact h

theorem gridThree_base_slice_1132 :
    gridThreeBaseSlice 752 1008 256 = 2440915440 := by
  decide +kernel

theorem gridThree_slice_upper_1132 :
    gridThreeSlice 752 1008 256 ≤ 2440915440 := by
  have h := gridThreeSlice_le_base 752 1008 256
  rw [gridThree_base_slice_1132] at h
  exact h

theorem gridThree_base_slice_1133 :
    gridThreeBaseSlice 752 1264 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1133 :
    gridThreeSlice 752 1264 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 752 1264 256
  rw [gridThree_base_slice_1133] at h
  exact h

theorem gridThree_base_slice_1134 :
    gridThreeBaseSlice 752 1520 256 = 47288545462 := by
  decide +kernel

theorem gridThree_slice_upper_1134 :
    gridThreeSlice 752 1520 256 ≤ 47288545462 := by
  have h := gridThreeSlice_le_base 752 1520 256
  rw [gridThree_base_slice_1134] at h
  exact h

theorem gridThree_base_slice_1135 :
    gridThreeBaseSlice 753 753 256 = 38777728949 := by
  decide +kernel

theorem gridThree_slice_upper_1135 :
    gridThreeSlice 753 753 256 ≤ 38777728949 := by
  have h := gridThreeSlice_le_base 753 753 256
  rw [gridThree_base_slice_1135] at h
  exact h

theorem gridThree_base_slice_1136 :
    gridThreeBaseSlice 753 1009 256 = 2300058843 := by
  decide +kernel

theorem gridThree_slice_upper_1136 :
    gridThreeSlice 753 1009 256 ≤ 2300058843 := by
  have h := gridThreeSlice_le_base 753 1009 256
  rw [gridThree_base_slice_1136] at h
  exact h

theorem gridThree_base_slice_1137 :
    gridThreeBaseSlice 753 1265 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1137 :
    gridThreeSlice 753 1265 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 753 1265 256
  rw [gridThree_base_slice_1137] at h
  exact h

theorem gridThree_base_slice_1138 :
    gridThreeBaseSlice 753 1521 256 = 47644713551 := by
  decide +kernel

theorem gridThree_slice_upper_1138 :
    gridThreeSlice 753 1521 256 ≤ 47644713551 := by
  have h := gridThreeSlice_le_base 753 1521 256
  rw [gridThree_base_slice_1138] at h
  exact h

theorem gridThree_base_slice_1139 :
    gridThreeBaseSlice 754 754 256 = 38713295367 := by
  decide +kernel

theorem gridThree_slice_upper_1139 :
    gridThreeSlice 754 754 256 ≤ 38713295367 := by
  have h := gridThreeSlice_le_base 754 754 256
  rw [gridThree_base_slice_1139] at h
  exact h

theorem gridThree_base_slice_1140 :
    gridThreeBaseSlice 754 1010 256 = 2159536238 := by
  decide +kernel

theorem gridThree_slice_upper_1140 :
    gridThreeSlice 754 1010 256 ≤ 2159536238 := by
  have h := gridThreeSlice_le_base 754 1010 256
  rw [gridThree_base_slice_1140] at h
  exact h

theorem gridThree_base_slice_1141 :
    gridThreeBaseSlice 754 1266 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1141 :
    gridThreeSlice 754 1266 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 754 1266 256
  rw [gridThree_base_slice_1141] at h
  exact h

theorem gridThree_base_slice_1142 :
    gridThreeBaseSlice 754 1522 256 = 47611335496 := by
  decide +kernel

theorem gridThree_slice_upper_1142 :
    gridThreeSlice 754 1522 256 ≤ 47611335496 := by
  have h := gridThreeSlice_le_base 754 1522 256
  rw [gridThree_base_slice_1142] at h
  exact h

theorem gridThree_base_slice_1143 :
    gridThreeBaseSlice 755 755 256 = 38649114255 := by
  decide +kernel

theorem gridThree_slice_upper_1143 :
    gridThreeSlice 755 755 256 ≤ 38649114255 := by
  have h := gridThreeSlice_le_base 755 755 256
  rw [gridThree_base_slice_1143] at h
  exact h

theorem gridThree_base_slice_1144 :
    gridThreeBaseSlice 755 1011 256 = 2019345968 := by
  decide +kernel

theorem gridThree_slice_upper_1144 :
    gridThreeSlice 755 1011 256 ≤ 2019345968 := by
  have h := gridThreeSlice_le_base 755 1011 256
  rw [gridThree_base_slice_1144] at h
  exact h

theorem gridThree_base_slice_1145 :
    gridThreeBaseSlice 755 1267 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1145 :
    gridThreeSlice 755 1267 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 755 1267 256
  rw [gridThree_base_slice_1145] at h
  exact h

theorem gridThree_base_slice_1146 :
    gridThreeBaseSlice 755 1523 256 = 47966904082 := by
  decide +kernel

theorem gridThree_slice_upper_1146 :
    gridThreeSlice 755 1523 256 ≤ 47966904082 := by
  have h := gridThreeSlice_le_base 755 1523 256
  rw [gridThree_base_slice_1146] at h
  exact h

theorem gridThree_base_slice_1147 :
    gridThreeBaseSlice 756 756 256 = 38585184437 := by
  decide +kernel

theorem gridThree_slice_upper_1147 :
    gridThreeSlice 756 756 256 ≤ 38585184437 := by
  have h := gridThreeSlice_le_base 756 756 256
  rw [gridThree_base_slice_1147] at h
  exact h

theorem gridThree_base_slice_1148 :
    gridThreeBaseSlice 756 1012 256 = 1879486378 := by
  decide +kernel

theorem gridThree_slice_upper_1148 :
    gridThreeSlice 756 1012 256 ≤ 1879486378 := by
  have h := gridThreeSlice_le_base 756 1012 256
  rw [gridThree_base_slice_1148] at h
  exact h

theorem gridThree_base_slice_1149 :
    gridThreeBaseSlice 756 1268 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1149 :
    gridThreeSlice 756 1268 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 756 1268 256
  rw [gridThree_base_slice_1149] at h
  exact h

theorem gridThree_base_slice_1150 :
    gridThreeBaseSlice 756 1524 256 = 47933495004 := by
  decide +kernel

theorem gridThree_slice_upper_1150 :
    gridThreeSlice 756 1524 256 ≤ 47933495004 := by
  have h := gridThreeSlice_le_base 756 1524 256
  rw [gridThree_base_slice_1150] at h
  exact h

theorem gridThree_base_slice_1151 :
    gridThreeBaseSlice 757 757 256 = 38521504757 := by
  decide +kernel

theorem gridThree_slice_upper_1151 :
    gridThreeSlice 757 757 256 ≤ 38521504757 := by
  have h := gridThreeSlice_le_base 757 757 256
  rw [gridThree_base_slice_1151] at h
  exact h

theorem gridThree_base_slice_1152 :
    gridThreeBaseSlice 757 1013 256 = 1739955832 := by
  decide +kernel

theorem gridThree_slice_upper_1152 :
    gridThreeSlice 757 1013 256 ≤ 1739955832 := by
  have h := gridThreeSlice_le_base 757 1013 256
  rw [gridThree_base_slice_1152] at h
  exact h

theorem gridThree_base_slice_1153 :
    gridThreeBaseSlice 757 1269 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1153 :
    gridThreeSlice 757 1269 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 757 1269 256
  rw [gridThree_base_slice_1153] at h
  exact h

theorem gridThree_base_slice_1154 :
    gridThreeBaseSlice 757 1525 256 = 48288470172 := by
  decide +kernel

theorem gridThree_slice_upper_1154 :
    gridThreeSlice 757 1525 256 ≤ 48288470172 := by
  have h := gridThreeSlice_le_base 757 1525 256
  rw [gridThree_base_slice_1154] at h
  exact h

theorem gridThree_base_slice_1155 :
    gridThreeBaseSlice 758 758 256 = 38458074080 := by
  decide +kernel

theorem gridThree_slice_upper_1155 :
    gridThreeSlice 758 758 256 ≤ 38458074080 := by
  have h := gridThreeSlice_le_base 758 758 256
  rw [gridThree_base_slice_1155] at h
  exact h

theorem gridThree_base_slice_1156 :
    gridThreeBaseSlice 758 1014 256 = 1600752690 := by
  decide +kernel

theorem gridThree_slice_upper_1156 :
    gridThreeSlice 758 1014 256 ≤ 1600752690 := by
  have h := gridThreeSlice_le_base 758 1014 256
  rw [gridThree_base_slice_1156] at h
  exact h

theorem gridThree_base_slice_1157 :
    gridThreeBaseSlice 758 1270 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1157 :
    gridThreeSlice 758 1270 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 758 1270 256
  rw [gridThree_base_slice_1157] at h
  exact h

theorem gridThree_base_slice_1158 :
    gridThreeBaseSlice 758 1526 256 = 48255032313 := by
  decide +kernel

theorem gridThree_slice_upper_1158 :
    gridThreeSlice 758 1526 256 ≤ 48255032313 := by
  have h := gridThreeSlice_le_base 758 1526 256
  rw [gridThree_base_slice_1158] at h
  exact h

theorem gridThree_base_slice_1159 :
    gridThreeBaseSlice 759 759 256 = 38394891252 := by
  decide +kernel

theorem gridThree_slice_upper_1159 :
    gridThreeSlice 759 759 256 ≤ 38394891252 := by
  have h := gridThreeSlice_le_base 759 759 256
  rw [gridThree_base_slice_1159] at h
  exact h

theorem gridThree_base_slice_1160 :
    gridThreeBaseSlice 759 1015 256 = 1461875332 := by
  decide +kernel

theorem gridThree_slice_upper_1160 :
    gridThreeSlice 759 1015 256 ≤ 1461875332 := by
  have h := gridThreeSlice_le_base 759 1015 256
  rw [gridThree_base_slice_1160] at h
  exact h

theorem gridThree_base_slice_1161 :
    gridThreeBaseSlice 759 1271 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1161 :
    gridThreeSlice 759 1271 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 759 1271 256
  rw [gridThree_base_slice_1161] at h
  exact h

theorem gridThree_base_slice_1162 :
    gridThreeBaseSlice 759 1527 256 = 48609420100 := by
  decide +kernel

theorem gridThree_slice_upper_1162 :
    gridThreeSlice 759 1527 256 ≤ 48609420100 := by
  have h := gridThreeSlice_le_base 759 1527 256
  rw [gridThree_base_slice_1162] at h
  exact h

theorem gridThree_base_slice_1163 :
    gridThreeBaseSlice 760 760 256 = 38331955162 := by
  decide +kernel

theorem gridThree_slice_upper_1163 :
    gridThreeSlice 760 760 256 ≤ 38331955162 := by
  have h := gridThreeSlice_le_base 760 760 256
  rw [gridThree_base_slice_1163] at h
  exact h

theorem gridThree_base_slice_1164 :
    gridThreeBaseSlice 760 1016 256 = 1323322141 := by
  decide +kernel

theorem gridThree_slice_upper_1164 :
    gridThreeSlice 760 1016 256 ≤ 1323322141 := by
  have h := gridThreeSlice_le_base 760 1016 256
  rw [gridThree_base_slice_1164] at h
  exact h

theorem gridThree_base_slice_1165 :
    gridThreeBaseSlice 760 1272 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1165 :
    gridThreeSlice 760 1272 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 760 1272 256
  rw [gridThree_base_slice_1165] at h
  exact h

theorem gridThree_base_slice_1166 :
    gridThreeBaseSlice 760 1528 256 = 48575955681 := by
  decide +kernel

theorem gridThree_slice_upper_1166 :
    gridThreeSlice 760 1528 256 ≤ 48575955681 := by
  have h := gridThreeSlice_le_base 760 1528 256
  rw [gridThree_base_slice_1166] at h
  exact h

theorem gridThree_base_slice_1167 :
    gridThreeBaseSlice 761 761 256 = 38269264672 := by
  decide +kernel

theorem gridThree_slice_upper_1167 :
    gridThreeSlice 761 761 256 ≤ 38269264672 := by
  have h := gridThreeSlice_le_base 761 761 256
  rw [gridThree_base_slice_1167] at h
  exact h

theorem gridThree_base_slice_1168 :
    gridThreeBaseSlice 761 1017 256 = 1185091508 := by
  decide +kernel

theorem gridThree_slice_upper_1168 :
    gridThreeSlice 761 1017 256 ≤ 1185091508 := by
  have h := gridThreeSlice_le_base 761 1017 256
  rw [gridThree_base_slice_1168] at h
  exact h

theorem gridThree_base_slice_1169 :
    gridThreeBaseSlice 761 1273 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1169 :
    gridThreeSlice 761 1273 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 761 1273 256
  rw [gridThree_base_slice_1169] at h
  exact h

theorem gridThree_base_slice_1170 :
    gridThreeBaseSlice 761 1529 256 = 48929762055 := by
  decide +kernel

theorem gridThree_slice_upper_1170 :
    gridThreeSlice 761 1529 256 ≤ 48929762055 := by
  have h := gridThreeSlice_le_base 761 1529 256
  rw [gridThree_base_slice_1170] at h
  exact h

theorem gridThree_base_slice_1171 :
    gridThreeBaseSlice 762 762 256 = 38206818672 := by
  decide +kernel

theorem gridThree_slice_upper_1171 :
    gridThreeSlice 762 762 256 ≤ 38206818672 := by
  have h := gridThreeSlice_le_base 762 762 256
  rw [gridThree_base_slice_1171] at h
  exact h

theorem gridThree_base_slice_1172 :
    gridThreeBaseSlice 762 1018 256 = 1047181835 := by
  decide +kernel

theorem gridThree_slice_upper_1172 :
    gridThreeSlice 762 1018 256 ≤ 1047181835 := by
  have h := gridThreeSlice_le_base 762 1018 256
  rw [gridThree_base_slice_1172] at h
  exact h

theorem gridThree_base_slice_1173 :
    gridThreeBaseSlice 762 1274 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1173 :
    gridThreeSlice 762 1274 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 762 1274 256
  rw [gridThree_base_slice_1173] at h
  exact h

theorem gridThree_base_slice_1174 :
    gridThreeBaseSlice 762 1530 256 = 48896273260 := by
  decide +kernel

theorem gridThree_slice_upper_1174 :
    gridThreeSlice 762 1530 256 ≤ 48896273260 := by
  have h := gridThreeSlice_le_base 762 1530 256
  rw [gridThree_base_slice_1174] at h
  exact h

theorem gridThree_base_slice_1175 :
    gridThreeBaseSlice 763 763 256 = 38144616047 := by
  decide +kernel

theorem gridThree_slice_upper_1175 :
    gridThreeSlice 763 763 256 ≤ 38144616047 := by
  have h := gridThreeSlice_le_base 763 763 256
  rw [gridThree_base_slice_1175] at h
  exact h

theorem gridThree_base_slice_1176 :
    gridThreeBaseSlice 763 1019 256 = 909591528 := by
  decide +kernel

theorem gridThree_slice_upper_1176 :
    gridThreeSlice 763 1019 256 ≤ 909591528 := by
  have h := gridThreeSlice_le_base 763 1019 256
  rw [gridThree_base_slice_1176] at h
  exact h

theorem gridThree_base_slice_1177 :
    gridThreeBaseSlice 763 1275 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1177 :
    gridThreeSlice 763 1275 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 763 1275 256
  rw [gridThree_base_slice_1177] at h
  exact h

theorem gridThree_base_slice_1178 :
    gridThreeBaseSlice 763 1531 256 = 49249504162 := by
  decide +kernel

theorem gridThree_slice_upper_1178 :
    gridThreeSlice 763 1531 256 ≤ 49249504162 := by
  have h := gridThreeSlice_le_base 763 1531 256
  rw [gridThree_base_slice_1178] at h
  exact h

theorem gridThree_base_slice_1179 :
    gridThreeBaseSlice 764 764 256 = 38082655681 := by
  decide +kernel

theorem gridThree_slice_upper_1179 :
    gridThreeSlice 764 764 256 ≤ 38082655681 := by
  have h := gridThreeSlice_le_base 764 764 256
  rw [gridThree_base_slice_1179] at h
  exact h

theorem gridThree_base_slice_1180 :
    gridThreeBaseSlice 764 1020 256 = 772319003 := by
  decide +kernel

theorem gridThree_slice_upper_1180 :
    gridThreeSlice 764 1020 256 ≤ 772319003 := by
  have h := gridThreeSlice_le_base 764 1020 256
  rw [gridThree_base_slice_1180] at h
  exact h

theorem gridThree_base_slice_1181 :
    gridThreeBaseSlice 764 1276 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1181 :
    gridThreeSlice 764 1276 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 764 1276 256
  rw [gridThree_base_slice_1181] at h
  exact h

theorem gridThree_base_slice_1182 :
    gridThreeBaseSlice 764 1532 256 = 49215993170 := by
  decide +kernel

theorem gridThree_slice_upper_1182 :
    gridThreeSlice 764 1532 256 ≤ 49215993170 := by
  have h := gridThreeSlice_le_base 764 1532 256
  rw [gridThree_base_slice_1182] at h
  exact h

theorem gridThree_base_slice_1183 :
    gridThreeBaseSlice 765 765 256 = 38020936499 := by
  decide +kernel

theorem gridThree_slice_upper_1183 :
    gridThreeSlice 765 765 256 ≤ 38020936499 := by
  have h := gridThreeSlice_le_base 765 765 256
  rw [gridThree_base_slice_1183] at h
  exact h

theorem gridThree_base_slice_1184 :
    gridThreeBaseSlice 765 1021 256 = 635362688 := by
  decide +kernel

theorem gridThree_slice_upper_1184 :
    gridThreeSlice 765 1021 256 ≤ 635362688 := by
  have h := gridThreeSlice_le_base 765 1021 256
  rw [gridThree_base_slice_1184] at h
  exact h

theorem gridThree_base_slice_1185 :
    gridThreeBaseSlice 765 1277 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1185 :
    gridThreeSlice 765 1277 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 765 1277 256
  rw [gridThree_base_slice_1185] at h
  exact h

theorem gridThree_base_slice_1186 :
    gridThreeBaseSlice 765 1533 256 = 49568654482 := by
  decide +kernel

theorem gridThree_slice_upper_1186 :
    gridThreeSlice 765 1533 256 ≤ 49568654482 := by
  have h := gridThreeSlice_le_base 765 1533 256
  rw [gridThree_base_slice_1186] at h
  exact h

theorem gridThree_base_slice_1187 :
    gridThreeBaseSlice 766 766 256 = 37959457402 := by
  decide +kernel

theorem gridThree_slice_upper_1187 :
    gridThreeSlice 766 766 256 ≤ 37959457402 := by
  have h := gridThreeSlice_le_base 766 766 256
  rw [gridThree_base_slice_1187] at h
  exact h

theorem gridThree_base_slice_1188 :
    gridThreeBaseSlice 766 1022 256 = 498721015 := by
  decide +kernel

theorem gridThree_slice_upper_1188 :
    gridThreeSlice 766 1022 256 ≤ 498721015 := by
  have h := gridThreeSlice_le_base 766 1022 256
  rw [gridThree_base_slice_1188] at h
  exact h

theorem gridThree_base_slice_1189 :
    gridThreeBaseSlice 766 1278 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1189 :
    gridThreeSlice 766 1278 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 766 1278 256
  rw [gridThree_base_slice_1189] at h
  exact h

theorem gridThree_base_slice_1190 :
    gridThreeBaseSlice 766 1534 256 = 49535123435 := by
  decide +kernel

theorem gridThree_slice_upper_1190 :
    gridThreeSlice 766 1534 256 ≤ 49535123435 := by
  have h := gridThreeSlice_le_base 766 1534 256
  rw [gridThree_base_slice_1190] at h
  exact h

theorem gridThree_base_slice_1191 :
    gridThreeBaseSlice 767 767 256 = 37898217294 := by
  decide +kernel

theorem gridThree_slice_upper_1191 :
    gridThreeSlice 767 767 256 ≤ 37898217294 := by
  have h := gridThreeSlice_le_base 767 767 256
  rw [gridThree_base_slice_1191] at h
  exact h

theorem gridThree_base_slice_1192 :
    gridThreeBaseSlice 767 1023 256 = 362392423 := by
  decide +kernel

theorem gridThree_slice_upper_1192 :
    gridThreeSlice 767 1023 256 ≤ 362392423 := by
  have h := gridThreeSlice_le_base 767 1023 256
  rw [gridThree_base_slice_1192] at h
  exact h

theorem gridThree_base_slice_1193 :
    gridThreeBaseSlice 767 1279 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1193 :
    gridThreeSlice 767 1279 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 767 1279 256
  rw [gridThree_base_slice_1193] at h
  exact h

theorem gridThree_base_slice_1194 :
    gridThreeBaseSlice 767 1535 256 = 49887220996 := by
  decide +kernel

theorem gridThree_slice_upper_1194 :
    gridThreeSlice 767 1535 256 ≤ 49887220996 := by
  have h := gridThreeSlice_le_base 767 1535 256
  rw [gridThree_base_slice_1194] at h
  exact h

theorem gridThree_base_slice_1195 :
    gridThreeBaseSlice 768 768 256 = 37927765259 := by
  decide +kernel

theorem gridThree_slice_upper_1195 :
    gridThreeSlice 768 768 256 ≤ 37927765259 := by
  have h := gridThreeSlice_le_base 768 768 256
  rw [gridThree_base_slice_1195] at h
  exact h

theorem gridThree_base_slice_1196 :
    gridThreeBaseSlice 768 1024 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1196 :
    gridThreeSlice 768 1024 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 768 1024 256
  rw [gridThree_base_slice_1196] at h
  exact h

theorem gridThree_base_slice_1197 :
    gridThreeBaseSlice 768 1280 256 = 387993776 := by
  decide +kernel

theorem gridThree_slice_upper_1197 :
    gridThreeSlice 768 1280 256 ≤ 387993776 := by
  have h := gridThreeSlice_le_base 768 1280 256
  rw [gridThree_base_slice_1197] at h
  exact h

theorem gridThree_base_slice_1198 :
    gridThreeBaseSlice 768 1536 256 = 49465678252 := by
  decide +kernel

theorem gridThree_slice_upper_1198 :
    gridThreeSlice 768 1536 256 ≤ 49465678252 := by
  have h := gridThreeSlice_le_base 768 1536 256
  rw [gridThree_base_slice_1198] at h
  exact h

theorem gridThree_base_slice_1199 :
    gridThreeBaseSlice 769 769 256 = 37595629246 := by
  decide +kernel

theorem gridThree_slice_upper_1199 :
    gridThreeSlice 769 769 256 ≤ 37595629246 := by
  have h := gridThreeSlice_le_base 769 769 256
  rw [gridThree_base_slice_1199] at h
  exact h

theorem gridThree_base_slice_1200 :
    gridThreeBaseSlice 769 1025 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1200 :
    gridThreeSlice 769 1025 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 769 1025 256
  rw [gridThree_base_slice_1200] at h
  exact h

theorem gridThree_base_slice_1201 :
    gridThreeBaseSlice 769 1281 256 = 1163117410 := by
  decide +kernel

theorem gridThree_slice_upper_1201 :
    gridThreeSlice 769 1281 256 ≤ 1163117410 := by
  have h := gridThreeSlice_le_base 769 1281 256
  rw [gridThree_base_slice_1201] at h
  exact h

theorem gridThree_base_slice_1202 :
    gridThreeBaseSlice 769 1537 256 = 49042094199 := by
  decide +kernel

theorem gridThree_slice_upper_1202 :
    gridThreeSlice 769 1537 256 ≤ 49042094199 := by
  have h := gridThreeSlice_le_base 769 1537 256
  rw [gridThree_base_slice_1202] at h
  exact h

theorem gridThree_base_slice_1203 :
    gridThreeBaseSlice 770 770 256 = 37264198068 := by
  decide +kernel

theorem gridThree_slice_upper_1203 :
    gridThreeSlice 770 770 256 ≤ 37264198068 := by
  have h := gridThreeSlice_le_base 770 770 256
  rw [gridThree_base_slice_1203] at h
  exact h

theorem gridThree_base_slice_1204 :
    gridThreeBaseSlice 770 1026 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1204 :
    gridThreeSlice 770 1026 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 770 1026 256
  rw [gridThree_base_slice_1204] at h
  exact h

theorem gridThree_base_slice_1205 :
    gridThreeBaseSlice 770 1282 256 = 1937094583 := by
  decide +kernel

theorem gridThree_slice_upper_1205 :
    gridThreeSlice 770 1282 256 ≤ 1937094583 := by
  have h := gridThreeSlice_le_base 770 1282 256
  rw [gridThree_base_slice_1205] at h
  exact h

theorem gridThree_base_slice_1206 :
    gridThreeBaseSlice 770 1538 256 = 48234552242 := by
  decide +kernel

theorem gridThree_slice_upper_1206 :
    gridThreeSlice 770 1538 256 ≤ 48234552242 := by
  have h := gridThreeSlice_le_base 770 1538 256
  rw [gridThree_base_slice_1206] at h
  exact h

theorem gridThree_base_slice_1207 :
    gridThreeBaseSlice 771 771 256 = 36933468158 := by
  decide +kernel

theorem gridThree_slice_upper_1207 :
    gridThreeSlice 771 771 256 ≤ 36933468158 := by
  have h := gridThreeSlice_le_base 771 771 256
  rw [gridThree_base_slice_1207] at h
  exact h

theorem gridThree_base_slice_1208 :
    gridThreeBaseSlice 771 1027 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1208 :
    gridThreeSlice 771 1027 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 771 1027 256
  rw [gridThree_base_slice_1208] at h
  exact h

theorem gridThree_base_slice_1209 :
    gridThreeBaseSlice 771 1283 256 = 2709931789 := by
  decide +kernel

theorem gridThree_slice_upper_1209 :
    gridThreeSlice 771 1283 256 ≤ 2709931789 := by
  have h := gridThreeSlice_le_base 771 1283 256
  rw [gridThree_base_slice_1209] at h
  exact h

theorem gridThree_base_slice_1210 :
    gridThreeBaseSlice 771 1539 256 = 47812702393 := by
  decide +kernel

theorem gridThree_slice_upper_1210 :
    gridThreeSlice 771 1539 256 ≤ 47812702393 := by
  have h := gridThreeSlice_le_base 771 1539 256
  rw [gridThree_base_slice_1210] at h
  exact h

theorem gridThree_base_slice_1211 :
    gridThreeBaseSlice 772 772 256 = 36603435940 := by
  decide +kernel

theorem gridThree_slice_upper_1211 :
    gridThreeSlice 772 772 256 ≤ 36603435940 := by
  have h := gridThreeSlice_le_base 772 772 256
  rw [gridThree_base_slice_1211] at h
  exact h

theorem gridThree_base_slice_1212 :
    gridThreeBaseSlice 772 1028 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1212 :
    gridThreeSlice 772 1028 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 772 1028 256
  rw [gridThree_base_slice_1212] at h
  exact h

theorem gridThree_base_slice_1213 :
    gridThreeBaseSlice 772 1284 256 = 3481635492 := by
  decide +kernel

theorem gridThree_slice_upper_1213 :
    gridThreeSlice 772 1284 256 ≤ 3481635492 := by
  have h := gridThreeSlice_le_base 772 1284 256
  rw [gridThree_base_slice_1213] at h
  exact h

theorem gridThree_base_slice_1214 :
    gridThreeBaseSlice 772 1540 256 = 47007420174 := by
  decide +kernel

theorem gridThree_slice_upper_1214 :
    gridThreeSlice 772 1540 256 ≤ 47007420174 := by
  have h := gridThreeSlice_le_base 772 1540 256
  rw [gridThree_base_slice_1214] at h
  exact h

theorem gridThree_base_slice_1215 :
    gridThreeBaseSlice 773 773 256 = 36274097910 := by
  decide +kernel

theorem gridThree_slice_upper_1215 :
    gridThreeSlice 773 773 256 ≤ 36274097910 := by
  have h := gridThreeSlice_le_base 773 773 256
  rw [gridThree_base_slice_1215] at h
  exact h

theorem gridThree_base_slice_1216 :
    gridThreeBaseSlice 773 1029 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1216 :
    gridThreeSlice 773 1029 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 773 1029 256
  rw [gridThree_base_slice_1216] at h
  exact h

theorem gridThree_base_slice_1217 :
    gridThreeBaseSlice 773 1285 256 = 4252212125 := by
  decide +kernel

theorem gridThree_slice_upper_1217 :
    gridThreeSlice 773 1285 256 ≤ 4252212125 := by
  have h := gridThreeSlice_le_base 773 1285 256
  rw [gridThree_base_slice_1217] at h
  exact h

theorem gridThree_base_slice_1218 :
    gridThreeBaseSlice 773 1541 256 = 46587284352 := by
  decide +kernel

theorem gridThree_slice_upper_1218 :
    gridThreeSlice 773 1541 256 ≤ 46587284352 := by
  have h := gridThreeSlice_le_base 773 1541 256
  rw [gridThree_base_slice_1218] at h
  exact h

theorem gridThree_base_slice_1219 :
    gridThreeBaseSlice 774 774 256 = 35945450508 := by
  decide +kernel

theorem gridThree_slice_upper_1219 :
    gridThreeSlice 774 774 256 ≤ 35945450508 := by
  have h := gridThreeSlice_le_base 774 774 256
  rw [gridThree_base_slice_1219] at h
  exact h

theorem gridThree_base_slice_1220 :
    gridThreeBaseSlice 774 1030 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1220 :
    gridThreeSlice 774 1030 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 774 1030 256
  rw [gridThree_base_slice_1220] at h
  exact h

theorem gridThree_base_slice_1221 :
    gridThreeBaseSlice 774 1286 256 = 5021668100 := by
  decide +kernel

theorem gridThree_slice_upper_1221 :
    gridThreeSlice 774 1286 256 ≤ 5021668100 := by
  have h := gridThreeSlice_le_base 774 1286 256
  rw [gridThree_base_slice_1221] at h
  exact h

theorem gridThree_base_slice_1222 :
    gridThreeBaseSlice 774 1542 256 = 45784238193 := by
  decide +kernel

theorem gridThree_slice_upper_1222 :
    gridThreeSlice 774 1542 256 ≤ 45784238193 := by
  have h := gridThreeSlice_le_base 774 1542 256
  rw [gridThree_base_slice_1222] at h
  exact h

theorem gridThree_base_slice_1223 :
    gridThreeBaseSlice 775 775 256 = 35617490232 := by
  decide +kernel

theorem gridThree_slice_upper_1223 :
    gridThreeSlice 775 775 256 ≤ 35617490232 := by
  have h := gridThreeSlice_le_base 775 775 256
  rw [gridThree_base_slice_1223] at h
  exact h

theorem gridThree_base_slice_1224 :
    gridThreeBaseSlice 775 1031 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1224 :
    gridThreeSlice 775 1031 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 775 1031 256
  rw [gridThree_base_slice_1224] at h
  exact h

theorem gridThree_base_slice_1225 :
    gridThreeBaseSlice 775 1287 256 = 5790009793 := by
  decide +kernel

theorem gridThree_slice_upper_1225 :
    gridThreeSlice 775 1287 256 ≤ 5790009793 := by
  have h := gridThreeSlice_le_base 775 1287 256
  rw [gridThree_base_slice_1225] at h
  exact h

theorem gridThree_base_slice_1226 :
    gridThreeBaseSlice 775 1543 256 = 45365796419 := by
  decide +kernel

theorem gridThree_slice_upper_1226 :
    gridThreeSlice 775 1543 256 ≤ 45365796419 := by
  have h := gridThreeSlice_le_base 775 1543 256
  rw [gridThree_base_slice_1226] at h
  exact h

theorem gridThree_base_slice_1227 :
    gridThreeBaseSlice 776 776 256 = 35290213599 := by
  decide +kernel

theorem gridThree_slice_upper_1227 :
    gridThreeSlice 776 776 256 ≤ 35290213599 := by
  have h := gridThreeSlice_le_base 776 776 256
  rw [gridThree_base_slice_1227] at h
  exact h

theorem gridThree_base_slice_1228 :
    gridThreeBaseSlice 776 1032 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1228 :
    gridThreeSlice 776 1032 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 776 1032 256
  rw [gridThree_base_slice_1228] at h
  exact h

theorem gridThree_base_slice_1229 :
    gridThreeBaseSlice 776 1288 256 = 6557243562 := by
  decide +kernel

theorem gridThree_slice_upper_1229 :
    gridThreeSlice 776 1288 256 ≤ 6557243562 := by
  have h := gridThreeSlice_le_base 776 1288 256
  rw [gridThree_base_slice_1229] at h
  exact h

theorem gridThree_base_slice_1230 :
    gridThreeBaseSlice 776 1544 256 = 44564962857 := by
  decide +kernel

theorem gridThree_slice_upper_1230 :
    gridThreeSlice 776 1544 256 ≤ 44564962857 := by
  have h := gridThreeSlice_le_base 776 1544 256
  rw [gridThree_base_slice_1230] at h
  exact h

theorem gridThree_base_slice_1231 :
    gridThreeBaseSlice 777 777 256 = 34963617160 := by
  decide +kernel

theorem gridThree_slice_upper_1231 :
    gridThreeSlice 777 777 256 ≤ 34963617160 := by
  have h := gridThreeSlice_le_base 777 777 256
  rw [gridThree_base_slice_1231] at h
  exact h

theorem gridThree_base_slice_1232 :
    gridThreeBaseSlice 777 1033 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1232 :
    gridThreeSlice 777 1033 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 777 1033 256
  rw [gridThree_base_slice_1232] at h
  exact h

theorem gridThree_base_slice_1233 :
    gridThreeBaseSlice 777 1289 256 = 7323375726 := by
  decide +kernel

theorem gridThree_slice_upper_1233 :
    gridThreeSlice 777 1289 256 ≤ 7323375726 := by
  have h := gridThreeSlice_le_base 777 1289 256
  rw [gridThree_base_slice_1233] at h
  exact h

theorem gridThree_base_slice_1234 :
    gridThreeBaseSlice 777 1545 256 = 44148195310 := by
  decide +kernel

theorem gridThree_slice_upper_1234 :
    gridThreeSlice 777 1545 256 ≤ 44148195310 := by
  have h := gridThreeSlice_le_base 777 1545 256
  rw [gridThree_base_slice_1234] at h
  exact h

theorem gridThree_base_slice_1235 :
    gridThreeBaseSlice 778 778 256 = 34637697434 := by
  decide +kernel

theorem gridThree_slice_upper_1235 :
    gridThreeSlice 778 778 256 ≤ 34637697434 := by
  have h := gridThreeSlice_le_base 778 778 256
  rw [gridThree_base_slice_1235] at h
  exact h

theorem gridThree_base_slice_1236 :
    gridThreeBaseSlice 778 1034 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1236 :
    gridThreeSlice 778 1034 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 778 1034 256
  rw [gridThree_base_slice_1236] at h
  exact h

theorem gridThree_base_slice_1237 :
    gridThreeBaseSlice 778 1290 256 = 8088412591 := by
  decide +kernel

theorem gridThree_slice_upper_1237 :
    gridThreeSlice 778 1290 256 ≤ 8088412591 := by
  have h := gridThreeSlice_le_base 778 1290 256
  rw [gridThree_base_slice_1237] at h
  exact h

theorem gridThree_base_slice_1238 :
    gridThreeBaseSlice 778 1546 256 = 43349551056 := by
  decide +kernel

theorem gridThree_slice_upper_1238 :
    gridThreeSlice 778 1546 256 ≤ 43349551056 := by
  have h := gridThreeSlice_le_base 778 1546 256
  rw [gridThree_base_slice_1238] at h
  exact h

theorem gridThree_base_slice_1239 :
    gridThreeBaseSlice 779 779 256 = 34312451014 := by
  decide +kernel

theorem gridThree_slice_upper_1239 :
    gridThreeSlice 779 779 256 ≤ 34312451014 := by
  have h := gridThreeSlice_le_base 779 779 256
  rw [gridThree_base_slice_1239] at h
  exact h

theorem gridThree_base_slice_1240 :
    gridThreeBaseSlice 779 1035 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1240 :
    gridThreeSlice 779 1035 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 779 1035 256
  rw [gridThree_base_slice_1240] at h
  exact h

theorem gridThree_base_slice_1241 :
    gridThreeBaseSlice 779 1291 256 = 8852360425 := by
  decide +kernel

theorem gridThree_slice_upper_1241 :
    gridThreeSlice 779 1291 256 ≤ 8852360425 := by
  have h := gridThreeSlice_le_base 779 1291 256
  rw [gridThree_base_slice_1241] at h
  exact h

theorem gridThree_base_slice_1242 :
    gridThreeBaseSlice 779 1547 256 = 42934438094 := by
  decide +kernel

theorem gridThree_slice_upper_1242 :
    gridThreeSlice 779 1547 256 ≤ 42934438094 := by
  have h := gridThreeSlice_le_base 779 1547 256
  rw [gridThree_base_slice_1242] at h
  exact h

theorem gridThree_base_slice_1243 :
    gridThreeBaseSlice 780 780 256 = 33987874458 := by
  decide +kernel

theorem gridThree_slice_upper_1243 :
    gridThreeSlice 780 780 256 ≤ 33987874458 := by
  have h := gridThreeSlice_le_base 780 780 256
  rw [gridThree_base_slice_1243] at h
  exact h

theorem gridThree_base_slice_1244 :
    gridThreeBaseSlice 780 1036 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1244 :
    gridThreeSlice 780 1036 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 780 1036 256
  rw [gridThree_base_slice_1244] at h
  exact h

theorem gridThree_base_slice_1245 :
    gridThreeBaseSlice 780 1292 256 = 9615225474 := by
  decide +kernel

theorem gridThree_slice_upper_1245 :
    gridThreeSlice 780 1292 256 ≤ 9615225474 := by
  have h := gridThreeSlice_le_base 780 1292 256
  rw [gridThree_base_slice_1245] at h
  exact h

theorem gridThree_base_slice_1246 :
    gridThreeBaseSlice 780 1548 256 = 42137960067 := by
  decide +kernel

theorem gridThree_slice_upper_1246 :
    gridThreeSlice 780 1548 256 ≤ 42137960067 := by
  have h := gridThreeSlice_le_base 780 1548 256
  rw [gridThree_base_slice_1246] at h
  exact h

theorem gridThree_base_slice_1247 :
    gridThreeBaseSlice 781 781 256 = 33663964374 := by
  decide +kernel

theorem gridThree_slice_upper_1247 :
    gridThreeSlice 781 781 256 ≤ 33663964374 := by
  have h := gridThreeSlice_le_base 781 781 256
  rw [gridThree_base_slice_1247] at h
  exact h

theorem gridThree_base_slice_1248 :
    gridThreeBaseSlice 781 1037 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1248 :
    gridThreeSlice 781 1037 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 781 1037 256
  rw [gridThree_base_slice_1248] at h
  exact h

theorem gridThree_base_slice_1249 :
    gridThreeBaseSlice 781 1293 256 = 10377013958 := by
  decide +kernel

theorem gridThree_slice_upper_1249 :
    gridThreeSlice 781 1293 256 ≤ 10377013958 := by
  have h := gridThreeSlice_le_base 781 1293 256
  rw [gridThree_base_slice_1249] at h
  exact h

theorem gridThree_base_slice_1250 :
    gridThreeBaseSlice 781 1549 256 = 41724482227 := by
  decide +kernel

theorem gridThree_slice_upper_1250 :
    gridThreeSlice 781 1549 256 ≤ 41724482227 := by
  have h := gridThreeSlice_le_base 781 1549 256
  rw [gridThree_base_slice_1250] at h
  exact h

theorem gridThree_base_slice_1251 :
    gridThreeBaseSlice 782 782 256 = 33340717382 := by
  decide +kernel

theorem gridThree_slice_upper_1251 :
    gridThreeSlice 782 782 256 ≤ 33340717382 := by
  have h := gridThreeSlice_le_base 782 782 256
  rw [gridThree_base_slice_1251] at h
  exact h

theorem gridThree_base_slice_1252 :
    gridThreeBaseSlice 782 1038 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1252 :
    gridThreeSlice 782 1038 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 782 1038 256
  rw [gridThree_base_slice_1252] at h
  exact h

theorem gridThree_base_slice_1253 :
    gridThreeBaseSlice 782 1294 256 = 11137732068 := by
  decide +kernel

theorem gridThree_slice_upper_1253 :
    gridThreeSlice 782 1294 256 ≤ 11137732068 := by
  have h := gridThreeSlice_le_base 782 1294 256
  rw [gridThree_base_slice_1253] at h
  exact h

theorem gridThree_base_slice_1254 :
    gridThreeBaseSlice 782 1550 256 = 40930147543 := by
  decide +kernel

theorem gridThree_slice_upper_1254 :
    gridThreeSlice 782 1550 256 ≤ 40930147543 := by
  have h := gridThreeSlice_le_base 782 1550 256
  rw [gridThree_base_slice_1254] at h
  exact h

theorem gridThree_base_slice_1255 :
    gridThreeBaseSlice 783 783 256 = 33018130122 := by
  decide +kernel

theorem gridThree_slice_upper_1255 :
    gridThreeSlice 783 783 256 ≤ 33018130122 := by
  have h := gridThreeSlice_le_base 783 783 256
  rw [gridThree_base_slice_1255] at h
  exact h

theorem gridThree_base_slice_1256 :
    gridThreeBaseSlice 783 1039 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1256 :
    gridThreeSlice 783 1039 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 783 1039 256
  rw [gridThree_base_slice_1256] at h
  exact h

theorem gridThree_base_slice_1257 :
    gridThreeBaseSlice 783 1295 256 = 11897385979 := by
  decide +kernel

theorem gridThree_slice_upper_1257 :
    gridThreeSlice 783 1295 256 ≤ 11897385979 := by
  have h := gridThreeSlice_le_base 783 1295 256
  rw [gridThree_base_slice_1257] at h
  exact h

theorem gridThree_base_slice_1258 :
    gridThreeBaseSlice 783 1551 256 = 40518285516 := by
  decide +kernel

theorem gridThree_slice_upper_1258 :
    gridThreeSlice 783 1551 256 ≤ 40518285516 := by
  have h := gridThreeSlice_le_base 783 1551 256
  rw [gridThree_base_slice_1258] at h
  exact h

theorem gridThree_base_slice_1259 :
    gridThreeBaseSlice 784 784 256 = 32696199242 := by
  decide +kernel

theorem gridThree_slice_upper_1259 :
    gridThreeSlice 784 784 256 ≤ 32696199242 := by
  have h := gridThreeSlice_le_base 784 784 256
  rw [gridThree_base_slice_1259] at h
  exact h

theorem gridThree_base_slice_1260 :
    gridThreeBaseSlice 784 1040 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1260 :
    gridThreeSlice 784 1040 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 784 1040 256
  rw [gridThree_base_slice_1260] at h
  exact h

theorem gridThree_base_slice_1261 :
    gridThreeBaseSlice 784 1296 256 = 12655981818 := by
  decide +kernel

theorem gridThree_slice_upper_1261 :
    gridThreeSlice 784 1296 256 ≤ 12655981818 := by
  have h := gridThreeSlice_le_base 784 1296 256
  rw [gridThree_base_slice_1261] at h
  exact h

theorem gridThree_base_slice_1262 :
    gridThreeBaseSlice 784 1552 256 = 39726071465 := by
  decide +kernel

theorem gridThree_slice_upper_1262 :
    gridThreeSlice 784 1552 256 ≤ 39726071465 := by
  have h := gridThreeSlice_le_base 784 1552 256
  rw [gridThree_base_slice_1262] at h
  exact h

theorem gridThree_base_slice_1263 :
    gridThreeBaseSlice 785 785 256 = 32374921409 := by
  decide +kernel

theorem gridThree_slice_upper_1263 :
    gridThreeSlice 785 785 256 ≤ 32374921409 := by
  have h := gridThreeSlice_le_base 785 785 256
  rw [gridThree_base_slice_1263] at h
  exact h

theorem gridThree_base_slice_1264 :
    gridThreeBaseSlice 785 1041 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1264 :
    gridThreeSlice 785 1041 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 785 1041 256
  rw [gridThree_base_slice_1264] at h
  exact h

theorem gridThree_base_slice_1265 :
    gridThreeBaseSlice 785 1297 256 = 13413525712 := by
  decide +kernel

theorem gridThree_slice_upper_1265 :
    gridThreeSlice 785 1297 256 ≤ 13413525712 := by
  have h := gridThreeSlice_le_base 785 1297 256
  rw [gridThree_base_slice_1265] at h
  exact h

theorem gridThree_base_slice_1266 :
    gridThreeBaseSlice 785 1553 256 = 39315806103 := by
  decide +kernel

theorem gridThree_slice_upper_1266 :
    gridThreeSlice 785 1553 256 ≤ 39315806103 := by
  have h := gridThreeSlice_le_base 785 1553 256
  rw [gridThree_base_slice_1266] at h
  exact h

theorem gridThree_base_slice_1267 :
    gridThreeBaseSlice 786 786 256 = 32054293315 := by
  decide +kernel

theorem gridThree_slice_upper_1267 :
    gridThreeSlice 786 786 256 ≤ 32054293315 := by
  have h := gridThreeSlice_le_base 786 786 256
  rw [gridThree_base_slice_1267] at h
  exact h

theorem gridThree_base_slice_1268 :
    gridThreeBaseSlice 786 1042 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1268 :
    gridThreeSlice 786 1042 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 786 1042 256
  rw [gridThree_base_slice_1268] at h
  exact h

theorem gridThree_base_slice_1269 :
    gridThreeBaseSlice 786 1298 256 = 14170023750 := by
  decide +kernel

theorem gridThree_slice_upper_1269 :
    gridThreeSlice 786 1298 256 ≤ 14170023750 := by
  have h := gridThreeSlice_le_base 786 1298 256
  rw [gridThree_base_slice_1269] at h
  exact h

theorem gridThree_base_slice_1270 :
    gridThreeBaseSlice 786 1554 256 = 38525690183 := by
  decide +kernel

theorem gridThree_slice_upper_1270 :
    gridThreeSlice 786 1554 256 ≤ 38525690183 := by
  have h := gridThreeSlice_le_base 786 1554 256
  rw [gridThree_base_slice_1270] at h
  exact h

theorem gridThree_base_slice_1271 :
    gridThreeBaseSlice 787 787 256 = 31734311646 := by
  decide +kernel

theorem gridThree_slice_upper_1271 :
    gridThreeSlice 787 787 256 ≤ 31734311646 := by
  have h := gridThreeSlice_le_base 787 787 256
  rw [gridThree_base_slice_1271] at h
  exact h

theorem gridThree_base_slice_1272 :
    gridThreeBaseSlice 787 1043 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1272 :
    gridThreeSlice 787 1043 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 787 1043 256
  rw [gridThree_base_slice_1272] at h
  exact h

theorem gridThree_base_slice_1273 :
    gridThreeBaseSlice 787 1299 256 = 14925481992 := by
  decide +kernel

theorem gridThree_slice_upper_1273 :
    gridThreeSlice 787 1299 256 ≤ 14925481992 := by
  have h := gridThreeSlice_le_base 787 1299 256
  rw [gridThree_base_slice_1273] at h
  exact h

theorem gridThree_base_slice_1274 :
    gridThreeBaseSlice 787 1555 256 = 38117002511 := by
  decide +kernel

theorem gridThree_slice_upper_1274 :
    gridThreeSlice 787 1555 256 ≤ 38117002511 := by
  have h := gridThreeSlice_le_base 787 1555 256
  rw [gridThree_base_slice_1274] at h
  exact h

theorem gridThree_base_slice_1275 :
    gridThreeBaseSlice 788 788 256 = 31414973129 := by
  decide +kernel

theorem gridThree_slice_upper_1275 :
    gridThreeSlice 788 788 256 ≤ 31414973129 := by
  have h := gridThreeSlice_le_base 788 788 256
  rw [gridThree_base_slice_1275] at h
  exact h

theorem gridThree_base_slice_1276 :
    gridThreeBaseSlice 788 1044 256 = 0 := by
  decide +kernel

theorem gridThree_slice_upper_1276 :
    gridThreeSlice 788 1044 256 ≤ 0 := by
  have h := gridThreeSlice_le_base 788 1044 256
  rw [gridThree_base_slice_1276] at h
  exact h

theorem gridThree_base_slice_1277 :
    gridThreeBaseSlice 788 1300 256 = 15679906483 := by
  decide +kernel

theorem gridThree_slice_upper_1277 :
    gridThreeSlice 788 1300 256 ≤ 15679906483 := by
  have h := gridThreeSlice_le_base 788 1300 256
  rw [gridThree_base_slice_1277] at h
  exact h

theorem gridThree_base_slice_1278 :
    gridThreeBaseSlice 788 1556 256 = 37328962383 := by
  decide +kernel

theorem gridThree_slice_upper_1278 :
    gridThreeSlice 788 1556 256 ≤ 37328962383 := by
  have h := gridThreeSlice_le_base 788 1556 256
  rw [gridThree_base_slice_1278] at h
  exact h

theorem gridThree_base_slice_1279 :
    gridThreeBaseSlice 789 789 256 = 31096274507 := by
  decide +kernel

theorem gridThree_slice_upper_1279 :
    gridThreeSlice 789 789 256 ≤ 31096274507 := by
  have h := gridThreeSlice_le_base 789 789 256
  rw [gridThree_base_slice_1279] at h
  exact h

end GoldbachChowla.Certificate
