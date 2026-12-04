import GoldbachChowla.Certificate.GridFiveBatch000
import GoldbachChowla.Certificate.GridFiveBatch001
import GoldbachChowla.Certificate.GridFiveBatch002
import GoldbachChowla.Certificate.GridFiveBatch003
import GoldbachChowla.Certificate.GridFiveBatch004
import GoldbachChowla.Certificate.GridFiveBatch005
import GoldbachChowla.Certificate.GridFiveBatch006
import GoldbachChowla.Certificate.GridFiveBatch007
import GoldbachChowla.Certificate.GridFiveBatch008
import GoldbachChowla.Certificate.GridFiveBatch009
import GoldbachChowla.Certificate.GridFiveBatch010
import GoldbachChowla.Certificate.GridFiveBatch011
import GoldbachChowla.Certificate.GridFiveNodeFirst

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridFive_node2_32_33 : gridKernelSum 256 2 [32, 33] = 21906655855 := by
  rw [gridKernelSum_step 256 1 [32, 33] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 33] = [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0032,
      gridFive_leaf_0033,
      gridFive_leaf_0034,
      gridFive_leaf_0035,
      gridFive_leaf_0036,
      gridFive_leaf_0037,
      gridFive_leaf_0038,
      gridFive_leaf_0039,
      gridFive_leaf_0040,
      gridFive_leaf_0041,
      gridFive_leaf_0042,
      gridFive_leaf_0043,
      gridFive_leaf_0044,
      gridFive_leaf_0045,
      gridFive_leaf_0046,
      gridFive_leaf_0047,
      gridFive_leaf_0048,
      gridFive_leaf_0049,
      gridFive_leaf_0050,
      gridFive_leaf_0051,
      gridFive_leaf_0052,
      gridFive_leaf_0053,
      gridFive_leaf_0054,
      gridFive_leaf_0055,
      gridFive_leaf_0056,
      gridFive_leaf_0057,
      gridFive_leaf_0058,
      gridFive_leaf_0059,
      gridFive_leaf_0060,
      gridFive_leaf_0061,
      gridFive_leaf_0062]
  all_goals decide +kernel

theorem gridFive_node2_32_34 : gridKernelSum 256 2 [32, 34] = 16303976860 := by
  rw [gridKernelSum_step 256 1 [32, 34] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 34] = [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0063,
      gridFive_leaf_0064,
      gridFive_leaf_0065,
      gridFive_leaf_0066,
      gridFive_leaf_0067,
      gridFive_leaf_0068,
      gridFive_leaf_0069,
      gridFive_leaf_0070,
      gridFive_leaf_0071,
      gridFive_leaf_0072,
      gridFive_leaf_0073,
      gridFive_leaf_0074,
      gridFive_leaf_0075,
      gridFive_leaf_0076,
      gridFive_leaf_0077,
      gridFive_leaf_0078,
      gridFive_leaf_0079,
      gridFive_leaf_0080,
      gridFive_leaf_0081,
      gridFive_leaf_0082,
      gridFive_leaf_0083,
      gridFive_leaf_0084,
      gridFive_leaf_0085,
      gridFive_leaf_0086,
      gridFive_leaf_0087,
      gridFive_leaf_0088,
      gridFive_leaf_0089,
      gridFive_leaf_0090,
      gridFive_leaf_0091,
      gridFive_leaf_0092]
  all_goals decide +kernel

theorem gridFive_node2_32_35 : gridKernelSum 256 2 [32, 35] = 10837501785 := by
  rw [gridKernelSum_step 256 1 [32, 35] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 35] = [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0093,
      gridFive_leaf_0094,
      gridFive_leaf_0095,
      gridFive_leaf_0096,
      gridFive_leaf_0097,
      gridFive_leaf_0098,
      gridFive_leaf_0099,
      gridFive_leaf_0100,
      gridFive_leaf_0101,
      gridFive_leaf_0102,
      gridFive_leaf_0103,
      gridFive_leaf_0104,
      gridFive_leaf_0105,
      gridFive_leaf_0106,
      gridFive_leaf_0107,
      gridFive_leaf_0108,
      gridFive_leaf_0109,
      gridFive_leaf_0110,
      gridFive_leaf_0111,
      gridFive_leaf_0112,
      gridFive_leaf_0113,
      gridFive_leaf_0114,
      gridFive_leaf_0115,
      gridFive_leaf_0116,
      gridFive_leaf_0117,
      gridFive_leaf_0118,
      gridFive_leaf_0119,
      gridFive_leaf_0120]
  all_goals decide +kernel

theorem gridFive_node2_32_36 : gridKernelSum 256 2 [32, 36] = 5435173083 := by
  rw [gridKernelSum_step 256 1 [32, 36] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 36] = [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0121,
      gridFive_leaf_0122,
      gridFive_leaf_0123,
      gridFive_leaf_0124,
      gridFive_leaf_0125,
      gridFive_leaf_0126,
      gridFive_leaf_0127,
      gridFive_leaf_0128,
      gridFive_leaf_0129,
      gridFive_leaf_0130,
      gridFive_leaf_0131,
      gridFive_leaf_0132,
      gridFive_leaf_0133,
      gridFive_leaf_0134,
      gridFive_leaf_0135,
      gridFive_leaf_0136,
      gridFive_leaf_0137,
      gridFive_leaf_0138,
      gridFive_leaf_0139,
      gridFive_leaf_0140,
      gridFive_leaf_0141,
      gridFive_leaf_0142,
      gridFive_leaf_0143,
      gridFive_leaf_0144,
      gridFive_leaf_0145,
      gridFive_leaf_0146,
      gridFive_leaf_0147]
  all_goals decide +kernel

theorem gridFive_node2_32_37 : gridKernelSum 256 2 [32, 37] = 832420417 := by
  rw [gridKernelSum_step 256 1 [32, 37] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 37] = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0148,
      gridFive_leaf_0149,
      gridFive_leaf_0150,
      gridFive_leaf_0151,
      gridFive_leaf_0152,
      gridFive_leaf_0153,
      gridFive_leaf_0154,
      gridFive_leaf_0155,
      gridFive_leaf_0156,
      gridFive_leaf_0157,
      gridFive_leaf_0158,
      gridFive_leaf_0159,
      gridFive_leaf_0160,
      gridFive_leaf_0161,
      gridFive_leaf_0162,
      gridFive_leaf_0163,
      gridFive_leaf_0164,
      gridFive_leaf_0165,
      gridFive_leaf_0166,
      gridFive_leaf_0167,
      gridFive_leaf_0168,
      gridFive_leaf_0169,
      gridFive_leaf_0170,
      gridFive_leaf_0171,
      gridFive_leaf_0172,
      gridFive_leaf_0173]
  all_goals decide +kernel

theorem gridFive_node2_32_38 : gridKernelSum 256 2 [32, 38] = 317055971 := by
  rw [gridKernelSum_step 256 1 [32, 38] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0174,
      gridFive_leaf_0175,
      gridFive_leaf_0176,
      gridFive_leaf_0177,
      gridFive_leaf_0178,
      gridFive_leaf_0179,
      gridFive_leaf_0180,
      gridFive_leaf_0181,
      gridFive_leaf_0182,
      gridFive_leaf_0183,
      gridFive_leaf_0184,
      gridFive_leaf_0185,
      gridFive_leaf_0186,
      gridFive_leaf_0187,
      gridFive_leaf_0188,
      gridFive_leaf_0189,
      gridFive_leaf_0190,
      gridFive_leaf_0191,
      gridFive_leaf_0192,
      gridFive_leaf_0193,
      gridFive_leaf_0194,
      gridFive_leaf_0195,
      gridFive_leaf_0196,
      gridFive_leaf_0197]
  all_goals decide +kernel

theorem gridFive_node2_32_39 : gridKernelSum 256 2 [32, 39] = 260647279 := by
  rw [gridKernelSum_step 256 1 [32, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0198,
      gridFive_leaf_0199,
      gridFive_leaf_0200,
      gridFive_leaf_0201,
      gridFive_leaf_0202,
      gridFive_leaf_0203,
      gridFive_leaf_0204,
      gridFive_leaf_0205,
      gridFive_leaf_0206,
      gridFive_leaf_0207,
      gridFive_leaf_0208,
      gridFive_leaf_0209,
      gridFive_leaf_0210,
      gridFive_leaf_0211,
      gridFive_leaf_0212,
      gridFive_leaf_0213,
      gridFive_leaf_0214,
      gridFive_leaf_0215,
      gridFive_leaf_0216,
      gridFive_leaf_0217,
      gridFive_leaf_0218,
      gridFive_leaf_0219,
      gridFive_leaf_0220]
  all_goals decide +kernel

theorem gridFive_node2_32_40 : gridKernelSum 256 2 [32, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0221,
      gridFive_leaf_0222,
      gridFive_leaf_0223,
      gridFive_leaf_0224,
      gridFive_leaf_0225,
      gridFive_leaf_0226,
      gridFive_leaf_0227,
      gridFive_leaf_0228,
      gridFive_leaf_0229,
      gridFive_leaf_0230,
      gridFive_leaf_0231,
      gridFive_leaf_0232,
      gridFive_leaf_0233,
      gridFive_leaf_0234,
      gridFive_leaf_0235,
      gridFive_leaf_0236,
      gridFive_leaf_0237,
      gridFive_leaf_0238,
      gridFive_leaf_0239,
      gridFive_leaf_0240,
      gridFive_leaf_0241,
      gridFive_leaf_0242]
  all_goals decide +kernel

theorem gridFive_node2_32_41 : gridKernelSum 256 2 [32, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0243,
      gridFive_leaf_0244,
      gridFive_leaf_0245,
      gridFive_leaf_0246,
      gridFive_leaf_0247,
      gridFive_leaf_0248,
      gridFive_leaf_0249,
      gridFive_leaf_0250,
      gridFive_leaf_0251,
      gridFive_leaf_0252,
      gridFive_leaf_0253,
      gridFive_leaf_0254,
      gridFive_leaf_0255,
      gridFive_leaf_0256,
      gridFive_leaf_0257,
      gridFive_leaf_0258,
      gridFive_leaf_0259,
      gridFive_leaf_0260,
      gridFive_leaf_0261,
      gridFive_leaf_0262]
  all_goals decide +kernel

theorem gridFive_node2_32_42 : gridKernelSum 256 2 [32, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0263,
      gridFive_leaf_0264,
      gridFive_leaf_0265,
      gridFive_leaf_0266,
      gridFive_leaf_0267,
      gridFive_leaf_0268,
      gridFive_leaf_0269,
      gridFive_leaf_0270,
      gridFive_leaf_0271,
      gridFive_leaf_0272,
      gridFive_leaf_0273,
      gridFive_leaf_0274,
      gridFive_leaf_0275,
      gridFive_leaf_0276,
      gridFive_leaf_0277,
      gridFive_leaf_0278,
      gridFive_leaf_0279,
      gridFive_leaf_0280,
      gridFive_leaf_0281]
  all_goals decide +kernel

theorem gridFive_node2_32_43 : gridKernelSum 256 2 [32, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0282,
      gridFive_leaf_0283,
      gridFive_leaf_0284,
      gridFive_leaf_0285,
      gridFive_leaf_0286,
      gridFive_leaf_0287,
      gridFive_leaf_0288,
      gridFive_leaf_0289,
      gridFive_leaf_0290,
      gridFive_leaf_0291,
      gridFive_leaf_0292,
      gridFive_leaf_0293,
      gridFive_leaf_0294,
      gridFive_leaf_0295,
      gridFive_leaf_0296,
      gridFive_leaf_0297,
      gridFive_leaf_0298,
      gridFive_leaf_0299]
  all_goals decide +kernel

theorem gridFive_node2_32_44 : gridKernelSum 256 2 [32, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0300,
      gridFive_leaf_0301,
      gridFive_leaf_0302,
      gridFive_leaf_0303,
      gridFive_leaf_0304,
      gridFive_leaf_0305,
      gridFive_leaf_0306,
      gridFive_leaf_0307,
      gridFive_leaf_0308,
      gridFive_leaf_0309,
      gridFive_leaf_0310,
      gridFive_leaf_0311,
      gridFive_leaf_0312,
      gridFive_leaf_0313,
      gridFive_leaf_0314,
      gridFive_leaf_0315]
  all_goals decide +kernel

theorem gridFive_node2_32_45 : gridKernelSum 256 2 [32, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0316,
      gridFive_leaf_0317,
      gridFive_leaf_0318,
      gridFive_leaf_0319,
      gridFive_leaf_0320,
      gridFive_leaf_0321,
      gridFive_leaf_0322,
      gridFive_leaf_0323,
      gridFive_leaf_0324,
      gridFive_leaf_0325,
      gridFive_leaf_0326,
      gridFive_leaf_0327,
      gridFive_leaf_0328,
      gridFive_leaf_0329,
      gridFive_leaf_0330]
  all_goals decide +kernel

theorem gridFive_node2_32_46 : gridKernelSum 256 2 [32, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0331,
      gridFive_leaf_0332,
      gridFive_leaf_0333,
      gridFive_leaf_0334,
      gridFive_leaf_0335,
      gridFive_leaf_0336,
      gridFive_leaf_0337,
      gridFive_leaf_0338,
      gridFive_leaf_0339,
      gridFive_leaf_0340,
      gridFive_leaf_0341,
      gridFive_leaf_0342,
      gridFive_leaf_0343,
      gridFive_leaf_0344]
  all_goals decide +kernel

theorem gridFive_node2_32_47 : gridKernelSum 256 2 [32, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0345,
      gridFive_leaf_0346,
      gridFive_leaf_0347,
      gridFive_leaf_0348,
      gridFive_leaf_0349,
      gridFive_leaf_0350,
      gridFive_leaf_0351,
      gridFive_leaf_0352,
      gridFive_leaf_0353,
      gridFive_leaf_0354,
      gridFive_leaf_0355,
      gridFive_leaf_0356]
  all_goals decide +kernel

theorem gridFive_node2_32_48 : gridKernelSum 256 2 [32, 48] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0357,
      gridFive_leaf_0358,
      gridFive_leaf_0359,
      gridFive_leaf_0360,
      gridFive_leaf_0361,
      gridFive_leaf_0362,
      gridFive_leaf_0363,
      gridFive_leaf_0364,
      gridFive_leaf_0365,
      gridFive_leaf_0366,
      gridFive_leaf_0367]
  all_goals decide +kernel

theorem gridFive_node2_32_49 : gridKernelSum 256 2 [32, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 49] = [49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0368,
      gridFive_leaf_0369,
      gridFive_leaf_0370,
      gridFive_leaf_0371,
      gridFive_leaf_0372,
      gridFive_leaf_0373,
      gridFive_leaf_0374,
      gridFive_leaf_0375,
      gridFive_leaf_0376,
      gridFive_leaf_0377]
  all_goals decide +kernel

theorem gridFive_node2_32_50 : gridKernelSum 256 2 [32, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 50] = [50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0378,
      gridFive_leaf_0379,
      gridFive_leaf_0380,
      gridFive_leaf_0381,
      gridFive_leaf_0382,
      gridFive_leaf_0383,
      gridFive_leaf_0384,
      gridFive_leaf_0385]
  all_goals decide +kernel

theorem gridFive_node2_32_51 : gridKernelSum 256 2 [32, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 51] = [51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0386,
      gridFive_leaf_0387,
      gridFive_leaf_0388,
      gridFive_leaf_0389,
      gridFive_leaf_0390,
      gridFive_leaf_0391,
      gridFive_leaf_0392]
  all_goals decide +kernel

theorem gridFive_node2_32_52 : gridKernelSum 256 2 [32, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 52] = [52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0393,
      gridFive_leaf_0394,
      gridFive_leaf_0395,
      gridFive_leaf_0396,
      gridFive_leaf_0397,
      gridFive_leaf_0398]
  all_goals decide +kernel

theorem gridFive_node2_32_53 : gridKernelSum 256 2 [32, 53] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 53] = [53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0399,
      gridFive_leaf_0400,
      gridFive_leaf_0401,
      gridFive_leaf_0402]
  all_goals decide +kernel

theorem gridFive_node2_32_54 : gridKernelSum 256 2 [32, 54] = 0 := by
  rw [gridKernelSum_step 256 1 [32, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 54] = [54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0403,
      gridFive_leaf_0404,
      gridFive_leaf_0405]
  all_goals decide +kernel

theorem gridFive_node2_32_55 : gridKernelSum 256 2 [32, 55] = 18833479 := by
  rw [gridKernelSum_step 256 1 [32, 55] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 55] = [55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0406,
      gridFive_leaf_0407]
  all_goals decide +kernel

theorem gridFive_node2_33_33 : gridKernelSum 256 2 [33, 33] = 23269599069 := by
  rw [gridKernelSum_step 256 1 [33, 33] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 33] = [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0408,
      gridFive_leaf_0409,
      gridFive_leaf_0410,
      gridFive_leaf_0411,
      gridFive_leaf_0412,
      gridFive_leaf_0413,
      gridFive_leaf_0414,
      gridFive_leaf_0415,
      gridFive_leaf_0416,
      gridFive_leaf_0417,
      gridFive_leaf_0418,
      gridFive_leaf_0419,
      gridFive_leaf_0420,
      gridFive_leaf_0421,
      gridFive_leaf_0422,
      gridFive_leaf_0423,
      gridFive_leaf_0424,
      gridFive_leaf_0425,
      gridFive_leaf_0426,
      gridFive_leaf_0427,
      gridFive_leaf_0428,
      gridFive_leaf_0429,
      gridFive_leaf_0430,
      gridFive_leaf_0431,
      gridFive_leaf_0432,
      gridFive_leaf_0433,
      gridFive_leaf_0434,
      gridFive_leaf_0435,
      gridFive_leaf_0436,
      gridFive_leaf_0437,
      gridFive_leaf_0438]
  all_goals decide +kernel

theorem gridFive_node2_33_34 : gridKernelSum 256 2 [33, 34] = 23921223889 := by
  rw [gridKernelSum_step 256 1 [33, 34] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 34] = [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0439,
      gridFive_leaf_0440,
      gridFive_leaf_0441,
      gridFive_leaf_0442,
      gridFive_leaf_0443,
      gridFive_leaf_0444,
      gridFive_leaf_0445,
      gridFive_leaf_0446,
      gridFive_leaf_0447,
      gridFive_leaf_0448,
      gridFive_leaf_0449,
      gridFive_leaf_0450,
      gridFive_leaf_0451,
      gridFive_leaf_0452,
      gridFive_leaf_0453,
      gridFive_leaf_0454,
      gridFive_leaf_0455,
      gridFive_leaf_0456,
      gridFive_leaf_0457,
      gridFive_leaf_0458,
      gridFive_leaf_0459,
      gridFive_leaf_0460,
      gridFive_leaf_0461,
      gridFive_leaf_0462,
      gridFive_leaf_0463,
      gridFive_leaf_0464,
      gridFive_leaf_0465,
      gridFive_leaf_0466,
      gridFive_leaf_0467]
  all_goals decide +kernel

theorem gridFive_node2_33_35 : gridKernelSum 256 2 [33, 35] = 15417878728 := by
  rw [gridKernelSum_step 256 1 [33, 35] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 35] = [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0468,
      gridFive_leaf_0469,
      gridFive_leaf_0470,
      gridFive_leaf_0471,
      gridFive_leaf_0472,
      gridFive_leaf_0473,
      gridFive_leaf_0474,
      gridFive_leaf_0475,
      gridFive_leaf_0476,
      gridFive_leaf_0477,
      gridFive_leaf_0478,
      gridFive_leaf_0479,
      gridFive_leaf_0480,
      gridFive_leaf_0481,
      gridFive_leaf_0482,
      gridFive_leaf_0483,
      gridFive_leaf_0484,
      gridFive_leaf_0485,
      gridFive_leaf_0486,
      gridFive_leaf_0487,
      gridFive_leaf_0488,
      gridFive_leaf_0489,
      gridFive_leaf_0490,
      gridFive_leaf_0491,
      gridFive_leaf_0492,
      gridFive_leaf_0493,
      gridFive_leaf_0494,
      gridFive_leaf_0495]
  all_goals decide +kernel

theorem gridFive_node2_33_36 : gridKernelSum 256 2 [33, 36] = 7041271146 := by
  rw [gridKernelSum_step 256 1 [33, 36] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 36] = [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0496,
      gridFive_leaf_0497,
      gridFive_leaf_0498,
      gridFive_leaf_0499,
      gridFive_leaf_0500,
      gridFive_leaf_0501,
      gridFive_leaf_0502,
      gridFive_leaf_0503,
      gridFive_leaf_0504,
      gridFive_leaf_0505,
      gridFive_leaf_0506,
      gridFive_leaf_0507,
      gridFive_leaf_0508,
      gridFive_leaf_0509,
      gridFive_leaf_0510,
      gridFive_leaf_0511,
      gridFive_leaf_0512,
      gridFive_leaf_0513,
      gridFive_leaf_0514,
      gridFive_leaf_0515,
      gridFive_leaf_0516,
      gridFive_leaf_0517,
      gridFive_leaf_0518,
      gridFive_leaf_0519,
      gridFive_leaf_0520,
      gridFive_leaf_0521,
      gridFive_leaf_0522]
  all_goals decide +kernel

theorem gridFive_node2_33_37 : gridKernelSum 256 2 [33, 37] = 994884914 := by
  rw [gridKernelSum_step 256 1 [33, 37] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 37] = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0523,
      gridFive_leaf_0524,
      gridFive_leaf_0525,
      gridFive_leaf_0526,
      gridFive_leaf_0527,
      gridFive_leaf_0528,
      gridFive_leaf_0529,
      gridFive_leaf_0530,
      gridFive_leaf_0531,
      gridFive_leaf_0532,
      gridFive_leaf_0533,
      gridFive_leaf_0534,
      gridFive_leaf_0535,
      gridFive_leaf_0536,
      gridFive_leaf_0537,
      gridFive_leaf_0538,
      gridFive_leaf_0539,
      gridFive_leaf_0540,
      gridFive_leaf_0541,
      gridFive_leaf_0542,
      gridFive_leaf_0543,
      gridFive_leaf_0544,
      gridFive_leaf_0545,
      gridFive_leaf_0546,
      gridFive_leaf_0547]
  all_goals decide +kernel

theorem gridFive_node2_33_38 : gridKernelSum 256 2 [33, 38] = 455751054 := by
  rw [gridKernelSum_step 256 1 [33, 38] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0548,
      gridFive_leaf_0549,
      gridFive_leaf_0550,
      gridFive_leaf_0551,
      gridFive_leaf_0552,
      gridFive_leaf_0553,
      gridFive_leaf_0554,
      gridFive_leaf_0555,
      gridFive_leaf_0556,
      gridFive_leaf_0557,
      gridFive_leaf_0558,
      gridFive_leaf_0559,
      gridFive_leaf_0560,
      gridFive_leaf_0561,
      gridFive_leaf_0562,
      gridFive_leaf_0563,
      gridFive_leaf_0564,
      gridFive_leaf_0565,
      gridFive_leaf_0566,
      gridFive_leaf_0567,
      gridFive_leaf_0568,
      gridFive_leaf_0569,
      gridFive_leaf_0570,
      gridFive_leaf_0571]
  all_goals decide +kernel

theorem gridFive_node2_33_39 : gridKernelSum 256 2 [33, 39] = 111123884 := by
  rw [gridKernelSum_step 256 1 [33, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0572,
      gridFive_leaf_0573,
      gridFive_leaf_0574,
      gridFive_leaf_0575,
      gridFive_leaf_0576,
      gridFive_leaf_0577,
      gridFive_leaf_0578,
      gridFive_leaf_0579,
      gridFive_leaf_0580,
      gridFive_leaf_0581,
      gridFive_leaf_0582,
      gridFive_leaf_0583,
      gridFive_leaf_0584,
      gridFive_leaf_0585,
      gridFive_leaf_0586,
      gridFive_leaf_0587,
      gridFive_leaf_0588,
      gridFive_leaf_0589,
      gridFive_leaf_0590,
      gridFive_leaf_0591,
      gridFive_leaf_0592,
      gridFive_leaf_0593,
      gridFive_leaf_0594]
  all_goals decide +kernel

theorem gridFive_node2_33_40 : gridKernelSum 256 2 [33, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0595,
      gridFive_leaf_0596,
      gridFive_leaf_0597,
      gridFive_leaf_0598,
      gridFive_leaf_0599,
      gridFive_leaf_0600,
      gridFive_leaf_0601,
      gridFive_leaf_0602,
      gridFive_leaf_0603,
      gridFive_leaf_0604,
      gridFive_leaf_0605,
      gridFive_leaf_0606,
      gridFive_leaf_0607,
      gridFive_leaf_0608,
      gridFive_leaf_0609,
      gridFive_leaf_0610,
      gridFive_leaf_0611,
      gridFive_leaf_0612,
      gridFive_leaf_0613,
      gridFive_leaf_0614,
      gridFive_leaf_0615]
  all_goals decide +kernel

theorem gridFive_node2_33_41 : gridKernelSum 256 2 [33, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0616,
      gridFive_leaf_0617,
      gridFive_leaf_0618,
      gridFive_leaf_0619,
      gridFive_leaf_0620,
      gridFive_leaf_0621,
      gridFive_leaf_0622,
      gridFive_leaf_0623,
      gridFive_leaf_0624,
      gridFive_leaf_0625,
      gridFive_leaf_0626,
      gridFive_leaf_0627,
      gridFive_leaf_0628,
      gridFive_leaf_0629,
      gridFive_leaf_0630,
      gridFive_leaf_0631,
      gridFive_leaf_0632,
      gridFive_leaf_0633,
      gridFive_leaf_0634,
      gridFive_leaf_0635]
  all_goals decide +kernel

theorem gridFive_node2_33_42 : gridKernelSum 256 2 [33, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0636,
      gridFive_leaf_0637,
      gridFive_leaf_0638,
      gridFive_leaf_0639,
      gridFive_leaf_0640,
      gridFive_leaf_0641,
      gridFive_leaf_0642,
      gridFive_leaf_0643,
      gridFive_leaf_0644,
      gridFive_leaf_0645,
      gridFive_leaf_0646,
      gridFive_leaf_0647,
      gridFive_leaf_0648,
      gridFive_leaf_0649,
      gridFive_leaf_0650,
      gridFive_leaf_0651,
      gridFive_leaf_0652,
      gridFive_leaf_0653,
      gridFive_leaf_0654]
  all_goals decide +kernel

theorem gridFive_node2_33_43 : gridKernelSum 256 2 [33, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0655,
      gridFive_leaf_0656,
      gridFive_leaf_0657,
      gridFive_leaf_0658,
      gridFive_leaf_0659,
      gridFive_leaf_0660,
      gridFive_leaf_0661,
      gridFive_leaf_0662,
      gridFive_leaf_0663,
      gridFive_leaf_0664,
      gridFive_leaf_0665,
      gridFive_leaf_0666,
      gridFive_leaf_0667,
      gridFive_leaf_0668,
      gridFive_leaf_0669,
      gridFive_leaf_0670,
      gridFive_leaf_0671]
  all_goals decide +kernel

theorem gridFive_node2_33_44 : gridKernelSum 256 2 [33, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0672,
      gridFive_leaf_0673,
      gridFive_leaf_0674,
      gridFive_leaf_0675,
      gridFive_leaf_0676,
      gridFive_leaf_0677,
      gridFive_leaf_0678,
      gridFive_leaf_0679,
      gridFive_leaf_0680,
      gridFive_leaf_0681,
      gridFive_leaf_0682,
      gridFive_leaf_0683,
      gridFive_leaf_0684,
      gridFive_leaf_0685,
      gridFive_leaf_0686,
      gridFive_leaf_0687]
  all_goals decide +kernel

theorem gridFive_node2_33_45 : gridKernelSum 256 2 [33, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0688,
      gridFive_leaf_0689,
      gridFive_leaf_0690,
      gridFive_leaf_0691,
      gridFive_leaf_0692,
      gridFive_leaf_0693,
      gridFive_leaf_0694,
      gridFive_leaf_0695,
      gridFive_leaf_0696,
      gridFive_leaf_0697,
      gridFive_leaf_0698,
      gridFive_leaf_0699,
      gridFive_leaf_0700,
      gridFive_leaf_0701,
      gridFive_leaf_0702]
  all_goals decide +kernel

theorem gridFive_node2_33_46 : gridKernelSum 256 2 [33, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0703,
      gridFive_leaf_0704,
      gridFive_leaf_0705,
      gridFive_leaf_0706,
      gridFive_leaf_0707,
      gridFive_leaf_0708,
      gridFive_leaf_0709,
      gridFive_leaf_0710,
      gridFive_leaf_0711,
      gridFive_leaf_0712,
      gridFive_leaf_0713,
      gridFive_leaf_0714,
      gridFive_leaf_0715]
  all_goals decide +kernel

theorem gridFive_node2_33_47 : gridKernelSum 256 2 [33, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0716,
      gridFive_leaf_0717,
      gridFive_leaf_0718,
      gridFive_leaf_0719,
      gridFive_leaf_0720,
      gridFive_leaf_0721,
      gridFive_leaf_0722,
      gridFive_leaf_0723,
      gridFive_leaf_0724,
      gridFive_leaf_0725,
      gridFive_leaf_0726,
      gridFive_leaf_0727]
  all_goals decide +kernel

theorem gridFive_node2_33_48 : gridKernelSum 256 2 [33, 48] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0728,
      gridFive_leaf_0729,
      gridFive_leaf_0730,
      gridFive_leaf_0731,
      gridFive_leaf_0732,
      gridFive_leaf_0733,
      gridFive_leaf_0734,
      gridFive_leaf_0735,
      gridFive_leaf_0736,
      gridFive_leaf_0737,
      gridFive_leaf_0738]
  all_goals decide +kernel

theorem gridFive_node2_33_49 : gridKernelSum 256 2 [33, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 49] = [49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0739,
      gridFive_leaf_0740,
      gridFive_leaf_0741,
      gridFive_leaf_0742,
      gridFive_leaf_0743,
      gridFive_leaf_0744,
      gridFive_leaf_0745,
      gridFive_leaf_0746,
      gridFive_leaf_0747]
  all_goals decide +kernel

theorem gridFive_node2_33_50 : gridKernelSum 256 2 [33, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 50] = [50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0748,
      gridFive_leaf_0749,
      gridFive_leaf_0750,
      gridFive_leaf_0751,
      gridFive_leaf_0752,
      gridFive_leaf_0753,
      gridFive_leaf_0754,
      gridFive_leaf_0755]
  all_goals decide +kernel

theorem gridFive_node2_33_51 : gridKernelSum 256 2 [33, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 51] = [51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0756,
      gridFive_leaf_0757,
      gridFive_leaf_0758,
      gridFive_leaf_0759,
      gridFive_leaf_0760,
      gridFive_leaf_0761,
      gridFive_leaf_0762]
  all_goals decide +kernel

theorem gridFive_node2_33_52 : gridKernelSum 256 2 [33, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 52] = [52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0763,
      gridFive_leaf_0764,
      gridFive_leaf_0765,
      gridFive_leaf_0766,
      gridFive_leaf_0767]
  all_goals decide +kernel

theorem gridFive_node2_33_53 : gridKernelSum 256 2 [33, 53] = 0 := by
  rw [gridKernelSum_step 256 1 [33, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 53] = [53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0768,
      gridFive_leaf_0769,
      gridFive_leaf_0770,
      gridFive_leaf_0771]
  all_goals decide +kernel

theorem gridFive_node2_33_54 : gridKernelSum 256 2 [33, 54] = 26900024 := by
  rw [gridKernelSum_step 256 1 [33, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 54] = [54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0772,
      gridFive_leaf_0773,
      gridFive_leaf_0774]
  all_goals decide +kernel

theorem gridFive_node2_33_55 : gridKernelSum 256 2 [33, 55] = 41230622 := by
  rw [gridKernelSum_step 256 1 [33, 55] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [33, 55] = [55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0775]
  all_goals decide +kernel

theorem gridFive_node2_34_34 : gridKernelSum 256 2 [34, 34] = 21660411307 := by
  rw [gridKernelSum_step 256 1 [34, 34] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 34] = [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0776,
      gridFive_leaf_0777,
      gridFive_leaf_0778,
      gridFive_leaf_0779,
      gridFive_leaf_0780,
      gridFive_leaf_0781,
      gridFive_leaf_0782,
      gridFive_leaf_0783,
      gridFive_leaf_0784,
      gridFive_leaf_0785,
      gridFive_leaf_0786,
      gridFive_leaf_0787,
      gridFive_leaf_0788,
      gridFive_leaf_0789,
      gridFive_leaf_0790,
      gridFive_leaf_0791,
      gridFive_leaf_0792,
      gridFive_leaf_0793,
      gridFive_leaf_0794,
      gridFive_leaf_0795,
      gridFive_leaf_0796,
      gridFive_leaf_0797,
      gridFive_leaf_0798,
      gridFive_leaf_0799,
      gridFive_leaf_0800,
      gridFive_leaf_0801,
      gridFive_leaf_0802,
      gridFive_leaf_0803,
      gridFive_leaf_0804]
  all_goals decide +kernel

theorem gridFive_node2_34_35 : gridKernelSum 256 2 [34, 35] = 18880448587 := by
  rw [gridKernelSum_step 256 1 [34, 35] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 35] = [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0805,
      gridFive_leaf_0806,
      gridFive_leaf_0807,
      gridFive_leaf_0808,
      gridFive_leaf_0809,
      gridFive_leaf_0810,
      gridFive_leaf_0811,
      gridFive_leaf_0812,
      gridFive_leaf_0813,
      gridFive_leaf_0814,
      gridFive_leaf_0815,
      gridFive_leaf_0816,
      gridFive_leaf_0817,
      gridFive_leaf_0818,
      gridFive_leaf_0819,
      gridFive_leaf_0820,
      gridFive_leaf_0821,
      gridFive_leaf_0822,
      gridFive_leaf_0823,
      gridFive_leaf_0824,
      gridFive_leaf_0825,
      gridFive_leaf_0826,
      gridFive_leaf_0827,
      gridFive_leaf_0828,
      gridFive_leaf_0829,
      gridFive_leaf_0830,
      gridFive_leaf_0831,
      gridFive_leaf_0832]
  all_goals decide +kernel

theorem gridFive_node2_34_36 : gridKernelSum 256 2 [34, 36] = 7691939542 := by
  rw [gridKernelSum_step 256 1 [34, 36] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 36] = [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0833,
      gridFive_leaf_0834,
      gridFive_leaf_0835,
      gridFive_leaf_0836,
      gridFive_leaf_0837,
      gridFive_leaf_0838,
      gridFive_leaf_0839,
      gridFive_leaf_0840,
      gridFive_leaf_0841,
      gridFive_leaf_0842,
      gridFive_leaf_0843,
      gridFive_leaf_0844,
      gridFive_leaf_0845,
      gridFive_leaf_0846,
      gridFive_leaf_0847,
      gridFive_leaf_0848,
      gridFive_leaf_0849,
      gridFive_leaf_0850,
      gridFive_leaf_0851,
      gridFive_leaf_0852,
      gridFive_leaf_0853,
      gridFive_leaf_0854,
      gridFive_leaf_0855,
      gridFive_leaf_0856,
      gridFive_leaf_0857,
      gridFive_leaf_0858]
  all_goals decide +kernel

theorem gridFive_node2_34_37 : gridKernelSum 256 2 [34, 37] = 1095574918 := by
  rw [gridKernelSum_step 256 1 [34, 37] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 37] = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0859,
      gridFive_leaf_0860,
      gridFive_leaf_0861,
      gridFive_leaf_0862,
      gridFive_leaf_0863,
      gridFive_leaf_0864,
      gridFive_leaf_0865,
      gridFive_leaf_0866,
      gridFive_leaf_0867,
      gridFive_leaf_0868,
      gridFive_leaf_0869,
      gridFive_leaf_0870,
      gridFive_leaf_0871,
      gridFive_leaf_0872,
      gridFive_leaf_0873,
      gridFive_leaf_0874,
      gridFive_leaf_0875,
      gridFive_leaf_0876,
      gridFive_leaf_0877,
      gridFive_leaf_0878,
      gridFive_leaf_0879,
      gridFive_leaf_0880,
      gridFive_leaf_0881,
      gridFive_leaf_0882,
      gridFive_leaf_0883]
  all_goals decide +kernel

theorem gridFive_node2_34_38 : gridKernelSum 256 2 [34, 38] = 316220548 := by
  rw [gridKernelSum_step 256 1 [34, 38] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0884,
      gridFive_leaf_0885,
      gridFive_leaf_0886,
      gridFive_leaf_0887,
      gridFive_leaf_0888,
      gridFive_leaf_0889,
      gridFive_leaf_0890,
      gridFive_leaf_0891,
      gridFive_leaf_0892,
      gridFive_leaf_0893,
      gridFive_leaf_0894,
      gridFive_leaf_0895,
      gridFive_leaf_0896,
      gridFive_leaf_0897,
      gridFive_leaf_0898,
      gridFive_leaf_0899,
      gridFive_leaf_0900,
      gridFive_leaf_0901,
      gridFive_leaf_0902,
      gridFive_leaf_0903,
      gridFive_leaf_0904,
      gridFive_leaf_0905,
      gridFive_leaf_0906,
      gridFive_leaf_0907]
  all_goals decide +kernel

theorem gridFive_node2_34_39 : gridKernelSum 256 2 [34, 39] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0908,
      gridFive_leaf_0909,
      gridFive_leaf_0910,
      gridFive_leaf_0911,
      gridFive_leaf_0912,
      gridFive_leaf_0913,
      gridFive_leaf_0914,
      gridFive_leaf_0915,
      gridFive_leaf_0916,
      gridFive_leaf_0917,
      gridFive_leaf_0918,
      gridFive_leaf_0919,
      gridFive_leaf_0920,
      gridFive_leaf_0921,
      gridFive_leaf_0922,
      gridFive_leaf_0923,
      gridFive_leaf_0924,
      gridFive_leaf_0925,
      gridFive_leaf_0926,
      gridFive_leaf_0927,
      gridFive_leaf_0928,
      gridFive_leaf_0929]
  all_goals decide +kernel

theorem gridFive_node2_34_40 : gridKernelSum 256 2 [34, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0930,
      gridFive_leaf_0931,
      gridFive_leaf_0932,
      gridFive_leaf_0933,
      gridFive_leaf_0934,
      gridFive_leaf_0935,
      gridFive_leaf_0936,
      gridFive_leaf_0937,
      gridFive_leaf_0938,
      gridFive_leaf_0939,
      gridFive_leaf_0940,
      gridFive_leaf_0941,
      gridFive_leaf_0942,
      gridFive_leaf_0943,
      gridFive_leaf_0944,
      gridFive_leaf_0945,
      gridFive_leaf_0946,
      gridFive_leaf_0947,
      gridFive_leaf_0948,
      gridFive_leaf_0949,
      gridFive_leaf_0950]
  all_goals decide +kernel

theorem gridFive_node2_34_41 : gridKernelSum 256 2 [34, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0951,
      gridFive_leaf_0952,
      gridFive_leaf_0953,
      gridFive_leaf_0954,
      gridFive_leaf_0955,
      gridFive_leaf_0956,
      gridFive_leaf_0957,
      gridFive_leaf_0958,
      gridFive_leaf_0959,
      gridFive_leaf_0960,
      gridFive_leaf_0961,
      gridFive_leaf_0962,
      gridFive_leaf_0963,
      gridFive_leaf_0964,
      gridFive_leaf_0965,
      gridFive_leaf_0966,
      gridFive_leaf_0967,
      gridFive_leaf_0968,
      gridFive_leaf_0969,
      gridFive_leaf_0970]
  all_goals decide +kernel

theorem gridFive_node2_34_42 : gridKernelSum 256 2 [34, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0971,
      gridFive_leaf_0972,
      gridFive_leaf_0973,
      gridFive_leaf_0974,
      gridFive_leaf_0975,
      gridFive_leaf_0976,
      gridFive_leaf_0977,
      gridFive_leaf_0978,
      gridFive_leaf_0979,
      gridFive_leaf_0980,
      gridFive_leaf_0981,
      gridFive_leaf_0982,
      gridFive_leaf_0983,
      gridFive_leaf_0984,
      gridFive_leaf_0985,
      gridFive_leaf_0986,
      gridFive_leaf_0987,
      gridFive_leaf_0988]
  all_goals decide +kernel

theorem gridFive_node2_34_43 : gridKernelSum 256 2 [34, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0989,
      gridFive_leaf_0990,
      gridFive_leaf_0991,
      gridFive_leaf_0992,
      gridFive_leaf_0993,
      gridFive_leaf_0994,
      gridFive_leaf_0995,
      gridFive_leaf_0996,
      gridFive_leaf_0997,
      gridFive_leaf_0998,
      gridFive_leaf_0999,
      gridFive_leaf_1000,
      gridFive_leaf_1001,
      gridFive_leaf_1002,
      gridFive_leaf_1003,
      gridFive_leaf_1004,
      gridFive_leaf_1005]
  all_goals decide +kernel

theorem gridFive_node2_34_44 : gridKernelSum 256 2 [34, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1006,
      gridFive_leaf_1007,
      gridFive_leaf_1008,
      gridFive_leaf_1009,
      gridFive_leaf_1010,
      gridFive_leaf_1011,
      gridFive_leaf_1012,
      gridFive_leaf_1013,
      gridFive_leaf_1014,
      gridFive_leaf_1015,
      gridFive_leaf_1016,
      gridFive_leaf_1017,
      gridFive_leaf_1018,
      gridFive_leaf_1019,
      gridFive_leaf_1020,
      gridFive_leaf_1021]
  all_goals decide +kernel

theorem gridFive_node2_34_45 : gridKernelSum 256 2 [34, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1022,
      gridFive_leaf_1023,
      gridFive_leaf_1024,
      gridFive_leaf_1025,
      gridFive_leaf_1026,
      gridFive_leaf_1027,
      gridFive_leaf_1028,
      gridFive_leaf_1029,
      gridFive_leaf_1030,
      gridFive_leaf_1031,
      gridFive_leaf_1032,
      gridFive_leaf_1033,
      gridFive_leaf_1034,
      gridFive_leaf_1035]
  all_goals decide +kernel

theorem gridFive_node2_34_46 : gridKernelSum 256 2 [34, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1036,
      gridFive_leaf_1037,
      gridFive_leaf_1038,
      gridFive_leaf_1039,
      gridFive_leaf_1040,
      gridFive_leaf_1041,
      gridFive_leaf_1042,
      gridFive_leaf_1043,
      gridFive_leaf_1044,
      gridFive_leaf_1045,
      gridFive_leaf_1046,
      gridFive_leaf_1047,
      gridFive_leaf_1048]
  all_goals decide +kernel

theorem gridFive_node2_34_47 : gridKernelSum 256 2 [34, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1049,
      gridFive_leaf_1050,
      gridFive_leaf_1051,
      gridFive_leaf_1052,
      gridFive_leaf_1053,
      gridFive_leaf_1054,
      gridFive_leaf_1055,
      gridFive_leaf_1056,
      gridFive_leaf_1057,
      gridFive_leaf_1058,
      gridFive_leaf_1059,
      gridFive_leaf_1060]
  all_goals decide +kernel

theorem gridFive_node2_34_48 : gridKernelSum 256 2 [34, 48] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1061,
      gridFive_leaf_1062,
      gridFive_leaf_1063,
      gridFive_leaf_1064,
      gridFive_leaf_1065,
      gridFive_leaf_1066,
      gridFive_leaf_1067,
      gridFive_leaf_1068,
      gridFive_leaf_1069,
      gridFive_leaf_1070]
  all_goals decide +kernel

theorem gridFive_node2_34_49 : gridKernelSum 256 2 [34, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 49] = [49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1071,
      gridFive_leaf_1072,
      gridFive_leaf_1073,
      gridFive_leaf_1074,
      gridFive_leaf_1075,
      gridFive_leaf_1076,
      gridFive_leaf_1077,
      gridFive_leaf_1078,
      gridFive_leaf_1079]
  all_goals decide +kernel

theorem gridFive_node2_34_50 : gridKernelSum 256 2 [34, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 50] = [50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1080,
      gridFive_leaf_1081,
      gridFive_leaf_1082,
      gridFive_leaf_1083,
      gridFive_leaf_1084,
      gridFive_leaf_1085,
      gridFive_leaf_1086,
      gridFive_leaf_1087]
  all_goals decide +kernel

theorem gridFive_node2_34_51 : gridKernelSum 256 2 [34, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 51] = [51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1088,
      gridFive_leaf_1089,
      gridFive_leaf_1090,
      gridFive_leaf_1091,
      gridFive_leaf_1092,
      gridFive_leaf_1093]
  all_goals decide +kernel

theorem gridFive_node2_34_52 : gridKernelSum 256 2 [34, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [34, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 52] = [52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1094,
      gridFive_leaf_1095,
      gridFive_leaf_1096,
      gridFive_leaf_1097,
      gridFive_leaf_1098]
  all_goals decide +kernel

theorem gridFive_node2_34_53 : gridKernelSum 256 2 [34, 53] = 20454827 := by
  rw [gridKernelSum_step 256 1 [34, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 53] = [53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1099,
      gridFive_leaf_1100,
      gridFive_leaf_1101,
      gridFive_leaf_1102]
  all_goals decide +kernel

theorem gridFive_node2_34_54 : gridKernelSum 256 2 [34, 54] = 96121757 := by
  rw [gridKernelSum_step 256 1 [34, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 54] = [54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1103,
      gridFive_leaf_1104]
  all_goals decide +kernel

theorem gridFive_node2_34_55 : gridKernelSum 256 2 [34, 55] = 8191407 := by
  rw [gridKernelSum_step 256 1 [34, 55] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [34, 55] = [55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1105]
  all_goals decide +kernel

theorem gridFive_node2_35_35 : gridKernelSum 256 2 [35, 35] = 14947088364 := by
  rw [gridKernelSum_step 256 1 [35, 35] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 35] = [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1106,
      gridFive_leaf_1107,
      gridFive_leaf_1108,
      gridFive_leaf_1109,
      gridFive_leaf_1110,
      gridFive_leaf_1111,
      gridFive_leaf_1112,
      gridFive_leaf_1113,
      gridFive_leaf_1114,
      gridFive_leaf_1115,
      gridFive_leaf_1116,
      gridFive_leaf_1117,
      gridFive_leaf_1118,
      gridFive_leaf_1119,
      gridFive_leaf_1120,
      gridFive_leaf_1121,
      gridFive_leaf_1122,
      gridFive_leaf_1123,
      gridFive_leaf_1124,
      gridFive_leaf_1125,
      gridFive_leaf_1126,
      gridFive_leaf_1127,
      gridFive_leaf_1128,
      gridFive_leaf_1129,
      gridFive_leaf_1130,
      gridFive_leaf_1131,
      gridFive_leaf_1132]
  all_goals decide +kernel

theorem gridFive_node2_35_36 : gridKernelSum 256 2 [35, 36] = 7823294721 := by
  rw [gridKernelSum_step 256 1 [35, 36] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 36] = [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1133,
      gridFive_leaf_1134,
      gridFive_leaf_1135,
      gridFive_leaf_1136,
      gridFive_leaf_1137,
      gridFive_leaf_1138,
      gridFive_leaf_1139,
      gridFive_leaf_1140,
      gridFive_leaf_1141,
      gridFive_leaf_1142,
      gridFive_leaf_1143,
      gridFive_leaf_1144,
      gridFive_leaf_1145,
      gridFive_leaf_1146,
      gridFive_leaf_1147,
      gridFive_leaf_1148,
      gridFive_leaf_1149,
      gridFive_leaf_1150,
      gridFive_leaf_1151,
      gridFive_leaf_1152,
      gridFive_leaf_1153,
      gridFive_leaf_1154,
      gridFive_leaf_1155,
      gridFive_leaf_1156,
      gridFive_leaf_1157,
      gridFive_leaf_1158]
  all_goals decide +kernel

theorem gridFive_node2_35_37 : gridKernelSum 256 2 [35, 37] = 969247221 := by
  rw [gridKernelSum_step 256 1 [35, 37] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 37] = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1159,
      gridFive_leaf_1160,
      gridFive_leaf_1161,
      gridFive_leaf_1162,
      gridFive_leaf_1163,
      gridFive_leaf_1164,
      gridFive_leaf_1165,
      gridFive_leaf_1166,
      gridFive_leaf_1167,
      gridFive_leaf_1168,
      gridFive_leaf_1169,
      gridFive_leaf_1170,
      gridFive_leaf_1171,
      gridFive_leaf_1172,
      gridFive_leaf_1173,
      gridFive_leaf_1174,
      gridFive_leaf_1175,
      gridFive_leaf_1176,
      gridFive_leaf_1177,
      gridFive_leaf_1178,
      gridFive_leaf_1179,
      gridFive_leaf_1180,
      gridFive_leaf_1181,
      gridFive_leaf_1182,
      gridFive_leaf_1183]
  all_goals decide +kernel

theorem gridFive_node2_35_38 : gridKernelSum 256 2 [35, 38] = 104847321 := by
  rw [gridKernelSum_step 256 1 [35, 38] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1184,
      gridFive_leaf_1185,
      gridFive_leaf_1186,
      gridFive_leaf_1187,
      gridFive_leaf_1188,
      gridFive_leaf_1189,
      gridFive_leaf_1190,
      gridFive_leaf_1191,
      gridFive_leaf_1192,
      gridFive_leaf_1193,
      gridFive_leaf_1194,
      gridFive_leaf_1195,
      gridFive_leaf_1196,
      gridFive_leaf_1197,
      gridFive_leaf_1198,
      gridFive_leaf_1199,
      gridFive_leaf_1200,
      gridFive_leaf_1201,
      gridFive_leaf_1202,
      gridFive_leaf_1203,
      gridFive_leaf_1204,
      gridFive_leaf_1205,
      gridFive_leaf_1206]
  all_goals decide +kernel

theorem gridFive_node2_35_39 : gridKernelSum 256 2 [35, 39] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1207,
      gridFive_leaf_1208,
      gridFive_leaf_1209,
      gridFive_leaf_1210,
      gridFive_leaf_1211,
      gridFive_leaf_1212,
      gridFive_leaf_1213,
      gridFive_leaf_1214,
      gridFive_leaf_1215,
      gridFive_leaf_1216,
      gridFive_leaf_1217,
      gridFive_leaf_1218,
      gridFive_leaf_1219,
      gridFive_leaf_1220,
      gridFive_leaf_1221,
      gridFive_leaf_1222,
      gridFive_leaf_1223,
      gridFive_leaf_1224,
      gridFive_leaf_1225,
      gridFive_leaf_1226,
      gridFive_leaf_1227,
      gridFive_leaf_1228]
  all_goals decide +kernel

theorem gridFive_node2_35_40 : gridKernelSum 256 2 [35, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1229,
      gridFive_leaf_1230,
      gridFive_leaf_1231,
      gridFive_leaf_1232,
      gridFive_leaf_1233,
      gridFive_leaf_1234,
      gridFive_leaf_1235,
      gridFive_leaf_1236,
      gridFive_leaf_1237,
      gridFive_leaf_1238,
      gridFive_leaf_1239,
      gridFive_leaf_1240,
      gridFive_leaf_1241,
      gridFive_leaf_1242,
      gridFive_leaf_1243,
      gridFive_leaf_1244,
      gridFive_leaf_1245,
      gridFive_leaf_1246,
      gridFive_leaf_1247,
      gridFive_leaf_1248,
      gridFive_leaf_1249]
  all_goals decide +kernel

theorem gridFive_node2_35_41 : gridKernelSum 256 2 [35, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1250,
      gridFive_leaf_1251,
      gridFive_leaf_1252,
      gridFive_leaf_1253,
      gridFive_leaf_1254,
      gridFive_leaf_1255,
      gridFive_leaf_1256,
      gridFive_leaf_1257,
      gridFive_leaf_1258,
      gridFive_leaf_1259,
      gridFive_leaf_1260,
      gridFive_leaf_1261,
      gridFive_leaf_1262,
      gridFive_leaf_1263,
      gridFive_leaf_1264,
      gridFive_leaf_1265,
      gridFive_leaf_1266,
      gridFive_leaf_1267,
      gridFive_leaf_1268]
  all_goals decide +kernel

theorem gridFive_node2_35_42 : gridKernelSum 256 2 [35, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1269,
      gridFive_leaf_1270,
      gridFive_leaf_1271,
      gridFive_leaf_1272,
      gridFive_leaf_1273,
      gridFive_leaf_1274,
      gridFive_leaf_1275,
      gridFive_leaf_1276,
      gridFive_leaf_1277,
      gridFive_leaf_1278,
      gridFive_leaf_1279,
      gridFive_leaf_1280,
      gridFive_leaf_1281,
      gridFive_leaf_1282,
      gridFive_leaf_1283,
      gridFive_leaf_1284,
      gridFive_leaf_1285,
      gridFive_leaf_1286]
  all_goals decide +kernel

theorem gridFive_node2_35_43 : gridKernelSum 256 2 [35, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1287,
      gridFive_leaf_1288,
      gridFive_leaf_1289,
      gridFive_leaf_1290,
      gridFive_leaf_1291,
      gridFive_leaf_1292,
      gridFive_leaf_1293,
      gridFive_leaf_1294,
      gridFive_leaf_1295,
      gridFive_leaf_1296,
      gridFive_leaf_1297,
      gridFive_leaf_1298,
      gridFive_leaf_1299,
      gridFive_leaf_1300,
      gridFive_leaf_1301,
      gridFive_leaf_1302,
      gridFive_leaf_1303]
  all_goals decide +kernel

theorem gridFive_node2_35_44 : gridKernelSum 256 2 [35, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1304,
      gridFive_leaf_1305,
      gridFive_leaf_1306,
      gridFive_leaf_1307,
      gridFive_leaf_1308,
      gridFive_leaf_1309,
      gridFive_leaf_1310,
      gridFive_leaf_1311,
      gridFive_leaf_1312,
      gridFive_leaf_1313,
      gridFive_leaf_1314,
      gridFive_leaf_1315,
      gridFive_leaf_1316,
      gridFive_leaf_1317,
      gridFive_leaf_1318]
  all_goals decide +kernel

theorem gridFive_node2_35_45 : gridKernelSum 256 2 [35, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1319,
      gridFive_leaf_1320,
      gridFive_leaf_1321,
      gridFive_leaf_1322,
      gridFive_leaf_1323,
      gridFive_leaf_1324,
      gridFive_leaf_1325,
      gridFive_leaf_1326,
      gridFive_leaf_1327,
      gridFive_leaf_1328,
      gridFive_leaf_1329,
      gridFive_leaf_1330,
      gridFive_leaf_1331,
      gridFive_leaf_1332]
  all_goals decide +kernel

theorem gridFive_node2_35_46 : gridKernelSum 256 2 [35, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1333,
      gridFive_leaf_1334,
      gridFive_leaf_1335,
      gridFive_leaf_1336,
      gridFive_leaf_1337,
      gridFive_leaf_1338,
      gridFive_leaf_1339,
      gridFive_leaf_1340,
      gridFive_leaf_1341,
      gridFive_leaf_1342,
      gridFive_leaf_1343,
      gridFive_leaf_1344,
      gridFive_leaf_1345]
  all_goals decide +kernel

theorem gridFive_node2_35_47 : gridKernelSum 256 2 [35, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1346,
      gridFive_leaf_1347,
      gridFive_leaf_1348,
      gridFive_leaf_1349,
      gridFive_leaf_1350,
      gridFive_leaf_1351,
      gridFive_leaf_1352,
      gridFive_leaf_1353,
      gridFive_leaf_1354,
      gridFive_leaf_1355,
      gridFive_leaf_1356]
  all_goals decide +kernel

theorem gridFive_node2_35_48 : gridKernelSum 256 2 [35, 48] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1357,
      gridFive_leaf_1358,
      gridFive_leaf_1359,
      gridFive_leaf_1360,
      gridFive_leaf_1361,
      gridFive_leaf_1362,
      gridFive_leaf_1363,
      gridFive_leaf_1364,
      gridFive_leaf_1365,
      gridFive_leaf_1366]
  all_goals decide +kernel

theorem gridFive_node2_35_49 : gridKernelSum 256 2 [35, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 49] = [49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1367,
      gridFive_leaf_1368,
      gridFive_leaf_1369,
      gridFive_leaf_1370,
      gridFive_leaf_1371,
      gridFive_leaf_1372,
      gridFive_leaf_1373,
      gridFive_leaf_1374,
      gridFive_leaf_1375]
  all_goals decide +kernel

theorem gridFive_node2_35_50 : gridKernelSum 256 2 [35, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 50] = [50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1376,
      gridFive_leaf_1377,
      gridFive_leaf_1378,
      gridFive_leaf_1379,
      gridFive_leaf_1380,
      gridFive_leaf_1381,
      gridFive_leaf_1382]
  all_goals decide +kernel

theorem gridFive_node2_35_51 : gridKernelSum 256 2 [35, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 51] = [51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1383,
      gridFive_leaf_1384,
      gridFive_leaf_1385,
      gridFive_leaf_1386,
      gridFive_leaf_1387,
      gridFive_leaf_1388]
  all_goals decide +kernel

theorem gridFive_node2_35_52 : gridKernelSum 256 2 [35, 52] = 20256315 := by
  rw [gridKernelSum_step 256 1 [35, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 52] = [52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1389,
      gridFive_leaf_1390,
      gridFive_leaf_1391,
      gridFive_leaf_1392,
      gridFive_leaf_1393]
  all_goals decide +kernel

theorem gridFive_node2_35_53 : gridKernelSum 256 2 [35, 53] = 97138597 := by
  rw [gridKernelSum_step 256 1 [35, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 53] = [53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1394,
      gridFive_leaf_1395,
      gridFive_leaf_1396]
  all_goals decide +kernel

theorem gridFive_node2_35_54 : gridKernelSum 256 2 [35, 54] = 73022793 := by
  rw [gridKernelSum_step 256 1 [35, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 54] = [54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1397,
      gridFive_leaf_1398]
  all_goals decide +kernel

theorem gridFive_node2_35_55 : gridKernelSum 256 2 [35, 55] = 0 := by
  rw [gridKernelSum_step 256 1 [35, 55] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [35, 55] = [55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1399]
  all_goals decide +kernel

theorem gridFive_node2_36_36 : gridKernelSum 256 2 [36, 36] = 5093136091 := by
  rw [gridKernelSum_step 256 1 [36, 36] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 36] = [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1400,
      gridFive_leaf_1401,
      gridFive_leaf_1402,
      gridFive_leaf_1403,
      gridFive_leaf_1404,
      gridFive_leaf_1405,
      gridFive_leaf_1406,
      gridFive_leaf_1407,
      gridFive_leaf_1408,
      gridFive_leaf_1409,
      gridFive_leaf_1410,
      gridFive_leaf_1411,
      gridFive_leaf_1412,
      gridFive_leaf_1413,
      gridFive_leaf_1414,
      gridFive_leaf_1415,
      gridFive_leaf_1416,
      gridFive_leaf_1417,
      gridFive_leaf_1418,
      gridFive_leaf_1419,
      gridFive_leaf_1420,
      gridFive_leaf_1421,
      gridFive_leaf_1422,
      gridFive_leaf_1423,
      gridFive_leaf_1424,
      gridFive_leaf_1425]
  all_goals decide +kernel

theorem gridFive_node2_36_37 : gridKernelSum 256 2 [36, 37] = 808636478 := by
  rw [gridKernelSum_step 256 1 [36, 37] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 37] = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1426,
      gridFive_leaf_1427,
      gridFive_leaf_1428,
      gridFive_leaf_1429,
      gridFive_leaf_1430,
      gridFive_leaf_1431,
      gridFive_leaf_1432,
      gridFive_leaf_1433,
      gridFive_leaf_1434,
      gridFive_leaf_1435,
      gridFive_leaf_1436,
      gridFive_leaf_1437,
      gridFive_leaf_1438,
      gridFive_leaf_1439,
      gridFive_leaf_1440,
      gridFive_leaf_1441,
      gridFive_leaf_1442,
      gridFive_leaf_1443,
      gridFive_leaf_1444,
      gridFive_leaf_1445,
      gridFive_leaf_1446,
      gridFive_leaf_1447,
      gridFive_leaf_1448,
      gridFive_leaf_1449]
  all_goals decide +kernel

theorem gridFive_node2_36_38 : gridKernelSum 256 2 [36, 38] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 38] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1450,
      gridFive_leaf_1451,
      gridFive_leaf_1452,
      gridFive_leaf_1453,
      gridFive_leaf_1454,
      gridFive_leaf_1455,
      gridFive_leaf_1456,
      gridFive_leaf_1457,
      gridFive_leaf_1458,
      gridFive_leaf_1459,
      gridFive_leaf_1460,
      gridFive_leaf_1461,
      gridFive_leaf_1462,
      gridFive_leaf_1463,
      gridFive_leaf_1464,
      gridFive_leaf_1465,
      gridFive_leaf_1466,
      gridFive_leaf_1467,
      gridFive_leaf_1468,
      gridFive_leaf_1469,
      gridFive_leaf_1470,
      gridFive_leaf_1471,
      gridFive_leaf_1472]
  all_goals decide +kernel

theorem gridFive_node2_36_39 : gridKernelSum 256 2 [36, 39] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1473,
      gridFive_leaf_1474,
      gridFive_leaf_1475,
      gridFive_leaf_1476,
      gridFive_leaf_1477,
      gridFive_leaf_1478,
      gridFive_leaf_1479,
      gridFive_leaf_1480,
      gridFive_leaf_1481,
      gridFive_leaf_1482,
      gridFive_leaf_1483,
      gridFive_leaf_1484,
      gridFive_leaf_1485,
      gridFive_leaf_1486,
      gridFive_leaf_1487,
      gridFive_leaf_1488,
      gridFive_leaf_1489,
      gridFive_leaf_1490,
      gridFive_leaf_1491,
      gridFive_leaf_1492,
      gridFive_leaf_1493,
      gridFive_leaf_1494]
  all_goals decide +kernel

theorem gridFive_node2_36_40 : gridKernelSum 256 2 [36, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1495,
      gridFive_leaf_1496,
      gridFive_leaf_1497,
      gridFive_leaf_1498,
      gridFive_leaf_1499,
      gridFive_leaf_1500,
      gridFive_leaf_1501,
      gridFive_leaf_1502,
      gridFive_leaf_1503,
      gridFive_leaf_1504,
      gridFive_leaf_1505,
      gridFive_leaf_1506,
      gridFive_leaf_1507,
      gridFive_leaf_1508,
      gridFive_leaf_1509,
      gridFive_leaf_1510,
      gridFive_leaf_1511,
      gridFive_leaf_1512,
      gridFive_leaf_1513,
      gridFive_leaf_1514]
  all_goals decide +kernel

theorem gridFive_node2_36_41 : gridKernelSum 256 2 [36, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1515,
      gridFive_leaf_1516,
      gridFive_leaf_1517,
      gridFive_leaf_1518,
      gridFive_leaf_1519,
      gridFive_leaf_1520,
      gridFive_leaf_1521,
      gridFive_leaf_1522,
      gridFive_leaf_1523,
      gridFive_leaf_1524,
      gridFive_leaf_1525,
      gridFive_leaf_1526,
      gridFive_leaf_1527,
      gridFive_leaf_1528,
      gridFive_leaf_1529,
      gridFive_leaf_1530,
      gridFive_leaf_1531,
      gridFive_leaf_1532,
      gridFive_leaf_1533]
  all_goals decide +kernel

theorem gridFive_node2_36_42 : gridKernelSum 256 2 [36, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1534,
      gridFive_leaf_1535,
      gridFive_leaf_1536,
      gridFive_leaf_1537,
      gridFive_leaf_1538,
      gridFive_leaf_1539,
      gridFive_leaf_1540,
      gridFive_leaf_1541,
      gridFive_leaf_1542,
      gridFive_leaf_1543,
      gridFive_leaf_1544,
      gridFive_leaf_1545,
      gridFive_leaf_1546,
      gridFive_leaf_1547,
      gridFive_leaf_1548,
      gridFive_leaf_1549,
      gridFive_leaf_1550,
      gridFive_leaf_1551]
  all_goals decide +kernel

theorem gridFive_node2_36_43 : gridKernelSum 256 2 [36, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1552,
      gridFive_leaf_1553,
      gridFive_leaf_1554,
      gridFive_leaf_1555,
      gridFive_leaf_1556,
      gridFive_leaf_1557,
      gridFive_leaf_1558,
      gridFive_leaf_1559,
      gridFive_leaf_1560,
      gridFive_leaf_1561,
      gridFive_leaf_1562,
      gridFive_leaf_1563,
      gridFive_leaf_1564,
      gridFive_leaf_1565,
      gridFive_leaf_1566,
      gridFive_leaf_1567]
  all_goals decide +kernel

theorem gridFive_node2_36_44 : gridKernelSum 256 2 [36, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1568,
      gridFive_leaf_1569,
      gridFive_leaf_1570,
      gridFive_leaf_1571,
      gridFive_leaf_1572,
      gridFive_leaf_1573,
      gridFive_leaf_1574,
      gridFive_leaf_1575,
      gridFive_leaf_1576,
      gridFive_leaf_1577,
      gridFive_leaf_1578,
      gridFive_leaf_1579,
      gridFive_leaf_1580,
      gridFive_leaf_1581,
      gridFive_leaf_1582]
  all_goals decide +kernel

theorem gridFive_node2_36_45 : gridKernelSum 256 2 [36, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1583,
      gridFive_leaf_1584,
      gridFive_leaf_1585,
      gridFive_leaf_1586,
      gridFive_leaf_1587,
      gridFive_leaf_1588,
      gridFive_leaf_1589,
      gridFive_leaf_1590,
      gridFive_leaf_1591,
      gridFive_leaf_1592,
      gridFive_leaf_1593,
      gridFive_leaf_1594,
      gridFive_leaf_1595,
      gridFive_leaf_1596]
  all_goals decide +kernel

theorem gridFive_node2_36_46 : gridKernelSum 256 2 [36, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1597,
      gridFive_leaf_1598,
      gridFive_leaf_1599,
      gridFive_leaf_1600,
      gridFive_leaf_1601,
      gridFive_leaf_1602,
      gridFive_leaf_1603,
      gridFive_leaf_1604,
      gridFive_leaf_1605,
      gridFive_leaf_1606,
      gridFive_leaf_1607,
      gridFive_leaf_1608]
  all_goals decide +kernel

theorem gridFive_node2_36_47 : gridKernelSum 256 2 [36, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1609,
      gridFive_leaf_1610,
      gridFive_leaf_1611,
      gridFive_leaf_1612,
      gridFive_leaf_1613,
      gridFive_leaf_1614,
      gridFive_leaf_1615,
      gridFive_leaf_1616,
      gridFive_leaf_1617,
      gridFive_leaf_1618,
      gridFive_leaf_1619]
  all_goals decide +kernel

theorem gridFive_node2_36_48 : gridKernelSum 256 2 [36, 48] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1620,
      gridFive_leaf_1621,
      gridFive_leaf_1622,
      gridFive_leaf_1623,
      gridFive_leaf_1624,
      gridFive_leaf_1625,
      gridFive_leaf_1626,
      gridFive_leaf_1627,
      gridFive_leaf_1628,
      gridFive_leaf_1629]
  all_goals decide +kernel

theorem gridFive_node2_36_49 : gridKernelSum 256 2 [36, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 49] = [49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1630,
      gridFive_leaf_1631,
      gridFive_leaf_1632,
      gridFive_leaf_1633,
      gridFive_leaf_1634,
      gridFive_leaf_1635,
      gridFive_leaf_1636,
      gridFive_leaf_1637]
  all_goals decide +kernel

theorem gridFive_node2_36_50 : gridKernelSum 256 2 [36, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [36, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 50] = [50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1638,
      gridFive_leaf_1639,
      gridFive_leaf_1640,
      gridFive_leaf_1641,
      gridFive_leaf_1642,
      gridFive_leaf_1643,
      gridFive_leaf_1644]
  all_goals decide +kernel

theorem gridFive_node2_36_51 : gridKernelSum 256 2 [36, 51] = 20083069 := by
  rw [gridKernelSum_step 256 1 [36, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 51] = [51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1645,
      gridFive_leaf_1646,
      gridFive_leaf_1647,
      gridFive_leaf_1648,
      gridFive_leaf_1649,
      gridFive_leaf_1650]
  all_goals decide +kernel

theorem gridFive_node2_36_52 : gridKernelSum 256 2 [36, 52] = 90232598 := by
  rw [gridKernelSum_step 256 1 [36, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 52] = [52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1651,
      gridFive_leaf_1652,
      gridFive_leaf_1653,
      gridFive_leaf_1654]
  all_goals decide +kernel

theorem gridFive_node2_36_53 : gridKernelSum 256 2 [36, 53] = 144691877 := by
  rw [gridKernelSum_step 256 1 [36, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 53] = [53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1655,
      gridFive_leaf_1656,
      gridFive_leaf_1657]
  all_goals decide +kernel

theorem gridFive_node2_36_54 : gridKernelSum 256 2 [36, 54] = 12058510 := by
  rw [gridKernelSum_step 256 1 [36, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [36, 54] = [54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1658,
      gridFive_leaf_1659]
  all_goals decide +kernel

theorem gridFive_node2_37_37 : gridKernelSum 256 2 [37, 37] = 329609372 := by
  rw [gridKernelSum_step 256 1 [37, 37] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 37] = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1660,
      gridFive_leaf_1661,
      gridFive_leaf_1662,
      gridFive_leaf_1663,
      gridFive_leaf_1664,
      gridFive_leaf_1665,
      gridFive_leaf_1666,
      gridFive_leaf_1667,
      gridFive_leaf_1668,
      gridFive_leaf_1669,
      gridFive_leaf_1670,
      gridFive_leaf_1671,
      gridFive_leaf_1672,
      gridFive_leaf_1673,
      gridFive_leaf_1674,
      gridFive_leaf_1675,
      gridFive_leaf_1676,
      gridFive_leaf_1677,
      gridFive_leaf_1678,
      gridFive_leaf_1679,
      gridFive_leaf_1680,
      gridFive_leaf_1681,
      gridFive_leaf_1682,
      gridFive_leaf_1683]
  all_goals decide +kernel

theorem gridFive_node2_37_38 : gridKernelSum 256 2 [37, 38] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 38] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1684,
      gridFive_leaf_1685,
      gridFive_leaf_1686,
      gridFive_leaf_1687,
      gridFive_leaf_1688,
      gridFive_leaf_1689,
      gridFive_leaf_1690,
      gridFive_leaf_1691,
      gridFive_leaf_1692,
      gridFive_leaf_1693,
      gridFive_leaf_1694,
      gridFive_leaf_1695,
      gridFive_leaf_1696,
      gridFive_leaf_1697,
      gridFive_leaf_1698,
      gridFive_leaf_1699,
      gridFive_leaf_1700,
      gridFive_leaf_1701,
      gridFive_leaf_1702,
      gridFive_leaf_1703,
      gridFive_leaf_1704,
      gridFive_leaf_1705,
      gridFive_leaf_1706]
  all_goals decide +kernel

theorem gridFive_node2_37_39 : gridKernelSum 256 2 [37, 39] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1707,
      gridFive_leaf_1708,
      gridFive_leaf_1709,
      gridFive_leaf_1710,
      gridFive_leaf_1711,
      gridFive_leaf_1712,
      gridFive_leaf_1713,
      gridFive_leaf_1714,
      gridFive_leaf_1715,
      gridFive_leaf_1716,
      gridFive_leaf_1717,
      gridFive_leaf_1718,
      gridFive_leaf_1719,
      gridFive_leaf_1720,
      gridFive_leaf_1721,
      gridFive_leaf_1722,
      gridFive_leaf_1723,
      gridFive_leaf_1724,
      gridFive_leaf_1725,
      gridFive_leaf_1726,
      gridFive_leaf_1727]
  all_goals decide +kernel

theorem gridFive_node2_37_40 : gridKernelSum 256 2 [37, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1728,
      gridFive_leaf_1729,
      gridFive_leaf_1730,
      gridFive_leaf_1731,
      gridFive_leaf_1732,
      gridFive_leaf_1733,
      gridFive_leaf_1734,
      gridFive_leaf_1735,
      gridFive_leaf_1736,
      gridFive_leaf_1737,
      gridFive_leaf_1738,
      gridFive_leaf_1739,
      gridFive_leaf_1740,
      gridFive_leaf_1741,
      gridFive_leaf_1742,
      gridFive_leaf_1743,
      gridFive_leaf_1744,
      gridFive_leaf_1745,
      gridFive_leaf_1746,
      gridFive_leaf_1747]
  all_goals decide +kernel

theorem gridFive_node2_37_41 : gridKernelSum 256 2 [37, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1748,
      gridFive_leaf_1749,
      gridFive_leaf_1750,
      gridFive_leaf_1751,
      gridFive_leaf_1752,
      gridFive_leaf_1753,
      gridFive_leaf_1754,
      gridFive_leaf_1755,
      gridFive_leaf_1756,
      gridFive_leaf_1757,
      gridFive_leaf_1758,
      gridFive_leaf_1759,
      gridFive_leaf_1760,
      gridFive_leaf_1761,
      gridFive_leaf_1762,
      gridFive_leaf_1763,
      gridFive_leaf_1764,
      gridFive_leaf_1765,
      gridFive_leaf_1766]
  all_goals decide +kernel

theorem gridFive_node2_37_42 : gridKernelSum 256 2 [37, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1767,
      gridFive_leaf_1768,
      gridFive_leaf_1769,
      gridFive_leaf_1770,
      gridFive_leaf_1771,
      gridFive_leaf_1772,
      gridFive_leaf_1773,
      gridFive_leaf_1774,
      gridFive_leaf_1775,
      gridFive_leaf_1776,
      gridFive_leaf_1777,
      gridFive_leaf_1778,
      gridFive_leaf_1779,
      gridFive_leaf_1780,
      gridFive_leaf_1781,
      gridFive_leaf_1782,
      gridFive_leaf_1783]
  all_goals decide +kernel

theorem gridFive_node2_37_43 : gridKernelSum 256 2 [37, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1784,
      gridFive_leaf_1785,
      gridFive_leaf_1786,
      gridFive_leaf_1787,
      gridFive_leaf_1788,
      gridFive_leaf_1789,
      gridFive_leaf_1790,
      gridFive_leaf_1791,
      gridFive_leaf_1792,
      gridFive_leaf_1793,
      gridFive_leaf_1794,
      gridFive_leaf_1795,
      gridFive_leaf_1796,
      gridFive_leaf_1797,
      gridFive_leaf_1798,
      gridFive_leaf_1799]
  all_goals decide +kernel

theorem gridFive_node2_37_44 : gridKernelSum 256 2 [37, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1800,
      gridFive_leaf_1801,
      gridFive_leaf_1802,
      gridFive_leaf_1803,
      gridFive_leaf_1804,
      gridFive_leaf_1805,
      gridFive_leaf_1806,
      gridFive_leaf_1807,
      gridFive_leaf_1808,
      gridFive_leaf_1809,
      gridFive_leaf_1810,
      gridFive_leaf_1811,
      gridFive_leaf_1812,
      gridFive_leaf_1813,
      gridFive_leaf_1814]
  all_goals decide +kernel

theorem gridFive_node2_37_45 : gridKernelSum 256 2 [37, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1815,
      gridFive_leaf_1816,
      gridFive_leaf_1817,
      gridFive_leaf_1818,
      gridFive_leaf_1819,
      gridFive_leaf_1820,
      gridFive_leaf_1821,
      gridFive_leaf_1822,
      gridFive_leaf_1823,
      gridFive_leaf_1824,
      gridFive_leaf_1825,
      gridFive_leaf_1826,
      gridFive_leaf_1827]
  all_goals decide +kernel

theorem gridFive_node2_37_46 : gridKernelSum 256 2 [37, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1828,
      gridFive_leaf_1829,
      gridFive_leaf_1830,
      gridFive_leaf_1831,
      gridFive_leaf_1832,
      gridFive_leaf_1833,
      gridFive_leaf_1834,
      gridFive_leaf_1835,
      gridFive_leaf_1836,
      gridFive_leaf_1837,
      gridFive_leaf_1838,
      gridFive_leaf_1839]
  all_goals decide +kernel

theorem gridFive_node2_37_47 : gridKernelSum 256 2 [37, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1840,
      gridFive_leaf_1841,
      gridFive_leaf_1842,
      gridFive_leaf_1843,
      gridFive_leaf_1844,
      gridFive_leaf_1845,
      gridFive_leaf_1846,
      gridFive_leaf_1847,
      gridFive_leaf_1848,
      gridFive_leaf_1849,
      gridFive_leaf_1850]
  all_goals decide +kernel

theorem gridFive_node2_37_48 : gridKernelSum 256 2 [37, 48] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1851,
      gridFive_leaf_1852,
      gridFive_leaf_1853,
      gridFive_leaf_1854,
      gridFive_leaf_1855,
      gridFive_leaf_1856,
      gridFive_leaf_1857,
      gridFive_leaf_1858,
      gridFive_leaf_1859]
  all_goals decide +kernel

theorem gridFive_node2_37_49 : gridKernelSum 256 2 [37, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 49] = [49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1860,
      gridFive_leaf_1861,
      gridFive_leaf_1862,
      gridFive_leaf_1863,
      gridFive_leaf_1864,
      gridFive_leaf_1865,
      gridFive_leaf_1866,
      gridFive_leaf_1867]
  all_goals decide +kernel

theorem gridFive_node2_37_50 : gridKernelSum 256 2 [37, 50] = 19933891 := by
  rw [gridKernelSum_step 256 1 [37, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 50] = [50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1868,
      gridFive_leaf_1869,
      gridFive_leaf_1870,
      gridFive_leaf_1871,
      gridFive_leaf_1872,
      gridFive_leaf_1873,
      gridFive_leaf_1874]
  all_goals decide +kernel

theorem gridFive_node2_37_51 : gridKernelSum 256 2 [37, 51] = 89525158 := by
  rw [gridKernelSum_step 256 1 [37, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 51] = [51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1875,
      gridFive_leaf_1876,
      gridFive_leaf_1877,
      gridFive_leaf_1878,
      gridFive_leaf_1879]
  all_goals decide +kernel

theorem gridFive_node2_37_52 : gridKernelSum 256 2 [37, 52] = 149455048 := by
  rw [gridKernelSum_step 256 1 [37, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 52] = [52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1880,
      gridFive_leaf_1881,
      gridFive_leaf_1882,
      gridFive_leaf_1883]
  all_goals decide +kernel

theorem gridFive_node2_37_53 : gridKernelSum 256 2 [37, 53] = 95711262 := by
  rw [gridKernelSum_step 256 1 [37, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 53] = [53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1884,
      gridFive_leaf_1885,
      gridFive_leaf_1886]
  all_goals decide +kernel

theorem gridFive_node2_37_54 : gridKernelSum 256 2 [37, 54] = 0 := by
  rw [gridKernelSum_step 256 1 [37, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [37, 54] = [54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1887]
  all_goals decide +kernel

theorem gridFive_node2_38_38 : gridKernelSum 256 2 [38, 38] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 38] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1888,
      gridFive_leaf_1889,
      gridFive_leaf_1890,
      gridFive_leaf_1891,
      gridFive_leaf_1892,
      gridFive_leaf_1893,
      gridFive_leaf_1894,
      gridFive_leaf_1895,
      gridFive_leaf_1896,
      gridFive_leaf_1897,
      gridFive_leaf_1898,
      gridFive_leaf_1899,
      gridFive_leaf_1900,
      gridFive_leaf_1901,
      gridFive_leaf_1902,
      gridFive_leaf_1903,
      gridFive_leaf_1904,
      gridFive_leaf_1905,
      gridFive_leaf_1906,
      gridFive_leaf_1907,
      gridFive_leaf_1908,
      gridFive_leaf_1909]
  all_goals decide +kernel

theorem gridFive_node2_38_39 : gridKernelSum 256 2 [38, 39] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1910,
      gridFive_leaf_1911,
      gridFive_leaf_1912,
      gridFive_leaf_1913,
      gridFive_leaf_1914,
      gridFive_leaf_1915,
      gridFive_leaf_1916,
      gridFive_leaf_1917,
      gridFive_leaf_1918,
      gridFive_leaf_1919,
      gridFive_leaf_1920,
      gridFive_leaf_1921,
      gridFive_leaf_1922,
      gridFive_leaf_1923,
      gridFive_leaf_1924,
      gridFive_leaf_1925,
      gridFive_leaf_1926,
      gridFive_leaf_1927,
      gridFive_leaf_1928,
      gridFive_leaf_1929,
      gridFive_leaf_1930]
  all_goals decide +kernel

theorem gridFive_node2_38_40 : gridKernelSum 256 2 [38, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1931,
      gridFive_leaf_1932,
      gridFive_leaf_1933,
      gridFive_leaf_1934,
      gridFive_leaf_1935,
      gridFive_leaf_1936,
      gridFive_leaf_1937,
      gridFive_leaf_1938,
      gridFive_leaf_1939,
      gridFive_leaf_1940,
      gridFive_leaf_1941,
      gridFive_leaf_1942,
      gridFive_leaf_1943,
      gridFive_leaf_1944,
      gridFive_leaf_1945,
      gridFive_leaf_1946,
      gridFive_leaf_1947,
      gridFive_leaf_1948,
      gridFive_leaf_1949,
      gridFive_leaf_1950]
  all_goals decide +kernel

theorem gridFive_node2_38_41 : gridKernelSum 256 2 [38, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1951,
      gridFive_leaf_1952,
      gridFive_leaf_1953,
      gridFive_leaf_1954,
      gridFive_leaf_1955,
      gridFive_leaf_1956,
      gridFive_leaf_1957,
      gridFive_leaf_1958,
      gridFive_leaf_1959,
      gridFive_leaf_1960,
      gridFive_leaf_1961,
      gridFive_leaf_1962,
      gridFive_leaf_1963,
      gridFive_leaf_1964,
      gridFive_leaf_1965,
      gridFive_leaf_1966,
      gridFive_leaf_1967,
      gridFive_leaf_1968]
  all_goals decide +kernel

theorem gridFive_node2_38_42 : gridKernelSum 256 2 [38, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1969,
      gridFive_leaf_1970,
      gridFive_leaf_1971,
      gridFive_leaf_1972,
      gridFive_leaf_1973,
      gridFive_leaf_1974,
      gridFive_leaf_1975,
      gridFive_leaf_1976,
      gridFive_leaf_1977,
      gridFive_leaf_1978,
      gridFive_leaf_1979,
      gridFive_leaf_1980,
      gridFive_leaf_1981,
      gridFive_leaf_1982,
      gridFive_leaf_1983,
      gridFive_leaf_1984,
      gridFive_leaf_1985]
  all_goals decide +kernel

theorem gridFive_node2_38_43 : gridKernelSum 256 2 [38, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_1986,
      gridFive_leaf_1987,
      gridFive_leaf_1988,
      gridFive_leaf_1989,
      gridFive_leaf_1990,
      gridFive_leaf_1991,
      gridFive_leaf_1992,
      gridFive_leaf_1993,
      gridFive_leaf_1994,
      gridFive_leaf_1995,
      gridFive_leaf_1996,
      gridFive_leaf_1997,
      gridFive_leaf_1998,
      gridFive_leaf_1999,
      gridFive_leaf_2000,
      gridFive_leaf_2001]
  all_goals decide +kernel

theorem gridFive_node2_38_44 : gridKernelSum 256 2 [38, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2002,
      gridFive_leaf_2003,
      gridFive_leaf_2004,
      gridFive_leaf_2005,
      gridFive_leaf_2006,
      gridFive_leaf_2007,
      gridFive_leaf_2008,
      gridFive_leaf_2009,
      gridFive_leaf_2010,
      gridFive_leaf_2011,
      gridFive_leaf_2012,
      gridFive_leaf_2013,
      gridFive_leaf_2014,
      gridFive_leaf_2015]
  all_goals decide +kernel

theorem gridFive_node2_38_45 : gridKernelSum 256 2 [38, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2016,
      gridFive_leaf_2017,
      gridFive_leaf_2018,
      gridFive_leaf_2019,
      gridFive_leaf_2020,
      gridFive_leaf_2021,
      gridFive_leaf_2022,
      gridFive_leaf_2023,
      gridFive_leaf_2024,
      gridFive_leaf_2025,
      gridFive_leaf_2026,
      gridFive_leaf_2027,
      gridFive_leaf_2028]
  all_goals decide +kernel

theorem gridFive_node2_38_46 : gridKernelSum 256 2 [38, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2029,
      gridFive_leaf_2030,
      gridFive_leaf_2031,
      gridFive_leaf_2032,
      gridFive_leaf_2033,
      gridFive_leaf_2034,
      gridFive_leaf_2035,
      gridFive_leaf_2036,
      gridFive_leaf_2037,
      gridFive_leaf_2038,
      gridFive_leaf_2039,
      gridFive_leaf_2040]
  all_goals decide +kernel

theorem gridFive_node2_38_47 : gridKernelSum 256 2 [38, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2041,
      gridFive_leaf_2042,
      gridFive_leaf_2043,
      gridFive_leaf_2044,
      gridFive_leaf_2045,
      gridFive_leaf_2046,
      gridFive_leaf_2047,
      gridFive_leaf_2048,
      gridFive_leaf_2049,
      gridFive_leaf_2050]
  all_goals decide +kernel

theorem gridFive_node2_38_48 : gridKernelSum 256 2 [38, 48] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2051,
      gridFive_leaf_2052,
      gridFive_leaf_2053,
      gridFive_leaf_2054,
      gridFive_leaf_2055,
      gridFive_leaf_2056,
      gridFive_leaf_2057,
      gridFive_leaf_2058,
      gridFive_leaf_2059]
  all_goals decide +kernel

theorem gridFive_node2_38_49 : gridKernelSum 256 2 [38, 49] = 19807778 := by
  rw [gridKernelSum_step 256 1 [38, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 49] = [49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2060,
      gridFive_leaf_2061,
      gridFive_leaf_2062,
      gridFive_leaf_2063,
      gridFive_leaf_2064,
      gridFive_leaf_2065,
      gridFive_leaf_2066,
      gridFive_leaf_2067]
  all_goals decide +kernel

theorem gridFive_node2_38_50 : gridKernelSum 256 2 [38, 50] = 88920956 := by
  rw [gridKernelSum_step 256 1 [38, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 50] = [50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2068,
      gridFive_leaf_2069,
      gridFive_leaf_2070,
      gridFive_leaf_2071,
      gridFive_leaf_2072,
      gridFive_leaf_2073]
  all_goals decide +kernel

theorem gridFive_node2_38_51 : gridKernelSum 256 2 [38, 51] = 142440238 := by
  rw [gridKernelSum_step 256 1 [38, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 51] = [51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2074,
      gridFive_leaf_2075,
      gridFive_leaf_2076,
      gridFive_leaf_2077,
      gridFive_leaf_2078]
  all_goals decide +kernel

theorem gridFive_node2_38_52 : gridKernelSum 256 2 [38, 52] = 186066574 := by
  rw [gridKernelSum_step 256 1 [38, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 52] = [52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2079,
      gridFive_leaf_2080,
      gridFive_leaf_2081,
      gridFive_leaf_2082]
  all_goals decide +kernel

theorem gridFive_node2_38_53 : gridKernelSum 256 2 [38, 53] = 15831189 := by
  rw [gridKernelSum_step 256 1 [38, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 53] = [53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2083,
      gridFive_leaf_2084]
  all_goals decide +kernel

theorem gridFive_node2_38_54 : gridKernelSum 256 2 [38, 54] = 0 := by
  rw [gridKernelSum_step 256 1 [38, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [38, 54] = [54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2085]
  all_goals decide +kernel

theorem gridFive_node2_39_39 : gridKernelSum 256 2 [39, 39] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 39] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2086,
      gridFive_leaf_2087,
      gridFive_leaf_2088,
      gridFive_leaf_2089,
      gridFive_leaf_2090,
      gridFive_leaf_2091,
      gridFive_leaf_2092,
      gridFive_leaf_2093,
      gridFive_leaf_2094,
      gridFive_leaf_2095,
      gridFive_leaf_2096,
      gridFive_leaf_2097,
      gridFive_leaf_2098,
      gridFive_leaf_2099,
      gridFive_leaf_2100,
      gridFive_leaf_2101,
      gridFive_leaf_2102,
      gridFive_leaf_2103,
      gridFive_leaf_2104,
      gridFive_leaf_2105,
      gridFive_leaf_2106]
  all_goals decide +kernel

theorem gridFive_node2_39_40 : gridKernelSum 256 2 [39, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2107,
      gridFive_leaf_2108,
      gridFive_leaf_2109,
      gridFive_leaf_2110,
      gridFive_leaf_2111,
      gridFive_leaf_2112,
      gridFive_leaf_2113,
      gridFive_leaf_2114,
      gridFive_leaf_2115,
      gridFive_leaf_2116,
      gridFive_leaf_2117,
      gridFive_leaf_2118,
      gridFive_leaf_2119,
      gridFive_leaf_2120,
      gridFive_leaf_2121,
      gridFive_leaf_2122,
      gridFive_leaf_2123,
      gridFive_leaf_2124,
      gridFive_leaf_2125]
  all_goals decide +kernel

theorem gridFive_node2_39_41 : gridKernelSum 256 2 [39, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2126,
      gridFive_leaf_2127,
      gridFive_leaf_2128,
      gridFive_leaf_2129,
      gridFive_leaf_2130,
      gridFive_leaf_2131,
      gridFive_leaf_2132,
      gridFive_leaf_2133,
      gridFive_leaf_2134,
      gridFive_leaf_2135,
      gridFive_leaf_2136,
      gridFive_leaf_2137,
      gridFive_leaf_2138,
      gridFive_leaf_2139,
      gridFive_leaf_2140,
      gridFive_leaf_2141,
      gridFive_leaf_2142,
      gridFive_leaf_2143]
  all_goals decide +kernel

theorem gridFive_node2_39_42 : gridKernelSum 256 2 [39, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2144,
      gridFive_leaf_2145,
      gridFive_leaf_2146,
      gridFive_leaf_2147,
      gridFive_leaf_2148,
      gridFive_leaf_2149,
      gridFive_leaf_2150,
      gridFive_leaf_2151,
      gridFive_leaf_2152,
      gridFive_leaf_2153,
      gridFive_leaf_2154,
      gridFive_leaf_2155,
      gridFive_leaf_2156,
      gridFive_leaf_2157,
      gridFive_leaf_2158,
      gridFive_leaf_2159,
      gridFive_leaf_2160]
  all_goals decide +kernel

theorem gridFive_node2_39_43 : gridKernelSum 256 2 [39, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2161,
      gridFive_leaf_2162,
      gridFive_leaf_2163,
      gridFive_leaf_2164,
      gridFive_leaf_2165,
      gridFive_leaf_2166,
      gridFive_leaf_2167,
      gridFive_leaf_2168,
      gridFive_leaf_2169,
      gridFive_leaf_2170,
      gridFive_leaf_2171,
      gridFive_leaf_2172,
      gridFive_leaf_2173,
      gridFive_leaf_2174,
      gridFive_leaf_2175]
  all_goals decide +kernel

theorem gridFive_node2_39_44 : gridKernelSum 256 2 [39, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2176,
      gridFive_leaf_2177,
      gridFive_leaf_2178,
      gridFive_leaf_2179,
      gridFive_leaf_2180,
      gridFive_leaf_2181,
      gridFive_leaf_2182,
      gridFive_leaf_2183,
      gridFive_leaf_2184,
      gridFive_leaf_2185,
      gridFive_leaf_2186,
      gridFive_leaf_2187,
      gridFive_leaf_2188,
      gridFive_leaf_2189]
  all_goals decide +kernel

theorem gridFive_node2_39_45 : gridKernelSum 256 2 [39, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2190,
      gridFive_leaf_2191,
      gridFive_leaf_2192,
      gridFive_leaf_2193,
      gridFive_leaf_2194,
      gridFive_leaf_2195,
      gridFive_leaf_2196,
      gridFive_leaf_2197,
      gridFive_leaf_2198,
      gridFive_leaf_2199,
      gridFive_leaf_2200,
      gridFive_leaf_2201,
      gridFive_leaf_2202]
  all_goals decide +kernel

theorem gridFive_node2_39_46 : gridKernelSum 256 2 [39, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2203,
      gridFive_leaf_2204,
      gridFive_leaf_2205,
      gridFive_leaf_2206,
      gridFive_leaf_2207,
      gridFive_leaf_2208,
      gridFive_leaf_2209,
      gridFive_leaf_2210,
      gridFive_leaf_2211,
      gridFive_leaf_2212,
      gridFive_leaf_2213]
  all_goals decide +kernel

theorem gridFive_node2_39_47 : gridKernelSum 256 2 [39, 47] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2214,
      gridFive_leaf_2215,
      gridFive_leaf_2216,
      gridFive_leaf_2217,
      gridFive_leaf_2218,
      gridFive_leaf_2219,
      gridFive_leaf_2220,
      gridFive_leaf_2221,
      gridFive_leaf_2222,
      gridFive_leaf_2223]
  all_goals decide +kernel

theorem gridFive_node2_39_48 : gridKernelSum 256 2 [39, 48] = 19703895 := by
  rw [gridKernelSum_step 256 1 [39, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 48] = [48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2224,
      gridFive_leaf_2225,
      gridFive_leaf_2226,
      gridFive_leaf_2227,
      gridFive_leaf_2228,
      gridFive_leaf_2229,
      gridFive_leaf_2230,
      gridFive_leaf_2231,
      gridFive_leaf_2232]
  all_goals decide +kernel

theorem gridFive_node2_39_49 : gridKernelSum 256 2 [39, 49] = 88416044 := by
  rw [gridKernelSum_step 256 1 [39, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 49] = [49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2233,
      gridFive_leaf_2234,
      gridFive_leaf_2235,
      gridFive_leaf_2236,
      gridFive_leaf_2237,
      gridFive_leaf_2238,
      gridFive_leaf_2239]
  all_goals decide +kernel

theorem gridFive_node2_39_50 : gridKernelSum 256 2 [39, 50] = 141574299 := by
  rw [gridKernelSum_step 256 1 [39, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 50] = [50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2240,
      gridFive_leaf_2241,
      gridFive_leaf_2242,
      gridFive_leaf_2243,
      gridFive_leaf_2244,
      gridFive_leaf_2245]
  all_goals decide +kernel

theorem gridFive_node2_39_51 : gridKernelSum 256 2 [39, 51] = 194681963 := by
  rw [gridKernelSum_step 256 1 [39, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 51] = [51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2246,
      gridFive_leaf_2247,
      gridFive_leaf_2248,
      gridFive_leaf_2249,
      gridFive_leaf_2250]
  all_goals decide +kernel

theorem gridFive_node2_39_52 : gridKernelSum 256 2 [39, 52] = 118040025 := by
  rw [gridKernelSum_step 256 1 [39, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 52] = [52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2251,
      gridFive_leaf_2252,
      gridFive_leaf_2253]
  all_goals decide +kernel

theorem gridFive_node2_39_53 : gridKernelSum 256 2 [39, 53] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 53] = [53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2254,
      gridFive_leaf_2255]
  all_goals decide +kernel

theorem gridFive_node2_39_54 : gridKernelSum 256 2 [39, 54] = 0 := by
  rw [gridKernelSum_step 256 1 [39, 54] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [39, 54] = [54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2256]
  all_goals decide +kernel

theorem gridFive_node2_40_40 : gridKernelSum 256 2 [40, 40] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 40] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2257,
      gridFive_leaf_2258,
      gridFive_leaf_2259,
      gridFive_leaf_2260,
      gridFive_leaf_2261,
      gridFive_leaf_2262,
      gridFive_leaf_2263,
      gridFive_leaf_2264,
      gridFive_leaf_2265,
      gridFive_leaf_2266,
      gridFive_leaf_2267,
      gridFive_leaf_2268,
      gridFive_leaf_2269,
      gridFive_leaf_2270,
      gridFive_leaf_2271,
      gridFive_leaf_2272,
      gridFive_leaf_2273,
      gridFive_leaf_2274,
      gridFive_leaf_2275]
  all_goals decide +kernel

theorem gridFive_node2_40_41 : gridKernelSum 256 2 [40, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2276,
      gridFive_leaf_2277,
      gridFive_leaf_2278,
      gridFive_leaf_2279,
      gridFive_leaf_2280,
      gridFive_leaf_2281,
      gridFive_leaf_2282,
      gridFive_leaf_2283,
      gridFive_leaf_2284,
      gridFive_leaf_2285,
      gridFive_leaf_2286,
      gridFive_leaf_2287,
      gridFive_leaf_2288,
      gridFive_leaf_2289,
      gridFive_leaf_2290,
      gridFive_leaf_2291,
      gridFive_leaf_2292,
      gridFive_leaf_2293]
  all_goals decide +kernel

theorem gridFive_node2_40_42 : gridKernelSum 256 2 [40, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2294,
      gridFive_leaf_2295,
      gridFive_leaf_2296,
      gridFive_leaf_2297,
      gridFive_leaf_2298,
      gridFive_leaf_2299,
      gridFive_leaf_2300,
      gridFive_leaf_2301,
      gridFive_leaf_2302,
      gridFive_leaf_2303,
      gridFive_leaf_2304,
      gridFive_leaf_2305,
      gridFive_leaf_2306,
      gridFive_leaf_2307,
      gridFive_leaf_2308,
      gridFive_leaf_2309]
  all_goals decide +kernel

theorem gridFive_node2_40_43 : gridKernelSum 256 2 [40, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2310,
      gridFive_leaf_2311,
      gridFive_leaf_2312,
      gridFive_leaf_2313,
      gridFive_leaf_2314,
      gridFive_leaf_2315,
      gridFive_leaf_2316,
      gridFive_leaf_2317,
      gridFive_leaf_2318,
      gridFive_leaf_2319,
      gridFive_leaf_2320,
      gridFive_leaf_2321,
      gridFive_leaf_2322,
      gridFive_leaf_2323,
      gridFive_leaf_2324]
  all_goals decide +kernel

theorem gridFive_node2_40_44 : gridKernelSum 256 2 [40, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2325,
      gridFive_leaf_2326,
      gridFive_leaf_2327,
      gridFive_leaf_2328,
      gridFive_leaf_2329,
      gridFive_leaf_2330,
      gridFive_leaf_2331,
      gridFive_leaf_2332,
      gridFive_leaf_2333,
      gridFive_leaf_2334,
      gridFive_leaf_2335,
      gridFive_leaf_2336,
      gridFive_leaf_2337,
      gridFive_leaf_2338]
  all_goals decide +kernel

theorem gridFive_node2_40_45 : gridKernelSum 256 2 [40, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2339,
      gridFive_leaf_2340,
      gridFive_leaf_2341,
      gridFive_leaf_2342,
      gridFive_leaf_2343,
      gridFive_leaf_2344,
      gridFive_leaf_2345,
      gridFive_leaf_2346,
      gridFive_leaf_2347,
      gridFive_leaf_2348,
      gridFive_leaf_2349,
      gridFive_leaf_2350]
  all_goals decide +kernel

theorem gridFive_node2_40_46 : gridKernelSum 256 2 [40, 46] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2351,
      gridFive_leaf_2352,
      gridFive_leaf_2353,
      gridFive_leaf_2354,
      gridFive_leaf_2355,
      gridFive_leaf_2356,
      gridFive_leaf_2357,
      gridFive_leaf_2358,
      gridFive_leaf_2359,
      gridFive_leaf_2360,
      gridFive_leaf_2361]
  all_goals decide +kernel

theorem gridFive_node2_40_47 : gridKernelSum 256 2 [40, 47] = 19621571 := by
  rw [gridKernelSum_step 256 1 [40, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2362,
      gridFive_leaf_2363,
      gridFive_leaf_2364,
      gridFive_leaf_2365,
      gridFive_leaf_2366,
      gridFive_leaf_2367,
      gridFive_leaf_2368,
      gridFive_leaf_2369,
      gridFive_leaf_2370,
      gridFive_leaf_2371]
  all_goals decide +kernel

theorem gridFive_node2_40_48 : gridKernelSum 256 2 [40, 48] = 88007180 := by
  rw [gridKernelSum_step 256 1 [40, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 48] = [48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2372,
      gridFive_leaf_2373,
      gridFive_leaf_2374,
      gridFive_leaf_2375,
      gridFive_leaf_2376,
      gridFive_leaf_2377,
      gridFive_leaf_2378,
      gridFive_leaf_2379]
  all_goals decide +kernel

theorem gridFive_node2_40_49 : gridKernelSum 256 2 [40, 49] = 140860680 := by
  rw [gridKernelSum_step 256 1 [40, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 49] = [49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2380,
      gridFive_leaf_2381,
      gridFive_leaf_2382,
      gridFive_leaf_2383,
      gridFive_leaf_2384,
      gridFive_leaf_2385,
      gridFive_leaf_2386]
  all_goals decide +kernel

theorem gridFive_node2_40_50 : gridKernelSum 256 2 [40, 50] = 187737705 := by
  rw [gridKernelSum_step 256 1 [40, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 50] = [50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2387,
      gridFive_leaf_2388,
      gridFive_leaf_2389,
      gridFive_leaf_2390,
      gridFive_leaf_2391,
      gridFive_leaf_2392]
  all_goals decide +kernel

theorem gridFive_node2_40_51 : gridKernelSum 256 2 [40, 51] = 226972420 := by
  rw [gridKernelSum_step 256 1 [40, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 51] = [51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2393,
      gridFive_leaf_2394,
      gridFive_leaf_2395,
      gridFive_leaf_2396]
  all_goals decide +kernel

theorem gridFive_node2_40_52 : gridKernelSum 256 2 [40, 52] = 19552190 := by
  rw [gridKernelSum_step 256 1 [40, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 52] = [52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2397,
      gridFive_leaf_2398,
      gridFive_leaf_2399]
  all_goals decide +kernel

theorem gridFive_node2_40_53 : gridKernelSum 256 2 [40, 53] = 0 := by
  rw [gridKernelSum_step 256 1 [40, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [40, 53] = [53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2400,
      gridFive_leaf_2401]
  all_goals decide +kernel

theorem gridFive_node2_41_41 : gridKernelSum 256 2 [41, 41] = 0 := by
  rw [gridKernelSum_step 256 1 [41, 41] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2402,
      gridFive_leaf_2403,
      gridFive_leaf_2404,
      gridFive_leaf_2405,
      gridFive_leaf_2406,
      gridFive_leaf_2407,
      gridFive_leaf_2408,
      gridFive_leaf_2409,
      gridFive_leaf_2410,
      gridFive_leaf_2411,
      gridFive_leaf_2412,
      gridFive_leaf_2413,
      gridFive_leaf_2414,
      gridFive_leaf_2415,
      gridFive_leaf_2416,
      gridFive_leaf_2417,
      gridFive_leaf_2418]
  all_goals decide +kernel

theorem gridFive_node2_41_42 : gridKernelSum 256 2 [41, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [41, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2419,
      gridFive_leaf_2420,
      gridFive_leaf_2421,
      gridFive_leaf_2422,
      gridFive_leaf_2423,
      gridFive_leaf_2424,
      gridFive_leaf_2425,
      gridFive_leaf_2426,
      gridFive_leaf_2427,
      gridFive_leaf_2428,
      gridFive_leaf_2429,
      gridFive_leaf_2430,
      gridFive_leaf_2431,
      gridFive_leaf_2432,
      gridFive_leaf_2433,
      gridFive_leaf_2434]
  all_goals decide +kernel

theorem gridFive_node2_41_43 : gridKernelSum 256 2 [41, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [41, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2435,
      gridFive_leaf_2436,
      gridFive_leaf_2437,
      gridFive_leaf_2438,
      gridFive_leaf_2439,
      gridFive_leaf_2440,
      gridFive_leaf_2441,
      gridFive_leaf_2442,
      gridFive_leaf_2443,
      gridFive_leaf_2444,
      gridFive_leaf_2445,
      gridFive_leaf_2446,
      gridFive_leaf_2447,
      gridFive_leaf_2448,
      gridFive_leaf_2449]
  all_goals decide +kernel

theorem gridFive_node2_41_44 : gridKernelSum 256 2 [41, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [41, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2450,
      gridFive_leaf_2451,
      gridFive_leaf_2452,
      gridFive_leaf_2453,
      gridFive_leaf_2454,
      gridFive_leaf_2455,
      gridFive_leaf_2456,
      gridFive_leaf_2457,
      gridFive_leaf_2458,
      gridFive_leaf_2459,
      gridFive_leaf_2460,
      gridFive_leaf_2461,
      gridFive_leaf_2462]
  all_goals decide +kernel

theorem gridFive_node2_41_45 : gridKernelSum 256 2 [41, 45] = 0 := by
  rw [gridKernelSum_step 256 1 [41, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2463,
      gridFive_leaf_2464,
      gridFive_leaf_2465,
      gridFive_leaf_2466,
      gridFive_leaf_2467,
      gridFive_leaf_2468,
      gridFive_leaf_2469,
      gridFive_leaf_2470,
      gridFive_leaf_2471,
      gridFive_leaf_2472,
      gridFive_leaf_2473,
      gridFive_leaf_2474]
  all_goals decide +kernel

theorem gridFive_node2_41_46 : gridKernelSum 256 2 [41, 46] = 19560278 := by
  rw [gridKernelSum_step 256 1 [41, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2475,
      gridFive_leaf_2476,
      gridFive_leaf_2477,
      gridFive_leaf_2478,
      gridFive_leaf_2479,
      gridFive_leaf_2480,
      gridFive_leaf_2481,
      gridFive_leaf_2482,
      gridFive_leaf_2483,
      gridFive_leaf_2484,
      gridFive_leaf_2485]
  all_goals decide +kernel

theorem gridFive_node2_41_47 : gridKernelSum 256 2 [41, 47] = 87691780 := by
  rw [gridKernelSum_step 256 1 [41, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2486,
      gridFive_leaf_2487,
      gridFive_leaf_2488,
      gridFive_leaf_2489,
      gridFive_leaf_2490,
      gridFive_leaf_2491,
      gridFive_leaf_2492,
      gridFive_leaf_2493,
      gridFive_leaf_2494]
  all_goals decide +kernel

theorem gridFive_node2_41_48 : gridKernelSum 256 2 [41, 48] = 140294951 := by
  rw [gridKernelSum_step 256 1 [41, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 48] = [48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2495,
      gridFive_leaf_2496,
      gridFive_leaf_2497,
      gridFive_leaf_2498,
      gridFive_leaf_2499,
      gridFive_leaf_2500,
      gridFive_leaf_2501,
      gridFive_leaf_2502]
  all_goals decide +kernel

theorem gridFive_node2_41_49 : gridKernelSum 256 2 [41, 49] = 186906477 := by
  rw [gridKernelSum_step 256 1 [41, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 49] = [49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2503,
      gridFive_leaf_2504,
      gridFive_leaf_2505,
      gridFive_leaf_2506,
      gridFive_leaf_2507,
      gridFive_leaf_2508,
      gridFive_leaf_2509]
  all_goals decide +kernel

theorem gridFive_node2_41_50 : gridKernelSum 256 2 [41, 50] = 239504918 := by
  rw [gridKernelSum_step 256 1 [41, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 50] = [50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2510,
      gridFive_leaf_2511,
      gridFive_leaf_2512,
      gridFive_leaf_2513,
      gridFive_leaf_2514]
  all_goals decide +kernel

theorem gridFive_node2_41_51 : gridKernelSum 256 2 [41, 51] = 140242545 := by
  rw [gridKernelSum_step 256 1 [41, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 51] = [51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2515,
      gridFive_leaf_2516,
      gridFive_leaf_2517,
      gridFive_leaf_2518]
  all_goals decide +kernel

theorem gridFive_node2_41_52 : gridKernelSum 256 2 [41, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [41, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 52] = [52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2519,
      gridFive_leaf_2520,
      gridFive_leaf_2521]
  all_goals decide +kernel

theorem gridFive_node2_41_53 : gridKernelSum 256 2 [41, 53] = 0 := by
  rw [gridKernelSum_step 256 1 [41, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [41, 53] = [53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2522]
  all_goals decide +kernel

theorem gridFive_node2_42_42 : gridKernelSum 256 2 [42, 42] = 0 := by
  rw [gridKernelSum_step 256 1 [42, 42] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2523,
      gridFive_leaf_2524,
      gridFive_leaf_2525,
      gridFive_leaf_2526,
      gridFive_leaf_2527,
      gridFive_leaf_2528,
      gridFive_leaf_2529,
      gridFive_leaf_2530,
      gridFive_leaf_2531,
      gridFive_leaf_2532,
      gridFive_leaf_2533,
      gridFive_leaf_2534,
      gridFive_leaf_2535,
      gridFive_leaf_2536,
      gridFive_leaf_2537,
      gridFive_leaf_2538]
  all_goals decide +kernel

theorem gridFive_node2_42_43 : gridKernelSum 256 2 [42, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [42, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2539,
      gridFive_leaf_2540,
      gridFive_leaf_2541,
      gridFive_leaf_2542,
      gridFive_leaf_2543,
      gridFive_leaf_2544,
      gridFive_leaf_2545,
      gridFive_leaf_2546,
      gridFive_leaf_2547,
      gridFive_leaf_2548,
      gridFive_leaf_2549,
      gridFive_leaf_2550,
      gridFive_leaf_2551,
      gridFive_leaf_2552]
  all_goals decide +kernel

theorem gridFive_node2_42_44 : gridKernelSum 256 2 [42, 44] = 0 := by
  rw [gridKernelSum_step 256 1 [42, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2553,
      gridFive_leaf_2554,
      gridFive_leaf_2555,
      gridFive_leaf_2556,
      gridFive_leaf_2557,
      gridFive_leaf_2558,
      gridFive_leaf_2559,
      gridFive_leaf_2560,
      gridFive_leaf_2561,
      gridFive_leaf_2562,
      gridFive_leaf_2563,
      gridFive_leaf_2564,
      gridFive_leaf_2565]
  all_goals decide +kernel

theorem gridFive_node2_42_45 : gridKernelSum 256 2 [42, 45] = 19519629 := by
  rw [gridKernelSum_step 256 1 [42, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2566,
      gridFive_leaf_2567,
      gridFive_leaf_2568,
      gridFive_leaf_2569,
      gridFive_leaf_2570,
      gridFive_leaf_2571,
      gridFive_leaf_2572,
      gridFive_leaf_2573,
      gridFive_leaf_2574,
      gridFive_leaf_2575,
      gridFive_leaf_2576,
      gridFive_leaf_2577]
  all_goals decide +kernel

theorem gridFive_node2_42_46 : gridKernelSum 256 2 [42, 46] = 87467871 := by
  rw [gridKernelSum_step 256 1 [42, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2578,
      gridFive_leaf_2579,
      gridFive_leaf_2580,
      gridFive_leaf_2581,
      gridFive_leaf_2582,
      gridFive_leaf_2583,
      gridFive_leaf_2584,
      gridFive_leaf_2585,
      gridFive_leaf_2586,
      gridFive_leaf_2587]
  all_goals decide +kernel

theorem gridFive_node2_42_47 : gridKernelSum 256 2 [42, 47] = 139873627 := by
  rw [gridKernelSum_step 256 1 [42, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2588,
      gridFive_leaf_2589,
      gridFive_leaf_2590,
      gridFive_leaf_2591,
      gridFive_leaf_2592,
      gridFive_leaf_2593,
      gridFive_leaf_2594,
      gridFive_leaf_2595,
      gridFive_leaf_2596]
  all_goals decide +kernel

theorem gridFive_node2_42_48 : gridKernelSum 256 2 [42, 48] = 186265049 := by
  rw [gridKernelSum_step 256 1 [42, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 48] = [48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2597,
      gridFive_leaf_2598,
      gridFive_leaf_2599,
      gridFive_leaf_2600,
      gridFive_leaf_2601,
      gridFive_leaf_2602,
      gridFive_leaf_2603,
      gridFive_leaf_2604]
  all_goals decide +kernel

theorem gridFive_node2_42_49 : gridKernelSum 256 2 [42, 49] = 232737411 := by
  rw [gridKernelSum_step 256 1 [42, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 49] = [49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2605,
      gridFive_leaf_2606,
      gridFive_leaf_2607,
      gridFive_leaf_2608,
      gridFive_leaf_2609,
      gridFive_leaf_2610]
  all_goals decide +kernel

theorem gridFive_node2_42_50 : gridKernelSum 256 2 [42, 50] = 267816766 := by
  rw [gridKernelSum_step 256 1 [42, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 50] = [50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2611,
      gridFive_leaf_2612,
      gridFive_leaf_2613,
      gridFive_leaf_2614,
      gridFive_leaf_2615]
  all_goals decide +kernel

theorem gridFive_node2_42_51 : gridKernelSum 256 2 [42, 51] = 23259171 := by
  rw [gridKernelSum_step 256 1 [42, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 51] = [51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2616,
      gridFive_leaf_2617,
      gridFive_leaf_2618,
      gridFive_leaf_2619]
  all_goals decide +kernel

theorem gridFive_node2_42_52 : gridKernelSum 256 2 [42, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [42, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 52] = [52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2620,
      gridFive_leaf_2621]
  all_goals decide +kernel

theorem gridFive_node2_42_53 : gridKernelSum 256 2 [42, 53] = 0 := by
  rw [gridKernelSum_step 256 1 [42, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [42, 53] = [53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2622]
  all_goals decide +kernel

theorem gridFive_node2_43_43 : gridKernelSum 256 2 [43, 43] = 0 := by
  rw [gridKernelSum_step 256 1 [43, 43] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2623,
      gridFive_leaf_2624,
      gridFive_leaf_2625,
      gridFive_leaf_2626,
      gridFive_leaf_2627,
      gridFive_leaf_2628,
      gridFive_leaf_2629,
      gridFive_leaf_2630,
      gridFive_leaf_2631,
      gridFive_leaf_2632,
      gridFive_leaf_2633,
      gridFive_leaf_2634,
      gridFive_leaf_2635,
      gridFive_leaf_2636]
  all_goals decide +kernel

theorem gridFive_node2_43_44 : gridKernelSum 256 2 [43, 44] = 19499368 := by
  rw [gridKernelSum_step 256 1 [43, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2637,
      gridFive_leaf_2638,
      gridFive_leaf_2639,
      gridFive_leaf_2640,
      gridFive_leaf_2641,
      gridFive_leaf_2642,
      gridFive_leaf_2643,
      gridFive_leaf_2644,
      gridFive_leaf_2645,
      gridFive_leaf_2646,
      gridFive_leaf_2647,
      gridFive_leaf_2648,
      gridFive_leaf_2649]
  all_goals decide +kernel

theorem gridFive_node2_43_45 : gridKernelSum 256 2 [43, 45] = 87334078 := by
  rw [gridKernelSum_step 256 1 [43, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2650,
      gridFive_leaf_2651,
      gridFive_leaf_2652,
      gridFive_leaf_2653,
      gridFive_leaf_2654,
      gridFive_leaf_2655,
      gridFive_leaf_2656,
      gridFive_leaf_2657,
      gridFive_leaf_2658,
      gridFive_leaf_2659,
      gridFive_leaf_2660]
  all_goals decide +kernel

theorem gridFive_node2_43_46 : gridKernelSum 256 2 [43, 46] = 139594144 := by
  rw [gridKernelSum_step 256 1 [43, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2661,
      gridFive_leaf_2662,
      gridFive_leaf_2663,
      gridFive_leaf_2664,
      gridFive_leaf_2665,
      gridFive_leaf_2666,
      gridFive_leaf_2667,
      gridFive_leaf_2668,
      gridFive_leaf_2669,
      gridFive_leaf_2670]
  all_goals decide +kernel

theorem gridFive_node2_43_47 : gridKernelSum 256 2 [43, 47] = 185809568 := by
  rw [gridKernelSum_step 256 1 [43, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 47] = [47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2671,
      gridFive_leaf_2672,
      gridFive_leaf_2673,
      gridFive_leaf_2674,
      gridFive_leaf_2675,
      gridFive_leaf_2676,
      gridFive_leaf_2677,
      gridFive_leaf_2678,
      gridFive_leaf_2679]
  all_goals decide +kernel

theorem gridFive_node2_43_48 : gridKernelSum 256 2 [43, 48] = 232068531 := by
  rw [gridKernelSum_step 256 1 [43, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 48] = [48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2680,
      gridFive_leaf_2681,
      gridFive_leaf_2682,
      gridFive_leaf_2683,
      gridFive_leaf_2684,
      gridFive_leaf_2685,
      gridFive_leaf_2686]
  all_goals decide +kernel

theorem gridFive_node2_43_49 : gridKernelSum 256 2 [43, 49] = 284356118 := by
  rw [gridKernelSum_step 256 1 [43, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 49] = [49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2687,
      gridFive_leaf_2688,
      gridFive_leaf_2689,
      gridFive_leaf_2690,
      gridFive_leaf_2691,
      gridFive_leaf_2692]
  all_goals decide +kernel

theorem gridFive_node2_43_50 : gridKernelSum 256 2 [43, 50] = 162528609 := by
  rw [gridKernelSum_step 256 1 [43, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 50] = [50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2693,
      gridFive_leaf_2694,
      gridFive_leaf_2695,
      gridFive_leaf_2696,
      gridFive_leaf_2697]
  all_goals decide +kernel

theorem gridFive_node2_43_51 : gridKernelSum 256 2 [43, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [43, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 51] = [51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2698,
      gridFive_leaf_2699,
      gridFive_leaf_2700]
  all_goals decide +kernel

theorem gridFive_node2_43_52 : gridKernelSum 256 2 [43, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [43, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 52] = [52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2701,
      gridFive_leaf_2702]
  all_goals decide +kernel

theorem gridFive_node2_43_53 : gridKernelSum 256 2 [43, 53] = 0 := by
  rw [gridKernelSum_step 256 1 [43, 53] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [43, 53] = [53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2703]
  all_goals decide +kernel

theorem gridFive_node2_44_44 : gridKernelSum 256 2 [44, 44] = 64028861 := by
  rw [gridKernelSum_step 256 1 [44, 44] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 44] = [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2704,
      gridFive_leaf_2705,
      gridFive_leaf_2706,
      gridFive_leaf_2707,
      gridFive_leaf_2708,
      gridFive_leaf_2709,
      gridFive_leaf_2710,
      gridFive_leaf_2711,
      gridFive_leaf_2712,
      gridFive_leaf_2713,
      gridFive_leaf_2714,
      gridFive_leaf_2715]
  all_goals decide +kernel

theorem gridFive_node2_44_45 : gridKernelSum 256 2 [44, 45] = 139454826 := by
  rw [gridKernelSum_step 256 1 [44, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2716,
      gridFive_leaf_2717,
      gridFive_leaf_2718,
      gridFive_leaf_2719,
      gridFive_leaf_2720,
      gridFive_leaf_2721,
      gridFive_leaf_2722,
      gridFive_leaf_2723,
      gridFive_leaf_2724,
      gridFive_leaf_2725,
      gridFive_leaf_2726]
  all_goals decide +kernel

theorem gridFive_node2_44_46 : gridKernelSum 256 2 [44, 46] = 185537345 := by
  rw [gridKernelSum_step 256 1 [44, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2727,
      gridFive_leaf_2728,
      gridFive_leaf_2729,
      gridFive_leaf_2730,
      gridFive_leaf_2731,
      gridFive_leaf_2732,
      gridFive_leaf_2733,
      gridFive_leaf_2734,
      gridFive_leaf_2735,
      gridFive_leaf_2736]
  all_goals decide +kernel

theorem gridFive_node2_44_47 : gridKernelSum 256 2 [44, 47] = 231624738 := by
  rw [gridKernelSum_step 256 1 [44, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 47] = [47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2737,
      gridFive_leaf_2738,
      gridFive_leaf_2739,
      gridFive_leaf_2740,
      gridFive_leaf_2741,
      gridFive_leaf_2742,
      gridFive_leaf_2743,
      gridFive_leaf_2744]
  all_goals decide +kernel

theorem gridFive_node2_44_48 : gridKernelSum 256 2 [44, 48] = 277860609 := by
  rw [gridKernelSum_step 256 1 [44, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 48] = [48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2745,
      gridFive_leaf_2746,
      gridFive_leaf_2747,
      gridFive_leaf_2748,
      gridFive_leaf_2749,
      gridFive_leaf_2750,
      gridFive_leaf_2751]
  all_goals decide +kernel

theorem gridFive_node2_44_49 : gridKernelSum 256 2 [44, 49] = 308970629 := by
  rw [gridKernelSum_step 256 1 [44, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 49] = [49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2752,
      gridFive_leaf_2753,
      gridFive_leaf_2754,
      gridFive_leaf_2755,
      gridFive_leaf_2756,
      gridFive_leaf_2757]
  all_goals decide +kernel

theorem gridFive_node2_44_50 : gridKernelSum 256 2 [44, 50] = 26986218 := by
  rw [gridKernelSum_step 256 1 [44, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 50] = [50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2758,
      gridFive_leaf_2759,
      gridFive_leaf_2760,
      gridFive_leaf_2761]
  all_goals decide +kernel

theorem gridFive_node2_44_51 : gridKernelSum 256 2 [44, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [44, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 51] = [51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2762,
      gridFive_leaf_2763,
      gridFive_leaf_2764]
  all_goals decide +kernel

theorem gridFive_node2_44_52 : gridKernelSum 256 2 [44, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [44, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [44, 52] = [52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2765,
      gridFive_leaf_2766]
  all_goals decide +kernel

theorem gridFive_node2_45_45 : gridKernelSum 256 2 [45, 45] = 139083124 := by
  rw [gridKernelSum_step 256 1 [45, 45] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 45] = [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2767,
      gridFive_leaf_2768,
      gridFive_leaf_2769,
      gridFive_leaf_2770,
      gridFive_leaf_2771,
      gridFive_leaf_2772,
      gridFive_leaf_2773,
      gridFive_leaf_2774,
      gridFive_leaf_2775,
      gridFive_leaf_2776,
      gridFive_leaf_2777]
  all_goals decide +kernel

theorem gridFive_node2_45_46 : gridKernelSum 256 2 [45, 46] = 231403482 := by
  rw [gridKernelSum_step 256 1 [45, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2778,
      gridFive_leaf_2779,
      gridFive_leaf_2780,
      gridFive_leaf_2781,
      gridFive_leaf_2782,
      gridFive_leaf_2783,
      gridFive_leaf_2784,
      gridFive_leaf_2785,
      gridFive_leaf_2786]
  all_goals decide +kernel

theorem gridFive_node2_45_47 : gridKernelSum 256 2 [45, 47] = 277470865 := by
  rw [gridKernelSum_step 256 1 [45, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 47] = [47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2787,
      gridFive_leaf_2788,
      gridFive_leaf_2789,
      gridFive_leaf_2790,
      gridFive_leaf_2791,
      gridFive_leaf_2792,
      gridFive_leaf_2793,
      gridFive_leaf_2794]
  all_goals decide +kernel

theorem gridFive_node2_45_48 : gridKernelSum 256 2 [45, 48] = 329633047 := by
  rw [gridKernelSum_step 256 1 [45, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 48] = [48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2795,
      gridFive_leaf_2796,
      gridFive_leaf_2797,
      gridFive_leaf_2798,
      gridFive_leaf_2799,
      gridFive_leaf_2800,
      gridFive_leaf_2801]
  all_goals decide +kernel

theorem gridFive_node2_45_49 : gridKernelSum 256 2 [45, 49] = 185092125 := by
  rw [gridKernelSum_step 256 1 [45, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 49] = [49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2802,
      gridFive_leaf_2803,
      gridFive_leaf_2804,
      gridFive_leaf_2805,
      gridFive_leaf_2806]
  all_goals decide +kernel

theorem gridFive_node2_45_50 : gridKernelSum 256 2 [45, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [45, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 50] = [50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2807,
      gridFive_leaf_2808,
      gridFive_leaf_2809,
      gridFive_leaf_2810]
  all_goals decide +kernel

theorem gridFive_node2_45_51 : gridKernelSum 256 2 [45, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [45, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 51] = [51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2811,
      gridFive_leaf_2812,
      gridFive_leaf_2813]
  all_goals decide +kernel

theorem gridFive_node2_45_52 : gridKernelSum 256 2 [45, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [45, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [45, 52] = [52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2814]
  all_goals decide +kernel

theorem gridFive_node2_46_46 : gridKernelSum 256 2 [46, 46] = 208007291 := by
  rw [gridKernelSum_step 256 1 [46, 46] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [46, 46] = [46, 47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2815,
      gridFive_leaf_2816,
      gridFive_leaf_2817,
      gridFive_leaf_2818,
      gridFive_leaf_2819,
      gridFive_leaf_2820,
      gridFive_leaf_2821,
      gridFive_leaf_2822,
      gridFive_leaf_2823]
  all_goals decide +kernel

theorem gridFive_node2_46_47 : gridKernelSum 256 2 [46, 47] = 323498318 := by
  rw [gridKernelSum_step 256 1 [46, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [46, 47] = [47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2824,
      gridFive_leaf_2825,
      gridFive_leaf_2826,
      gridFive_leaf_2827,
      gridFive_leaf_2828,
      gridFive_leaf_2829,
      gridFive_leaf_2830,
      gridFive_leaf_2831]
  all_goals decide +kernel

theorem gridFive_node2_46_48 : gridKernelSum 256 2 [46, 48] = 350781434 := by
  rw [gridKernelSum_step 256 1 [46, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [46, 48] = [48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2832,
      gridFive_leaf_2833,
      gridFive_leaf_2834,
      gridFive_leaf_2835,
      gridFive_leaf_2836,
      gridFive_leaf_2837]
  all_goals decide +kernel

theorem gridFive_node2_46_49 : gridKernelSum 256 2 [46, 49] = 30765081 := by
  rw [gridKernelSum_step 256 1 [46, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [46, 49] = [49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2838,
      gridFive_leaf_2839,
      gridFive_leaf_2840,
      gridFive_leaf_2841,
      gridFive_leaf_2842]
  all_goals decide +kernel

theorem gridFive_node2_46_50 : gridKernelSum 256 2 [46, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [46, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [46, 50] = [50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2843,
      gridFive_leaf_2844,
      gridFive_leaf_2845,
      gridFive_leaf_2846]
  all_goals decide +kernel

theorem gridFive_node2_46_51 : gridKernelSum 256 2 [46, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [46, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [46, 51] = [51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2847,
      gridFive_leaf_2848]
  all_goals decide +kernel

theorem gridFive_node2_46_52 : gridKernelSum 256 2 [46, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [46, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [46, 52] = [52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2849]
  all_goals decide +kernel

theorem gridFive_node2_47_47 : gridKernelSum 256 2 [47, 47] = 287155609 := by
  rw [gridKernelSum_step 256 1 [47, 47] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [47, 47] = [47, 48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2850,
      gridFive_leaf_2851,
      gridFive_leaf_2852,
      gridFive_leaf_2853,
      gridFive_leaf_2854,
      gridFive_leaf_2855,
      gridFive_leaf_2856]
  all_goals decide +kernel

theorem gridFive_node2_47_48 : gridKernelSum 256 2 [47, 48] = 212021032 := by
  rw [gridKernelSum_step 256 1 [47, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [47, 48] = [48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2857,
      gridFive_leaf_2858,
      gridFive_leaf_2859,
      gridFive_leaf_2860,
      gridFive_leaf_2861,
      gridFive_leaf_2862]
  all_goals decide +kernel

theorem gridFive_node2_47_49 : gridKernelSum 256 2 [47, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [47, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [47, 49] = [49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2863,
      gridFive_leaf_2864,
      gridFive_leaf_2865,
      gridFive_leaf_2866,
      gridFive_leaf_2867]
  all_goals decide +kernel

theorem gridFive_node2_47_50 : gridKernelSum 256 2 [47, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [47, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [47, 50] = [50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2868,
      gridFive_leaf_2869,
      gridFive_leaf_2870]
  all_goals decide +kernel

theorem gridFive_node2_47_51 : gridKernelSum 256 2 [47, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [47, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [47, 51] = [51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2871,
      gridFive_leaf_2872]
  all_goals decide +kernel

theorem gridFive_node2_47_52 : gridKernelSum 256 2 [47, 52] = 0 := by
  rw [gridKernelSum_step 256 1 [47, 52] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [47, 52] = [52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2873]
  all_goals decide +kernel

theorem gridFive_node2_48_48 : gridKernelSum 256 2 [48, 48] = 36570688 := by
  rw [gridKernelSum_step 256 1 [48, 48] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [48, 48] = [48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2874,
      gridFive_leaf_2875,
      gridFive_leaf_2876,
      gridFive_leaf_2877,
      gridFive_leaf_2878,
      gridFive_leaf_2879]
  all_goals decide +kernel

theorem gridFive_node2_48_49 : gridKernelSum 256 2 [48, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [48, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [48, 49] = [49, 50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2880,
      gridFive_leaf_2881,
      gridFive_leaf_2882,
      gridFive_leaf_2883]
  all_goals decide +kernel

theorem gridFive_node2_48_50 : gridKernelSum 256 2 [48, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [48, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [48, 50] = [50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2884,
      gridFive_leaf_2885,
      gridFive_leaf_2886]
  all_goals decide +kernel

theorem gridFive_node2_48_51 : gridKernelSum 256 2 [48, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [48, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [48, 51] = [51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2887,
      gridFive_leaf_2888]
  all_goals decide +kernel

theorem gridFive_node2_49_49 : gridKernelSum 256 2 [49, 49] = 0 := by
  rw [gridKernelSum_step 256 1 [49, 49] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [49, 49] = [49, 50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2889,
      gridFive_leaf_2890,
      gridFive_leaf_2891,
      gridFive_leaf_2892]
  all_goals decide +kernel

theorem gridFive_node2_49_50 : gridKernelSum 256 2 [49, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [49, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [49, 50] = [50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2893,
      gridFive_leaf_2894,
      gridFive_leaf_2895]
  all_goals decide +kernel

theorem gridFive_node2_49_51 : gridKernelSum 256 2 [49, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [49, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [49, 51] = [51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2896]
  all_goals decide +kernel

theorem gridFive_node2_50_50 : gridKernelSum 256 2 [50, 50] = 0 := by
  rw [gridKernelSum_step 256 1 [50, 50] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [50, 50] = [50, 51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2897,
      gridFive_leaf_2898]
  all_goals decide +kernel

theorem gridFive_node2_50_51 : gridKernelSum 256 2 [50, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [50, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [50, 51] = [51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2899]
  all_goals decide +kernel

theorem gridFive_node2_51_51 : gridKernelSum 256 2 [51, 51] = 0 := by
  rw [gridKernelSum_step 256 1 [51, 51] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [51, 51] = [51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_2900]
  all_goals decide +kernel

theorem gridFive_node3_32 : gridKernelSum 256 3 [32] = 75367359747 := by
  rw [gridKernelSum_step 256 2 [32] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [32] = [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_32_32,
      gridFive_node2_32_33,
      gridFive_node2_32_34,
      gridFive_node2_32_35,
      gridFive_node2_32_36,
      gridFive_node2_32_37,
      gridFive_node2_32_38,
      gridFive_node2_32_39,
      gridFive_node2_32_40,
      gridFive_node2_32_41,
      gridFive_node2_32_42,
      gridFive_node2_32_43,
      gridFive_node2_32_44,
      gridFive_node2_32_45,
      gridFive_node2_32_46,
      gridFive_node2_32_47,
      gridFive_node2_32_48,
      gridFive_node2_32_49,
      gridFive_node2_32_50,
      gridFive_node2_32_51,
      gridFive_node2_32_52,
      gridFive_node2_32_53,
      gridFive_node2_32_54,
      gridFive_node2_32_55]
  all_goals decide +kernel

theorem gridFive_node3_33 : gridKernelSum 256 3 [33] = 71279863330 := by
  rw [gridKernelSum_step 256 2 [33] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [33] = [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_33_33,
      gridFive_node2_33_34,
      gridFive_node2_33_35,
      gridFive_node2_33_36,
      gridFive_node2_33_37,
      gridFive_node2_33_38,
      gridFive_node2_33_39,
      gridFive_node2_33_40,
      gridFive_node2_33_41,
      gridFive_node2_33_42,
      gridFive_node2_33_43,
      gridFive_node2_33_44,
      gridFive_node2_33_45,
      gridFive_node2_33_46,
      gridFive_node2_33_47,
      gridFive_node2_33_48,
      gridFive_node2_33_49,
      gridFive_node2_33_50,
      gridFive_node2_33_51,
      gridFive_node2_33_52,
      gridFive_node2_33_53,
      gridFive_node2_33_54,
      gridFive_node2_33_55]
  all_goals decide +kernel

theorem gridFive_node3_34 : gridKernelSum 256 3 [34] = 49769362893 := by
  rw [gridKernelSum_step 256 2 [34] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [34] = [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_34_34,
      gridFive_node2_34_35,
      gridFive_node2_34_36,
      gridFive_node2_34_37,
      gridFive_node2_34_38,
      gridFive_node2_34_39,
      gridFive_node2_34_40,
      gridFive_node2_34_41,
      gridFive_node2_34_42,
      gridFive_node2_34_43,
      gridFive_node2_34_44,
      gridFive_node2_34_45,
      gridFive_node2_34_46,
      gridFive_node2_34_47,
      gridFive_node2_34_48,
      gridFive_node2_34_49,
      gridFive_node2_34_50,
      gridFive_node2_34_51,
      gridFive_node2_34_52,
      gridFive_node2_34_53,
      gridFive_node2_34_54,
      gridFive_node2_34_55]
  all_goals decide +kernel

theorem gridFive_node3_35 : gridKernelSum 256 3 [35] = 24034895332 := by
  rw [gridKernelSum_step 256 2 [35] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [35] = [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_35_35,
      gridFive_node2_35_36,
      gridFive_node2_35_37,
      gridFive_node2_35_38,
      gridFive_node2_35_39,
      gridFive_node2_35_40,
      gridFive_node2_35_41,
      gridFive_node2_35_42,
      gridFive_node2_35_43,
      gridFive_node2_35_44,
      gridFive_node2_35_45,
      gridFive_node2_35_46,
      gridFive_node2_35_47,
      gridFive_node2_35_48,
      gridFive_node2_35_49,
      gridFive_node2_35_50,
      gridFive_node2_35_51,
      gridFive_node2_35_52,
      gridFive_node2_35_53,
      gridFive_node2_35_54,
      gridFive_node2_35_55]
  all_goals decide +kernel

theorem gridFive_node3_36 : gridKernelSum 256 3 [36] = 6168838623 := by
  rw [gridKernelSum_step 256 2 [36] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [36] = [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_36_36,
      gridFive_node2_36_37,
      gridFive_node2_36_38,
      gridFive_node2_36_39,
      gridFive_node2_36_40,
      gridFive_node2_36_41,
      gridFive_node2_36_42,
      gridFive_node2_36_43,
      gridFive_node2_36_44,
      gridFive_node2_36_45,
      gridFive_node2_36_46,
      gridFive_node2_36_47,
      gridFive_node2_36_48,
      gridFive_node2_36_49,
      gridFive_node2_36_50,
      gridFive_node2_36_51,
      gridFive_node2_36_52,
      gridFive_node2_36_53,
      gridFive_node2_36_54]
  all_goals decide +kernel

theorem gridFive_node3_37 : gridKernelSum 256 3 [37] = 684234731 := by
  rw [gridKernelSum_step 256 2 [37] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [37] = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_37_37,
      gridFive_node2_37_38,
      gridFive_node2_37_39,
      gridFive_node2_37_40,
      gridFive_node2_37_41,
      gridFive_node2_37_42,
      gridFive_node2_37_43,
      gridFive_node2_37_44,
      gridFive_node2_37_45,
      gridFive_node2_37_46,
      gridFive_node2_37_47,
      gridFive_node2_37_48,
      gridFive_node2_37_49,
      gridFive_node2_37_50,
      gridFive_node2_37_51,
      gridFive_node2_37_52,
      gridFive_node2_37_53,
      gridFive_node2_37_54]
  all_goals decide +kernel

theorem gridFive_node3_38 : gridKernelSum 256 3 [38] = 453066735 := by
  rw [gridKernelSum_step 256 2 [38] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [38] = [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_38_38,
      gridFive_node2_38_39,
      gridFive_node2_38_40,
      gridFive_node2_38_41,
      gridFive_node2_38_42,
      gridFive_node2_38_43,
      gridFive_node2_38_44,
      gridFive_node2_38_45,
      gridFive_node2_38_46,
      gridFive_node2_38_47,
      gridFive_node2_38_48,
      gridFive_node2_38_49,
      gridFive_node2_38_50,
      gridFive_node2_38_51,
      gridFive_node2_38_52,
      gridFive_node2_38_53,
      gridFive_node2_38_54]
  all_goals decide +kernel

theorem gridFive_node3_39 : gridKernelSum 256 3 [39] = 562416226 := by
  rw [gridKernelSum_step 256 2 [39] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [39] = [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_39_39,
      gridFive_node2_39_40,
      gridFive_node2_39_41,
      gridFive_node2_39_42,
      gridFive_node2_39_43,
      gridFive_node2_39_44,
      gridFive_node2_39_45,
      gridFive_node2_39_46,
      gridFive_node2_39_47,
      gridFive_node2_39_48,
      gridFive_node2_39_49,
      gridFive_node2_39_50,
      gridFive_node2_39_51,
      gridFive_node2_39_52,
      gridFive_node2_39_53,
      gridFive_node2_39_54]
  all_goals decide +kernel

theorem gridFive_node3_40 : gridKernelSum 256 3 [40] = 682751746 := by
  rw [gridKernelSum_step 256 2 [40] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [40] = [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_40_40,
      gridFive_node2_40_41,
      gridFive_node2_40_42,
      gridFive_node2_40_43,
      gridFive_node2_40_44,
      gridFive_node2_40_45,
      gridFive_node2_40_46,
      gridFive_node2_40_47,
      gridFive_node2_40_48,
      gridFive_node2_40_49,
      gridFive_node2_40_50,
      gridFive_node2_40_51,
      gridFive_node2_40_52,
      gridFive_node2_40_53]
  all_goals decide +kernel

theorem gridFive_node3_41 : gridKernelSum 256 3 [41] = 814200949 := by
  rw [gridKernelSum_step 256 2 [41] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [41] = [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_41_41,
      gridFive_node2_41_42,
      gridFive_node2_41_43,
      gridFive_node2_41_44,
      gridFive_node2_41_45,
      gridFive_node2_41_46,
      gridFive_node2_41_47,
      gridFive_node2_41_48,
      gridFive_node2_41_49,
      gridFive_node2_41_50,
      gridFive_node2_41_51,
      gridFive_node2_41_52,
      gridFive_node2_41_53]
  all_goals decide +kernel

theorem gridFive_node3_42 : gridKernelSum 256 3 [42] = 956939524 := by
  rw [gridKernelSum_step 256 2 [42] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [42] = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_42_42,
      gridFive_node2_42_43,
      gridFive_node2_42_44,
      gridFive_node2_42_45,
      gridFive_node2_42_46,
      gridFive_node2_42_47,
      gridFive_node2_42_48,
      gridFive_node2_42_49,
      gridFive_node2_42_50,
      gridFive_node2_42_51,
      gridFive_node2_42_52,
      gridFive_node2_42_53]
  all_goals decide +kernel

theorem gridFive_node3_43 : gridKernelSum 256 3 [43] = 1111190416 := by
  rw [gridKernelSum_step 256 2 [43] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [43] = [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_43_43,
      gridFive_node2_43_44,
      gridFive_node2_43_45,
      gridFive_node2_43_46,
      gridFive_node2_43_47,
      gridFive_node2_43_48,
      gridFive_node2_43_49,
      gridFive_node2_43_50,
      gridFive_node2_43_51,
      gridFive_node2_43_52,
      gridFive_node2_43_53]
  all_goals decide +kernel

theorem gridFive_node3_44 : gridKernelSum 256 3 [44] = 1234463226 := by
  rw [gridKernelSum_step 256 2 [44] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [44] = [44, 45, 46, 47, 48, 49, 50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_44_44,
      gridFive_node2_44_45,
      gridFive_node2_44_46,
      gridFive_node2_44_47,
      gridFive_node2_44_48,
      gridFive_node2_44_49,
      gridFive_node2_44_50,
      gridFive_node2_44_51,
      gridFive_node2_44_52]
  all_goals decide +kernel

theorem gridFive_node3_45 : gridKernelSum 256 3 [45] = 1162682643 := by
  rw [gridKernelSum_step 256 2 [45] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [45] = [45, 46, 47, 48, 49, 50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_45_45,
      gridFive_node2_45_46,
      gridFive_node2_45_47,
      gridFive_node2_45_48,
      gridFive_node2_45_49,
      gridFive_node2_45_50,
      gridFive_node2_45_51,
      gridFive_node2_45_52]
  all_goals decide +kernel

theorem gridFive_node3_46 : gridKernelSum 256 3 [46] = 913052124 := by
  rw [gridKernelSum_step 256 2 [46] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [46] = [46, 47, 48, 49, 50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_46_46,
      gridFive_node2_46_47,
      gridFive_node2_46_48,
      gridFive_node2_46_49,
      gridFive_node2_46_50,
      gridFive_node2_46_51,
      gridFive_node2_46_52]
  all_goals decide +kernel

theorem gridFive_node3_47 : gridKernelSum 256 3 [47] = 499176641 := by
  rw [gridKernelSum_step 256 2 [47] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [47] = [47, 48, 49, 50, 51, 52] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_47_47,
      gridFive_node2_47_48,
      gridFive_node2_47_49,
      gridFive_node2_47_50,
      gridFive_node2_47_51,
      gridFive_node2_47_52]
  all_goals decide +kernel

theorem gridFive_node3_48 : gridKernelSum 256 3 [48] = 36570688 := by
  rw [gridKernelSum_step 256 2 [48] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [48] = [48, 49, 50, 51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_48_48,
      gridFive_node2_48_49,
      gridFive_node2_48_50,
      gridFive_node2_48_51]
  all_goals decide +kernel

theorem gridFive_node3_49 : gridKernelSum 256 3 [49] = 0 := by
  rw [gridKernelSum_step 256 2 [49] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [49] = [49, 50, 51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_49_49,
      gridFive_node2_49_50,
      gridFive_node2_49_51]
  all_goals decide +kernel

theorem gridFive_node3_50 : gridKernelSum 256 3 [50] = 0 := by
  rw [gridKernelSum_step 256 2 [50] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [50] = [50, 51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_50_50,
      gridFive_node2_50_51]
  all_goals decide +kernel

theorem gridFive_node3_51 : gridKernelSum 256 3 [51] = 0 := by
  rw [gridKernelSum_step 256 2 [51] (by decide +kernel)]
  have hrange : gridBranchRange 256 2 [51] = [51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node2_51_51]
  all_goals decide +kernel

theorem gridFive_tree_total : gridKernelSum 256 4 [] = 235731065574 := by
  rw [gridKernelSum_step 256 3 [] (by decide +kernel)]
  have hrange : gridBranchRange 256 3 [] = [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_node3_32,
      gridFive_node3_33,
      gridFive_node3_34,
      gridFive_node3_35,
      gridFive_node3_36,
      gridFive_node3_37,
      gridFive_node3_38,
      gridFive_node3_39,
      gridFive_node3_40,
      gridFive_node3_41,
      gridFive_node3_42,
      gridFive_node3_43,
      gridFive_node3_44,
      gridFive_node3_45,
      gridFive_node3_46,
      gridFive_node3_47,
      gridFive_node3_48,
      gridFive_node3_49,
      gridFive_node3_50,
      gridFive_node3_51]
  all_goals decide +kernel

/-- All 38225 actual parents, all selected, with every leaf kernel checked. -/
theorem gridFive_checkedTotal : checkedTotal 5 256 selectedFiveAll = 235731065574 :=
  checkedTotal_five_all_eq_tree.trans gridFive_tree_total

theorem gridFive_checkedTotal_le : checkedTotal 5 256 selectedFiveAll ≤ 245755179053 := by
  rw [gridFive_checkedTotal]
  decide +kernel

end GoldbachChowla.Certificate
