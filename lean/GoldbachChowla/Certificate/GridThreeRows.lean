import GoldbachChowla.Certificate.GridThreeBatch000
import GoldbachChowla.Certificate.GridThreeBatch001
import GoldbachChowla.Certificate.GridThreeBatch002
import GoldbachChowla.Certificate.GridThreeBatch003
import GoldbachChowla.Certificate.GridThreeBatch004
import GoldbachChowla.Certificate.GridThreeBatch005
import GoldbachChowla.Certificate.GridThreeBatch006
import GoldbachChowla.Certificate.GridThreeBatch007
import GoldbachChowla.Certificate.GridThreeBatch008
import GoldbachChowla.Certificate.GridThreeBatch009
import GoldbachChowla.Certificate.GridThreeBatch010
import GoldbachChowla.Certificate.GridThreeRowBounds

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_row_0512 : gridKernelSum 4096 1 [512] ≤ 117708493430 := by
  have hh := gridThree_row_le_padded 512 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 512 512 5 ≤ 65897005542 + (51302126628 + (135676435 + (0 + (373684825 + (0))))) := by
    exact gridThreePadded_le_step 512 512 4 65897005542 (51302126628 + (135676435 + (0 + (373684825 + (0))))) (le_of_eq gridThree_slice_0000) (gridThreePadded_le_step 512 768 3 51302126628 (135676435 + (0 + (373684825 + (0)))) (le_of_eq gridThree_slice_0001) (gridThreePadded_le_step 512 1024 2 135676435 (0 + (373684825 + (0))) (le_of_eq gridThree_slice_0002) (gridThreePadded_le_step 512 1280 1 0 (373684825 + (0)) (le_of_eq gridThree_slice_0003) (gridThreePadded_le_step 512 1536 0 373684825 (0) (le_of_eq gridThree_slice_0004) (gridThreePadded_le_zero 512 1792)))))
  have hvalues : 65897005542 + (51302126628 + (135676435 + (0 + (373684825 + (0))))) = 117708493430 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0513 : gridKernelSum 4096 1 [513] ≤ 117465255342 := by
  have hh := gridThree_row_le_padded 513 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 513 513 5 ≤ 65708054459 + (50999688952 + (135518023 + (0 + (621993908 + (0))))) := by
    exact gridThreePadded_le_step 513 513 4 65708054459 (50999688952 + (135518023 + (0 + (621993908 + (0))))) (le_of_eq gridThree_slice_0005) (gridThreePadded_le_step 513 769 3 50999688952 (135518023 + (0 + (621993908 + (0)))) (le_of_eq gridThree_slice_0006) (gridThreePadded_le_step 513 1025 2 135518023 (0 + (621993908 + (0))) (le_of_eq gridThree_slice_0007) (gridThreePadded_le_step 513 1281 1 0 (621993908 + (0)) (le_of_eq gridThree_slice_0008) (gridThreePadded_le_step 513 1537 0 621993908 (0) (le_of_eq gridThree_slice_0009) (gridThreePadded_le_zero 513 1793)))))
  have hvalues : 65708054459 + (50999688952 + (135518023 + (0 + (621993908 + (0))))) = 117465255342 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0514 : gridKernelSum 4096 1 [514] ≤ 117223565395 := by
  have hh := gridThree_row_le_padded 514 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 514 514 5 ≤ 65520096591 + (50698493433 + (135360392 + (0 + (869614979 + (0))))) := by
    exact gridThreePadded_le_step 514 514 4 65520096591 (50698493433 + (135360392 + (0 + (869614979 + (0))))) (le_of_eq gridThree_slice_0010) (gridThreePadded_le_step 514 770 3 50698493433 (135360392 + (0 + (869614979 + (0)))) (le_of_eq gridThree_slice_0011) (gridThreePadded_le_step 514 1026 2 135360392 (0 + (869614979 + (0))) (le_of_eq gridThree_slice_0012) (gridThreePadded_le_step 514 1282 1 0 (869614979 + (0)) (le_of_eq gridThree_slice_0013) (gridThreePadded_le_step 514 1538 0 869614979 (0) (le_of_eq gridThree_slice_0014) (gridThreePadded_le_zero 514 1794)))))
  have hvalues : 65520096591 + (50698493433 + (135360392 + (0 + (869614979 + (0))))) = 117223565395 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0515 : gridKernelSum 4096 1 [515] ≤ 116983413133 := by
  have hh := gridThree_row_le_padded 515 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 515 515 5 ≤ 65333124956 + (50398532205 + (135203540 + (0 + (1116552432 + (0))))) := by
    exact gridThreePadded_le_step 515 515 4 65333124956 (50398532205 + (135203540 + (0 + (1116552432 + (0))))) (le_of_eq gridThree_slice_0015) (gridThreePadded_le_step 515 771 3 50398532205 (135203540 + (0 + (1116552432 + (0)))) (le_of_eq gridThree_slice_0016) (gridThreePadded_le_step 515 1027 2 135203540 (0 + (1116552432 + (0))) (le_of_eq gridThree_slice_0017) (gridThreePadded_le_step 515 1283 1 0 (1116552432 + (0)) (le_of_eq gridThree_slice_0018) (gridThreePadded_le_step 515 1539 0 1116552432 (0) (le_of_eq gridThree_slice_0019) (gridThreePadded_le_zero 515 1795)))))
  have hvalues : 65333124956 + (50398532205 + (135203540 + (0 + (1116552432 + (0))))) = 116983413133 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0516 : gridKernelSum 4096 1 [516] ≤ 116744788234 := by
  have hh := gridThree_row_le_padded 516 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 516 516 5 ≤ 65147132729 + (50099797417 + (135047460 + (0 + (1362810628 + (0))))) := by
    exact gridThreePadded_le_step 516 516 4 65147132729 (50099797417 + (135047460 + (0 + (1362810628 + (0))))) (le_of_eq gridThree_slice_0020) (gridThreePadded_le_step 516 772 3 50099797417 (135047460 + (0 + (1362810628 + (0)))) (le_of_eq gridThree_slice_0021) (gridThreePadded_le_step 516 1028 2 135047460 (0 + (1362810628 + (0))) (le_of_eq gridThree_slice_0022) (gridThreePadded_le_step 516 1284 1 0 (1362810628 + (0)) (le_of_eq gridThree_slice_0023) (gridThreePadded_le_step 516 1540 0 1362810628 (0) (le_of_eq gridThree_slice_0024) (gridThreePadded_le_zero 516 1796)))))
  have hvalues : 65147132729 + (50099797417 + (135047460 + (0 + (1362810628 + (0))))) = 116744788234 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0517 : gridKernelSum 4096 1 [517] ≤ 116507680573 := by
  have hh := gridThree_row_le_padded 517 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 517 517 5 ≤ 64962113076 + (49802281455 + (134892150 + (0 + (1608393892 + (0))))) := by
    exact gridThreePadded_le_step 517 517 4 64962113076 (49802281455 + (134892150 + (0 + (1608393892 + (0))))) (le_of_eq gridThree_slice_0025) (gridThreePadded_le_step 517 773 3 49802281455 (134892150 + (0 + (1608393892 + (0)))) (le_of_eq gridThree_slice_0026) (gridThreePadded_le_step 517 1029 2 134892150 (0 + (1608393892 + (0))) (le_of_eq gridThree_slice_0027) (gridThreePadded_le_step 517 1285 1 0 (1608393892 + (0)) (le_of_eq gridThree_slice_0028) (gridThreePadded_le_step 517 1541 0 1608393892 (0) (le_of_eq gridThree_slice_0029) (gridThreePadded_le_zero 517 1797)))))
  have hvalues : 64962113076 + (49802281455 + (134892150 + (0 + (1608393892 + (0))))) = 116507680573 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0518 : gridKernelSum 4096 1 [518] ≤ 116272079982 := by
  have hh := gridThree_row_le_padded 518 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 518 518 5 ≤ 64778059270 + (49505976592 + (134737603 + (0 + (1853306517 + (0))))) := by
    exact gridThreePadded_le_step 518 518 4 64778059270 (49505976592 + (134737603 + (0 + (1853306517 + (0))))) (le_of_eq gridThree_slice_0030) (gridThreePadded_le_step 518 774 3 49505976592 (134737603 + (0 + (1853306517 + (0)))) (le_of_eq gridThree_slice_0031) (gridThreePadded_le_step 518 1030 2 134737603 (0 + (1853306517 + (0))) (le_of_eq gridThree_slice_0032) (gridThreePadded_le_step 518 1286 1 0 (1853306517 + (0)) (le_of_eq gridThree_slice_0033) (gridThreePadded_le_step 518 1542 0 1853306517 (0) (le_of_eq gridThree_slice_0034) (gridThreePadded_le_zero 518 1798)))))
  have hvalues : 64778059270 + (49505976592 + (134737603 + (0 + (1853306517 + (0))))) = 116272079982 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0519 : gridKernelSum 4096 1 [519] ≤ 116037976496 := by
  have hh := gridThree_row_le_padded 519 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 519 519 5 ≤ 64594964643 + (49210875265 + (134583820 + (0 + (2097552768 + (0))))) := by
    exact gridThreePadded_le_step 519 519 4 64594964643 (49210875265 + (134583820 + (0 + (2097552768 + (0))))) (le_of_eq gridThree_slice_0035) (gridThreePadded_le_step 519 775 3 49210875265 (134583820 + (0 + (2097552768 + (0)))) (le_of_eq gridThree_slice_0036) (gridThreePadded_le_step 519 1031 2 134583820 (0 + (2097552768 + (0))) (le_of_eq gridThree_slice_0037) (gridThreePadded_le_step 519 1287 1 0 (2097552768 + (0)) (le_of_eq gridThree_slice_0038) (gridThreePadded_le_step 519 1543 0 2097552768 (0) (le_of_eq gridThree_slice_0039) (gridThreePadded_le_zero 519 1799)))))
  have hvalues : 64594964643 + (49210875265 + (134583820 + (0 + (2097552768 + (0))))) = 116037976496 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0520 : gridKernelSum 4096 1 [520] ≤ 115805360099 := by
  have hh := gridThree_row_le_padded 520 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 520 520 5 ≤ 64412822506 + (48916969928 + (134430793 + (0 + (2341136872 + (0))))) := by
    exact gridThreePadded_le_step 520 520 4 64412822506 (48916969928 + (134430793 + (0 + (2341136872 + (0))))) (le_of_eq gridThree_slice_0040) (gridThreePadded_le_step 520 776 3 48916969928 (134430793 + (0 + (2341136872 + (0)))) (le_of_eq gridThree_slice_0041) (gridThreePadded_le_step 520 1032 2 134430793 (0 + (2341136872 + (0))) (le_of_eq gridThree_slice_0042) (gridThreePadded_le_step 520 1288 1 0 (2341136872 + (0)) (le_of_eq gridThree_slice_0043) (gridThreePadded_le_step 520 1544 0 2341136872 (0) (le_of_eq gridThree_slice_0044) (gridThreePadded_le_zero 520 1800)))))
  have hvalues : 64412822506 + (48916969928 + (134430793 + (0 + (2341136872 + (0))))) = 115805360099 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0521 : gridKernelSum 4096 1 [521] ≤ 115574221048 := by
  have hh := gridThree_row_le_padded 521 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 521 521 5 ≤ 64231626396 + (48624253101 + (134278519 + (0 + (2584063032 + (0))))) := by
    exact gridThreePadded_le_step 521 521 4 64231626396 (48624253101 + (134278519 + (0 + (2584063032 + (0))))) (le_of_eq gridThree_slice_0045) (gridThreePadded_le_step 521 777 3 48624253101 (134278519 + (0 + (2584063032 + (0)))) (le_of_eq gridThree_slice_0046) (gridThreePadded_le_step 521 1033 2 134278519 (0 + (2584063032 + (0))) (le_of_eq gridThree_slice_0047) (gridThreePadded_le_step 521 1289 1 0 (2584063032 + (0)) (le_of_eq gridThree_slice_0048) (gridThreePadded_le_step 521 1545 0 2584063032 (0) (le_of_eq gridThree_slice_0049) (gridThreePadded_le_zero 521 1801)))))
  have hvalues : 64231626396 + (48624253101 + (134278519 + (0 + (2584063032 + (0))))) = 115574221048 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0522 : gridKernelSum 4096 1 [522] ≤ 115344549408 := by
  have hh := gridThree_row_le_padded 522 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 522 522 5 ≤ 64051369663 + (48332717345 + (134126994 + (0 + (2826335406 + (0))))) := by
    exact gridThreePadded_le_step 522 522 4 64051369663 (48332717345 + (134126994 + (0 + (2826335406 + (0))))) (le_of_eq gridThree_slice_0050) (gridThreePadded_le_step 522 778 3 48332717345 (134126994 + (0 + (2826335406 + (0)))) (le_of_eq gridThree_slice_0051) (gridThreePadded_le_step 522 1034 2 134126994 (0 + (2826335406 + (0))) (le_of_eq gridThree_slice_0052) (gridThreePadded_le_step 522 1290 1 0 (2826335406 + (0)) (le_of_eq gridThree_slice_0053) (gridThreePadded_le_step 522 1546 0 2826335406 (0) (le_of_eq gridThree_slice_0054) (gridThreePadded_le_zero 522 1802)))))
  have hvalues : 64051369663 + (48332717345 + (134126994 + (0 + (2826335406 + (0))))) = 115344549408 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0523 : gridKernelSum 4096 1 [523] ≤ 115116335680 := by
  have hh := gridThree_row_le_padded 523 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 523 523 5 ≤ 63872045990 + (48042355337 + (133976216 + (0 + (3067958137 + (0))))) := by
    exact gridThreePadded_le_step 523 523 4 63872045990 (48042355337 + (133976216 + (0 + (3067958137 + (0))))) (le_of_eq gridThree_slice_0055) (gridThreePadded_le_step 523 779 3 48042355337 (133976216 + (0 + (3067958137 + (0)))) (le_of_eq gridThree_slice_0056) (gridThreePadded_le_step 523 1035 2 133976216 (0 + (3067958137 + (0))) (le_of_eq gridThree_slice_0057) (gridThreePadded_le_step 523 1291 1 0 (3067958137 + (0)) (le_of_eq gridThree_slice_0058) (gridThreePadded_le_step 523 1547 0 3067958137 (0) (le_of_eq gridThree_slice_0059) (gridThreePadded_le_zero 523 1803)))))
  have hvalues : 63872045990 + (48042355337 + (133976216 + (0 + (3067958137 + (0))))) = 115116335680 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0524 : gridKernelSum 4096 1 [524] ≤ 114889570121 := by
  have hh := gridThree_row_le_padded 524 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 524 524 5 ≤ 63693648906 + (47753159716 + (133826177 + (0 + (3308935322 + (0))))) := by
    exact gridThreePadded_le_step 524 524 4 63693648906 (47753159716 + (133826177 + (0 + (3308935322 + (0))))) (le_of_eq gridThree_slice_0060) (gridThreePadded_le_step 524 780 3 47753159716 (133826177 + (0 + (3308935322 + (0)))) (le_of_eq gridThree_slice_0061) (gridThreePadded_le_step 524 1036 2 133826177 (0 + (3308935322 + (0))) (le_of_eq gridThree_slice_0062) (gridThreePadded_le_step 524 1292 1 0 (3308935322 + (0)) (le_of_eq gridThree_slice_0063) (gridThreePadded_le_step 524 1548 0 3308935322 (0) (le_of_eq gridThree_slice_0064) (gridThreePadded_le_zero 524 1804)))))
  have hvalues : 63693648906 + (47753159716 + (133826177 + (0 + (3308935322 + (0))))) = 114889570121 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0525 : gridKernelSum 4096 1 [525] ≤ 114664243317 := by
  have hh := gridThree_row_le_padded 525 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 525 525 5 ≤ 63516172090 + (47465123305 + (133676878 + (0 + (3549271044 + (0))))) := by
    exact gridThreePadded_le_step 525 525 4 63516172090 (47465123305 + (133676878 + (0 + (3549271044 + (0))))) (le_of_eq gridThree_slice_0065) (gridThreePadded_le_step 525 781 3 47465123305 (133676878 + (0 + (3549271044 + (0)))) (le_of_eq gridThree_slice_0066) (gridThreePadded_le_step 525 1037 2 133676878 (0 + (3549271044 + (0))) (le_of_eq gridThree_slice_0067) (gridThreePadded_le_step 525 1293 1 0 (3549271044 + (0)) (le_of_eq gridThree_slice_0068) (gridThreePadded_le_step 525 1549 0 3549271044 (0) (le_of_eq gridThree_slice_0069) (gridThreePadded_le_zero 525 1805)))))
  have hvalues : 63516172090 + (47465123305 + (133676878 + (0 + (3549271044 + (0))))) = 114664243317 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0526 : gridKernelSum 4096 1 [526] ≤ 114440345799 := by
  have hh := gridThree_row_le_padded 526 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 526 526 5 ≤ 63339609265 + (47178238882 + (133528312 + (0 + (3788969340 + (0))))) := by
    exact gridThreePadded_le_step 526 526 4 63339609265 (47178238882 + (133528312 + (0 + (3788969340 + (0))))) (le_of_eq gridThree_slice_0070) (gridThreePadded_le_step 526 782 3 47178238882 (133528312 + (0 + (3788969340 + (0)))) (le_of_eq gridThree_slice_0071) (gridThreePadded_le_step 526 1038 2 133528312 (0 + (3788969340 + (0))) (le_of_eq gridThree_slice_0072) (gridThreePadded_le_step 526 1294 1 0 (3788969340 + (0)) (le_of_eq gridThree_slice_0073) (gridThreePadded_le_step 526 1550 0 3788969340 (0) (le_of_eq gridThree_slice_0074) (gridThreePadded_le_zero 526 1806)))))
  have hvalues : 63339609265 + (47178238882 + (133528312 + (0 + (3788969340 + (0))))) = 114440345799 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0527 : gridKernelSum 4096 1 [527] ≤ 114217868155 := by
  have hh := gridThree_row_le_padded 527 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 527 527 5 ≤ 63163954166 + (46892499290 + (133380476 + (0 + (4028034223 + (0))))) := by
    exact gridThreePadded_le_step 527 527 4 63163954166 (46892499290 + (133380476 + (0 + (4028034223 + (0))))) (le_of_eq gridThree_slice_0075) (gridThreePadded_le_step 527 783 3 46892499290 (133380476 + (0 + (4028034223 + (0)))) (le_of_eq gridThree_slice_0076) (gridThreePadded_le_step 527 1039 2 133380476 (0 + (4028034223 + (0))) (le_of_eq gridThree_slice_0077) (gridThreePadded_le_step 527 1295 1 0 (4028034223 + (0)) (le_of_eq gridThree_slice_0078) (gridThreePadded_le_step 527 1551 0 4028034223 (0) (le_of_eq gridThree_slice_0079) (gridThreePadded_le_zero 527 1807)))))
  have hvalues : 63163954166 + (46892499290 + (133380476 + (0 + (4028034223 + (0))))) = 114217868155 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0528 : gridKernelSum 4096 1 [528] ≤ 113996801183 := by
  have hh := gridThree_row_le_padded 528 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 528 528 5 ≤ 62989200679 + (46607897456 + (133233366 + (0 + (4266469682 + (0))))) := by
    exact gridThreePadded_le_step 528 528 4 62989200679 (46607897456 + (133233366 + (0 + (4266469682 + (0))))) (le_of_eq gridThree_slice_0080) (gridThreePadded_le_step 528 784 3 46607897456 (133233366 + (0 + (4266469682 + (0)))) (le_of_eq gridThree_slice_0081) (gridThreePadded_le_step 528 1040 2 133233366 (0 + (4266469682 + (0))) (le_of_eq gridThree_slice_0082) (gridThreePadded_le_step 528 1296 1 0 (4266469682 + (0)) (le_of_eq gridThree_slice_0083) (gridThreePadded_le_step 528 1552 0 4266469682 (0) (le_of_eq gridThree_slice_0084) (gridThreePadded_le_zero 528 1808)))))
  have hvalues : 62989200679 + (46607897456 + (133233366 + (0 + (4266469682 + (0))))) = 113996801183 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0529 : gridKernelSum 4096 1 [529] ≤ 113777135628 := by
  have hh := gridThree_row_le_padded 529 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 529 529 5 ≤ 62815342603 + (46324426376 + (133086979 + (0 + (4504279670 + (0))))) := by
    exact gridThreePadded_le_step 529 529 4 62815342603 (46324426376 + (133086979 + (0 + (4504279670 + (0))))) (le_of_eq gridThree_slice_0085) (gridThreePadded_le_step 529 785 3 46324426376 (133086979 + (0 + (4504279670 + (0)))) (le_of_eq gridThree_slice_0086) (gridThreePadded_le_step 529 1041 2 133086979 (0 + (4504279670 + (0))) (le_of_eq gridThree_slice_0087) (gridThreePadded_le_step 529 1297 1 0 (4504279670 + (0)) (le_of_eq gridThree_slice_0088) (gridThreePadded_le_step 529 1553 0 4504279670 (0) (le_of_eq gridThree_slice_0089) (gridThreePadded_le_zero 529 1809)))))
  have hvalues : 62815342603 + (46324426376 + (133086979 + (0 + (4504279670 + (0))))) = 113777135628 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0530 : gridKernelSum 4096 1 [530] ≤ 113558862464 := by
  have hh := gridThree_row_le_padded 530 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 530 530 5 ≤ 62642373958 + (46042079090 + (132941310 + (0 + (4741468106 + (0))))) := by
    exact gridThreePadded_le_step 530 530 4 62642373958 (46042079090 + (132941310 + (0 + (4741468106 + (0))))) (le_of_eq gridThree_slice_0090) (gridThreePadded_le_step 530 786 3 46042079090 (132941310 + (0 + (4741468106 + (0)))) (le_of_eq gridThree_slice_0091) (gridThreePadded_le_step 530 1042 2 132941310 (0 + (4741468106 + (0))) (le_of_eq gridThree_slice_0092) (gridThreePadded_le_step 530 1298 1 0 (4741468106 + (0)) (le_of_eq gridThree_slice_0093) (gridThreePadded_le_step 530 1554 0 4741468106 (0) (le_of_eq gridThree_slice_0094) (gridThreePadded_le_zero 530 1810)))))
  have hvalues : 62642373958 + (46042079090 + (132941310 + (0 + (4741468106 + (0))))) = 113558862464 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0531 : gridKernelSum 4096 1 [531] ≤ 113341972549 := by
  have hh := gridThree_row_le_padded 531 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 531 531 5 ≤ 62470288659 + (45760848637 + (132796357 + (0 + (4978038896 + (0))))) := by
    exact gridThreePadded_le_step 531 531 4 62470288659 (45760848637 + (132796357 + (0 + (4978038896 + (0))))) (le_of_eq gridThree_slice_0095) (gridThreePadded_le_step 531 787 3 45760848637 (132796357 + (0 + (4978038896 + (0)))) (le_of_eq gridThree_slice_0096) (gridThreePadded_le_step 531 1043 2 132796357 (0 + (4978038896 + (0))) (le_of_eq gridThree_slice_0097) (gridThreePadded_le_step 531 1299 1 0 (4978038896 + (0)) (le_of_eq gridThree_slice_0098) (gridThreePadded_le_step 531 1555 0 4978038896 (0) (le_of_eq gridThree_slice_0099) (gridThreePadded_le_zero 531 1811)))))
  have hvalues : 62470288659 + (45760848637 + (132796357 + (0 + (4978038896 + (0))))) = 113341972549 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0532 : gridKernelSum 4096 1 [532] ≤ 113126456967 := by
  have hh := gridThree_row_le_padded 532 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 532 532 5 ≤ 62299080776 + (45480728171 + (132652116 + (0 + (5213995904 + (0))))) := by
    exact gridThreePadded_le_step 532 532 4 62299080776 (45480728171 + (132652116 + (0 + (5213995904 + (0))))) (le_of_eq gridThree_slice_0100) (gridThreePadded_le_step 532 788 3 45480728171 (132652116 + (0 + (5213995904 + (0)))) (le_of_eq gridThree_slice_0101) (gridThreePadded_le_step 532 1044 2 132652116 (0 + (5213995904 + (0))) (le_of_eq gridThree_slice_0102) (gridThreePadded_le_step 532 1300 1 0 (5213995904 + (0)) (le_of_eq gridThree_slice_0103) (gridThreePadded_le_step 532 1556 0 5213995904 (0) (le_of_eq gridThree_slice_0104) (gridThreePadded_le_zero 532 1812)))))
  have hvalues : 62299080776 + (45480728171 + (132652116 + (0 + (5213995904 + (0))))) = 113126456967 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0533 : gridKernelSum 4096 1 [533] ≤ 112912306818 := by
  have hh := gridThree_row_le_padded 533 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 533 533 5 ≤ 62128744362 + (45201710906 + (132508583 + (0 + (5449342967 + (0))))) := by
    exact gridThreePadded_le_step 533 533 4 62128744362 (45201710906 + (132508583 + (0 + (5449342967 + (0))))) (le_of_eq gridThree_slice_0105) (gridThreePadded_le_step 533 789 3 45201710906 (132508583 + (0 + (5449342967 + (0)))) (le_of_eq gridThree_slice_0106) (gridThreePadded_le_step 533 1045 2 132508583 (0 + (5449342967 + (0))) (le_of_eq gridThree_slice_0107) (gridThreePadded_le_step 533 1301 1 0 (5449342967 + (0)) (le_of_eq gridThree_slice_0108) (gridThreePadded_le_step 533 1557 0 5449342967 (0) (le_of_eq gridThree_slice_0109) (gridThreePadded_le_zero 533 1813)))))
  have hvalues : 62128744362 + (45201710906 + (132508583 + (0 + (5449342967 + (0))))) = 112912306818 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0534 : gridKernelSum 4096 1 [534] ≤ 112699513315 := by
  have hh := gridThree_row_le_padded 534 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 534 534 5 ≤ 61959273619 + (44923790044 + (132365753 + (0 + (5684083899 + (0))))) := by
    exact gridThreePadded_le_step 534 534 4 61959273619 (44923790044 + (132365753 + (0 + (5684083899 + (0))))) (le_of_eq gridThree_slice_0110) (gridThreePadded_le_step 534 790 3 44923790044 (132365753 + (0 + (5684083899 + (0)))) (le_of_eq gridThree_slice_0111) (gridThreePadded_le_step 534 1046 2 132365753 (0 + (5684083899 + (0))) (le_of_eq gridThree_slice_0112) (gridThreePadded_le_step 534 1302 1 0 (5684083899 + (0)) (le_of_eq gridThree_slice_0113) (gridThreePadded_le_step 534 1558 0 5684083899 (0) (le_of_eq gridThree_slice_0114) (gridThreePadded_le_zero 534 1814)))))
  have hvalues : 61959273619 + (44923790044 + (132365753 + (0 + (5684083899 + (0))))) = 112699513315 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0535 : gridKernelSum 4096 1 [535] ≤ 112488067689 := by
  have hh := gridThree_row_le_padded 535 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 535 535 5 ≤ 61790662664 + (44646958921 + (132223625 + (0 + (5918222479 + (0))))) := by
    exact gridThreePadded_le_step 535 535 4 61790662664 (44646958921 + (132223625 + (0 + (5918222479 + (0))))) (le_of_eq gridThree_slice_0115) (gridThreePadded_le_step 535 791 3 44646958921 (132223625 + (0 + (5918222479 + (0)))) (le_of_eq gridThree_slice_0116) (gridThreePadded_le_step 535 1047 2 132223625 (0 + (5918222479 + (0))) (le_of_eq gridThree_slice_0117) (gridThreePadded_le_step 535 1303 1 0 (5918222479 + (0)) (le_of_eq gridThree_slice_0118) (gridThreePadded_le_step 535 1559 0 5918222479 (0) (le_of_eq gridThree_slice_0119) (gridThreePadded_le_zero 535 1815)))))
  have hvalues : 61790662664 + (44646958921 + (132223625 + (0 + (5918222479 + (0))))) = 112488067689 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0536 : gridKernelSum 4096 1 [536] ≤ 112277961292 := by
  have hh := gridThree_row_le_padded 536 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 536 536 5 ≤ 61622905803 + (44371210821 + (132082195 + (0 + (6151762473 + (0))))) := by
    exact gridThreePadded_le_step 536 536 4 61622905803 (44371210821 + (132082195 + (0 + (6151762473 + (0))))) (le_of_eq gridThree_slice_0120) (gridThreePadded_le_step 536 792 3 44371210821 (132082195 + (0 + (6151762473 + (0)))) (le_of_eq gridThree_slice_0121) (gridThreePadded_le_step 536 1048 2 132082195 (0 + (6151762473 + (0))) (le_of_eq gridThree_slice_0122) (gridThreePadded_le_step 536 1304 1 0 (6151762473 + (0)) (le_of_eq gridThree_slice_0123) (gridThreePadded_le_step 536 1560 0 6151762473 (0) (le_of_eq gridThree_slice_0124) (gridThreePadded_le_zero 536 1816)))))
  have hvalues : 61622905803 + (44371210821 + (132082195 + (0 + (6151762473 + (0))))) = 112277961292 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0537 : gridKernelSum 4096 1 [537] ≤ 112069185507 := by
  have hh := gridThree_row_le_padded 537 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 537 537 5 ≤ 61455997249 + (44096539199 + (131941457 + (0 + (6384707602 + (0))))) := by
    exact gridThreePadded_le_step 537 537 4 61455997249 (44096539199 + (131941457 + (0 + (6384707602 + (0))))) (le_of_eq gridThree_slice_0125) (gridThreePadded_le_step 537 793 3 44096539199 (131941457 + (0 + (6384707602 + (0)))) (le_of_eq gridThree_slice_0126) (gridThreePadded_le_step 537 1049 2 131941457 (0 + (6384707602 + (0))) (le_of_eq gridThree_slice_0127) (gridThreePadded_le_step 537 1305 1 0 (6384707602 + (0)) (le_of_eq gridThree_slice_0128) (gridThreePadded_le_step 537 1561 0 6384707602 (0) (le_of_eq gridThree_slice_0129) (gridThreePadded_le_zero 537 1817)))))
  have hvalues : 61455997249 + (44096539199 + (131941457 + (0 + (6384707602 + (0))))) = 112069185507 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0538 : gridKernelSum 4096 1 [538] ≤ 111861731813 := by
  have hh := gridThree_row_le_padded 538 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 538 538 5 ≤ 61289931382 + (43822937447 + (131801410 + (0 + (6617061574 + (0))))) := by
    exact gridThreePadded_le_step 538 538 4 61289931382 (43822937447 + (131801410 + (0 + (6617061574 + (0))))) (le_of_eq gridThree_slice_0130) (gridThreePadded_le_step 538 794 3 43822937447 (131801410 + (0 + (6617061574 + (0)))) (le_of_eq gridThree_slice_0131) (gridThreePadded_le_step 538 1050 2 131801410 (0 + (6617061574 + (0))) (le_of_eq gridThree_slice_0132) (gridThreePadded_le_step 538 1306 1 0 (6617061574 + (0)) (le_of_eq gridThree_slice_0133) (gridThreePadded_le_step 538 1562 0 6617061574 (0) (le_of_eq gridThree_slice_0134) (gridThreePadded_le_zero 538 1818)))))
  have hvalues : 61289931382 + (43822937447 + (131801410 + (0 + (6617061574 + (0))))) = 111861731813 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0539 : gridKernelSum 4096 1 [539] ≤ 111655591844 := by
  have hh := gridThree_row_le_padded 539 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 539 539 5 ≤ 61124702607 + (43550399122 + (131662051 + (0 + (6848828064 + (0))))) := by
    exact gridThreePadded_le_step 539 539 4 61124702607 (43550399122 + (131662051 + (0 + (6848828064 + (0))))) (le_of_eq gridThree_slice_0135) (gridThreePadded_le_step 539 795 3 43550399122 (131662051 + (0 + (6848828064 + (0)))) (le_of_eq gridThree_slice_0136) (gridThreePadded_le_step 539 1051 2 131662051 (0 + (6848828064 + (0))) (le_of_eq gridThree_slice_0137) (gridThreePadded_le_step 539 1307 1 0 (6848828064 + (0)) (le_of_eq gridThree_slice_0138) (gridThreePadded_le_step 539 1563 0 6848828064 (0) (le_of_eq gridThree_slice_0139) (gridThreePadded_le_zero 539 1819)))))
  have hvalues : 61124702607 + (43550399122 + (131662051 + (0 + (6848828064 + (0))))) = 111655591844 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0540 : gridKernelSum 4096 1 [540] ≤ 111450757092 := by
  have hh := gridThree_row_le_padded 540 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 540 540 5 ≤ 60960305291 + (43278917722 + (131523374 + (0 + (7080010705 + (0))))) := by
    exact gridThreePadded_le_step 540 540 4 60960305291 (43278917722 + (131523374 + (0 + (7080010705 + (0))))) (le_of_eq gridThree_slice_0140) (gridThreePadded_le_step 540 796 3 43278917722 (131523374 + (0 + (7080010705 + (0)))) (le_of_eq gridThree_slice_0141) (gridThreePadded_le_step 540 1052 2 131523374 (0 + (7080010705 + (0))) (le_of_eq gridThree_slice_0142) (gridThreePadded_le_step 540 1308 1 0 (7080010705 + (0)) (le_of_eq gridThree_slice_0143) (gridThreePadded_le_step 540 1564 0 7080010705 (0) (le_of_eq gridThree_slice_0144) (gridThreePadded_le_zero 540 1820)))))
  have hvalues : 60960305291 + (43278917722 + (131523374 + (0 + (7080010705 + (0))))) = 111450757092 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0541 : gridKernelSum 4096 1 [541] ≤ 111247219321 := by
  have hh := gridThree_row_le_padded 541 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 541 541 5 ≤ 60796733964 + (43008486838 + (131385378 + (0 + (7310613141 + (0))))) := by
    exact gridThreePadded_le_step 541 541 4 60796733964 (43008486838 + (131385378 + (0 + (7310613141 + (0))))) (le_of_eq gridThree_slice_0145) (gridThreePadded_le_step 541 797 3 43008486838 (131385378 + (0 + (7310613141 + (0)))) (le_of_eq gridThree_slice_0146) (gridThreePadded_le_step 541 1053 2 131385378 (0 + (7310613141 + (0))) (le_of_eq gridThree_slice_0147) (gridThreePadded_le_step 541 1309 1 0 (7310613141 + (0)) (le_of_eq gridThree_slice_0148) (gridThreePadded_le_step 541 1565 0 7310613141 (0) (le_of_eq gridThree_slice_0149) (gridThreePadded_le_zero 541 1821)))))
  have hvalues : 60796733964 + (43008486838 + (131385378 + (0 + (7310613141 + (0))))) = 111247219321 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0542 : gridKernelSum 4096 1 [542] ≤ 111044970330 := by
  have hh := gridThree_row_le_padded 542 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 542 542 5 ≤ 60633983175 + (42739100139 + (131248059 + (0 + (7540638957 + (0))))) := by
    exact gridThreePadded_le_step 542 542 4 60633983175 (42739100139 + (131248059 + (0 + (7540638957 + (0))))) (le_of_eq gridThree_slice_0150) (gridThreePadded_le_step 542 798 3 42739100139 (131248059 + (0 + (7540638957 + (0)))) (le_of_eq gridThree_slice_0151) (gridThreePadded_le_step 542 1054 2 131248059 (0 + (7540638957 + (0))) (le_of_eq gridThree_slice_0152) (gridThreePadded_le_step 542 1310 1 0 (7540638957 + (0)) (le_of_eq gridThree_slice_0153) (gridThreePadded_le_step 542 1566 0 7540638957 (0) (le_of_eq gridThree_slice_0154) (gridThreePadded_le_zero 542 1822)))))
  have hvalues : 60633983175 + (42739100139 + (131248059 + (0 + (7540638957 + (0))))) = 111044970330 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0543 : gridKernelSum 4096 1 [543] ≤ 110844001859 := by
  have hh := gridThree_row_le_padded 543 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 543 543 5 ≤ 60472047437 + (42470751285 + (131111413 + (0 + (7770091724 + (0))))) := by
    exact gridThreePadded_le_step 543 543 4 60472047437 (42470751285 + (131111413 + (0 + (7770091724 + (0))))) (le_of_eq gridThree_slice_0155) (gridThreePadded_le_step 543 799 3 42470751285 (131111413 + (0 + (7770091724 + (0)))) (le_of_eq gridThree_slice_0156) (gridThreePadded_le_step 543 1055 2 131111413 (0 + (7770091724 + (0))) (le_of_eq gridThree_slice_0157) (gridThreePadded_le_step 543 1311 1 0 (7770091724 + (0)) (le_of_eq gridThree_slice_0158) (gridThreePadded_le_step 543 1567 0 7770091724 (0) (le_of_eq gridThree_slice_0159) (gridThreePadded_le_zero 543 1823)))))
  have hvalues : 60472047437 + (42470751285 + (131111413 + (0 + (7770091724 + (0))))) = 110844001859 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0544 : gridKernelSum 4096 1 [544] ≤ 110644305831 := by
  have hh := gridThree_row_le_padded 544 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 544 544 5 ≤ 60310921403 + (42203434001 + (130975438 + (0 + (7998974989 + (0))))) := by
    exact gridThreePadded_le_step 544 544 4 60310921403 (42203434001 + (130975438 + (0 + (7998974989 + (0))))) (le_of_eq gridThree_slice_0160) (gridThreePadded_le_step 544 800 3 42203434001 (130975438 + (0 + (7998974989 + (0)))) (le_of_eq gridThree_slice_0161) (gridThreePadded_le_step 544 1056 2 130975438 (0 + (7998974989 + (0))) (le_of_eq gridThree_slice_0162) (gridThreePadded_le_step 544 1312 1 0 (7998974989 + (0)) (le_of_eq gridThree_slice_0163) (gridThreePadded_le_step 544 1568 0 7998974989 (0) (le_of_eq gridThree_slice_0164) (gridThreePadded_le_zero 544 1824)))))
  have hvalues : 60310921403 + (42203434001 + (130975438 + (0 + (7998974989 + (0))))) = 110644305831 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0545 : gridKernelSum 4096 1 [545] ≤ 110445874270 := by
  have hh := gridThree_row_le_padded 545 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 545 545 5 ≤ 60150599724 + (41937142146 + (130840128 + (0 + (8227292272 + (0))))) := by
    exact gridThreePadded_le_step 545 545 4 60150599724 (41937142146 + (130840128 + (0 + (8227292272 + (0))))) (le_of_eq gridThree_slice_0165) (gridThreePadded_le_step 545 801 3 41937142146 (130840128 + (0 + (8227292272 + (0)))) (le_of_eq gridThree_slice_0166) (gridThreePadded_le_step 545 1057 2 130840128 (0 + (8227292272 + (0))) (le_of_eq gridThree_slice_0167) (gridThreePadded_le_step 545 1313 1 0 (8227292272 + (0)) (le_of_eq gridThree_slice_0168) (gridThreePadded_le_step 545 1569 0 8227292272 (0) (le_of_eq gridThree_slice_0169) (gridThreePadded_le_zero 545 1825)))))
  have hvalues : 60150599724 + (41937142146 + (130840128 + (0 + (8227292272 + (0))))) = 110445874270 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0546 : gridKernelSum 4096 1 [546] ≤ 110248699119 := by
  have hh := gridThree_row_le_padded 546 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 546 546 5 ≤ 59991077115 + (41671869454 + (130705483 + (0 + (8455047067 + (0))))) := by
    exact gridThreePadded_le_step 546 546 4 59991077115 (41671869454 + (130705483 + (0 + (8455047067 + (0))))) (le_of_eq gridThree_slice_0170) (gridThreePadded_le_step 546 802 3 41671869454 (130705483 + (0 + (8455047067 + (0)))) (le_of_eq gridThree_slice_0171) (gridThreePadded_le_step 546 1058 2 130705483 (0 + (8455047067 + (0))) (le_of_eq gridThree_slice_0172) (gridThreePadded_le_step 546 1314 1 0 (8455047067 + (0)) (le_of_eq gridThree_slice_0173) (gridThreePadded_le_step 546 1570 0 8455047067 (0) (le_of_eq gridThree_slice_0174) (gridThreePadded_le_zero 546 1826)))))
  have hvalues : 59991077115 + (41671869454 + (130705483 + (0 + (8455047067 + (0))))) = 110248699119 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0547 : gridKernelSum 4096 1 [547] ≤ 110052772549 := by
  have hh := gridThree_row_le_padded 547 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 547 547 5 ≤ 59832348349 + (41407609853 + (130571498 + (0 + (8682242849 + (0))))) := by
    exact gridThreePadded_le_step 547 547 4 59832348349 (41407609853 + (130571498 + (0 + (8682242849 + (0))))) (le_of_eq gridThree_slice_0175) (gridThreePadded_le_step 547 803 3 41407609853 (130571498 + (0 + (8682242849 + (0)))) (le_of_eq gridThree_slice_0176) (gridThreePadded_le_step 547 1059 2 130571498 (0 + (8682242849 + (0))) (le_of_eq gridThree_slice_0177) (gridThreePadded_le_step 547 1315 1 0 (8682242849 + (0)) (le_of_eq gridThree_slice_0178) (gridThreePadded_le_step 547 1571 0 8682242849 (0) (le_of_eq gridThree_slice_0179) (gridThreePadded_le_zero 547 1827)))))
  have hvalues : 59832348349 + (41407609853 + (130571498 + (0 + (8682242849 + (0))))) = 110052772549 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0548 : gridKernelSum 4096 1 [548] ≤ 109858086682 := by
  have hh := gridThree_row_le_padded 548 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 548 548 5 ≤ 59674408177 + (41144357276 + (130438170 + (0 + (8908883059 + (0))))) := by
    exact gridThreePadded_le_step 548 548 4 59674408177 (41144357276 + (130438170 + (0 + (8908883059 + (0))))) (le_of_eq gridThree_slice_0180) (gridThreePadded_le_step 548 804 3 41144357276 (130438170 + (0 + (8908883059 + (0)))) (le_of_eq gridThree_slice_0181) (gridThreePadded_le_step 548 1060 2 130438170 (0 + (8908883059 + (0))) (le_of_eq gridThree_slice_0182) (gridThreePadded_le_step 548 1316 1 0 (8908883059 + (0)) (le_of_eq gridThree_slice_0183) (gridThreePadded_le_step 548 1572 0 8908883059 (0) (le_of_eq gridThree_slice_0184) (gridThreePadded_le_zero 548 1828)))))
  have hvalues : 59674408177 + (41144357276 + (130438170 + (0 + (8908883059 + (0))))) = 109858086682 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0549 : gridKernelSum 4096 1 [549] ≤ 109664633753 := by
  have hh := gridThree_row_le_padded 549 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 549 549 5 ≤ 59517251487 + (40882105661 + (130305497 + (0 + (9134971108 + (0))))) := by
    exact gridThreePadded_le_step 549 549 4 59517251487 (40882105661 + (130305497 + (0 + (9134971108 + (0))))) (le_of_eq gridThree_slice_0185) (gridThreePadded_le_step 549 805 3 40882105661 (130305497 + (0 + (9134971108 + (0)))) (le_of_eq gridThree_slice_0186) (gridThreePadded_le_step 549 1061 2 130305497 (0 + (9134971108 + (0))) (le_of_eq gridThree_slice_0187) (gridThreePadded_le_step 549 1317 1 0 (9134971108 + (0)) (le_of_eq gridThree_slice_0188) (gridThreePadded_le_step 549 1573 0 9134971108 (0) (le_of_eq gridThree_slice_0189) (gridThreePadded_le_zero 549 1829)))))
  have hvalues : 59517251487 + (40882105661 + (130305497 + (0 + (9134971108 + (0))))) = 109664633753 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0550 : gridKernelSum 4096 1 [550] ≤ 109472406066 := by
  have hh := gridThree_row_le_padded 550 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 550 550 5 ≤ 59360873168 + (40620849022 + (130173473 + (0 + (9360510403 + (0))))) := by
    exact gridThreePadded_le_step 550 550 4 59360873168 (40620849022 + (130173473 + (0 + (9360510403 + (0))))) (le_of_eq gridThree_slice_0190) (gridThreePadded_le_step 550 806 3 40620849022 (130173473 + (0 + (9360510403 + (0)))) (le_of_eq gridThree_slice_0191) (gridThreePadded_le_step 550 1062 2 130173473 (0 + (9360510403 + (0))) (le_of_eq gridThree_slice_0192) (gridThreePadded_le_step 550 1318 1 0 (9360510403 + (0)) (le_of_eq gridThree_slice_0193) (gridThreePadded_le_step 550 1574 0 9360510403 (0) (le_of_eq gridThree_slice_0194) (gridThreePadded_le_zero 550 1830)))))
  have hvalues : 59360873168 + (40620849022 + (130173473 + (0 + (9360510403 + (0))))) = 109472406066 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0551 : gridKernelSum 4096 1 [551] ≤ 109281395943 := by
  have hh := gridThree_row_le_padded 551 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 551 551 5 ≤ 59205268079 + (40360581442 + (130042099 + (0 + (9585504323 + (0))))) := by
    exact gridThreePadded_le_step 551 551 4 59205268079 (40360581442 + (130042099 + (0 + (9585504323 + (0))))) (le_of_eq gridThree_slice_0195) (gridThreePadded_le_step 551 807 3 40360581442 (130042099 + (0 + (9585504323 + (0)))) (le_of_eq gridThree_slice_0196) (gridThreePadded_le_step 551 1063 2 130042099 (0 + (9585504323 + (0))) (le_of_eq gridThree_slice_0197) (gridThreePadded_le_step 551 1319 1 0 (9585504323 + (0)) (le_of_eq gridThree_slice_0198) (gridThreePadded_le_step 551 1575 0 9585504323 (0) (le_of_eq gridThree_slice_0199) (gridThreePadded_le_zero 551 1831)))))
  have hvalues : 59205268079 + (40360581442 + (130042099 + (0 + (9585504323 + (0))))) = 109281395943 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0552 : gridKernelSum 4096 1 [552] ≤ 109091595828 := by
  have hh := gridThree_row_le_padded 552 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 552 552 5 ≤ 59050431260 + (40101296998 + (129911368 + (0 + (9809956202 + (0))))) := by
    exact gridThreePadded_le_step 552 552 4 59050431260 (40101296998 + (129911368 + (0 + (9809956202 + (0))))) (le_of_eq gridThree_slice_0200) (gridThreePadded_le_step 552 808 3 40101296998 (129911368 + (0 + (9809956202 + (0)))) (le_of_eq gridThree_slice_0201) (gridThreePadded_le_step 552 1064 2 129911368 (0 + (9809956202 + (0))) (le_of_eq gridThree_slice_0202) (gridThreePadded_le_step 552 1320 1 0 (9809956202 + (0)) (le_of_eq gridThree_slice_0203) (gridThreePadded_le_step 552 1576 0 9809956202 (0) (le_of_eq gridThree_slice_0204) (gridThreePadded_le_zero 552 1832)))))
  have hvalues : 59050431260 + (40101296998 + (129911368 + (0 + (9809956202 + (0))))) = 109091595828 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0553 : gridKernelSum 4096 1 [553] ≤ 108902998161 := by
  have hh := gridThree_row_le_padded 553 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 553 553 5 ≤ 58896357700 + (39842989809 + (129781278 + (0 + (10033869374 + (0))))) := by
    exact gridThreePadded_le_step 553 553 4 58896357700 (39842989809 + (129781278 + (0 + (10033869374 + (0))))) (le_of_eq gridThree_slice_0205) (gridThreePadded_le_step 553 809 3 39842989809 (129781278 + (0 + (10033869374 + (0)))) (le_of_eq gridThree_slice_0206) (gridThreePadded_le_step 553 1065 2 129781278 (0 + (10033869374 + (0))) (le_of_eq gridThree_slice_0207) (gridThreePadded_le_step 553 1321 1 0 (10033869374 + (0)) (le_of_eq gridThree_slice_0208) (gridThreePadded_le_step 553 1577 0 10033869374 (0) (le_of_eq gridThree_slice_0209) (gridThreePadded_le_zero 553 1833)))))
  have hvalues : 58896357700 + (39842989809 + (129781278 + (0 + (10033869374 + (0))))) = 108902998161 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0554 : gridKernelSum 4096 1 [554] ≤ 108715595550 := by
  have hh := gridThree_row_le_padded 554 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 554 554 5 ≤ 58743042456 + (39585654123 + (129651827 + (0 + (10257247144 + (0))))) := by
    exact gridThreePadded_le_step 554 554 4 58743042456 (39585654123 + (129651827 + (0 + (10257247144 + (0))))) (le_of_eq gridThree_slice_0210) (gridThreePadded_le_step 554 810 3 39585654123 (129651827 + (0 + (10257247144 + (0)))) (le_of_eq gridThree_slice_0211) (gridThreePadded_le_step 554 1066 2 129651827 (0 + (10257247144 + (0))) (le_of_eq gridThree_slice_0212) (gridThreePadded_le_step 554 1322 1 0 (10257247144 + (0)) (le_of_eq gridThree_slice_0213) (gridThreePadded_le_step 554 1578 0 10257247144 (0) (le_of_eq gridThree_slice_0214) (gridThreePadded_le_zero 554 1834)))))
  have hvalues : 58743042456 + (39585654123 + (129651827 + (0 + (10257247144 + (0))))) = 108715595550 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0555 : gridKernelSum 4096 1 [555] ≤ 108529380561 := by
  have hh := gridThree_row_le_padded 555 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 555 555 5 ≤ 58590480624 + (39329284140 + (129523011 + (0 + (10480092786 + (0))))) := by
    exact gridThreePadded_le_step 555 555 4 58590480624 (39329284140 + (129523011 + (0 + (10480092786 + (0))))) (le_of_eq gridThree_slice_0215) (gridThreePadded_le_step 555 811 3 39329284140 (129523011 + (0 + (10480092786 + (0)))) (le_of_eq gridThree_slice_0216) (gridThreePadded_le_step 555 1067 2 129523011 (0 + (10480092786 + (0))) (le_of_eq gridThree_slice_0217) (gridThreePadded_le_step 555 1323 1 0 (10480092786 + (0)) (le_of_eq gridThree_slice_0218) (gridThreePadded_le_step 555 1579 0 10480092786 (0) (le_of_eq gridThree_slice_0219) (gridThreePadded_le_zero 555 1835)))))
  have hvalues : 58590480624 + (39329284140 + (129523011 + (0 + (10480092786 + (0))))) = 108529380561 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0556 : gridKernelSum 4096 1 [556] ≤ 108344345834 := by
  have hh := gridThree_row_le_padded 556 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 556 556 5 ≤ 58438667336 + (39073874112 + (129394829 + (0 + (10702409557 + (0))))) := by
    exact gridThreePadded_le_step 556 556 4 58438667336 (39073874112 + (129394829 + (0 + (10702409557 + (0))))) (le_of_eq gridThree_slice_0220) (gridThreePadded_le_step 556 812 3 39073874112 (129394829 + (0 + (10702409557 + (0)))) (le_of_eq gridThree_slice_0221) (gridThreePadded_le_step 556 1068 2 129394829 (0 + (10702409557 + (0))) (le_of_eq gridThree_slice_0222) (gridThreePadded_le_step 556 1324 1 0 (10702409557 + (0)) (le_of_eq gridThree_slice_0223) (gridThreePadded_le_step 556 1580 0 10702409557 (0) (le_of_eq gridThree_slice_0224) (gridThreePadded_le_zero 556 1836)))))
  have hvalues : 58438667336 + (39073874112 + (129394829 + (0 + (10702409557 + (0))))) = 108344345834 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0557 : gridKernelSum 4096 1 [557] ≤ 108160484093 := by
  have hh := gridThree_row_le_padded 557 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 557 557 5 ≤ 58287597735 + (38819418396 + (129267274 + (0 + (10924200688 + (0))))) := by
    exact gridThreePadded_le_step 557 557 4 58287597735 (38819418396 + (129267274 + (0 + (10924200688 + (0))))) (le_of_eq gridThree_slice_0225) (gridThreePadded_le_step 557 813 3 38819418396 (129267274 + (0 + (10924200688 + (0)))) (le_of_eq gridThree_slice_0226) (gridThreePadded_le_step 557 1069 2 129267274 (0 + (10924200688 + (0))) (le_of_eq gridThree_slice_0227) (gridThreePadded_le_step 557 1325 1 0 (10924200688 + (0)) (le_of_eq gridThree_slice_0228) (gridThreePadded_le_step 557 1581 0 10924200688 (0) (le_of_eq gridThree_slice_0229) (gridThreePadded_le_zero 557 1837)))))
  have hvalues : 58287597735 + (38819418396 + (129267274 + (0 + (10924200688 + (0))))) = 108160484093 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0558 : gridKernelSum 4096 1 [558] ≤ 107977788124 := by
  have hh := gridThree_row_le_padded 558 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 558 558 5 ≤ 58137267090 + (38565911292 + (129140347 + (0 + (11145469395 + (0))))) := by
    exact gridThreePadded_le_step 558 558 4 58137267090 (38565911292 + (129140347 + (0 + (11145469395 + (0))))) (le_of_eq gridThree_slice_0230) (gridThreePadded_le_step 558 814 3 38565911292 (129140347 + (0 + (11145469395 + (0)))) (le_of_eq gridThree_slice_0231) (gridThreePadded_le_step 558 1070 2 129140347 (0 + (11145469395 + (0))) (le_of_eq gridThree_slice_0232) (gridThreePadded_le_step 558 1326 1 0 (11145469395 + (0)) (le_of_eq gridThree_slice_0233) (gridThreePadded_le_step 558 1582 0 11145469395 (0) (le_of_eq gridThree_slice_0234) (gridThreePadded_le_zero 558 1838)))))
  have hvalues : 58137267090 + (38565911292 + (129140347 + (0 + (11145469395 + (0))))) = 107977788124 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0559 : gridKernelSum 4096 1 [559] ≤ 107796250754 := by
  have hh := gridThree_row_le_padded 559 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 559 559 5 ≤ 57987670593 + (38313347251 + (129014043 + (0 + (11366218867 + (0))))) := by
    exact gridThreePadded_le_step 559 559 4 57987670593 (38313347251 + (129014043 + (0 + (11366218867 + (0))))) (le_of_eq gridThree_slice_0235) (gridThreePadded_le_step 559 815 3 38313347251 (129014043 + (0 + (11366218867 + (0)))) (le_of_eq gridThree_slice_0236) (gridThreePadded_le_step 559 1071 2 129014043 (0 + (11366218867 + (0))) (le_of_eq gridThree_slice_0237) (gridThreePadded_le_step 559 1327 1 0 (11366218867 + (0)) (le_of_eq gridThree_slice_0238) (gridThreePadded_le_step 559 1583 0 11366218867 (0) (le_of_eq gridThree_slice_0239) (gridThreePadded_le_zero 559 1839)))))
  have hvalues : 57987670593 + (38313347251 + (129014043 + (0 + (11366218867 + (0))))) = 107796250754 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0560 : gridKernelSum 4096 1 [560] ≤ 107615864952 := by
  have hh := gridThree_row_le_padded 560 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 560 560 5 ≤ 57838803628 + (38061720702 + (128888359 + (0 + (11586452263 + (0))))) := by
    exact gridThreePadded_le_step 560 560 4 57838803628 (38061720702 + (128888359 + (0 + (11586452263 + (0))))) (le_of_eq gridThree_slice_0240) (gridThreePadded_le_step 560 816 3 38061720702 (128888359 + (0 + (11586452263 + (0)))) (le_of_eq gridThree_slice_0241) (gridThreePadded_le_step 560 1072 2 128888359 (0 + (11586452263 + (0))) (le_of_eq gridThree_slice_0242) (gridThreePadded_le_step 560 1328 1 0 (11586452263 + (0)) (le_of_eq gridThree_slice_0243) (gridThreePadded_le_step 560 1584 0 11586452263 (0) (le_of_eq gridThree_slice_0244) (gridThreePadded_le_zero 560 1840)))))
  have hvalues : 57838803628 + (38061720702 + (128888359 + (0 + (11586452263 + (0))))) = 107615864952 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0561 : gridKernelSum 4096 1 [561] ≤ 107436623548 := by
  have hh := gridThree_row_le_padded 561 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 561 561 5 ≤ 57690661428 + (37811026090 + (128763293 + (0 + (11806172737 + (0))))) := by
    exact gridThreePadded_le_step 561 561 4 57690661428 (37811026090 + (128763293 + (0 + (11806172737 + (0))))) (le_of_eq gridThree_slice_0245) (gridThreePadded_le_step 561 817 3 37811026090 (128763293 + (0 + (11806172737 + (0)))) (le_of_eq gridThree_slice_0246) (gridThreePadded_le_step 561 1073 2 128763293 (0 + (11806172737 + (0))) (le_of_eq gridThree_slice_0247) (gridThreePadded_le_step 561 1329 1 0 (11806172737 + (0)) (le_of_eq gridThree_slice_0248) (gridThreePadded_le_step 561 1585 0 11806172737 (0) (le_of_eq gridThree_slice_0249) (gridThreePadded_le_zero 561 1841)))))
  have hvalues : 57690661428 + (37811026090 + (128763293 + (0 + (11806172737 + (0))))) = 107436623548 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0562 : gridKernelSum 4096 1 [562] ≤ 107258519659 := by
  have hh := gridThree_row_le_padded 562 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 562 562 5 ≤ 57543239436 + (37561257974 + (128638842 + (0 + (12025383407 + (0))))) := by
    exact gridThreePadded_le_step 562 562 4 57543239436 (37561257974 + (128638842 + (0 + (12025383407 + (0))))) (le_of_eq gridThree_slice_0250) (gridThreePadded_le_step 562 818 3 37561257974 (128638842 + (0 + (12025383407 + (0)))) (le_of_eq gridThree_slice_0251) (gridThreePadded_le_step 562 1074 2 128638842 (0 + (12025383407 + (0))) (le_of_eq gridThree_slice_0252) (gridThreePadded_le_step 562 1330 1 0 (12025383407 + (0)) (le_of_eq gridThree_slice_0253) (gridThreePadded_le_step 562 1586 0 12025383407 (0) (le_of_eq gridThree_slice_0254) (gridThreePadded_le_zero 562 1842)))))
  have hvalues : 57543239436 + (37561257974 + (128638842 + (0 + (12025383407 + (0))))) = 107258519659 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0563 : gridKernelSum 4096 1 [563] ≤ 107081546313 := by
  have hh := gridThree_row_le_padded 563 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 563 563 5 ≤ 57396533035 + (37312410893 + (128515003 + (0 + (12244087382 + (0))))) := by
    exact gridThreePadded_le_step 563 563 4 57396533035 (37312410893 + (128515003 + (0 + (12244087382 + (0))))) (le_of_eq gridThree_slice_0255) (gridThreePadded_le_step 563 819 3 37312410893 (128515003 + (0 + (12244087382 + (0)))) (le_of_eq gridThree_slice_0256) (gridThreePadded_le_step 563 1075 2 128515003 (0 + (12244087382 + (0))) (le_of_eq gridThree_slice_0257) (gridThreePadded_le_step 563 1331 1 0 (12244087382 + (0)) (le_of_eq gridThree_slice_0258) (gridThreePadded_le_step 563 1587 0 12244087382 (0) (le_of_eq gridThree_slice_0259) (gridThreePadded_le_zero 563 1843)))))
  have hvalues : 57396533035 + (37312410893 + (128515003 + (0 + (12244087382 + (0))))) = 107081546313 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0564 : gridKernelSum 4096 1 [564] ≤ 106905696641 := by
  have hh := gridThree_row_le_padded 564 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 564 564 5 ≤ 57250537668 + (37064479471 + (128391772 + (0 + (12462287730 + (0))))) := by
    exact gridThreePadded_le_step 564 564 4 57250537668 (37064479471 + (128391772 + (0 + (12462287730 + (0))))) (le_of_eq gridThree_slice_0260) (gridThreePadded_le_step 564 820 3 37064479471 (128391772 + (0 + (12462287730 + (0)))) (le_of_eq gridThree_slice_0261) (gridThreePadded_le_step 564 1076 2 128391772 (0 + (12462287730 + (0))) (le_of_eq gridThree_slice_0262) (gridThreePadded_le_step 564 1332 1 0 (12462287730 + (0)) (le_of_eq gridThree_slice_0263) (gridThreePadded_le_step 564 1588 0 12462287730 (0) (le_of_eq gridThree_slice_0264) (gridThreePadded_le_zero 564 1844)))))
  have hvalues : 57250537668 + (37064479471 + (128391772 + (0 + (12462287730 + (0))))) = 106905696641 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0565 : gridKernelSum 4096 1 [565] ≤ 106730963790 := by
  have hh := gridThree_row_le_padded 565 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 565 565 5 ≤ 57105248814 + (36817458309 + (128269148 + (0 + (12679987519 + (0))))) := by
    exact gridThreePadded_le_step 565 565 4 57105248814 (36817458309 + (128269148 + (0 + (12679987519 + (0))))) (le_of_eq gridThree_slice_0265) (gridThreePadded_le_step 565 821 3 36817458309 (128269148 + (0 + (12679987519 + (0)))) (le_of_eq gridThree_slice_0266) (gridThreePadded_le_step 565 1077 2 128269148 (0 + (12679987519 + (0))) (le_of_eq gridThree_slice_0267) (gridThreePadded_le_step 565 1333 1 0 (12679987519 + (0)) (le_of_eq gridThree_slice_0268) (gridThreePadded_le_step 565 1589 0 12679987519 (0) (le_of_eq gridThree_slice_0269) (gridThreePadded_le_zero 565 1845)))))
  have hvalues : 57105248814 + (36817458309 + (128269148 + (0 + (12679987519 + (0))))) = 106730963790 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0566 : gridKernelSum 4096 1 [566] ≤ 106557340981 := by
  have hh := gridThree_row_le_padded 566 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 566 566 5 ≤ 56960661973 + (36571342096 + (128147128 + (0 + (12897189784 + (0))))) := by
    exact gridThreePadded_le_step 566 566 4 56960661973 (36571342096 + (128147128 + (0 + (12897189784 + (0))))) (le_of_eq gridThree_slice_0270) (gridThreePadded_le_step 566 822 3 36571342096 (128147128 + (0 + (12897189784 + (0)))) (le_of_eq gridThree_slice_0271) (gridThreePadded_le_step 566 1078 2 128147128 (0 + (12897189784 + (0))) (le_of_eq gridThree_slice_0272) (gridThreePadded_le_step 566 1334 1 0 (12897189784 + (0)) (le_of_eq gridThree_slice_0273) (gridThreePadded_le_step 566 1590 0 12897189784 (0) (le_of_eq gridThree_slice_0274) (gridThreePadded_le_zero 566 1846)))))
  have hvalues : 56960661973 + (36571342096 + (128147128 + (0 + (12897189784 + (0))))) = 106557340981 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0567 : gridKernelSum 4096 1 [567] ≤ 106384821585 := by
  have hh := gridThree_row_le_padded 567 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 567 567 5 ≤ 56816772772 + (36326125549 + (128025708 + (0 + (13113897556 + (0))))) := by
    exact gridThreePadded_le_step 567 567 4 56816772772 (36326125549 + (128025708 + (0 + (13113897556 + (0))))) (le_of_eq gridThree_slice_0275) (gridThreePadded_le_step 567 823 3 36326125549 (128025708 + (0 + (13113897556 + (0)))) (le_of_eq gridThree_slice_0276) (gridThreePadded_le_step 567 1079 2 128025708 (0 + (13113897556 + (0))) (le_of_eq gridThree_slice_0277) (gridThreePadded_le_step 567 1335 1 0 (13113897556 + (0)) (le_of_eq gridThree_slice_0278) (gridThreePadded_le_step 567 1591 0 13113897556 (0) (le_of_eq gridThree_slice_0279) (gridThreePadded_le_zero 567 1847)))))
  have hvalues : 56816772772 + (36326125549 + (128025708 + (0 + (13113897556 + (0))))) = 106384821585 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0568 : gridKernelSum 4096 1 [568] ≤ 106213398817 := by
  have hh := gridThree_row_le_padded 568 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 568 568 5 ≤ 56673576728 + (36081803399 + (127904885 + (0 + (13330113805 + (0))))) := by
    exact gridThreePadded_le_step 568 568 4 56673576728 (36081803399 + (127904885 + (0 + (13330113805 + (0))))) (le_of_eq gridThree_slice_0280) (gridThreePadded_le_step 568 824 3 36081803399 (127904885 + (0 + (13330113805 + (0)))) (le_of_eq gridThree_slice_0281) (gridThreePadded_le_step 568 1080 2 127904885 (0 + (13330113805 + (0))) (le_of_eq gridThree_slice_0282) (gridThreePadded_le_step 568 1336 1 0 (13330113805 + (0)) (le_of_eq gridThree_slice_0283) (gridThreePadded_le_step 568 1592 0 13330113805 (0) (le_of_eq gridThree_slice_0284) (gridThreePadded_le_zero 568 1848)))))
  have hvalues : 56673576728 + (36081803399 + (127904885 + (0 + (13330113805 + (0))))) = 106213398817 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0569 : gridKernelSum 4096 1 [569] ≤ 106043066211 := by
  have hh := gridThree_row_le_padded 569 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 569 569 5 ≤ 56531069513 + (35838370506 + (127784659 + (0 + (13545841533 + (0))))) := by
    exact gridThreePadded_le_step 569 569 4 56531069513 (35838370506 + (127784659 + (0 + (13545841533 + (0))))) (le_of_eq gridThree_slice_0285) (gridThreePadded_le_step 569 825 3 35838370506 (127784659 + (0 + (13545841533 + (0)))) (le_of_eq gridThree_slice_0286) (gridThreePadded_le_step 569 1081 2 127784659 (0 + (13545841533 + (0))) (le_of_eq gridThree_slice_0287) (gridThreePadded_le_step 569 1337 1 0 (13545841533 + (0)) (le_of_eq gridThree_slice_0288) (gridThreePadded_le_step 569 1593 0 13545841533 (0) (le_of_eq gridThree_slice_0289) (gridThreePadded_le_zero 569 1849)))))
  have hvalues : 56531069513 + (35838370506 + (127784659 + (0 + (13545841533 + (0))))) = 106043066211 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0570 : gridKernelSum 4096 1 [570] ≤ 105873817083 := by
  have hh := gridThree_row_le_padded 570 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 570 570 5 ≤ 56389246767 + (35595821615 + (127665024 + (0 + (13761083677 + (0))))) := by
    exact gridThreePadded_le_step 570 570 4 56389246767 (35595821615 + (127665024 + (0 + (13761083677 + (0))))) (le_of_eq gridThree_slice_0290) (gridThreePadded_le_step 570 826 3 35595821615 (127665024 + (0 + (13761083677 + (0)))) (le_of_eq gridThree_slice_0291) (gridThreePadded_le_step 570 1082 2 127665024 (0 + (13761083677 + (0))) (le_of_eq gridThree_slice_0292) (gridThreePadded_le_step 570 1338 1 0 (13761083677 + (0)) (le_of_eq gridThree_slice_0293) (gridThreePadded_le_step 570 1594 0 13761083677 (0) (le_of_eq gridThree_slice_0294) (gridThreePadded_le_zero 570 1850)))))
  have hvalues : 56389246767 + (35595821615 + (127665024 + (0 + (13761083677 + (0))))) = 105873817083 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0571 : gridKernelSum 4096 1 [571] ≤ 105705645002 := by
  have hh := gridThree_row_le_padded 571 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 571 571 5 ≤ 56248104183 + (35354151653 + (127545979 + (0 + (13975843187 + (0))))) := by
    exact gridThreePadded_le_step 571 571 4 56248104183 (35354151653 + (127545979 + (0 + (13975843187 + (0))))) (le_of_eq gridThree_slice_0295) (gridThreePadded_le_step 571 827 3 35354151653 (127545979 + (0 + (13975843187 + (0)))) (le_of_eq gridThree_slice_0296) (gridThreePadded_le_step 571 1083 2 127545979 (0 + (13975843187 + (0))) (le_of_eq gridThree_slice_0297) (gridThreePadded_le_step 571 1339 1 0 (13975843187 + (0)) (le_of_eq gridThree_slice_0298) (gridThreePadded_le_step 571 1595 0 13975843187 (0) (le_of_eq gridThree_slice_0299) (gridThreePadded_le_zero 571 1851)))))
  have hvalues : 56248104183 + (35354151653 + (127545979 + (0 + (13975843187 + (0))))) = 105705645002 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0572 : gridKernelSum 4096 1 [572] ≤ 105538543501 := by
  have hh := gridThree_row_le_padded 572 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 572 572 5 ≤ 56107637535 + (35113355458 + (127427521 + (0 + (14190122987 + (0))))) := by
    exact gridThreePadded_le_step 572 572 4 56107637535 (35113355458 + (127427521 + (0 + (14190122987 + (0))))) (le_of_eq gridThree_slice_0300) (gridThreePadded_le_step 572 828 3 35113355458 (127427521 + (0 + (14190122987 + (0)))) (le_of_eq gridThree_slice_0301) (gridThreePadded_le_step 572 1084 2 127427521 (0 + (14190122987 + (0))) (le_of_eq gridThree_slice_0302) (gridThreePadded_le_step 572 1340 1 0 (14190122987 + (0)) (le_of_eq gridThree_slice_0303) (gridThreePadded_le_step 572 1596 0 14190122987 (0) (le_of_eq gridThree_slice_0304) (gridThreePadded_le_zero 572 1852)))))
  have hvalues : 56107637535 + (35113355458 + (127427521 + (0 + (14190122987 + (0))))) = 105538543501 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0573 : gridKernelSum 4096 1 [573] ≤ 105372506198 := by
  have hh := gridThree_row_le_padded 573 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 573 573 5 ≤ 55967842550 + (34873428047 + (127309648 + (0 + (14403925953 + (0))))) := by
    exact gridThreePadded_le_step 573 573 4 55967842550 (34873428047 + (127309648 + (0 + (14403925953 + (0))))) (le_of_eq gridThree_slice_0305) (gridThreePadded_le_step 573 829 3 34873428047 (127309648 + (0 + (14403925953 + (0)))) (le_of_eq gridThree_slice_0306) (gridThreePadded_le_step 573 1085 2 127309648 (0 + (14403925953 + (0))) (le_of_eq gridThree_slice_0307) (gridThreePadded_le_step 573 1341 1 0 (14403925953 + (0)) (le_of_eq gridThree_slice_0308) (gridThreePadded_le_step 573 1597 0 14403925953 (0) (le_of_eq gridThree_slice_0309) (gridThreePadded_le_zero 573 1853)))))
  have hvalues : 55967842550 + (34873428047 + (127309648 + (0 + (14403925953 + (0))))) = 105372506198 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0574 : gridKernelSum 4096 1 [574] ≤ 105207526701 := by
  have hh := gridThree_row_le_padded 574 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 574 574 5 ≤ 55828715030 + (34634364333 + (127192356 + (0 + (14617254982 + (0))))) := by
    exact gridThreePadded_le_step 574 574 4 55828715030 (34634364333 + (127192356 + (0 + (14617254982 + (0))))) (le_of_eq gridThree_slice_0310) (gridThreePadded_le_step 574 830 3 34634364333 (127192356 + (0 + (14617254982 + (0)))) (le_of_eq gridThree_slice_0311) (gridThreePadded_le_step 574 1086 2 127192356 (0 + (14617254982 + (0))) (le_of_eq gridThree_slice_0312) (gridThreePadded_le_step 574 1342 1 0 (14617254982 + (0)) (le_of_eq gridThree_slice_0313) (gridThreePadded_le_step 574 1598 0 14617254982 (0) (le_of_eq gridThree_slice_0314) (gridThreePadded_le_zero 574 1854)))))
  have hvalues : 55828715030 + (34634364333 + (127192356 + (0 + (14617254982 + (0))))) = 105207526701 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0575 : gridKernelSum 4096 1 [575] ≤ 105043598707 := by
  have hh := gridThree_row_le_padded 575 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 575 575 5 ≤ 55690250827 + (34396159316 + (127075644 + (0 + (14830112920 + (0))))) := by
    exact gridThreePadded_le_step 575 575 4 55690250827 (34396159316 + (127075644 + (0 + (14830112920 + (0))))) (le_of_eq gridThree_slice_0315) (gridThreePadded_le_step 575 831 3 34396159316 (127075644 + (0 + (14830112920 + (0)))) (le_of_eq gridThree_slice_0316) (gridThreePadded_le_step 575 1087 2 127075644 (0 + (14830112920 + (0))) (le_of_eq gridThree_slice_0317) (gridThreePadded_le_step 575 1343 1 0 (14830112920 + (0)) (le_of_eq gridThree_slice_0318) (gridThreePadded_le_step 575 1599 0 14830112920 (0) (le_of_eq gridThree_slice_0319) (gridThreePadded_le_zero 575 1855)))))
  have hvalues : 55690250827 + (34396159316 + (127075644 + (0 + (14830112920 + (0))))) = 105043598707 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0576 : gridKernelSum 4096 1 [576] ≤ 104880716079 := by
  have hh := gridThree_row_le_padded 576 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 576 576 5 ≤ 55552445834 + (34158808131 + (126959508 + (0 + (15042502606 + (0))))) := by
    exact gridThreePadded_le_step 576 576 4 55552445834 (34158808131 + (126959508 + (0 + (15042502606 + (0))))) (le_of_eq gridThree_slice_0320) (gridThreePadded_le_step 576 832 3 34158808131 (126959508 + (0 + (15042502606 + (0)))) (le_of_eq gridThree_slice_0321) (gridThreePadded_le_step 576 1088 2 126959508 (0 + (15042502606 + (0))) (le_of_eq gridThree_slice_0322) (gridThreePadded_le_step 576 1344 1 0 (15042502606 + (0)) (le_of_eq gridThree_slice_0323) (gridThreePadded_le_step 576 1600 0 15042502606 (0) (le_of_eq gridThree_slice_0324) (gridThreePadded_le_zero 576 1856)))))
  have hvalues : 55552445834 + (34158808131 + (126959508 + (0 + (15042502606 + (0))))) = 104880716079 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0577 : gridKernelSum 4096 1 [577] ≤ 104718872468 := by
  have hh := gridThree_row_le_padded 577 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 577 577 5 ≤ 55415295900 + (33922305748 + (126843947 + (0 + (15254426873 + (0))))) := by
    exact gridThreePadded_le_step 577 577 4 55415295900 (33922305748 + (126843947 + (0 + (15254426873 + (0))))) (le_of_eq gridThree_slice_0325) (gridThreePadded_le_step 577 833 3 33922305748 (126843947 + (0 + (15254426873 + (0)))) (le_of_eq gridThree_slice_0326) (gridThreePadded_le_step 577 1089 2 126843947 (0 + (15254426873 + (0))) (le_of_eq gridThree_slice_0327) (gridThreePadded_le_step 577 1345 1 0 (15254426873 + (0)) (le_of_eq gridThree_slice_0328) (gridThreePadded_le_step 577 1601 0 15254426873 (0) (le_of_eq gridThree_slice_0329) (gridThreePadded_le_zero 577 1857)))))
  have hvalues : 55415295900 + (33922305748 + (126843947 + (0 + (15254426873 + (0))))) = 104718872468 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0578 : gridKernelSum 4096 1 [578] ≤ 104558061808 := by
  have hh := gridThree_row_le_padded 578 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 578 578 5 ≤ 55278796994 + (33686647358 + (126728956 + (0 + (15465888500 + (0))))) := by
    exact gridThreePadded_le_step 578 578 4 55278796994 (33686647358 + (126728956 + (0 + (15465888500 + (0))))) (le_of_eq gridThree_slice_0330) (gridThreePadded_le_step 578 834 3 33686647358 (126728956 + (0 + (15465888500 + (0)))) (le_of_eq gridThree_slice_0331) (gridThreePadded_le_step 578 1090 2 126728956 (0 + (15465888500 + (0))) (le_of_eq gridThree_slice_0332) (gridThreePadded_le_step 578 1346 1 0 (15465888500 + (0)) (le_of_eq gridThree_slice_0333) (gridThreePadded_le_step 578 1602 0 15465888500 (0) (le_of_eq gridThree_slice_0334) (gridThreePadded_le_zero 578 1858)))))
  have hvalues : 55278796994 + (33686647358 + (126728956 + (0 + (15465888500 + (0))))) = 104558061808 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0579 : gridKernelSum 4096 1 [579] ≤ 104398278001 := by
  have hh := gridThree_row_le_padded 579 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 579 579 5 ≤ 55142945081 + (33451828086 + (126614535 + (0 + (15676890299 + (0))))) := by
    exact gridThreePadded_le_step 579 579 4 55142945081 (33451828086 + (126614535 + (0 + (15676890299 + (0))))) (le_of_eq gridThree_slice_0335) (gridThreePadded_le_step 579 835 3 33451828086 (126614535 + (0 + (15676890299 + (0)))) (le_of_eq gridThree_slice_0336) (gridThreePadded_le_step 579 1091 2 126614535 (0 + (15676890299 + (0))) (le_of_eq gridThree_slice_0337) (gridThreePadded_le_step 579 1347 1 0 (15676890299 + (0)) (le_of_eq gridThree_slice_0338) (gridThreePadded_le_step 579 1603 0 15676890299 (0) (le_of_eq gridThree_slice_0339) (gridThreePadded_le_zero 579 1859)))))
  have hvalues : 55142945081 + (33451828086 + (126614535 + (0 + (15676890299 + (0))))) = 104398278001 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0580 : gridKernelSum 4096 1 [580] ≤ 104239514930 := by
  have hh := gridThree_row_le_padded 580 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 580 580 5 ≤ 55007736123 + (33217843113 + (126500680 + (0 + (15887435014 + (0))))) := by
    exact gridThreePadded_le_step 580 580 4 55007736123 (33217843113 + (126500680 + (0 + (15887435014 + (0))))) (le_of_eq gridThree_slice_0340) (gridThreePadded_le_step 580 836 3 33217843113 (126500680 + (0 + (15887435014 + (0)))) (le_of_eq gridThree_slice_0341) (gridThreePadded_le_step 580 1092 2 126500680 (0 + (15887435014 + (0))) (le_of_eq gridThree_slice_0342) (gridThreePadded_le_step 580 1348 1 0 (15887435014 + (0)) (le_of_eq gridThree_slice_0343) (gridThreePadded_le_step 580 1604 0 15887435014 (0) (le_of_eq gridThree_slice_0344) (gridThreePadded_le_zero 580 1860)))))
  have hvalues : 55007736123 + (33217843113 + (126500680 + (0 + (15887435014 + (0))))) = 104239514930 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0581 : gridKernelSum 4096 1 [581] ≤ 104081766635 := by
  have hh := gridThree_row_le_padded 581 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 581 581 5 ≤ 54873166193 + (32984687651 + (126387389 + (0 + (16097525402 + (0))))) := by
    exact gridThreePadded_le_step 581 581 4 54873166193 (32984687651 + (126387389 + (0 + (16097525402 + (0))))) (le_of_eq gridThree_slice_0345) (gridThreePadded_le_step 581 837 3 32984687651 (126387389 + (0 + (16097525402 + (0)))) (le_of_eq gridThree_slice_0346) (gridThreePadded_le_step 581 1093 2 126387389 (0 + (16097525402 + (0))) (le_of_eq gridThree_slice_0347) (gridThreePadded_le_step 581 1349 1 0 (16097525402 + (0)) (le_of_eq gridThree_slice_0348) (gridThreePadded_le_step 581 1605 0 16097525402 (0) (le_of_eq gridThree_slice_0349) (gridThreePadded_le_zero 581 1861)))))
  have hvalues : 54873166193 + (32984687651 + (126387389 + (0 + (16097525402 + (0))))) = 104081766635 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0582 : gridKernelSum 4096 1 [582] ≤ 103925027106 := by
  have hh := gridThree_row_le_padded 582 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 582 582 5 ≤ 54739231314 + (32752356957 + (126274660 + (0 + (16307164175 + (0))))) := by
    exact gridThreePadded_le_step 582 582 4 54739231314 (32752356957 + (126274660 + (0 + (16307164175 + (0))))) (le_of_eq gridThree_slice_0350) (gridThreePadded_le_step 582 838 3 32752356957 (126274660 + (0 + (16307164175 + (0)))) (le_of_eq gridThree_slice_0351) (gridThreePadded_le_step 582 1094 2 126274660 (0 + (16307164175 + (0))) (le_of_eq gridThree_slice_0352) (gridThreePadded_le_step 582 1350 1 0 (16307164175 + (0)) (le_of_eq gridThree_slice_0353) (gridThreePadded_le_step 582 1606 0 16307164175 (0) (le_of_eq gridThree_slice_0354) (gridThreePadded_le_zero 582 1862)))))
  have hvalues : 54739231314 + (32752356957 + (126274660 + (0 + (16307164175 + (0))))) = 103925027106 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0583 : gridKernelSum 4096 1 [583] ≤ 103769290515 := by
  have hh := gridThree_row_le_padded 583 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 583 583 5 ≤ 54605927635 + (32520846333 + (126162489 + (0 + (16516354058 + (0))))) := by
    exact gridThreePadded_le_step 583 583 4 54605927635 (32520846333 + (126162489 + (0 + (16516354058 + (0))))) (le_of_eq gridThree_slice_0355) (gridThreePadded_le_step 583 839 3 32520846333 (126162489 + (0 + (16516354058 + (0)))) (le_of_eq gridThree_slice_0356) (gridThreePadded_le_step 583 1095 2 126162489 (0 + (16516354058 + (0))) (le_of_eq gridThree_slice_0357) (gridThreePadded_le_step 583 1351 1 0 (16516354058 + (0)) (le_of_eq gridThree_slice_0358) (gridThreePadded_le_step 583 1607 0 16516354058 (0) (le_of_eq gridThree_slice_0359) (gridThreePadded_le_zero 583 1863)))))
  have hvalues : 54605927635 + (32520846333 + (126162489 + (0 + (16516354058 + (0))))) = 103769290515 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0584 : gridKernelSum 4096 1 [584] ≤ 103614550933 := by
  have hh := gridThree_row_le_padded 584 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 584 584 5 ≤ 54473251246 + (32290151069 + (126050874 + (0 + (16725097744 + (0))))) := by
    exact gridThreePadded_le_step 584 584 4 54473251246 (32290151069 + (126050874 + (0 + (16725097744 + (0))))) (le_of_eq gridThree_slice_0360) (gridThreePadded_le_step 584 840 3 32290151069 (126050874 + (0 + (16725097744 + (0)))) (le_of_eq gridThree_slice_0361) (gridThreePadded_le_step 584 1096 2 126050874 (0 + (16725097744 + (0))) (le_of_eq gridThree_slice_0362) (gridThreePadded_le_step 584 1352 1 0 (16725097744 + (0)) (le_of_eq gridThree_slice_0363) (gridThreePadded_le_step 584 1608 0 16725097744 (0) (le_of_eq gridThree_slice_0364) (gridThreePadded_le_zero 584 1864)))))
  have hvalues : 54473251246 + (32290151069 + (126050874 + (0 + (16725097744 + (0))))) = 103614550933 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0585 : gridKernelSum 4096 1 [585] ≤ 103460802538 := by
  have hh := gridThree_row_le_padded 585 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 585 585 5 ≤ 54341198300 + (32060266529 + (125939814 + (0 + (16933397895 + (0))))) := by
    exact gridThreePadded_le_step 585 585 4 54341198300 (32060266529 + (125939814 + (0 + (16933397895 + (0))))) (le_of_eq gridThree_slice_0365) (gridThreePadded_le_step 585 841 3 32060266529 (125939814 + (0 + (16933397895 + (0)))) (le_of_eq gridThree_slice_0366) (gridThreePadded_le_step 585 1097 2 125939814 (0 + (16933397895 + (0))) (le_of_eq gridThree_slice_0367) (gridThreePadded_le_step 585 1353 1 0 (16933397895 + (0)) (le_of_eq gridThree_slice_0368) (gridThreePadded_le_step 585 1609 0 16933397895 (0) (le_of_eq gridThree_slice_0369) (gridThreePadded_le_zero 585 1865)))))
  have hvalues : 54341198300 + (32060266529 + (125939814 + (0 + (16933397895 + (0))))) = 103460802538 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0586 : gridKernelSum 4096 1 [586] ≤ 103308039550 := by
  have hh := gridThree_row_le_padded 586 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 586 586 5 ≤ 54209764973 + (31831188090 + (125829306 + (0 + (17141257181 + (0))))) := by
    exact gridThreePadded_le_step 586 586 4 54209764973 (31831188090 + (125829306 + (0 + (17141257181 + (0))))) (le_of_eq gridThree_slice_0370) (gridThreePadded_le_step 586 842 3 31831188090 (125829306 + (0 + (17141257181 + (0)))) (le_of_eq gridThree_slice_0371) (gridThreePadded_le_step 586 1098 2 125829306 (0 + (17141257181 + (0))) (le_of_eq gridThree_slice_0372) (gridThreePadded_le_step 586 1354 1 0 (17141257181 + (0)) (le_of_eq gridThree_slice_0373) (gridThreePadded_le_step 586 1610 0 17141257181 (0) (le_of_eq gridThree_slice_0374) (gridThreePadded_le_zero 586 1866)))))
  have hvalues : 54209764973 + (31831188090 + (125829306 + (0 + (17141257181 + (0))))) = 103308039550 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0587 : gridKernelSum 4096 1 [587] ≤ 103156256288 := by
  have hh := gridThree_row_le_padded 587 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 587 587 5 ≤ 54078947531 + (31602911178 + (125719347 + (0 + (17348678232 + (0))))) := by
    exact gridThreePadded_le_step 587 587 4 54078947531 (31602911178 + (125719347 + (0 + (17348678232 + (0))))) (le_of_eq gridThree_slice_0375) (gridThreePadded_le_step 587 843 3 31602911178 (125719347 + (0 + (17348678232 + (0)))) (le_of_eq gridThree_slice_0376) (gridThreePadded_le_step 587 1099 2 125719347 (0 + (17348678232 + (0))) (le_of_eq gridThree_slice_0377) (gridThreePadded_le_step 587 1355 1 0 (17348678232 + (0)) (le_of_eq gridThree_slice_0378) (gridThreePadded_le_step 587 1611 0 17348678232 (0) (le_of_eq gridThree_slice_0379) (gridThreePadded_le_zero 587 1867)))))
  have hvalues : 54078947531 + (31602911178 + (125719347 + (0 + (17348678232 + (0))))) = 103156256288 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0588 : gridKernelSum 4096 1 [588] ≤ 103005446988 := by
  have hh := gridThree_row_le_padded 588 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 588 588 5 ≤ 53948742148 + (31375431226 + (125609935 + (0 + (17555663679 + (0))))) := by
    exact gridThreePadded_le_step 588 588 4 53948742148 (31375431226 + (125609935 + (0 + (17555663679 + (0))))) (le_of_eq gridThree_slice_0380) (gridThreePadded_le_step 588 844 3 31375431226 (125609935 + (0 + (17555663679 + (0)))) (le_of_eq gridThree_slice_0381) (gridThreePadded_le_step 588 1100 2 125609935 (0 + (17555663679 + (0))) (le_of_eq gridThree_slice_0382) (gridThreePadded_le_step 588 1356 1 0 (17555663679 + (0)) (le_of_eq gridThree_slice_0383) (gridThreePadded_le_step 588 1612 0 17555663679 (0) (le_of_eq gridThree_slice_0384) (gridThreePadded_le_zero 588 1868)))))
  have hvalues : 53948742148 + (31375431226 + (125609935 + (0 + (17555663679 + (0))))) = 103005446988 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0589 : gridKernelSum 4096 1 [589] ≤ 102855606036 := by
  have hh := gridThree_row_le_padded 589 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 589 589 5 ≤ 53819145131 + (31148743725 + (125501067 + (0 + (17762216113 + (0))))) := by
    exact gridThreePadded_le_step 589 589 4 53819145131 (31148743725 + (125501067 + (0 + (17762216113 + (0))))) (le_of_eq gridThree_slice_0385) (gridThreePadded_le_step 589 845 3 31148743725 (125501067 + (0 + (17762216113 + (0)))) (le_of_eq gridThree_slice_0386) (gridThreePadded_le_step 589 1101 2 125501067 (0 + (17762216113 + (0))) (le_of_eq gridThree_slice_0387) (gridThreePadded_le_step 589 1357 1 0 (17762216113 + (0)) (le_of_eq gridThree_slice_0388) (gridThreePadded_le_step 589 1613 0 17762216113 (0) (le_of_eq gridThree_slice_0389) (gridThreePadded_le_zero 589 1869)))))
  have hvalues : 53819145131 + (31148743725 + (125501067 + (0 + (17762216113 + (0))))) = 102855606036 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0590 : gridKernelSum 4096 1 [590] ≤ 102706727864 := by
  have hh := gridThree_row_le_padded 590 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 590 590 5 ≤ 53690152811 + (30922844170 + (125392742 + (0 + (17968338141 + (0))))) := by
    exact gridThreePadded_le_step 590 590 4 53690152811 (30922844170 + (125392742 + (0 + (17968338141 + (0))))) (le_of_eq gridThree_slice_0390) (gridThreePadded_le_step 590 846 3 30922844170 (125392742 + (0 + (17968338141 + (0)))) (le_of_eq gridThree_slice_0391) (gridThreePadded_le_step 590 1102 2 125392742 (0 + (17968338141 + (0))) (le_of_eq gridThree_slice_0392) (gridThreePadded_le_step 590 1358 1 0 (17968338141 + (0)) (le_of_eq gridThree_slice_0393) (gridThreePadded_le_step 590 1614 0 17968338141 (0) (le_of_eq gridThree_slice_0394) (gridThreePadded_le_zero 590 1870)))))
  have hvalues : 53690152811 + (30922844170 + (125392742 + (0 + (17968338141 + (0))))) = 102706727864 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0591 : gridKernelSum 4096 1 [591] ≤ 102558806847 := by
  have hh := gridThree_row_le_padded 591 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 591 591 5 ≤ 53561761458 + (30697728109 + (125284957 + (0 + (18174032323 + (0))))) := by
    exact gridThreePadded_le_step 591 591 4 53561761458 (30697728109 + (125284957 + (0 + (18174032323 + (0))))) (le_of_eq gridThree_slice_0395) (gridThreePadded_le_step 591 847 3 30697728109 (125284957 + (0 + (18174032323 + (0)))) (le_of_eq gridThree_slice_0396) (gridThreePadded_le_step 591 1103 2 125284957 (0 + (18174032323 + (0))) (le_of_eq gridThree_slice_0397) (gridThreePadded_le_step 591 1359 1 0 (18174032323 + (0)) (le_of_eq gridThree_slice_0398) (gridThreePadded_le_step 591 1615 0 18174032323 (0) (le_of_eq gridThree_slice_0399) (gridThreePadded_le_zero 591 1871)))))
  have hvalues : 53561761458 + (30697728109 + (125284957 + (0 + (18174032323 + (0))))) = 102558806847 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0592 : gridKernelSum 4096 1 [592] ≤ 102411837516 := by
  have hh := gridThree_row_le_padded 592 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 592 592 5 ≤ 53433967479 + (30473391120 + (125177709 + (0 + (18379301208 + (0))))) := by
    exact gridThreePadded_le_step 592 592 4 53433967479 (30473391120 + (125177709 + (0 + (18379301208 + (0))))) (le_of_eq gridThree_slice_0400) (gridThreePadded_le_step 592 848 3 30473391120 (125177709 + (0 + (18379301208 + (0)))) (le_of_eq gridThree_slice_0401) (gridThreePadded_le_step 592 1104 2 125177709 (0 + (18379301208 + (0))) (le_of_eq gridThree_slice_0402) (gridThreePadded_le_step 592 1360 1 0 (18379301208 + (0)) (le_of_eq gridThree_slice_0403) (gridThreePadded_le_step 592 1616 0 18379301208 (0) (le_of_eq gridThree_slice_0404) (gridThreePadded_le_zero 592 1872)))))
  have hvalues : 53433967479 + (30473391120 + (125177709 + (0 + (18379301208 + (0))))) = 102411837516 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0593 : gridKernelSum 4096 1 [593] ≤ 102265814430 := by
  have hh := gridThree_row_le_padded 593 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 593 593 5 ≤ 53306767276 + (30249828805 + (125070997 + (0 + (18584147352 + (0))))) := by
    exact gridThreePadded_le_step 593 593 4 53306767276 (30249828805 + (125070997 + (0 + (18584147352 + (0))))) (le_of_eq gridThree_slice_0405) (gridThreePadded_le_step 593 849 3 30249828805 (125070997 + (0 + (18584147352 + (0)))) (le_of_eq gridThree_slice_0406) (gridThreePadded_le_step 593 1105 2 125070997 (0 + (18584147352 + (0))) (le_of_eq gridThree_slice_0407) (gridThreePadded_le_step 593 1361 1 0 (18584147352 + (0)) (le_of_eq gridThree_slice_0408) (gridThreePadded_le_step 593 1617 0 18584147352 (0) (le_of_eq gridThree_slice_0409) (gridThreePadded_le_zero 593 1873)))))
  have hvalues : 53306767276 + (30249828805 + (125070997 + (0 + (18584147352 + (0))))) = 102265814430 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0594 : gridKernelSum 4096 1 [594] ≤ 102120732096 := by
  have hh := gridThree_row_le_padded 594 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 594 594 5 ≤ 53180157223 + (30027036790 + (124964818 + (0 + (18788573265 + (0))))) := by
    exact gridThreePadded_le_step 594 594 4 53180157223 (30027036790 + (124964818 + (0 + (18788573265 + (0))))) (le_of_eq gridThree_slice_0410) (gridThreePadded_le_step 594 850 3 30027036790 (124964818 + (0 + (18788573265 + (0)))) (le_of_eq gridThree_slice_0411) (gridThreePadded_le_step 594 1106 2 124964818 (0 + (18788573265 + (0))) (le_of_eq gridThree_slice_0412) (gridThreePadded_le_step 594 1362 1 0 (18788573265 + (0)) (le_of_eq gridThree_slice_0413) (gridThreePadded_le_step 594 1618 0 18788573265 (0) (le_of_eq gridThree_slice_0414) (gridThreePadded_le_zero 594 1874)))))
  have hvalues : 53180157223 + (30027036790 + (124964818 + (0 + (18788573265 + (0))))) = 102120732096 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0595 : gridKernelSum 4096 1 [595] ≤ 101976585142 := by
  have hh := gridThree_row_le_padded 595 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 595 595 5 ≤ 53054133800 + (29805010718 + (124859170 + (0 + (18992581454 + (0))))) := by
    exact gridThreePadded_le_step 595 595 4 53054133800 (29805010718 + (124859170 + (0 + (18992581454 + (0))))) (le_of_eq gridThree_slice_0415) (gridThreePadded_le_step 595 851 3 29805010718 (124859170 + (0 + (18992581454 + (0)))) (le_of_eq gridThree_slice_0416) (gridThreePadded_le_step 595 1107 2 124859170 (0 + (18992581454 + (0))) (le_of_eq gridThree_slice_0417) (gridThreePadded_le_step 595 1363 1 0 (18992581454 + (0)) (le_of_eq gridThree_slice_0418) (gridThreePadded_le_step 595 1619 0 18992581454 (0) (le_of_eq gridThree_slice_0419) (gridThreePadded_le_zero 595 1875)))))
  have hvalues : 53054133800 + (29805010718 + (124859170 + (0 + (18992581454 + (0))))) = 101976585142 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0596 : gridKernelSum 4096 1 [596] ≤ 101833368223 := by
  have hh := gridThree_row_le_padded 596 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 596 596 5 ≤ 52928693439 + (29583746323 + (124754050 + (0 + (19196174411 + (0))))) := by
    exact gridThreePadded_le_step 596 596 4 52928693439 (29583746323 + (124754050 + (0 + (19196174411 + (0))))) (le_of_eq gridThree_slice_0420) (gridThreePadded_le_step 596 852 3 29583746323 (124754050 + (0 + (19196174411 + (0)))) (le_of_eq gridThree_slice_0421) (gridThreePadded_le_step 596 1108 2 124754050 (0 + (19196174411 + (0))) (le_of_eq gridThree_slice_0422) (gridThreePadded_le_step 596 1364 1 0 (19196174411 + (0)) (le_of_eq gridThree_slice_0423) (gridThreePadded_le_step 596 1620 0 19196174411 (0) (le_of_eq gridThree_slice_0424) (gridThreePadded_le_zero 596 1876)))))
  have hvalues : 52928693439 + (29583746323 + (124754050 + (0 + (19196174411 + (0))))) = 101833368223 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0597 : gridKernelSum 4096 1 [597] ≤ 101691076049 := by
  have hh := gridThree_row_le_padded 597 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 597 597 5 ≤ 52803832702 + (29363239291 + (124649456 + (0 + (19399354600 + (0))))) := by
    exact gridThreePadded_le_step 597 597 4 52803832702 (29363239291 + (124649456 + (0 + (19399354600 + (0))))) (le_of_eq gridThree_slice_0425) (gridThreePadded_le_step 597 853 3 29363239291 (124649456 + (0 + (19399354600 + (0)))) (le_of_eq gridThree_slice_0426) (gridThreePadded_le_step 597 1109 2 124649456 (0 + (19399354600 + (0))) (le_of_eq gridThree_slice_0427) (gridThreePadded_le_step 597 1365 1 0 (19399354600 + (0)) (le_of_eq gridThree_slice_0428) (gridThreePadded_le_step 597 1621 0 19399354600 (0) (le_of_eq gridThree_slice_0429) (gridThreePadded_le_zero 597 1877)))))
  have hvalues : 52803832702 + (29363239291 + (124649456 + (0 + (19399354600 + (0))))) = 101691076049 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0598 : gridKernelSum 4096 1 [598] ≤ 101549703322 := by
  have hh := gridThree_row_le_padded 598 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 598 598 5 ≤ 52679548050 + (29143485387 + (124545386 + (0 + (19602124499 + (0))))) := by
    exact gridThreePadded_le_step 598 598 4 52679548050 (29143485387 + (124545386 + (0 + (19602124499 + (0))))) (le_of_eq gridThree_slice_0430) (gridThreePadded_le_step 598 854 3 29143485387 (124545386 + (0 + (19602124499 + (0)))) (le_of_eq gridThree_slice_0431) (gridThreePadded_le_step 598 1110 2 124545386 (0 + (19602124499 + (0))) (le_of_eq gridThree_slice_0432) (gridThreePadded_le_step 598 1366 1 0 (19602124499 + (0)) (le_of_eq gridThree_slice_0433) (gridThreePadded_le_step 598 1622 0 19602124499 (0) (le_of_eq gridThree_slice_0434) (gridThreePadded_le_zero 598 1878)))))
  have hvalues : 52679548050 + (29143485387 + (124545386 + (0 + (19602124499 + (0))))) = 101549703322 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0599 : gridKernelSum 4096 1 [599] ≤ 101409244882 := by
  have hh := gridThree_row_le_padded 599 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 599 599 5 ≤ 52555836096 + (28924480414 + (124441840 + (0 + (19804486532 + (0))))) := by
    exact gridThreePadded_le_step 599 599 4 52555836096 (28924480414 + (124441840 + (0 + (19804486532 + (0))))) (le_of_eq gridThree_slice_0435) (gridThreePadded_le_step 599 855 3 28924480414 (124441840 + (0 + (19804486532 + (0)))) (le_of_eq gridThree_slice_0436) (gridThreePadded_le_step 599 1111 2 124441840 (0 + (19804486532 + (0))) (le_of_eq gridThree_slice_0437) (gridThreePadded_le_step 599 1367 1 0 (19804486532 + (0)) (le_of_eq gridThree_slice_0438) (gridThreePadded_le_step 599 1623 0 19804486532 (0) (le_of_eq gridThree_slice_0439) (gridThreePadded_le_zero 599 1879)))))
  have hvalues : 52555836096 + (28924480414 + (124441840 + (0 + (19804486532 + (0))))) = 101409244882 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0600 : gridKernelSum 4096 1 [600] ≤ 101269695452 := by
  have hh := gridThree_row_le_padded 600 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 600 600 5 ≤ 52432693377 + (28706220127 + (124338812 + (0 + (20006443136 + (0))))) := by
    exact gridThreePadded_le_step 600 600 4 52432693377 (28706220127 + (124338812 + (0 + (20006443136 + (0))))) (le_of_eq gridThree_slice_0440) (gridThreePadded_le_step 600 856 3 28706220127 (124338812 + (0 + (20006443136 + (0)))) (le_of_eq gridThree_slice_0441) (gridThreePadded_le_step 600 1112 2 124338812 (0 + (20006443136 + (0))) (le_of_eq gridThree_slice_0442) (gridThreePadded_le_step 600 1368 1 0 (20006443136 + (0)) (le_of_eq gridThree_slice_0443) (gridThreePadded_le_step 600 1624 0 20006443136 (0) (le_of_eq gridThree_slice_0444) (gridThreePadded_le_zero 600 1880)))))
  have hvalues : 52432693377 + (28706220127 + (124338812 + (0 + (20006443136 + (0))))) = 101269695452 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0601 : gridKernelSum 4096 1 [601] ≤ 101131049950 := by
  have hh := gridThree_row_le_padded 601 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 601 601 5 ≤ 52310116543 + (28488700394 + (124236302 + (0 + (20207996711 + (0))))) := by
    exact gridThreePadded_le_step 601 601 4 52310116543 (28488700394 + (124236302 + (0 + (20207996711 + (0))))) (le_of_eq gridThree_slice_0445) (gridThreePadded_le_step 601 857 3 28488700394 (124236302 + (0 + (20207996711 + (0)))) (le_of_eq gridThree_slice_0446) (gridThreePadded_le_step 601 1113 2 124236302 (0 + (20207996711 + (0))) (le_of_eq gridThree_slice_0447) (gridThreePadded_le_step 601 1369 1 0 (20207996711 + (0)) (le_of_eq gridThree_slice_0448) (gridThreePadded_le_step 601 1625 0 20207996711 (0) (le_of_eq gridThree_slice_0449) (gridThreePadded_le_zero 601 1881)))))
  have hvalues : 52310116543 + (28488700394 + (124236302 + (0 + (20207996711 + (0))))) = 101131049950 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0602 : gridKernelSum 4096 1 [602] ≤ 100993303204 := by
  have hh := gridThree_row_le_padded 602 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 602 602 5 ≤ 52188102145 + (28271917086 + (124134308 + (0 + (20409149665 + (0))))) := by
    exact gridThreePadded_le_step 602 602 4 52188102145 (28271917086 + (124134308 + (0 + (20409149665 + (0))))) (le_of_eq gridThree_slice_0450) (gridThreePadded_le_step 602 858 3 28271917086 (124134308 + (0 + (20409149665 + (0)))) (le_of_eq gridThree_slice_0451) (gridThreePadded_le_step 602 1114 2 124134308 (0 + (20409149665 + (0))) (le_of_eq gridThree_slice_0452) (gridThreePadded_le_step 602 1370 1 0 (20409149665 + (0)) (le_of_eq gridThree_slice_0453) (gridThreePadded_le_step 602 1626 0 20409149665 (0) (le_of_eq gridThree_slice_0454) (gridThreePadded_le_zero 602 1882)))))
  have hvalues : 52188102145 + (28271917086 + (124134308 + (0 + (20409149665 + (0))))) = 100993303204 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0603 : gridKernelSum 4096 1 [603] ≤ 100856450217 := by
  have hh := gridThree_row_le_padded 603 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 603 603 5 ≤ 52066646944 + (28055866074 + (124032827 + (0 + (20609904372 + (0))))) := by
    exact gridThreePadded_le_step 603 603 4 52066646944 (28055866074 + (124032827 + (0 + (20609904372 + (0))))) (le_of_eq gridThree_slice_0455) (gridThreePadded_le_step 603 859 3 28055866074 (124032827 + (0 + (20609904372 + (0)))) (le_of_eq gridThree_slice_0456) (gridThreePadded_le_step 603 1115 2 124032827 (0 + (20609904372 + (0))) (le_of_eq gridThree_slice_0457) (gridThreePadded_le_step 603 1371 1 0 (20609904372 + (0)) (le_of_eq gridThree_slice_0458) (gridThreePadded_le_step 603 1627 0 20609904372 (0) (le_of_eq gridThree_slice_0459) (gridThreePadded_le_zero 603 1883)))))
  have hvalues : 52066646944 + (28055866074 + (124032827 + (0 + (20609904372 + (0))))) = 100856450217 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0604 : gridKernelSum 4096 1 [604] ≤ 100720485932 := by
  have hh := gridThree_row_le_padded 604 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 604 604 5 ≤ 51945747561 + (27840543309 + (123931857 + (0 + (20810263205 + (0))))) := by
    exact gridThreePadded_le_step 604 604 4 51945747561 (27840543309 + (123931857 + (0 + (20810263205 + (0))))) (le_of_eq gridThree_slice_0460) (gridThreePadded_le_step 604 860 3 27840543309 (123931857 + (0 + (20810263205 + (0)))) (le_of_eq gridThree_slice_0461) (gridThreePadded_le_step 604 1116 2 123931857 (0 + (20810263205 + (0))) (le_of_eq gridThree_slice_0462) (gridThreePadded_le_step 604 1372 1 0 (20810263205 + (0)) (le_of_eq gridThree_slice_0463) (gridThreePadded_le_step 604 1628 0 20810263205 (0) (le_of_eq gridThree_slice_0464) (gridThreePadded_le_zero 604 1884)))))
  have hvalues : 51945747561 + (27840543309 + (123931857 + (0 + (20810263205 + (0))))) = 100720485932 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0605 : gridKernelSum 4096 1 [605] ≤ 100585405330 := by
  have hh := gridThree_row_le_padded 605 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 605 605 5 ≤ 51825400708 + (27625944723 + (123831397 + (0 + (21010228502 + (0))))) := by
    exact gridThreePadded_le_step 605 605 4 51825400708 (27625944723 + (123831397 + (0 + (21010228502 + (0))))) (le_of_eq gridThree_slice_0465) (gridThreePadded_le_step 605 861 3 27625944723 (123831397 + (0 + (21010228502 + (0)))) (le_of_eq gridThree_slice_0466) (gridThreePadded_le_step 605 1117 2 123831397 (0 + (21010228502 + (0))) (le_of_eq gridThree_slice_0467) (gridThreePadded_le_step 605 1373 1 0 (21010228502 + (0)) (le_of_eq gridThree_slice_0468) (gridThreePadded_le_step 605 1629 0 21010228502 (0) (le_of_eq gridThree_slice_0469) (gridThreePadded_le_zero 605 1885)))))
  have hvalues : 51825400708 + (27625944723 + (123831397 + (0 + (21010228502 + (0))))) = 100585405330 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0606 : gridKernelSum 4096 1 [606] ≤ 100451203476 := by
  have hh := gridThree_row_le_padded 606 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 606 606 5 ≤ 51705603145 + (27412066276 + (123731443 + (0 + (21209802612 + (0))))) := by
    exact gridThreePadded_le_step 606 606 4 51705603145 (27412066276 + (123731443 + (0 + (21209802612 + (0))))) (le_of_eq gridThree_slice_0470) (gridThreePadded_le_step 606 862 3 27412066276 (123731443 + (0 + (21209802612 + (0)))) (le_of_eq gridThree_slice_0471) (gridThreePadded_le_step 606 1118 2 123731443 (0 + (21209802612 + (0))) (le_of_eq gridThree_slice_0472) (gridThreePadded_le_step 606 1374 1 0 (21209802612 + (0)) (le_of_eq gridThree_slice_0473) (gridThreePadded_le_step 606 1630 0 21209802612 (0) (le_of_eq gridThree_slice_0474) (gridThreePadded_le_zero 606 1886)))))
  have hvalues : 51705603145 + (27412066276 + (123731443 + (0 + (21209802612 + (0))))) = 100451203476 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0607 : gridKernelSum 4096 1 [607] ≤ 100317875456 := by
  have hh := gridThree_row_le_padded 607 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 607 607 5 ≤ 51586351627 + (27198903986 + (123631995 + (0 + (21408987848 + (0))))) := by
    exact gridThreePadded_le_step 607 607 4 51586351627 (27198903986 + (123631995 + (0 + (21408987848 + (0))))) (le_of_eq gridThree_slice_0475) (gridThreePadded_le_step 607 863 3 27198903986 (123631995 + (0 + (21408987848 + (0)))) (le_of_eq gridThree_slice_0476) (gridThreePadded_le_step 607 1119 2 123631995 (0 + (21408987848 + (0))) (le_of_eq gridThree_slice_0477) (gridThreePadded_le_step 607 1375 1 0 (21408987848 + (0)) (le_of_eq gridThree_slice_0478) (gridThreePadded_le_step 607 1631 0 21408987848 (0) (le_of_eq gridThree_slice_0479) (gridThreePadded_le_zero 607 1887)))))
  have hvalues : 51586351627 + (27198903986 + (123631995 + (0 + (21408987848 + (0))))) = 100317875456 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0608 : gridKernelSum 4096 1 [608] ≤ 100185416394 := by
  have hh := gridThree_row_le_padded 608 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 608 608 5 ≤ 51467642929 + (26986453905 + (123533050 + (0 + (21607786510 + (0))))) := by
    exact gridThreePadded_le_step 608 608 4 51467642929 (26986453905 + (123533050 + (0 + (21607786510 + (0))))) (le_of_eq gridThree_slice_0480) (gridThreePadded_le_step 608 864 3 26986453905 (123533050 + (0 + (21607786510 + (0)))) (le_of_eq gridThree_slice_0481) (gridThreePadded_le_step 608 1120 2 123533050 (0 + (21607786510 + (0))) (le_of_eq gridThree_slice_0482) (gridThreePadded_le_step 608 1376 1 0 (21607786510 + (0)) (le_of_eq gridThree_slice_0483) (gridThreePadded_le_step 608 1632 0 21607786510 (0) (le_of_eq gridThree_slice_0484) (gridThreePadded_le_zero 608 1888)))))
  have hvalues : 51467642929 + (26986453905 + (123533050 + (0 + (21607786510 + (0))))) = 100185416394 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0609 : gridKernelSum 4096 1 [609] ≤ 100053821422 := by
  have hh := gridThree_row_le_padded 609 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 609 609 5 ≤ 51349473872 + (26774712027 + (123434605 + (0 + (21806200918 + (0))))) := by
    exact gridThreePadded_le_step 609 609 4 51349473872 (26774712027 + (123434605 + (0 + (21806200918 + (0))))) (le_of_eq gridThree_slice_0485) (gridThreePadded_le_step 609 865 3 26774712027 (123434605 + (0 + (21806200918 + (0)))) (le_of_eq gridThree_slice_0486) (gridThreePadded_le_step 609 1121 2 123434605 (0 + (21806200918 + (0))) (le_of_eq gridThree_slice_0487) (gridThreePadded_le_step 609 1377 1 0 (21806200918 + (0)) (le_of_eq gridThree_slice_0488) (gridThreePadded_le_step 609 1633 0 21806200918 (0) (le_of_eq gridThree_slice_0489) (gridThreePadded_le_zero 609 1889)))))
  have hvalues : 51349473872 + (26774712027 + (123434605 + (0 + (21806200918 + (0))))) = 100053821422 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0610 : gridKernelSum 4096 1 [610] ≤ 99923085765 := by
  have hh := gridThree_row_le_padded 610 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 610 610 5 ≤ 51231841274 + (26563674510 + (123336660 + (0 + (22004233321 + (0))))) := by
    exact gridThreePadded_le_step 610 610 4 51231841274 (26563674510 + (123336660 + (0 + (22004233321 + (0))))) (le_of_eq gridThree_slice_0490) (gridThreePadded_le_step 610 866 3 26563674510 (123336660 + (0 + (22004233321 + (0)))) (le_of_eq gridThree_slice_0491) (gridThreePadded_le_step 610 1122 2 123336660 (0 + (22004233321 + (0))) (le_of_eq gridThree_slice_0492) (gridThreePadded_le_step 610 1378 1 0 (22004233321 + (0)) (le_of_eq gridThree_slice_0493) (gridThreePadded_le_step 610 1634 0 22004233321 (0) (le_of_eq gridThree_slice_0494) (gridThreePadded_le_zero 610 1890)))))
  have hvalues : 51231841274 + (26563674510 + (123336660 + (0 + (22004233321 + (0))))) = 99923085765 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0611 : gridKernelSum 4096 1 [611] ≤ 99793204591 := by
  have hh := gridThree_row_le_padded 611 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 611 611 5 ≤ 51114741991 + (26353337399 + (123239212 + (0 + (22201885989 + (0))))) := by
    exact gridThreePadded_le_step 611 611 4 51114741991 (26353337399 + (123239212 + (0 + (22201885989 + (0))))) (le_of_eq gridThree_slice_0495) (gridThreePadded_le_step 611 867 3 26353337399 (123239212 + (0 + (22201885989 + (0)))) (le_of_eq gridThree_slice_0496) (gridThreePadded_le_step 611 1123 2 123239212 (0 + (22201885989 + (0))) (le_of_eq gridThree_slice_0497) (gridThreePadded_le_step 611 1379 1 0 (22201885989 + (0)) (le_of_eq gridThree_slice_0498) (gridThreePadded_le_step 611 1635 0 22201885989 (0) (le_of_eq gridThree_slice_0499) (gridThreePadded_le_zero 611 1891)))))
  have hvalues : 51114741991 + (26353337399 + (123239212 + (0 + (22201885989 + (0))))) = 99793204591 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0612 : gridKernelSum 4096 1 [612] ≤ 99664173238 := by
  have hh := gridThree_row_le_padded 612 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 612 612 5 ≤ 50998172912 + (26143696875 + (123142259 + (0 + (22399161192 + (0))))) := by
    exact gridThreePadded_le_step 612 612 4 50998172912 (26143696875 + (123142259 + (0 + (22399161192 + (0))))) (le_of_eq gridThree_slice_0500) (gridThreePadded_le_step 612 868 3 26143696875 (123142259 + (0 + (22399161192 + (0)))) (le_of_eq gridThree_slice_0501) (gridThreePadded_le_step 612 1124 2 123142259 (0 + (22399161192 + (0))) (le_of_eq gridThree_slice_0502) (gridThreePadded_le_step 612 1380 1 0 (22399161192 + (0)) (le_of_eq gridThree_slice_0503) (gridThreePadded_le_step 612 1636 0 22399161192 (0) (le_of_eq gridThree_slice_0504) (gridThreePadded_le_zero 612 1892)))))
  have hvalues : 50998172912 + (26143696875 + (123142259 + (0 + (22399161192 + (0))))) = 99664173238 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0613 : gridKernelSum 4096 1 [613] ≤ 99535986944 := by
  have hh := gridThree_row_le_padded 613 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 613 613 5 ≤ 50882130954 + (25934749054 + (123045798 + (0 + (22596061138 + (0))))) := by
    exact gridThreePadded_le_step 613 613 4 50882130954 (25934749054 + (123045798 + (0 + (22596061138 + (0))))) (le_of_eq gridThree_slice_0505) (gridThreePadded_le_step 613 869 3 25934749054 (123045798 + (0 + (22596061138 + (0)))) (le_of_eq gridThree_slice_0506) (gridThreePadded_le_step 613 1125 2 123045798 (0 + (22596061138 + (0))) (le_of_eq gridThree_slice_0507) (gridThreePadded_le_step 613 1381 1 0 (22596061138 + (0)) (le_of_eq gridThree_slice_0508) (gridThreePadded_le_step 613 1637 0 22596061138 (0) (le_of_eq gridThree_slice_0509) (gridThreePadded_le_zero 613 1893)))))
  have hvalues : 50882130954 + (25934749054 + (123045798 + (0 + (22596061138 + (0))))) = 99535986944 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0614 : gridKernelSum 4096 1 [614] ≤ 99408641097 := by
  have hh := gridThree_row_le_padded 614 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 614 614 5 ≤ 50766613037 + (25726490164 + (122949829 + (0 + (22792588067 + (0))))) := by
    exact gridThreePadded_le_step 614 614 4 50766613037 (25726490164 + (122949829 + (0 + (22792588067 + (0))))) (le_of_eq gridThree_slice_0510) (gridThreePadded_le_step 614 870 3 25726490164 (122949829 + (0 + (22792588067 + (0)))) (le_of_eq gridThree_slice_0511) (gridThreePadded_le_step 614 1126 2 122949829 (0 + (22792588067 + (0))) (le_of_eq gridThree_slice_0512) (gridThreePadded_le_step 614 1382 1 0 (22792588067 + (0)) (le_of_eq gridThree_slice_0513) (gridThreePadded_le_step 614 1638 0 22792588067 (0) (le_of_eq gridThree_slice_0514) (gridThreePadded_le_zero 614 1894)))))
  have hvalues : 50766613037 + (25726490164 + (122949829 + (0 + (22792588067 + (0))))) = 99408641097 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0615 : gridKernelSum 4096 1 [615] ≤ 99282131033 := by
  have hh := gridThree_row_le_padded 615 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 615 615 5 ≤ 50651616098 + (25518916410 + (122854349 + (0 + (22988744176 + (0))))) := by
    exact gridThreePadded_le_step 615 615 4 50651616098 (25518916410 + (122854349 + (0 + (22988744176 + (0))))) (le_of_eq gridThree_slice_0515) (gridThreePadded_le_step 615 871 3 25518916410 (122854349 + (0 + (22988744176 + (0)))) (le_of_eq gridThree_slice_0516) (gridThreePadded_le_step 615 1127 2 122854349 (0 + (22988744176 + (0))) (le_of_eq gridThree_slice_0517) (gridThreePadded_le_step 615 1383 1 0 (22988744176 + (0)) (le_of_eq gridThree_slice_0518) (gridThreePadded_le_step 615 1639 0 22988744176 (0) (le_of_eq gridThree_slice_0519) (gridThreePadded_le_zero 615 1895)))))
  have hvalues : 50651616098 + (25518916410 + (122854349 + (0 + (22988744176 + (0))))) = 99282131033 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0616 : gridKernelSum 4096 1 [616] ≤ 99156452142 := by
  have hh := gridThree_row_le_padded 616 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 616 616 5 ≤ 50537137118 + (25312023995 + (122759356 + (0 + (23184531673 + (0))))) := by
    exact gridThreePadded_le_step 616 616 4 50537137118 (25312023995 + (122759356 + (0 + (23184531673 + (0))))) (le_of_eq gridThree_slice_0520) (gridThreePadded_le_step 616 872 3 25312023995 (122759356 + (0 + (23184531673 + (0)))) (le_of_eq gridThree_slice_0521) (gridThreePadded_le_step 616 1128 2 122759356 (0 + (23184531673 + (0))) (le_of_eq gridThree_slice_0522) (gridThreePadded_le_step 616 1384 1 0 (23184531673 + (0)) (le_of_eq gridThree_slice_0523) (gridThreePadded_le_step 616 1640 0 23184531673 (0) (le_of_eq gridThree_slice_0524) (gridThreePadded_le_zero 616 1896)))))
  have hvalues : 50537137118 + (25312023995 + (122759356 + (0 + (23184531673 + (0))))) = 99156452142 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0617 : gridKernelSum 4096 1 [617] ≤ 99031599932 := by
  have hh := gridThree_row_le_padded 617 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 617 617 5 ≤ 50423173118 + (25105809225 + (122664848 + (0 + (23379952741 + (0))))) := by
    exact gridThreePadded_le_step 617 617 4 50423173118 (25105809225 + (122664848 + (0 + (23379952741 + (0))))) (le_of_eq gridThree_slice_0525) (gridThreePadded_le_step 617 873 3 25105809225 (122664848 + (0 + (23379952741 + (0)))) (le_of_eq gridThree_slice_0526) (gridThreePadded_le_step 617 1129 2 122664848 (0 + (23379952741 + (0))) (le_of_eq gridThree_slice_0527) (gridThreePadded_le_step 617 1385 1 0 (23379952741 + (0)) (le_of_eq gridThree_slice_0528) (gridThreePadded_le_step 617 1641 0 23379952741 (0) (le_of_eq gridThree_slice_0529) (gridThreePadded_le_zero 617 1897)))))
  have hvalues : 50423173118 + (25105809225 + (122664848 + (0 + (23379952741 + (0))))) = 99031599932 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0618 : gridKernelSum 4096 1 [618] ≤ 98907569718 := by
  have hh := gridThree_row_le_padded 618 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 618 618 5 ≤ 50309721053 + (24900268320 + (122570824 + (0 + (23575009521 + (0))))) := by
    exact gridThreePadded_le_step 618 618 4 50309721053 (24900268320 + (122570824 + (0 + (23575009521 + (0))))) (le_of_eq gridThree_slice_0530) (gridThreePadded_le_step 618 874 3 24900268320 (122570824 + (0 + (23575009521 + (0)))) (le_of_eq gridThree_slice_0531) (gridThreePadded_le_step 618 1130 2 122570824 (0 + (23575009521 + (0))) (le_of_eq gridThree_slice_0532) (gridThreePadded_le_step 618 1386 1 0 (23575009521 + (0)) (le_of_eq gridThree_slice_0533) (gridThreePadded_le_step 618 1642 0 23575009521 (0) (le_of_eq gridThree_slice_0534) (gridThreePadded_le_zero 618 1898)))))
  have hvalues : 50309721053 + (24900268320 + (122570824 + (0 + (23575009521 + (0))))) = 98907569718 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0619 : gridKernelSum 4096 1 [619] ≤ 98784357194 := by
  have hh := gridThree_row_le_padded 619 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 619 619 5 ≤ 50196778047 + (24695397675 + (122477281 + (0 + (23769704191 + (0))))) := by
    exact gridThreePadded_le_step 619 619 4 50196778047 (24695397675 + (122477281 + (0 + (23769704191 + (0))))) (le_of_eq gridThree_slice_0535) (gridThreePadded_le_step 619 875 3 24695397675 (122477281 + (0 + (23769704191 + (0)))) (le_of_eq gridThree_slice_0536) (gridThreePadded_le_step 619 1131 2 122477281 (0 + (23769704191 + (0))) (le_of_eq gridThree_slice_0537) (gridThreePadded_le_step 619 1387 1 0 (23769704191 + (0)) (le_of_eq gridThree_slice_0538) (gridThreePadded_le_step 619 1643 0 23769704191 (0) (le_of_eq gridThree_slice_0539) (gridThreePadded_le_zero 619 1899)))))
  have hvalues : 50196778047 + (24695397675 + (122477281 + (0 + (23769704191 + (0))))) = 98784357194 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0620 : gridKernelSum 4096 1 [620] ≤ 98661957767 := by
  have hh := gridThree_row_le_padded 620 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 620 620 5 ≤ 50084341091 + (24491193570 + (122384218 + (0 + (23964038888 + (0))))) := by
    exact gridThreePadded_le_step 620 620 4 50084341091 (24491193570 + (122384218 + (0 + (23964038888 + (0))))) (le_of_eq gridThree_slice_0540) (gridThreePadded_le_step 620 876 3 24491193570 (122384218 + (0 + (23964038888 + (0)))) (le_of_eq gridThree_slice_0541) (gridThreePadded_le_step 620 1132 2 122384218 (0 + (23964038888 + (0))) (le_of_eq gridThree_slice_0542) (gridThreePadded_le_step 620 1388 1 0 (23964038888 + (0)) (le_of_eq gridThree_slice_0543) (gridThreePadded_le_step 620 1644 0 23964038888 (0) (le_of_eq gridThree_slice_0544) (gridThreePadded_le_zero 620 1900)))))
  have hvalues : 50084341091 + (24491193570 + (122384218 + (0 + (23964038888 + (0))))) = 98661957767 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0621 : gridKernelSum 4096 1 [621] ≤ 98540367083 := by
  have hh := gridThree_row_le_padded 621 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 621 621 5 ≤ 49972407331 + (24287652374 + (122291632 + (0 + (24158015746 + (0))))) := by
    exact gridThreePadded_le_step 621 621 4 49972407331 (24287652374 + (122291632 + (0 + (24158015746 + (0))))) (le_of_eq gridThree_slice_0545) (gridThreePadded_le_step 621 877 3 24287652374 (122291632 + (0 + (24158015746 + (0)))) (le_of_eq gridThree_slice_0546) (gridThreePadded_le_step 621 1133 2 122291632 (0 + (24158015746 + (0))) (le_of_eq gridThree_slice_0547) (gridThreePadded_le_step 621 1389 1 0 (24158015746 + (0)) (le_of_eq gridThree_slice_0548) (gridThreePadded_le_step 621 1645 0 24158015746 (0) (le_of_eq gridThree_slice_0549) (gridThreePadded_le_zero 621 1901)))))
  have hvalues : 49972407331 + (24287652374 + (122291632 + (0 + (24158015746 + (0))))) = 98540367083 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0622 : gridKernelSum 4096 1 [622] ≤ 98419580675 := by
  have hh := gridThree_row_le_padded 622 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 622 622 5 ≤ 49860973828 + (24084770467 + (122199522 + (0 + (24351636858 + (0))))) := by
    exact gridThreePadded_le_step 622 622 4 49860973828 (24084770467 + (122199522 + (0 + (24351636858 + (0))))) (le_of_eq gridThree_slice_0550) (gridThreePadded_le_step 622 878 3 24084770467 (122199522 + (0 + (24351636858 + (0)))) (le_of_eq gridThree_slice_0551) (gridThreePadded_le_step 622 1134 2 122199522 (0 + (24351636858 + (0))) (le_of_eq gridThree_slice_0552) (gridThreePadded_le_step 622 1390 1 0 (24351636858 + (0)) (le_of_eq gridThree_slice_0553) (gridThreePadded_le_step 622 1646 0 24351636858 (0) (le_of_eq gridThree_slice_0554) (gridThreePadded_le_zero 622 1902)))))
  have hvalues : 49860973828 + (24084770467 + (122199522 + (0 + (24351636858 + (0))))) = 98419580675 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0623 : gridKernelSum 4096 1 [623] ≤ 98299594237 := by
  have hh := gridThree_row_le_padded 623 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 623 623 5 ≤ 49750037750 + (23882544252 + (122107886 + (0 + (24544904349 + (0))))) := by
    exact gridThreePadded_le_step 623 623 4 49750037750 (23882544252 + (122107886 + (0 + (24544904349 + (0))))) (le_of_eq gridThree_slice_0555) (gridThreePadded_le_step 623 879 3 23882544252 (122107886 + (0 + (24544904349 + (0)))) (le_of_eq gridThree_slice_0556) (gridThreePadded_le_step 623 1135 2 122107886 (0 + (24544904349 + (0))) (le_of_eq gridThree_slice_0557) (gridThreePadded_le_step 623 1391 1 0 (24544904349 + (0)) (le_of_eq gridThree_slice_0558) (gridThreePadded_le_step 623 1647 0 24544904349 (0) (le_of_eq gridThree_slice_0559) (gridThreePadded_le_zero 623 1903)))))
  have hvalues : 49750037750 + (23882544252 + (122107886 + (0 + (24544904349 + (0))))) = 98299594237 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0624 : gridKernelSum 4096 1 [624] ≤ 98180403433 := by
  have hh := gridThree_row_le_padded 624 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 624 624 5 ≤ 49639596219 + (23680970182 + (122016724 + (0 + (24737820308 + (0))))) := by
    exact gridThreePadded_le_step 624 624 4 49639596219 (23680970182 + (122016724 + (0 + (24737820308 + (0))))) (le_of_eq gridThree_slice_0560) (gridThreePadded_le_step 624 880 3 23680970182 (122016724 + (0 + (24737820308 + (0)))) (le_of_eq gridThree_slice_0561) (gridThreePadded_le_step 624 1136 2 122016724 (0 + (24737820308 + (0))) (le_of_eq gridThree_slice_0562) (gridThreePadded_le_step 624 1392 1 0 (24737820308 + (0)) (le_of_eq gridThree_slice_0563) (gridThreePadded_le_step 624 1648 0 24737820308 (0) (le_of_eq gridThree_slice_0564) (gridThreePadded_le_zero 624 1904)))))
  have hvalues : 49639596219 + (23680970182 + (122016724 + (0 + (24737820308 + (0))))) = 98180403433 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0625 : gridKernelSum 4096 1 [625] ≤ 98062003908 := by
  have hh := gridThree_row_le_padded 625 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 625 625 5 ≤ 49529646404 + (23480044675 + (121926030 + (0 + (24930386799 + (0))))) := by
    exact gridThreePadded_le_step 625 625 4 49529646404 (23480044675 + (121926030 + (0 + (24930386799 + (0))))) (le_of_eq gridThree_slice_0565) (gridThreePadded_le_step 625 881 3 23480044675 (121926030 + (0 + (24930386799 + (0)))) (le_of_eq gridThree_slice_0566) (gridThreePadded_le_step 625 1137 2 121926030 (0 + (24930386799 + (0))) (le_of_eq gridThree_slice_0567) (gridThreePadded_le_step 625 1393 1 0 (24930386799 + (0)) (le_of_eq gridThree_slice_0568) (gridThreePadded_le_step 625 1649 0 24930386799 (0) (le_of_eq gridThree_slice_0569) (gridThreePadded_le_zero 625 1905)))))
  have hvalues : 49529646404 + (23480044675 + (121926030 + (0 + (24930386799 + (0))))) = 98062003908 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0626 : gridKernelSum 4096 1 [626] ≤ 97944391471 := by
  have hh := gridThree_row_le_padded 626 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 626 626 5 ≤ 49420185514 + (23279764248 + (121835806 + (0 + (25122605903 + (0))))) := by
    exact gridThreePadded_le_step 626 626 4 49420185514 (23279764248 + (121835806 + (0 + (25122605903 + (0))))) (le_of_eq gridThree_slice_0570) (gridThreePadded_le_step 626 882 3 23279764248 (121835806 + (0 + (25122605903 + (0)))) (le_of_eq gridThree_slice_0571) (gridThreePadded_le_step 626 1138 2 121835806 (0 + (25122605903 + (0))) (le_of_eq gridThree_slice_0572) (gridThreePadded_le_step 626 1394 1 0 (25122605903 + (0)) (le_of_eq gridThree_slice_0573) (gridThreePadded_le_step 626 1650 0 25122605903 (0) (le_of_eq gridThree_slice_0574) (gridThreePadded_le_zero 626 1906)))))
  have hvalues : 49420185514 + (23279764248 + (121835806 + (0 + (25122605903 + (0))))) = 97944391471 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0627 : gridKernelSum 4096 1 [627] ≤ 97827561808 := by
  have hh := gridThree_row_le_padded 627 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 627 627 5 ≤ 49311210763 + (23080125344 + (121746049 + (0 + (25314479652 + (0))))) := by
    exact gridThreePadded_le_step 627 627 4 49311210763 (23080125344 + (121746049 + (0 + (25314479652 + (0))))) (le_of_eq gridThree_slice_0575) (gridThreePadded_le_step 627 883 3 23080125344 (121746049 + (0 + (25314479652 + (0)))) (le_of_eq gridThree_slice_0576) (gridThreePadded_le_step 627 1139 2 121746049 (0 + (25314479652 + (0))) (le_of_eq gridThree_slice_0577) (gridThreePadded_le_step 627 1395 1 0 (25314479652 + (0)) (le_of_eq gridThree_slice_0578) (gridThreePadded_le_step 627 1651 0 25314479652 (0) (le_of_eq gridThree_slice_0579) (gridThreePadded_le_zero 627 1907)))))
  have hvalues : 49311210763 + (23080125344 + (121746049 + (0 + (25314479652 + (0))))) = 97827561808 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0628 : gridKernelSum 4096 1 [628] ≤ 97711510779 := by
  have hh := gridThree_row_le_padded 628 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 628 628 5 ≤ 49202719372 + (22881124545 + (121656757 + (0 + (25506010105 + (0))))) := by
    exact gridThreePadded_le_step 628 628 4 49202719372 (22881124545 + (121656757 + (0 + (25506010105 + (0))))) (le_of_eq gridThree_slice_0580) (gridThreePadded_le_step 628 884 3 22881124545 (121656757 + (0 + (25506010105 + (0)))) (le_of_eq gridThree_slice_0581) (gridThreePadded_le_step 628 1140 2 121656757 (0 + (25506010105 + (0))) (le_of_eq gridThree_slice_0582) (gridThreePadded_le_step 628 1396 1 0 (25506010105 + (0)) (le_of_eq gridThree_slice_0583) (gridThreePadded_le_step 628 1652 0 25506010105 (0) (le_of_eq gridThree_slice_0584) (gridThreePadded_le_zero 628 1908)))))
  have hvalues : 49202719372 + (22881124545 + (121656757 + (0 + (25506010105 + (0))))) = 97711510779 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0629 : gridKernelSum 4096 1 [629] ≤ 97596234143 := by
  have hh := gridThree_row_le_padded 629 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 629 629 5 ≤ 49094708574 + (22682758363 + (121567927 + (0 + (25697199279 + (0))))) := by
    exact gridThreePadded_le_step 629 629 4 49094708574 (22682758363 + (121567927 + (0 + (25697199279 + (0))))) (le_of_eq gridThree_slice_0585) (gridThreePadded_le_step 629 885 3 22682758363 (121567927 + (0 + (25697199279 + (0)))) (le_of_eq gridThree_slice_0586) (gridThreePadded_le_step 629 1141 2 121567927 (0 + (25697199279 + (0))) (le_of_eq gridThree_slice_0587) (gridThreePadded_le_step 629 1397 1 0 (25697199279 + (0)) (le_of_eq gridThree_slice_0588) (gridThreePadded_le_step 629 1653 0 25697199279 (0) (le_of_eq gridThree_slice_0589) (gridThreePadded_le_zero 629 1909)))))
  have hvalues : 49094708574 + (22682758363 + (121567927 + (0 + (25697199279 + (0))))) = 97596234143 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0630 : gridKernelSum 4096 1 [630] ≤ 97481727846 := by
  have hh := gridThree_row_le_padded 630 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 630 630 5 ≤ 48987175726 + (22485023369 + (121479560 + (0 + (25888049191 + (0))))) := by
    exact gridThreePadded_le_step 630 630 4 48987175726 (22485023369 + (121479560 + (0 + (25888049191 + (0))))) (le_of_eq gridThree_slice_0590) (gridThreePadded_le_step 630 886 3 22485023369 (121479560 + (0 + (25888049191 + (0)))) (le_of_eq gridThree_slice_0591) (gridThreePadded_le_step 630 1142 2 121479560 (0 + (25888049191 + (0))) (le_of_eq gridThree_slice_0592) (gridThreePadded_le_step 630 1398 1 0 (25888049191 + (0)) (le_of_eq gridThree_slice_0593) (gridThreePadded_le_step 630 1654 0 25888049191 (0) (le_of_eq gridThree_slice_0594) (gridThreePadded_le_zero 630 1910)))))
  have hvalues : 48987175726 + (22485023369 + (121479560 + (0 + (25888049191 + (0))))) = 97481727846 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0631 : gridKernelSum 4096 1 [631] ≤ 97367987660 := by
  have hh := gridThree_row_le_padded 631 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 631 631 5 ≤ 48880118035 + (22287916127 + (121391652 + (0 + (26078561846 + (0))))) := by
    exact gridThreePadded_le_step 631 631 4 48880118035 (22287916127 + (121391652 + (0 + (26078561846 + (0))))) (le_of_eq gridThree_slice_0595) (gridThreePadded_le_step 631 887 3 22287916127 (121391652 + (0 + (26078561846 + (0)))) (le_of_eq gridThree_slice_0596) (gridThreePadded_le_step 631 1143 2 121391652 (0 + (26078561846 + (0))) (le_of_eq gridThree_slice_0597) (gridThreePadded_le_step 631 1399 1 0 (26078561846 + (0)) (le_of_eq gridThree_slice_0598) (gridThreePadded_le_step 631 1655 0 26078561846 (0) (le_of_eq gridThree_slice_0599) (gridThreePadded_le_zero 631 1911)))))
  have hvalues : 48880118035 + (22287916127 + (121391652 + (0 + (26078561846 + (0))))) = 97367987660 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0632 : gridKernelSum 4096 1 [632] ≤ 97255009585 := by
  have hh := gridThree_row_le_padded 632 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 632 632 5 ≤ 48773532842 + (22091433304 + (121304203 + (0 + (26268739236 + (0))))) := by
    exact gridThreePadded_le_step 632 632 4 48773532842 (22091433304 + (121304203 + (0 + (26268739236 + (0))))) (le_of_eq gridThree_slice_0600) (gridThreePadded_le_step 632 888 3 22091433304 (121304203 + (0 + (26268739236 + (0)))) (le_of_eq gridThree_slice_0601) (gridThreePadded_le_step 632 1144 2 121304203 (0 + (26268739236 + (0))) (le_of_eq gridThree_slice_0602) (gridThreePadded_le_step 632 1400 1 0 (26268739236 + (0)) (le_of_eq gridThree_slice_0603) (gridThreePadded_le_step 632 1656 0 26268739236 (0) (le_of_eq gridThree_slice_0604) (gridThreePadded_le_zero 632 1912)))))
  have hvalues : 48773532842 + (22091433304 + (121304203 + (0 + (26268739236 + (0))))) = 97255009585 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0633 : gridKernelSum 4096 1 [633] ≤ 97142789538 := by
  have hh := gridThree_row_le_padded 633 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 633 633 5 ≤ 48667417505 + (21895571482 + (121217210 + (0 + (26458583341 + (0))))) := by
    exact gridThreePadded_le_step 633 633 4 48667417505 (21895571482 + (121217210 + (0 + (26458583341 + (0))))) (le_of_eq gridThree_slice_0605) (gridThreePadded_le_step 633 889 3 21895571482 (121217210 + (0 + (26458583341 + (0)))) (le_of_eq gridThree_slice_0606) (gridThreePadded_le_step 633 1145 2 121217210 (0 + (26458583341 + (0))) (le_of_eq gridThree_slice_0607) (gridThreePadded_le_step 633 1401 1 0 (26458583341 + (0)) (le_of_eq gridThree_slice_0608) (gridThreePadded_le_step 633 1657 0 26458583341 (0) (le_of_eq gridThree_slice_0609) (gridThreePadded_le_zero 633 1913)))))
  have hvalues : 48667417505 + (21895571482 + (121217210 + (0 + (26458583341 + (0))))) = 97142789538 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0634 : gridKernelSum 4096 1 [634] ≤ 97031323461 := by
  have hh := gridThree_row_le_padded 634 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 634 634 5 ≤ 48561769341 + (21700327325 + (121130672 + (0 + (26648096123 + (0))))) := by
    exact gridThreePadded_le_step 634 634 4 48561769341 (21700327325 + (121130672 + (0 + (26648096123 + (0))))) (le_of_eq gridThree_slice_0610) (gridThreePadded_le_step 634 890 3 21700327325 (121130672 + (0 + (26648096123 + (0)))) (le_of_eq gridThree_slice_0611) (gridThreePadded_le_step 634 1146 2 121130672 (0 + (26648096123 + (0))) (le_of_eq gridThree_slice_0612) (gridThreePadded_le_step 634 1402 1 0 (26648096123 + (0)) (le_of_eq gridThree_slice_0613) (gridThreePadded_le_step 634 1658 0 26648096123 (0) (le_of_eq gridThree_slice_0614) (gridThreePadded_le_zero 634 1914)))))
  have hvalues : 48561769341 + (21700327325 + (121130672 + (0 + (26648096123 + (0))))) = 97031323461 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0635 : gridKernelSum 4096 1 [635] ≤ 96920607395 := by
  have hh := gridThree_row_le_padded 635 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 635 635 5 ≤ 48456585739 + (21505697512 + (121044587 + (0 + (26837279557 + (0))))) := by
    exact gridThreePadded_le_step 635 635 4 48456585739 (21505697512 + (121044587 + (0 + (26837279557 + (0))))) (le_of_eq gridThree_slice_0615) (gridThreePadded_le_step 635 891 3 21505697512 (121044587 + (0 + (26837279557 + (0)))) (le_of_eq gridThree_slice_0616) (gridThreePadded_le_step 635 1147 2 121044587 (0 + (26837279557 + (0))) (le_of_eq gridThree_slice_0617) (gridThreePadded_le_step 635 1403 1 0 (26837279557 + (0)) (le_of_eq gridThree_slice_0618) (gridThreePadded_le_step 635 1659 0 26837279557 (0) (le_of_eq gridThree_slice_0619) (gridThreePadded_le_zero 635 1915)))))
  have hvalues : 48456585739 + (21505697512 + (121044587 + (0 + (26837279557 + (0))))) = 96920607395 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0636 : gridKernelSum 4096 1 [636] ≤ 96810637384 := by
  have hh := gridThree_row_le_padded 636 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 636 636 5 ≤ 48351864110 + (21311678754 + (120958952 + (0 + (27026135568 + (0))))) := by
    exact gridThreePadded_le_step 636 636 4 48351864110 (21311678754 + (120958952 + (0 + (27026135568 + (0))))) (le_of_eq gridThree_slice_0620) (gridThreePadded_le_step 636 892 3 21311678754 (120958952 + (0 + (27026135568 + (0)))) (le_of_eq gridThree_slice_0621) (gridThreePadded_le_step 636 1148 2 120958952 (0 + (27026135568 + (0))) (le_of_eq gridThree_slice_0622) (gridThreePadded_le_step 636 1404 1 0 (27026135568 + (0)) (le_of_eq gridThree_slice_0623) (gridThreePadded_le_step 636 1660 0 27026135568 (0) (le_of_eq gridThree_slice_0624) (gridThreePadded_le_zero 636 1916)))))
  have hvalues : 48351864110 + (21311678754 + (120958952 + (0 + (27026135568 + (0))))) = 96810637384 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0637 : gridKernelSum 4096 1 [637] ≤ 96701409445 := by
  have hh := gridThree_row_le_padded 637 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 637 637 5 ≤ 48247601826 + (21118267761 + (120873768 + (0 + (27214666090 + (0))))) := by
    exact gridThreePadded_le_step 637 637 4 48247601826 (21118267761 + (120873768 + (0 + (27214666090 + (0))))) (le_of_eq gridThree_slice_0625) (gridThreePadded_le_step 637 893 3 21118267761 (120873768 + (0 + (27214666090 + (0)))) (le_of_eq gridThree_slice_0626) (gridThreePadded_le_step 637 1149 2 120873768 (0 + (27214666090 + (0))) (le_of_eq gridThree_slice_0627) (gridThreePadded_le_step 637 1405 1 0 (27214666090 + (0)) (le_of_eq gridThree_slice_0628) (gridThreePadded_le_step 637 1661 0 27214666090 (0) (le_of_eq gridThree_slice_0629) (gridThreePadded_le_zero 637 1917)))))
  have hvalues : 48247601826 + (21118267761 + (120873768 + (0 + (27214666090 + (0))))) = 96701409445 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0638 : gridKernelSum 4096 1 [638] ≤ 96592919704 := by
  have hh := gridThree_row_le_padded 638 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 638 638 5 ≤ 48143796345 + (20925461275 + (120789032 + (0 + (27402873052 + (0))))) := by
    exact gridThreePadded_le_step 638 638 4 48143796345 (20925461275 + (120789032 + (0 + (27402873052 + (0))))) (le_of_eq gridThree_slice_0630) (gridThreePadded_le_step 638 894 3 20925461275 (120789032 + (0 + (27402873052 + (0)))) (le_of_eq gridThree_slice_0631) (gridThreePadded_le_step 638 1150 2 120789032 (0 + (27402873052 + (0))) (le_of_eq gridThree_slice_0632) (gridThreePadded_le_step 638 1406 1 0 (27402873052 + (0)) (le_of_eq gridThree_slice_0633) (gridThreePadded_le_step 638 1662 0 27402873052 (0) (le_of_eq gridThree_slice_0634) (gridThreePadded_le_zero 638 1918)))))
  have hvalues : 48143796345 + (20925461275 + (120789032 + (0 + (27402873052 + (0))))) = 96592919704 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0639 : gridKernelSum 4096 1 [639] ≤ 96485164254 := by
  have hh := gridThree_row_le_padded 639 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 639 639 5 ≤ 48040445121 + (20733256030 + (120704743 + (0 + (27590758360 + (0))))) := by
    exact gridThreePadded_le_step 639 639 4 48040445121 (20733256030 + (120704743 + (0 + (27590758360 + (0))))) (le_of_eq gridThree_slice_0635) (gridThreePadded_le_step 639 895 3 20733256030 (120704743 + (0 + (27590758360 + (0)))) (le_of_eq gridThree_slice_0636) (gridThreePadded_le_step 639 1151 2 120704743 (0 + (27590758360 + (0))) (le_of_eq gridThree_slice_0637) (gridThreePadded_le_step 639 1407 1 0 (27590758360 + (0)) (le_of_eq gridThree_slice_0638) (gridThreePadded_le_step 639 1663 0 27590758360 (0) (le_of_eq gridThree_slice_0639) (gridThreePadded_le_zero 639 1919)))))
  have hvalues : 48040445121 + (20733256030 + (120704743 + (0 + (27590758360 + (0))))) = 96485164254 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0640 : gridKernelSum 4096 1 [640] ≤ 96378139234 := by
  have hh := gridThree_row_le_padded 640 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 640 640 5 ≤ 47937545595 + (20662269718 + (0 + (322024897 + (27456299024 + (0))))) := by
    exact gridThreePadded_le_step 640 640 4 47937545595 (20662269718 + (0 + (322024897 + (27456299024 + (0))))) (le_of_eq gridThree_slice_0640) (gridThreePadded_le_step 640 896 3 20662269718 (0 + (322024897 + (27456299024 + (0)))) (le_of_eq gridThree_slice_0641) (gridThreePadded_le_step 640 1152 2 0 (322024897 + (27456299024 + (0))) (le_of_eq gridThree_slice_0642) (gridThreePadded_le_step 640 1408 1 322024897 (27456299024 + (0)) (le_of_eq gridThree_slice_0643) (gridThreePadded_le_step 640 1664 0 27456299024 (0) (le_of_eq gridThree_slice_0644) (gridThreePadded_le_zero 640 1920)))))
  have hvalues : 47937545595 + (20662269718 + (0 + (322024897 + (27456299024 + (0))))) = 96378139234 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0641 : gridKernelSum 4096 1 [641] ≤ 96271840882 := by
  have hh := gridThree_row_le_padded 641 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 641 641 5 ≤ 47835095272 + (20471173976 + (0 + (1179645615 + (26785926019 + (0))))) := by
    exact gridThreePadded_le_step 641 641 4 47835095272 (20471173976 + (0 + (1179645615 + (26785926019 + (0))))) (le_of_eq gridThree_slice_0645) (gridThreePadded_le_step 641 897 3 20471173976 (0 + (1179645615 + (26785926019 + (0)))) (le_of_eq gridThree_slice_0646) (gridThreePadded_le_step 641 1153 2 0 (1179645615 + (26785926019 + (0))) (le_of_eq gridThree_slice_0647) (gridThreePadded_le_step 641 1409 1 1179645615 (26785926019 + (0)) (le_of_eq gridThree_slice_0648) (gridThreePadded_le_step 641 1665 0 26785926019 (0) (le_of_eq gridThree_slice_0649) (gridThreePadded_le_zero 641 1921)))))
  have hvalues : 47835095272 + (20471173976 + (0 + (1179645615 + (26785926019 + (0))))) = 96271840882 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0642 : gridKernelSum 4096 1 [642] ≤ 96166265276 := by
  have hh := gridThree_row_le_padded 642 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 642 642 5 ≤ 47733091638 + (20280670300 + (0 + (2035554089 + (26116949249 + (0))))) := by
    exact gridThreePadded_le_step 642 642 4 47733091638 (20280670300 + (0 + (2035554089 + (26116949249 + (0))))) (le_of_eq gridThree_slice_0650) (gridThreePadded_le_step 642 898 3 20280670300 (0 + (2035554089 + (26116949249 + (0)))) (le_of_eq gridThree_slice_0651) (gridThreePadded_le_step 642 1154 2 0 (2035554089 + (26116949249 + (0))) (le_of_eq gridThree_slice_0652) (gridThreePadded_le_step 642 1410 1 2035554089 (26116949249 + (0)) (le_of_eq gridThree_slice_0653) (gridThreePadded_le_step 642 1666 0 26116949249 (0) (le_of_eq gridThree_slice_0654) (gridThreePadded_le_zero 642 1922)))))
  have hvalues : 47733091638 + (20280670300 + (0 + (2035554089 + (26116949249 + (0))))) = 96166265276 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0643 : gridKernelSum 4096 1 [643] ≤ 96061408764 := by
  have hh := gridThree_row_le_padded 643 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 643 643 5 ≤ 47631532241 + (20090755592 + (0 + (2889760493 + (25449360438 + (0))))) := by
    exact gridThreePadded_le_step 643 643 4 47631532241 (20090755592 + (0 + (2889760493 + (25449360438 + (0))))) (le_of_eq gridThree_slice_0655) (gridThreePadded_le_step 643 899 3 20090755592 (0 + (2889760493 + (25449360438 + (0)))) (le_of_eq gridThree_slice_0656) (gridThreePadded_le_step 643 1155 2 0 (2889760493 + (25449360438 + (0))) (le_of_eq gridThree_slice_0657) (gridThreePadded_le_step 643 1411 1 2889760493 (25449360438 + (0)) (le_of_eq gridThree_slice_0658) (gridThreePadded_le_step 643 1667 0 25449360438 (0) (le_of_eq gridThree_slice_0659) (gridThreePadded_le_zero 643 1923)))))
  have hvalues : 47631532241 + (20090755592 + (0 + (2889760493 + (25449360438 + (0))))) = 96061408764 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0644 : gridKernelSum 4096 1 [644] ≤ 95957267552 := by
  have hh := gridThree_row_le_padded 644 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 644 644 5 ≤ 47530414605 + (19901426686 + (0 + (3742274939 + (24783151322 + (0))))) := by
    exact gridThreePadded_le_step 644 644 4 47530414605 (19901426686 + (0 + (3742274939 + (24783151322 + (0))))) (le_of_eq gridThree_slice_0660) (gridThreePadded_le_step 644 900 3 19901426686 (0 + (3742274939 + (24783151322 + (0)))) (le_of_eq gridThree_slice_0661) (gridThreePadded_le_step 644 1156 2 0 (3742274939 + (24783151322 + (0))) (le_of_eq gridThree_slice_0662) (gridThreePadded_le_step 644 1412 1 3742274939 (24783151322 + (0)) (le_of_eq gridThree_slice_0663) (gridThreePadded_le_step 644 1668 0 24783151322 (0) (le_of_eq gridThree_slice_0664) (gridThreePadded_le_zero 644 1924)))))
  have hvalues : 47530414605 + (19901426686 + (0 + (3742274939 + (24783151322 + (0))))) = 95957267552 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0645 : gridKernelSum 4096 1 [645] ≤ 95853837914 := by
  have hh := gridThree_row_le_padded 645 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 645 645 5 ≤ 47429736275 + (19712680459 + (0 + (4593107490 + (24118313690 + (0))))) := by
    exact gridThreePadded_le_step 645 645 4 47429736275 (19712680459 + (0 + (4593107490 + (24118313690 + (0))))) (le_of_eq gridThree_slice_0665) (gridThreePadded_le_step 645 901 3 19712680459 (0 + (4593107490 + (24118313690 + (0)))) (le_of_eq gridThree_slice_0666) (gridThreePadded_le_step 645 1157 2 0 (4593107490 + (24118313690 + (0))) (le_of_eq gridThree_slice_0667) (gridThreePadded_le_step 645 1413 1 4593107490 (24118313690 + (0)) (le_of_eq gridThree_slice_0668) (gridThreePadded_le_step 645 1669 0 24118313690 (0) (le_of_eq gridThree_slice_0669) (gridThreePadded_le_zero 645 1925)))))
  have hvalues : 47429736275 + (19712680459 + (0 + (4593107490 + (24118313690 + (0))))) = 95853837914 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0646 : gridKernelSum 4096 1 [646] ≤ 95751116122 := by
  have hh := gridThree_row_le_padded 646 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 646 646 5 ≤ 47329494857 + (19524513784 + (0 + (5442268129 + (23454839352 + (0))))) := by
    exact gridThreePadded_le_step 646 646 4 47329494857 (19524513784 + (0 + (5442268129 + (23454839352 + (0))))) (le_of_eq gridThree_slice_0670) (gridThreePadded_le_step 646 902 3 19524513784 (0 + (5442268129 + (23454839352 + (0)))) (le_of_eq gridThree_slice_0671) (gridThreePadded_le_step 646 1158 2 0 (5442268129 + (23454839352 + (0))) (le_of_eq gridThree_slice_0672) (gridThreePadded_le_step 646 1414 1 5442268129 (23454839352 + (0)) (le_of_eq gridThree_slice_0673) (gridThreePadded_le_step 646 1670 0 23454839352 (0) (le_of_eq gridThree_slice_0674) (gridThreePadded_le_zero 646 1926)))))
  have hvalues : 47329494857 + (19524513784 + (0 + (5442268129 + (23454839352 + (0))))) = 95751116122 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0647 : gridKernelSum 4096 1 [647] ≤ 95649098612 := by
  have hh := gridThree_row_le_padded 647 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 647 647 5 ≤ 47229687930 + (19336923628 + (0 + (6289766822 + (22792720232 + (0))))) := by
    exact gridThreePadded_le_step 647 647 4 47229687930 (19336923628 + (0 + (6289766822 + (22792720232 + (0))))) (le_of_eq gridThree_slice_0675) (gridThreePadded_le_step 647 903 3 19336923628 (0 + (6289766822 + (22792720232 + (0)))) (le_of_eq gridThree_slice_0676) (gridThreePadded_le_step 647 1159 2 0 (6289766822 + (22792720232 + (0))) (le_of_eq gridThree_slice_0677) (gridThreePadded_le_step 647 1415 1 6289766822 (22792720232 + (0)) (le_of_eq gridThree_slice_0678) (gridThreePadded_le_step 647 1671 0 22792720232 (0) (le_of_eq gridThree_slice_0679) (gridThreePadded_le_zero 647 1927)))))
  have hvalues : 47229687930 + (19336923628 + (0 + (6289766822 + (22792720232 + (0))))) = 95649098612 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0648 : gridKernelSum 4096 1 [648] ≤ 95547781660 := by
  have hh := gridThree_row_le_padded 648 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 648 648 5 ≤ 47130313076 + (19149906901 + (0 + (7135613447 + (22131948236 + (0))))) := by
    exact gridThreePadded_le_step 648 648 4 47130313076 (19149906901 + (0 + (7135613447 + (22131948236 + (0))))) (le_of_eq gridThree_slice_0680) (gridThreePadded_le_step 648 904 3 19149906901 (0 + (7135613447 + (22131948236 + (0)))) (le_of_eq gridThree_slice_0681) (gridThreePadded_le_step 648 1160 2 0 (7135613447 + (22131948236 + (0))) (le_of_eq gridThree_slice_0682) (gridThreePadded_le_step 648 1416 1 7135613447 (22131948236 + (0)) (le_of_eq gridThree_slice_0683) (gridThreePadded_le_step 648 1672 0 22131948236 (0) (le_of_eq gridThree_slice_0684) (gridThreePadded_le_zero 648 1928)))))
  have hvalues : 47130313076 + (19149906901 + (0 + (7135613447 + (22131948236 + (0))))) = 95547781660 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0649 : gridKernelSum 4096 1 [649] ≤ 95447161654 := by
  have hh := gridThree_row_le_padded 649 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 649 649 5 ≤ 47031367949 + (18963460565 + (0 + (7979817839 + (21472515301 + (0))))) := by
    exact gridThreePadded_le_step 649 649 4 47031367949 (18963460565 + (0 + (7979817839 + (21472515301 + (0))))) (le_of_eq gridThree_slice_0685) (gridThreePadded_le_step 649 905 3 18963460565 (0 + (7979817839 + (21472515301 + (0)))) (le_of_eq gridThree_slice_0686) (gridThreePadded_le_step 649 1161 2 0 (7979817839 + (21472515301 + (0))) (le_of_eq gridThree_slice_0687) (gridThreePadded_le_step 649 1417 1 7979817839 (21472515301 + (0)) (le_of_eq gridThree_slice_0688) (gridThreePadded_le_step 649 1673 0 21472515301 (0) (le_of_eq gridThree_slice_0689) (gridThreePadded_le_zero 649 1929)))))
  have hvalues : 47031367949 + (18963460565 + (0 + (7979817839 + (21472515301 + (0))))) = 95447161654 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0650 : gridKernelSum 4096 1 [650] ≤ 95347235059 := by
  have hh := gridThree_row_le_padded 650 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 650 650 5 ≤ 46932850208 + (18777581597 + (0 + (8822389777 + (20814413477 + (0))))) := by
    exact gridThreePadded_le_step 650 650 4 46932850208 (18777581597 + (0 + (8822389777 + (20814413477 + (0))))) (le_of_eq gridThree_slice_0690) (gridThreePadded_le_step 650 906 3 18777581597 (0 + (8822389777 + (20814413477 + (0)))) (le_of_eq gridThree_slice_0691) (gridThreePadded_le_step 650 1162 2 0 (8822389777 + (20814413477 + (0))) (le_of_eq gridThree_slice_0692) (gridThreePadded_le_step 650 1418 1 8822389777 (20814413477 + (0)) (le_of_eq gridThree_slice_0693) (gridThreePadded_le_step 650 1674 0 20814413477 (0) (le_of_eq gridThree_slice_0694) (gridThreePadded_le_zero 650 1930)))))
  have hvalues : 46932850208 + (18777581597 + (0 + (8822389777 + (20814413477 + (0))))) = 95347235059 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0651 : gridKernelSum 4096 1 [651] ≤ 95247998270 := by
  have hh := gridThree_row_le_padded 651 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 651 651 5 ≤ 46834757491 + (18592266973 + (0 + (9663338998 + (20157634808 + (0))))) := by
    exact gridThreePadded_le_step 651 651 4 46834757491 (18592266973 + (0 + (9663338998 + (20157634808 + (0))))) (le_of_eq gridThree_slice_0695) (gridThreePadded_le_step 651 907 3 18592266973 (0 + (9663338998 + (20157634808 + (0)))) (le_of_eq gridThree_slice_0696) (gridThreePadded_le_step 651 1163 2 0 (9663338998 + (20157634808 + (0))) (le_of_eq gridThree_slice_0697) (gridThreePadded_le_step 651 1419 1 9663338998 (20157634808 + (0)) (le_of_eq gridThree_slice_0698) (gridThreePadded_le_step 651 1675 0 20157634808 (0) (le_of_eq gridThree_slice_0699) (gridThreePadded_le_zero 651 1931)))))
  have hvalues : 46834757491 + (18592266973 + (0 + (9663338998 + (20157634808 + (0))))) = 95247998270 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0652 : gridKernelSum 4096 1 [652] ≤ 95149447763 := by
  have hh := gridThree_row_le_padded 652 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 652 652 5 ≤ 46737087473 + (18407513741 + (0 + (10502675163 + (19502171386 + (0))))) := by
    exact gridThreePadded_le_step 652 652 4 46737087473 (18407513741 + (0 + (10502675163 + (19502171386 + (0))))) (le_of_eq gridThree_slice_0700) (gridThreePadded_le_step 652 908 3 18407513741 (0 + (10502675163 + (19502171386 + (0)))) (le_of_eq gridThree_slice_0701) (gridThreePadded_le_step 652 1164 2 0 (10502675163 + (19502171386 + (0))) (le_of_eq gridThree_slice_0702) (gridThreePadded_le_step 652 1420 1 10502675163 (19502171386 + (0)) (le_of_eq gridThree_slice_0703) (gridThreePadded_le_step 652 1676 0 19502171386 (0) (le_of_eq gridThree_slice_0704) (gridThreePadded_le_zero 652 1932)))))
  have hvalues : 46737087473 + (18407513741 + (0 + (10502675163 + (19502171386 + (0))))) = 95149447763 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0653 : gridKernelSum 4096 1 [653] ≤ 95051580021 := by
  have hh := gridThree_row_le_padded 653 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 653 653 5 ≤ 46639837858 + (18223318905 + (0 + (11340407899 + (18848015359 + (0))))) := by
    exact gridThreePadded_le_step 653 653 4 46639837858 (18223318905 + (0 + (11340407899 + (18848015359 + (0))))) (le_of_eq gridThree_slice_0705) (gridThreePadded_le_step 653 909 3 18223318905 (0 + (11340407899 + (18848015359 + (0)))) (le_of_eq gridThree_slice_0706) (gridThreePadded_le_step 653 1165 2 0 (11340407899 + (18848015359 + (0))) (le_of_eq gridThree_slice_0707) (gridThreePadded_le_step 653 1421 1 11340407899 (18848015359 + (0)) (le_of_eq gridThree_slice_0708) (gridThreePadded_le_step 653 1677 0 18848015359 (0) (le_of_eq gridThree_slice_0709) (gridThreePadded_le_zero 653 1933)))))
  have hvalues : 46639837858 + (18223318905 + (0 + (11340407899 + (18848015359 + (0))))) = 95051580021 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0654 : gridKernelSum 4096 1 [654] ≤ 94954391540 := by
  have hh := gridThree_row_le_padded 654 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 654 654 5 ≤ 46543006333 + (18039679540 + (0 + (12176546766 + (18195158901 + (0))))) := by
    exact gridThreePadded_le_step 654 654 4 46543006333 (18039679540 + (0 + (12176546766 + (18195158901 + (0))))) (le_of_eq gridThree_slice_0710) (gridThreePadded_le_step 654 910 3 18039679540 (0 + (12176546766 + (18195158901 + (0)))) (le_of_eq gridThree_slice_0711) (gridThreePadded_le_step 654 1166 2 0 (12176546766 + (18195158901 + (0))) (le_of_eq gridThree_slice_0712) (gridThreePadded_le_step 654 1422 1 12176546766 (18195158901 + (0)) (le_of_eq gridThree_slice_0713) (gridThreePadded_le_step 654 1678 0 18195158901 (0) (le_of_eq gridThree_slice_0714) (gridThreePadded_le_zero 654 1934)))))
  have hvalues : 46543006333 + (18039679540 + (0 + (12176546766 + (18195158901 + (0))))) = 94954391540 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0655 : gridKernelSum 4096 1 [655] ≤ 94857878903 := by
  have hh := gridThree_row_le_padded 655 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 655 655 5 ≤ 46446590672 + (17856592684 + (0 + (13011101287 + (17543594260 + (0))))) := by
    exact gridThreePadded_le_step 655 655 4 46446590672 (17856592684 + (0 + (13011101287 + (17543594260 + (0))))) (le_of_eq gridThree_slice_0715) (gridThreePadded_le_step 655 911 3 17856592684 (0 + (13011101287 + (17543594260 + (0)))) (le_of_eq gridThree_slice_0716) (gridThreePadded_le_step 655 1167 2 0 (13011101287 + (17543594260 + (0))) (le_of_eq gridThree_slice_0717) (gridThreePadded_le_step 655 1423 1 13011101287 (17543594260 + (0)) (le_of_eq gridThree_slice_0718) (gridThreePadded_le_step 655 1679 0 17543594260 (0) (le_of_eq gridThree_slice_0719) (gridThreePadded_le_zero 655 1935)))))
  have hvalues : 46446590672 + (17856592684 + (0 + (13011101287 + (17543594260 + (0))))) = 94857878903 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0656 : gridKernelSum 4096 1 [656] ≤ 94762038633 := by
  have hh := gridThree_row_le_padded 656 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 656 656 5 ≤ 46350588584 + (17674055435 + (0 + (13844080927 + (16893313687 + (0))))) := by
    exact gridThreePadded_le_step 656 656 4 46350588584 (17674055435 + (0 + (13844080927 + (16893313687 + (0))))) (le_of_eq gridThree_slice_0720) (gridThreePadded_le_step 656 912 3 17674055435 (0 + (13844080927 + (16893313687 + (0)))) (le_of_eq gridThree_slice_0721) (gridThreePadded_le_step 656 1168 2 0 (13844080927 + (16893313687 + (0))) (le_of_eq gridThree_slice_0722) (gridThreePadded_le_step 656 1424 1 13844080927 (16893313687 + (0)) (le_of_eq gridThree_slice_0723) (gridThreePadded_le_step 656 1680 0 16893313687 (0) (le_of_eq gridThree_slice_0724) (gridThreePadded_le_zero 656 1936)))))
  have hvalues : 46350588584 + (17674055435 + (0 + (13844080927 + (16893313687 + (0))))) = 94762038633 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0657 : gridKernelSum 4096 1 [657] ≤ 94666867318 := by
  have hh := gridThree_row_le_padded 657 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 657 657 5 ≤ 46254997823 + (17492064906 + (0 + (14675495084 + (16244309505 + (0))))) := by
    exact gridThreePadded_le_step 657 657 4 46254997823 (17492064906 + (0 + (14675495084 + (16244309505 + (0))))) (le_of_eq gridThree_slice_0725) (gridThreePadded_le_step 657 913 3 17492064906 (0 + (14675495084 + (16244309505 + (0)))) (le_of_eq gridThree_slice_0726) (gridThreePadded_le_step 657 1169 2 0 (14675495084 + (16244309505 + (0))) (le_of_eq gridThree_slice_0727) (gridThreePadded_le_step 657 1425 1 14675495084 (16244309505 + (0)) (le_of_eq gridThree_slice_0728) (gridThreePadded_le_step 657 1681 0 16244309505 (0) (le_of_eq gridThree_slice_0729) (gridThreePadded_le_zero 657 1937)))))
  have hvalues : 46254997823 + (17492064906 + (0 + (14675495084 + (16244309505 + (0))))) = 94666867318 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0658 : gridKernelSum 4096 1 [658] ≤ 94572361582 := by
  have hh := gridThree_row_le_padded 658 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 658 658 5 ≤ 46159816187 + (17310618208 + (0 + (15505353131 + (15596574056 + (0))))) := by
    exact gridThreePadded_le_step 658 658 4 46159816187 (17310618208 + (0 + (15505353131 + (15596574056 + (0))))) (le_of_eq gridThree_slice_0730) (gridThreePadded_le_step 658 914 3 17310618208 (0 + (15505353131 + (15596574056 + (0)))) (le_of_eq gridThree_slice_0731) (gridThreePadded_le_step 658 1170 2 0 (15505353131 + (15596574056 + (0))) (le_of_eq gridThree_slice_0732) (gridThreePadded_le_step 658 1426 1 15505353131 (15596574056 + (0)) (le_of_eq gridThree_slice_0733) (gridThreePadded_le_step 658 1682 0 15596574056 (0) (le_of_eq gridThree_slice_0734) (gridThreePadded_le_zero 658 1938)))))
  have hvalues : 46159816187 + (17310618208 + (0 + (15505353131 + (15596574056 + (0))))) = 94572361582 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0659 : gridKernelSum 4096 1 [659] ≤ 94478518048 := by
  have hh := gridThree_row_le_padded 659 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 659 659 5 ≤ 46065041453 + (17129712498 + (0 + (16333664375 + (14950099722 + (0))))) := by
    exact gridThreePadded_le_step 659 659 4 46065041453 (17129712498 + (0 + (16333664375 + (14950099722 + (0))))) (le_of_eq gridThree_slice_0735) (gridThreePadded_le_step 659 915 3 17129712498 (0 + (16333664375 + (14950099722 + (0)))) (le_of_eq gridThree_slice_0736) (gridThreePadded_le_step 659 1171 2 0 (16333664375 + (14950099722 + (0))) (le_of_eq gridThree_slice_0737) (gridThreePadded_le_step 659 1427 1 16333664375 (14950099722 + (0)) (le_of_eq gridThree_slice_0738) (gridThreePadded_le_step 659 1683 0 14950099722 (0) (le_of_eq gridThree_slice_0739) (gridThreePadded_le_zero 659 1939)))))
  have hvalues : 46065041453 + (17129712498 + (0 + (16333664375 + (14950099722 + (0))))) = 94478518048 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0660 : gridKernelSum 4096 1 [660] ≤ 94385333362 := by
  have hh := gridThree_row_le_padded 660 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 660 660 5 ≤ 45970671417 + (16949344912 + (0 + (17160438071 + (14304878962 + (0))))) := by
    exact gridThreePadded_le_step 660 660 4 45970671417 (16949344912 + (0 + (17160438071 + (14304878962 + (0))))) (le_of_eq gridThree_slice_0740) (gridThreePadded_le_step 660 916 3 16949344912 (0 + (17160438071 + (14304878962 + (0)))) (le_of_eq gridThree_slice_0741) (gridThreePadded_le_step 660 1172 2 0 (17160438071 + (14304878962 + (0))) (le_of_eq gridThree_slice_0742) (gridThreePadded_le_step 660 1428 1 17160438071 (14304878962 + (0)) (le_of_eq gridThree_slice_0743) (gridThreePadded_le_step 660 1684 0 14304878962 (0) (le_of_eq gridThree_slice_0744) (gridThreePadded_le_zero 660 1940)))))
  have hvalues : 45970671417 + (16949344912 + (0 + (17160438071 + (14304878962 + (0))))) = 94385333362 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0661 : gridKernelSum 4096 1 [661] ≤ 94292804250 := by
  have hh := gridThree_row_le_padded 661 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 661 661 5 ≤ 45876703933 + (16769512646 + (0 + (17985683435 + (13660904236 + (0))))) := by
    exact gridThreePadded_le_step 661 661 4 45876703933 (16769512646 + (0 + (17985683435 + (13660904236 + (0))))) (le_of_eq gridThree_slice_0745) (gridThreePadded_le_step 661 917 3 16769512646 (0 + (17985683435 + (13660904236 + (0)))) (le_of_eq gridThree_slice_0746) (gridThreePadded_le_step 661 1173 2 0 (17985683435 + (13660904236 + (0))) (le_of_eq gridThree_slice_0747) (gridThreePadded_le_step 661 1429 1 17985683435 (13660904236 + (0)) (le_of_eq gridThree_slice_0748) (gridThreePadded_le_step 661 1685 0 13660904236 (0) (le_of_eq gridThree_slice_0749) (gridThreePadded_le_zero 661 1941)))))
  have hvalues : 45876703933 + (16769512646 + (0 + (17985683435 + (13660904236 + (0))))) = 94292804250 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0662 : gridKernelSum 4096 1 [662] ≤ 94200927379 := by
  have hh := gridThree_row_le_padded 662 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 662 662 5 ≤ 45783136791 + (16590212893 + (0 + (18809409638 + (13018168057 + (0))))) := by
    exact gridThreePadded_le_step 662 662 4 45783136791 (16590212893 + (0 + (18809409638 + (13018168057 + (0))))) (le_of_eq gridThree_slice_0750) (gridThreePadded_le_step 662 918 3 16590212893 (0 + (18809409638 + (13018168057 + (0)))) (le_of_eq gridThree_slice_0751) (gridThreePadded_le_step 662 1174 2 0 (18809409638 + (13018168057 + (0))) (le_of_eq gridThree_slice_0752) (gridThreePadded_le_step 662 1430 1 18809409638 (13018168057 + (0)) (le_of_eq gridThree_slice_0753) (gridThreePadded_le_step 662 1686 0 13018168057 (0) (le_of_eq gridThree_slice_0754) (gridThreePadded_le_zero 662 1942)))))
  have hvalues : 45783136791 + (16590212893 + (0 + (18809409638 + (13018168057 + (0))))) = 94200927379 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0663 : gridKernelSum 4096 1 [663] ≤ 94109699451 := by
  have hh := gridThree_row_le_padded 663 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 663 663 5 ≤ 45689967870 + (16411442834 + (0 + (19631625769 + (12376662978 + (0))))) := by
    exact gridThreePadded_le_step 663 663 4 45689967870 (16411442834 + (0 + (19631625769 + (12376662978 + (0))))) (le_of_eq gridThree_slice_0755) (gridThreePadded_le_step 663 919 3 16411442834 (0 + (19631625769 + (12376662978 + (0)))) (le_of_eq gridThree_slice_0756) (gridThreePadded_le_step 663 1175 2 0 (19631625769 + (12376662978 + (0))) (le_of_eq gridThree_slice_0757) (gridThreePadded_le_step 663 1431 1 19631625769 (12376662978 + (0)) (le_of_eq gridThree_slice_0758) (gridThreePadded_le_step 663 1687 0 12376662978 (0) (le_of_eq gridThree_slice_0759) (gridThreePadded_le_zero 663 1943)))))
  have hvalues : 45689967870 + (16411442834 + (0 + (19631625769 + (12376662978 + (0))))) = 94109699451 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0664 : gridKernelSum 4096 1 [664] ≤ 94019117249 := by
  have hh := gridThree_row_le_padded 664 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 664 664 5 ≤ 45597195039 + (16233199704 + (0 + (20452340914 + (11736381592 + (0))))) := by
    exact gridThreePadded_le_step 664 664 4 45597195039 (16233199704 + (0 + (20452340914 + (11736381592 + (0))))) (le_of_eq gridThree_slice_0760) (gridThreePadded_le_step 664 920 3 16233199704 (0 + (20452340914 + (11736381592 + (0)))) (le_of_eq gridThree_slice_0761) (gridThreePadded_le_step 664 1176 2 0 (20452340914 + (11736381592 + (0))) (le_of_eq gridThree_slice_0762) (gridThreePadded_le_step 664 1432 1 20452340914 (11736381592 + (0)) (le_of_eq gridThree_slice_0763) (gridThreePadded_le_step 664 1688 0 11736381592 (0) (le_of_eq gridThree_slice_0764) (gridThreePadded_le_zero 664 1944)))))
  have hvalues : 45597195039 + (16233199704 + (0 + (20452340914 + (11736381592 + (0))))) = 94019117249 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0665 : gridKernelSum 4096 1 [665] ≤ 94269741364 := by
  have hh := gridThree_row_le_padded 665 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 665 665 5 ≤ 45504816153 + (16055480790 + (0 + (21393787879 + (11315656542 + (0))))) := by
    exact gridThreePadded_le_step 665 665 4 45504816153 (16055480790 + (0 + (21393787879 + (11315656542 + (0))))) (le_of_eq gridThree_slice_0765) (gridThreePadded_le_step 665 921 3 16055480790 (0 + (21393787879 + (11315656542 + (0)))) (le_of_eq gridThree_slice_0766) (gridThreePadded_le_step 665 1177 2 0 (21393787879 + (11315656542 + (0))) (le_of_eq gridThree_slice_0767) (gridThreePadded_le_step 665 1433 1 21393787879 (11315656542 + (0)) gridThree_slice_upper_0768 (gridThreePadded_le_step 665 1689 0 11315656542 (0) gridThree_slice_upper_0769 (gridThreePadded_le_zero 665 1945)))))
  have hvalues : 45504816153 + (16055480790 + (0 + (21393787879 + (11315656542 + (0))))) = 94269741364 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0666 : gridKernelSum 4096 1 [666] ≤ 94193483227 := by
  have hh := gridThree_row_le_padded 666 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 666 666 5 ≤ 45503160057 + (16010251336 + (0 + (22212087460 + (10467984374 + (0))))) := by
    exact gridThreePadded_le_step 666 666 4 45503160057 (16010251336 + (0 + (22212087460 + (10467984374 + (0))))) gridThree_slice_upper_0770 (gridThreePadded_le_step 666 922 3 16010251336 (0 + (22212087460 + (10467984374 + (0)))) gridThree_slice_upper_0771 (gridThreePadded_le_step 666 1178 2 0 (22212087460 + (10467984374 + (0))) gridThree_slice_upper_0772 (gridThreePadded_le_step 666 1434 1 22212087460 (10467984374 + (0)) gridThree_slice_upper_0773 (gridThreePadded_le_step 666 1690 0 10467984374 (0) gridThree_slice_upper_0774 (gridThreePadded_le_zero 666 1946)))))
  have hvalues : 45503160057 + (16010251336 + (0 + (22212087460 + (10467984374 + (0))))) = 94193483227 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0667 : gridKernelSum 4096 1 [667] ≤ 94313303860 := by
  have hh := gridThree_row_le_padded 667 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 667 667 5 ≤ 45411329961 + (15833343220 + (0 + (23028911510 + (10039719169 + (0))))) := by
    exact gridThreePadded_le_step 667 667 4 45411329961 (15833343220 + (0 + (23028911510 + (10039719169 + (0))))) gridThree_slice_upper_0775 (gridThreePadded_le_step 667 923 3 15833343220 (0 + (23028911510 + (10039719169 + (0)))) gridThree_slice_upper_0776 (gridThreePadded_le_step 667 1179 2 0 (23028911510 + (10039719169 + (0))) gridThree_slice_upper_0777 (gridThreePadded_le_step 667 1435 1 23028911510 (10039719169 + (0)) gridThree_slice_upper_0778 (gridThreePadded_le_step 667 1691 0 10039719169 (0) gridThree_slice_upper_0779 (gridThreePadded_le_zero 667 1947)))))
  have hvalues : 45411329961 + (15833343220 + (0 + (23028911510 + (10039719169 + (0))))) = 94313303860 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0668 : gridKernelSum 4096 1 [668] ≤ 94015939989 := by
  have hh := gridThree_row_le_padded 668 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 668 668 5 ≤ 45319888708 + (15656952193 + (0 + (23844268913 + (9194830175 + (0))))) := by
    exact gridThreePadded_le_step 668 668 4 45319888708 (15656952193 + (0 + (23844268913 + (9194830175 + (0))))) gridThree_slice_upper_0780 (gridThreePadded_le_step 668 924 3 15656952193 (0 + (23844268913 + (9194830175 + (0)))) gridThree_slice_upper_0781 (gridThreePadded_le_step 668 1180 2 0 (23844268913 + (9194830175 + (0))) gridThree_slice_upper_0782 (gridThreePadded_le_step 668 1436 1 23844268913 (9194830175 + (0)) gridThree_slice_upper_0783 (gridThreePadded_le_step 668 1692 0 9194830175 (0) gridThree_slice_upper_0784 (gridThreePadded_le_zero 668 1948)))))
  have hvalues : 45319888708 + (15656952193 + (0 + (23844268913 + (9194830175 + (0))))) = 94015939989 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0669 : gridKernelSum 4096 1 [669] ≤ 94136646472 := by
  have hh := gridThree_row_le_padded 669 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 669 669 5 ≤ 45228834227 + (15481075548 + (0 + (24658168490 + (8768568207 + (0))))) := by
    exact gridThreePadded_le_step 669 669 4 45228834227 (15481075548 + (0 + (24658168490 + (8768568207 + (0))))) gridThree_slice_upper_0785 (gridThreePadded_le_step 669 925 3 15481075548 (0 + (24658168490 + (8768568207 + (0)))) gridThree_slice_upper_0786 (gridThreePadded_le_step 669 1181 2 0 (24658168490 + (8768568207 + (0))) gridThree_slice_upper_0787 (gridThreePadded_le_step 669 1437 1 24658168490 (8768568207 + (0)) gridThree_slice_upper_0788 (gridThreePadded_le_step 669 1693 0 8768568207 (0) gridThree_slice_upper_0789 (gridThreePadded_le_zero 669 1949)))))
  have hvalues : 45228834227 + (15481075548 + (0 + (24658168490 + (8768568207 + (0))))) = 94136646472 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0670 : gridKernelSum 4096 1 [670] ≤ 93840924915 := by
  have hh := gridThree_row_le_padded 670 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 670 670 5 ≤ 45138164471 + (15305710624 + (0 + (25470619062 + (7926430758 + (0))))) := by
    exact gridThreePadded_le_step 670 670 4 45138164471 (15305710624 + (0 + (25470619062 + (7926430758 + (0))))) gridThree_slice_upper_0790 (gridThreePadded_le_step 670 926 3 15305710624 (0 + (25470619062 + (7926430758 + (0)))) gridThree_slice_upper_0791 (gridThreePadded_le_step 670 1182 2 0 (25470619062 + (7926430758 + (0))) gridThree_slice_upper_0792 (gridThreePadded_le_step 670 1438 1 25470619062 (7926430758 + (0)) gridThree_slice_upper_0793 (gridThreePadded_le_step 670 1694 0 7926430758 (0) gridThree_slice_upper_0794 (gridThreePadded_le_zero 670 1950)))))
  have hvalues : 45138164471 + (15305710624 + (0 + (25470619062 + (7926430758 + (0))))) = 93840924915 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0671 : gridKernelSum 4096 1 [671] ≤ 93962507444 := by
  have hh := gridThree_row_le_padded 671 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 671 671 5 ≤ 45047877399 + (15130854734 + (0 + (26281629354 + (7502145957 + (0))))) := by
    exact gridThreePadded_le_step 671 671 4 45047877399 (15130854734 + (0 + (26281629354 + (7502145957 + (0))))) gridThree_slice_upper_0795 (gridThreePadded_le_step 671 927 3 15130854734 (0 + (26281629354 + (7502145957 + (0)))) gridThree_slice_upper_0796 (gridThreePadded_le_step 671 1183 2 0 (26281629354 + (7502145957 + (0))) gridThree_slice_upper_0797 (gridThreePadded_le_step 671 1439 1 26281629354 (7502145957 + (0)) gridThree_slice_upper_0798 (gridThreePadded_le_step 671 1695 0 7502145957 (0) gridThree_slice_upper_0799 (gridThreePadded_le_zero 671 1951)))))
  have hvalues : 45047877399 + (15130854734 + (0 + (26281629354 + (7502145957 + (0))))) = 93962507444 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0672 : gridKernelSum 4096 1 [672] ≤ 93668413060 := by
  have hh := gridThree_row_le_padded 672 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 672 672 5 ≤ 44957970997 + (14956505253 + (0 + (27091208070 + (6662728740 + (0))))) := by
    exact gridThreePadded_le_step 672 672 4 44957970997 (14956505253 + (0 + (27091208070 + (6662728740 + (0))))) gridThree_slice_upper_0800 (gridThreePadded_le_step 672 928 3 14956505253 (0 + (27091208070 + (6662728740 + (0)))) gridThree_slice_upper_0801 (gridThreePadded_le_step 672 1184 2 0 (27091208070 + (6662728740 + (0))) gridThree_slice_upper_0802 (gridThreePadded_le_step 672 1440 1 27091208070 (6662728740 + (0)) gridThree_slice_upper_0803 (gridThreePadded_le_step 672 1696 0 6662728740 (0) gridThree_slice_upper_0804 (gridThreePadded_le_zero 672 1952)))))
  have hvalues : 44957970997 + (14956505253 + (0 + (27091208070 + (6662728740 + (0))))) = 93668413060 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0673 : gridKernelSum 4096 1 [673] ≤ 93790861997 := by
  have hh := gridThree_row_le_padded 673 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 673 673 5 ≤ 44868443251 + (14782659539 + (0 + (27899363883 + (6240395324 + (0))))) := by
    exact gridThreePadded_le_step 673 673 4 44868443251 (14782659539 + (0 + (27899363883 + (6240395324 + (0))))) gridThree_slice_upper_0805 (gridThreePadded_le_step 673 929 3 14782659539 (0 + (27899363883 + (6240395324 + (0)))) gridThree_slice_upper_0806 (gridThreePadded_le_step 673 1185 2 0 (27899363883 + (6240395324 + (0))) gridThree_slice_upper_0807 (gridThreePadded_le_step 673 1441 1 27899363883 (6240395324 + (0)) gridThree_slice_upper_0808 (gridThreePadded_le_step 673 1697 0 6240395324 (0) gridThree_slice_upper_0809 (gridThreePadded_le_zero 673 1953)))))
  have hvalues : 44868443251 + (14782659539 + (0 + (27899363883 + (6240395324 + (0))))) = 93790861997 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0674 : gridKernelSum 4096 1 [674] ≤ 93498379855 := by
  have hh := gridThree_row_le_padded 674 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 674 674 5 ≤ 44779292158 + (14609314971 + (0 + (28706105384 + (5403667342 + (0))))) := by
    exact gridThreePadded_le_step 674 674 4 44779292158 (14609314971 + (0 + (28706105384 + (5403667342 + (0))))) gridThree_slice_upper_0810 (gridThreePadded_le_step 674 930 3 14609314971 (0 + (28706105384 + (5403667342 + (0)))) gridThree_slice_upper_0811 (gridThreePadded_le_step 674 1186 2 0 (28706105384 + (5403667342 + (0))) gridThree_slice_upper_0812 (gridThreePadded_le_step 674 1442 1 28706105384 (5403667342 + (0)) gridThree_slice_upper_0813 (gridThreePadded_le_step 674 1698 0 5403667342 (0) gridThree_slice_upper_0814 (gridThreePadded_le_zero 674 1954)))))
  have hvalues : 44779292158 + (14609314971 + (0 + (28706105384 + (5403667342 + (0))))) = 93498379855 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0675 : gridKernelSum 4096 1 [675] ≤ 93621685632 := by
  have hh := gridThree_row_le_padded 675 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 675 675 5 ≤ 44690515736 + (14436468958 + (0 + (29511441146 + (4983259792 + (0))))) := by
    exact gridThreePadded_le_step 675 675 4 44690515736 (14436468958 + (0 + (29511441146 + (4983259792 + (0))))) gridThree_slice_upper_0815 (gridThreePadded_le_step 675 931 3 14436468958 (0 + (29511441146 + (4983259792 + (0)))) gridThree_slice_upper_0816 (gridThreePadded_le_step 675 1187 2 0 (29511441146 + (4983259792 + (0))) gridThree_slice_upper_0817 (gridThreePadded_le_step 675 1443 1 29511441146 (4983259792 + (0)) gridThree_slice_upper_0818 (gridThreePadded_le_step 675 1699 0 4983259792 (0) gridThree_slice_upper_0819 (gridThreePadded_le_zero 675 1955)))))
  have hvalues : 44690515736 + (14436468958 + (0 + (29511441146 + (4983259792 + (0))))) = 93621685632 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0676 : gridKernelSum 4096 1 [676] ≤ 93330801024 := by
  have hh := gridThree_row_le_padded 676 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 676 676 5 ≤ 44602112036 + (14264118922 + (0 + (30315379700 + (4149190366 + (0))))) := by
    exact gridThreePadded_le_step 676 676 4 44602112036 (14264118922 + (0 + (30315379700 + (4149190366 + (0))))) gridThree_slice_upper_0820 (gridThreePadded_le_step 676 932 3 14264118922 (0 + (30315379700 + (4149190366 + (0)))) gridThree_slice_upper_0821 (gridThreePadded_le_step 676 1188 2 0 (30315379700 + (4149190366 + (0))) gridThree_slice_upper_0822 (gridThreePadded_le_step 676 1444 1 30315379700 (4149190366 + (0)) gridThree_slice_upper_0823 (gridThreePadded_le_step 676 1700 0 4149190366 (0) gridThree_slice_upper_0824 (gridThreePadded_le_zero 676 1956)))))
  have hvalues : 44602112036 + (14264118922 + (0 + (30315379700 + (4149190366 + (0))))) = 93330801024 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0677 : gridKernelSum 4096 1 [677] ≤ 93454954276 := by
  have hh := gridThree_row_le_padded 677 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 677 677 5 ≤ 44514079077 + (14092262273 + (0 + (31117929510 + (3730683416 + (0))))) := by
    exact gridThreePadded_le_step 677 677 4 44514079077 (14092262273 + (0 + (31117929510 + (3730683416 + (0))))) gridThree_slice_upper_0825 (gridThreePadded_le_step 677 933 3 14092262273 (0 + (31117929510 + (3730683416 + (0)))) gridThree_slice_upper_0826 (gridThreePadded_le_step 677 1189 2 0 (31117929510 + (3730683416 + (0))) gridThree_slice_upper_0827 (gridThreePadded_le_step 677 1445 1 31117929510 (3730683416 + (0)) gridThree_slice_upper_0828 (gridThreePadded_le_step 677 1701 0 3730683416 (0) gridThree_slice_upper_0829 (gridThreePadded_le_zero 677 1957)))))
  have hvalues : 44514079077 + (14092262273 + (0 + (31117929510 + (3730683416 + (0))))) = 93454954276 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0678 : gridKernelSum 4096 1 [678] ≤ 93165652603 := by
  have hh := gridThree_row_le_padded 678 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 678 678 5 ≤ 44426414935 + (13920896473 + (0 + (31919099025 + (2899242170 + (0))))) := by
    exact gridThreePadded_le_step 678 678 4 44426414935 (13920896473 + (0 + (31919099025 + (2899242170 + (0))))) gridThree_slice_upper_0830 (gridThreePadded_le_step 678 934 3 13920896473 (0 + (31919099025 + (2899242170 + (0)))) gridThree_slice_upper_0831 (gridThreePadded_le_step 678 1190 2 0 (31919099025 + (2899242170 + (0))) gridThree_slice_upper_0832 (gridThreePadded_le_step 678 1446 1 31919099025 (2899242170 + (0)) gridThree_slice_upper_0833 (gridThreePadded_le_step 678 1702 0 2899242170 (0) gridThree_slice_upper_0834 (gridThreePadded_le_zero 678 1958)))))
  have hvalues : 44426414935 + (13920896473 + (0 + (31919099025 + (2899242170 + (0))))) = 93165652603 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0679 : gridKernelSum 4096 1 [679] ≤ 93290644113 := by
  have hh := gridThree_row_le_padded 679 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 679 679 5 ≤ 44339117678 + (13750018981 + (0 + (32718896625 + (2482610829 + (0))))) := by
    exact gridThreePadded_le_step 679 679 4 44339117678 (13750018981 + (0 + (32718896625 + (2482610829 + (0))))) gridThree_slice_upper_0835 (gridThreePadded_le_step 679 935 3 13750018981 (0 + (32718896625 + (2482610829 + (0)))) gridThree_slice_upper_0836 (gridThreePadded_le_step 679 1191 2 0 (32718896625 + (2482610829 + (0))) gridThree_slice_upper_0837 (gridThreePadded_le_step 679 1447 1 32718896625 (2482610829 + (0)) gridThree_slice_upper_0838 (gridThreePadded_le_step 679 1703 0 2482610829 (0) gridThree_slice_upper_0839 (gridThreePadded_le_zero 679 1959)))))
  have hvalues : 44339117678 + (13750018981 + (0 + (32718896625 + (2482610829 + (0))))) = 93290644113 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0680 : gridKernelSum 4096 1 [680] ≤ 93002911028 := by
  have hh := gridThree_row_le_padded 680 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 680 680 5 ≤ 44252185390 + (13579627278 + (0 + (33517330673 + (1653767687 + (0))))) := by
    exact gridThreePadded_le_step 680 680 4 44252185390 (13579627278 + (0 + (33517330673 + (1653767687 + (0))))) gridThree_slice_upper_0840 (gridThreePadded_le_step 680 936 3 13579627278 (0 + (33517330673 + (1653767687 + (0)))) gridThree_slice_upper_0841 (gridThreePadded_le_step 680 1192 2 0 (33517330673 + (1653767687 + (0))) gridThree_slice_upper_0842 (gridThreePadded_le_step 680 1448 1 33517330673 (1653767687 + (0)) gridThree_slice_upper_0843 (gridThreePadded_le_step 680 1704 0 1653767687 (0) gridThree_slice_upper_0844 (gridThreePadded_le_zero 680 1960)))))
  have hvalues : 44252185390 + (13579627278 + (0 + (33517330673 + (1653767687 + (0))))) = 93002911028 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0681 : gridKernelSum 4096 1 [681] ≤ 93128731691 := by
  have hh := gridThree_row_le_padded 681 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 681 681 5 ≤ 44165616170 + (13409718845 + (0 + (34314409465 + (1238987211 + (0))))) := by
    exact gridThreePadded_le_step 681 681 4 44165616170 (13409718845 + (0 + (34314409465 + (1238987211 + (0))))) gridThree_slice_upper_0845 (gridThreePadded_le_step 681 937 3 13409718845 (0 + (34314409465 + (1238987211 + (0)))) gridThree_slice_upper_0846 (gridThreePadded_le_step 681 1193 2 0 (34314409465 + (1238987211 + (0))) gridThree_slice_upper_0847 (gridThreePadded_le_step 681 1449 1 34314409465 (1238987211 + (0)) gridThree_slice_upper_0848 (gridThreePadded_le_step 681 1705 0 1238987211 (0) gridThree_slice_upper_0849 (gridThreePadded_le_zero 681 1961)))))
  have hvalues : 44165616170 + (13409718845 + (0 + (34314409465 + (1238987211 + (0))))) = 93128731691 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0682 : gridKernelSum 4096 1 [682] ≤ 92842552981 := by
  have hh := gridThree_row_le_padded 682 5 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 682 682 5 ≤ 44079408126 + (13240291192 + (0 + (35110141265 + (412712398 + (0))))) := by
    exact gridThreePadded_le_step 682 682 4 44079408126 (13240291192 + (0 + (35110141265 + (412712398 + (0))))) gridThree_slice_upper_0850 (gridThreePadded_le_step 682 938 3 13240291192 (0 + (35110141265 + (412712398 + (0)))) gridThree_slice_upper_0851 (gridThreePadded_le_step 682 1194 2 0 (35110141265 + (412712398 + (0))) gridThree_slice_upper_0852 (gridThreePadded_le_step 682 1450 1 35110141265 (412712398 + (0)) gridThree_slice_upper_0853 (gridThreePadded_le_step 682 1706 0 412712398 (0) gridThree_slice_upper_0854 (gridThreePadded_le_zero 682 1962)))))
  have hvalues : 44079408126 + (13240291192 + (0 + (35110141265 + (412712398 + (0))))) = 92842552981 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0683 : gridKernelSum 4096 1 [683] ≤ 92969193848 := by
  have hh := gridThree_row_le_padded 683 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 683 683 4 ≤ 43993559397 + (13071341847 + (0 + (35904292604 + (0)))) := by
    exact gridThreePadded_le_step 683 683 3 43993559397 (13071341847 + (0 + (35904292604 + (0)))) gridThree_slice_upper_0855 (gridThreePadded_le_step 683 939 2 13071341847 (0 + (35904292604 + (0))) gridThree_slice_upper_0856 (gridThreePadded_le_step 683 1195 1 0 (35904292604 + (0)) gridThree_slice_upper_0857 (gridThreePadded_le_step 683 1451 0 35904292604 (0) gridThree_slice_upper_0858 (gridThreePadded_le_zero 683 1707))))
  have hvalues : 43993559397 + (13071341847 + (0 + (35904292604 + (0)))) = 92969193848 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0684 : gridKernelSum 4096 1 [684] ≤ 92684555536 := by
  have hh := gridThree_row_le_padded 684 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 684 684 4 ≤ 43908068103 + (12902868341 + (0 + (35873619092 + (0)))) := by
    exact gridThreePadded_le_step 684 684 3 43908068103 (12902868341 + (0 + (35873619092 + (0)))) gridThree_slice_upper_0859 (gridThreePadded_le_step 684 940 2 12902868341 (0 + (35873619092 + (0))) gridThree_slice_upper_0860 (gridThreePadded_le_step 684 1196 1 0 (35873619092 + (0)) gridThree_slice_upper_0861 (gridThreePadded_le_step 684 1452 0 35873619092 (0) gridThree_slice_upper_0862 (gridThreePadded_le_zero 684 1708))))
  have hvalues : 43908068103 + (12902868341 + (0 + (35873619092 + (0)))) = 92684555536 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0685 : gridKernelSum 4096 1 [685] ≤ 92812007776 := by
  have hh := gridThree_row_le_padded 685 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 685 685 4 ≤ 43822932407 + (12734868233 + (0 + (36254207136 + (0)))) := by
    exact gridThreePadded_le_step 685 685 3 43822932407 (12734868233 + (0 + (36254207136 + (0)))) gridThree_slice_upper_0863 (gridThreePadded_le_step 685 941 2 12734868233 (0 + (36254207136 + (0))) gridThree_slice_upper_0864 (gridThreePadded_le_step 685 1197 1 0 (36254207136 + (0)) gridThree_slice_upper_0865 (gridThreePadded_le_step 685 1453 0 36254207136 (0) gridThree_slice_upper_0866 (gridThreePadded_le_zero 685 1709))))
  have hvalues : 43822932407 + (12734868233 + (0 + (36254207136 + (0)))) = 92812007776 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0686 : gridKernelSum 4096 1 [686] ≤ 92528896019 := by
  have hh := gridThree_row_le_padded 686 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 686 686 4 ≤ 43738150464 + (12567339065 + (0 + (36223406490 + (0)))) := by
    exact gridThreePadded_le_step 686 686 3 43738150464 (12567339065 + (0 + (36223406490 + (0)))) gridThree_slice_upper_0867 (gridThreePadded_le_step 686 942 2 12567339065 (0 + (36223406490 + (0))) gridThree_slice_upper_0868 (gridThreePadded_le_step 686 1198 1 0 (36223406490 + (0)) gridThree_slice_upper_0869 (gridThreePadded_le_step 686 1454 0 36223406490 (0) gridThree_slice_upper_0870 (gridThreePadded_le_zero 686 1710))))
  have hvalues : 43738150464 + (12567339065 + (0 + (36223406490 + (0)))) = 92528896019 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0687 : gridKernelSum 4096 1 [687] ≤ 92657150946 := by
  have hh := gridThree_row_le_padded 687 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 687 687 4 ≤ 43653720465 + (12400278440 + (0 + (36603152041 + (0)))) := by
    exact gridThreePadded_le_step 687 687 3 43653720465 (12400278440 + (0 + (36603152041 + (0)))) gridThree_slice_upper_0871 (gridThreePadded_le_step 687 943 2 12400278440 (0 + (36603152041 + (0))) gridThree_slice_upper_0872 (gridThreePadded_le_step 687 1199 1 0 (36603152041 + (0)) gridThree_slice_upper_0873 (gridThreePadded_le_step 687 1455 0 36603152041 (0) gridThree_slice_upper_0874 (gridThreePadded_le_zero 687 1711))))
  have hvalues : 43653720465 + (12400278440 + (0 + (36603152041 + (0)))) = 92657150946 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0688 : gridKernelSum 4096 1 [688] ≤ 92375552091 := by
  have hh := gridThree_row_le_padded 688 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 688 688 4 ≤ 43569640567 + (12233683942 + (0 + (36572227582 + (0)))) := by
    exact gridThreePadded_le_step 688 688 3 43569640567 (12233683942 + (0 + (36572227582 + (0)))) gridThree_slice_upper_0875 (gridThreePadded_le_step 688 944 2 12233683942 (0 + (36572227582 + (0))) gridThree_slice_upper_0876 (gridThreePadded_le_step 688 1200 1 0 (36572227582 + (0)) gridThree_slice_upper_0877 (gridThreePadded_le_step 688 1456 0 36572227582 (0) gridThree_slice_upper_0878 (gridThreePadded_le_zero 688 1712))))
  have hvalues : 43569640567 + (12233683942 + (0 + (36572227582 + (0)))) = 92375552091 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0689 : gridKernelSum 4096 1 [689] ≤ 92504601125 := by
  have hh := gridThree_row_le_padded 689 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 689 689 4 ≤ 43485908995 + (12067553176 + (0 + (36951138954 + (0)))) := by
    exact gridThreePadded_le_step 689 689 3 43485908995 (12067553176 + (0 + (36951138954 + (0)))) gridThree_slice_upper_0879 (gridThreePadded_le_step 689 945 2 12067553176 (0 + (36951138954 + (0))) gridThree_slice_upper_0880 (gridThreePadded_le_step 689 1201 1 0 (36951138954 + (0)) gridThree_slice_upper_0881 (gridThreePadded_le_step 689 1457 0 36951138954 (0) gridThree_slice_upper_0882 (gridThreePadded_le_zero 689 1713))))
  have hvalues : 43485908995 + (12067553176 + (0 + (36951138954 + (0)))) = 92504601125 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0690 : gridKernelSum 4096 1 [690] ≤ 92224501712 := by
  have hh := gridThree_row_le_padded 690 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 690 690 4 ≤ 43402523962 + (11901883767 + (0 + (36920093983 + (0)))) := by
    exact gridThreePadded_le_step 690 690 3 43402523962 (11901883767 + (0 + (36920093983 + (0)))) gridThree_slice_upper_0883 (gridThreePadded_le_step 690 946 2 11901883767 (0 + (36920093983 + (0))) gridThree_slice_upper_0884 (gridThreePadded_le_step 690 1202 1 0 (36920093983 + (0)) gridThree_slice_upper_0885 (gridThreePadded_le_step 690 1458 0 36920093983 (0) gridThree_slice_upper_0886 (gridThreePadded_le_zero 690 1714))))
  have hvalues : 43402523962 + (11901883767 + (0 + (36920093983 + (0)))) = 92224501712 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0691 : gridKernelSum 4096 1 [691] ≤ 92354336426 := by
  have hh := gridThree_row_le_padded 691 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 691 691 4 ≤ 43319483672 + (11736673349 + (0 + (37298179405 + (0)))) := by
    exact gridThreePadded_le_step 691 691 3 43319483672 (11736673349 + (0 + (37298179405 + (0)))) gridThree_slice_upper_0887 (gridThreePadded_le_step 691 947 2 11736673349 (0 + (37298179405 + (0))) gridThree_slice_upper_0888 (gridThreePadded_le_step 691 1203 1 0 (37298179405 + (0)) gridThree_slice_upper_0889 (gridThreePadded_le_step 691 1459 0 37298179405 (0) gridThree_slice_upper_0890 (gridThreePadded_le_zero 691 1715))))
  have hvalues : 43319483672 + (11736673349 + (0 + (37298179405 + (0)))) = 92354336426 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0692 : gridKernelSum 4096 1 [692] ≤ 92075723116 := by
  have hh := gridThree_row_le_padded 692 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 692 692 4 ≤ 43236786379 + (11571919577 + (0 + (37267017160 + (0)))) := by
    exact gridThreePadded_le_step 692 692 3 43236786379 (11571919577 + (0 + (37267017160 + (0)))) gridThree_slice_upper_0891 (gridThreePadded_le_step 692 948 2 11571919577 (0 + (37267017160 + (0))) gridThree_slice_upper_0892 (gridThreePadded_le_step 692 1204 1 0 (37267017160 + (0)) gridThree_slice_upper_0893 (gridThreePadded_le_step 692 1460 0 37267017160 (0) gridThree_slice_upper_0894 (gridThreePadded_le_zero 692 1716))))
  have hvalues : 43236786379 + (11571919577 + (0 + (37267017160 + (0)))) = 92075723116 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0693 : gridKernelSum 4096 1 [693] ≤ 92206335229 := by
  have hh := gridThree_row_le_padded 693 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 693 693 4 ≤ 43154430326 + (11407620106 + (0 + (37644284797 + (0)))) := by
    exact gridThreePadded_le_step 693 693 3 43154430326 (11407620106 + (0 + (37644284797 + (0)))) gridThree_slice_upper_0895 (gridThreePadded_le_step 693 949 2 11407620106 (0 + (37644284797 + (0))) gridThree_slice_upper_0896 (gridThreePadded_le_step 693 1205 1 0 (37644284797 + (0)) gridThree_slice_upper_0897 (gridThreePadded_le_step 693 1461 0 37644284797 (0) gridThree_slice_upper_0898 (gridThreePadded_le_zero 693 1717))))
  have hvalues : 43154430326 + (11407620106 + (0 + (37644284797 + (0)))) = 92206335229 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0694 : gridKernelSum 4096 1 [694] ≤ 91929194877 := by
  have hh := gridThree_row_le_padded 694 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 694 694 4 ≤ 43072413787 + (11243772613 + (0 + (37613008477 + (0)))) := by
    exact gridThreePadded_le_step 694 694 3 43072413787 (11243772613 + (0 + (37613008477 + (0)))) gridThree_slice_upper_0899 (gridThreePadded_le_step 694 950 2 11243772613 (0 + (37613008477 + (0))) gridThree_slice_upper_0900 (gridThreePadded_le_step 694 1206 1 0 (37613008477 + (0)) gridThree_slice_upper_0901 (gridThreePadded_le_step 694 1462 0 37613008477 (0) gridThree_slice_upper_0902 (gridThreePadded_le_zero 694 1718))))
  have hvalues : 43072413787 + (11243772613 + (0 + (37613008477 + (0)))) = 91929194877 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0695 : gridKernelSum 4096 1 [695] ≤ 92060576196 := by
  have hh := gridThree_row_le_padded 695 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 695 695 4 ≤ 42990735000 + (11080374789 + (0 + (37989466407 + (0)))) := by
    exact gridThreePadded_le_step 695 695 3 42990735000 (11080374789 + (0 + (37989466407 + (0)))) gridThree_slice_upper_0903 (gridThreePadded_le_step 695 951 2 11080374789 (0 + (37989466407 + (0))) gridThree_slice_upper_0904 (gridThreePadded_le_step 695 1207 1 0 (37989466407 + (0)) gridThree_slice_upper_0905 (gridThreePadded_le_step 695 1463 0 37989466407 (0) gridThree_slice_upper_0906 (gridThreePadded_le_zero 695 1719))))
  have hvalues : 42990735000 + (11080374789 + (0 + (37989466407 + (0)))) = 92060576196 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0696 : gridKernelSum 4096 1 [696] ≤ 91784895812 := by
  have hh := gridThree_row_le_padded 696 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 696 696 4 ≤ 42909392279 + (10917424346 + (0 + (37958079187 + (0)))) := by
    exact gridThreePadded_le_step 696 696 3 42909392279 (10917424346 + (0 + (37958079187 + (0)))) gridThree_slice_upper_0907 (gridThreePadded_le_step 696 952 2 10917424346 (0 + (37958079187 + (0))) gridThree_slice_upper_0908 (gridThreePadded_le_step 696 1208 1 0 (37958079187 + (0)) gridThree_slice_upper_0909 (gridThreePadded_le_step 696 1464 0 37958079187 (0) gridThree_slice_upper_0910 (gridThreePadded_le_zero 696 1720))))
  have hvalues : 42909392279 + (10917424346 + (0 + (37958079187 + (0)))) = 91784895812 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0697 : gridKernelSum 4096 1 [697] ≤ 91917038293 := by
  have hh := gridThree_row_le_padded 697 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 697 697 4 ≤ 42828383912 + (10754918985 + (0 + (38333735396 + (0)))) := by
    exact gridThreePadded_le_step 697 697 3 42828383912 (10754918985 + (0 + (38333735396 + (0)))) gridThree_slice_upper_0911 (gridThreePadded_le_step 697 953 2 10754918985 (0 + (38333735396 + (0))) gridThree_slice_upper_0912 (gridThreePadded_le_step 697 1209 1 0 (38333735396 + (0)) gridThree_slice_upper_0913 (gridThreePadded_le_step 697 1465 0 38333735396 (0) gridThree_slice_upper_0914 (gridThreePadded_le_zero 697 1721))))
  have hvalues : 42828383912 + (10754918985 + (0 + (38333735396 + (0)))) = 91917038293 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0698 : gridKernelSum 4096 1 [698] ≤ 91642805047 := by
  have hh := gridThree_row_le_padded 698 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 698 698 4 ≤ 42747708204 + (10592856450 + (0 + (38302240393 + (0)))) := by
    exact gridThreePadded_le_step 698 698 3 42747708204 (10592856450 + (0 + (38302240393 + (0)))) gridThree_slice_upper_0915 (gridThreePadded_le_step 698 954 2 10592856450 (0 + (38302240393 + (0))) gridThree_slice_upper_0916 (gridThreePadded_le_step 698 1210 1 0 (38302240393 + (0)) gridThree_slice_upper_0917 (gridThreePadded_le_step 698 1466 0 38302240393 (0) gridThree_slice_upper_0918 (gridThreePadded_le_zero 698 1722))))
  have hvalues : 42747708204 + (10592856450 + (0 + (38302240393 + (0)))) = 91642805047 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0699 : gridKernelSum 4096 1 [699] ≤ 91775700736 := by
  have hh := gridThree_row_le_padded 699 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 699 699 4 ≤ 42667363465 + (10431234469 + (0 + (38677102802 + (0)))) := by
    exact gridThreePadded_le_step 699 699 3 42667363465 (10431234469 + (0 + (38677102802 + (0)))) gridThree_slice_upper_0919 (gridThreePadded_le_step 699 955 2 10431234469 (0 + (38677102802 + (0))) gridThree_slice_upper_0920 (gridThreePadded_le_step 699 1211 1 0 (38677102802 + (0)) gridThree_slice_upper_0921 (gridThreePadded_le_step 699 1467 0 38677102802 (0) gridThree_slice_upper_0922 (gridThreePadded_le_zero 699 1723))))
  have hvalues : 42667363465 + (10431234469 + (0 + (38677102802 + (0)))) = 91775700736 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0700 : gridKernelSum 4096 1 [700] ≤ 91502901962 := by
  have hh := gridThree_row_le_padded 700 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 700 700 4 ≤ 42587348024 + (10270050809 + (0 + (38645503129 + (0)))) := by
    exact gridThreePadded_le_step 700 700 3 42587348024 (10270050809 + (0 + (38645503129 + (0)))) gridThree_slice_upper_0923 (gridThreePadded_le_step 700 956 2 10270050809 (0 + (38645503129 + (0))) gridThree_slice_upper_0924 (gridThreePadded_le_step 700 1212 1 0 (38645503129 + (0)) gridThree_slice_upper_0925 (gridThreePadded_le_step 700 1468 0 38645503129 (0) gridThree_slice_upper_0926 (gridThreePadded_le_zero 700 1724))))
  have hvalues : 42587348024 + (10270050809 + (0 + (38645503129 + (0)))) = 91502901962 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0701 : gridKernelSum 4096 1 [701] ≤ 91636543074 := by
  have hh := gridThree_row_le_padded 701 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 701 701 4 ≤ 42507660254 + (10109303235 + (0 + (39019579585 + (0)))) := by
    exact gridThreePadded_le_step 701 701 3 42507660254 (10109303235 + (0 + (39019579585 + (0)))) gridThree_slice_upper_0927 (gridThreePadded_le_step 701 957 2 10109303235 (0 + (39019579585 + (0))) gridThree_slice_upper_0928 (gridThreePadded_le_step 701 1213 1 0 (39019579585 + (0)) gridThree_slice_upper_0929 (gridThreePadded_le_step 701 1469 0 39019579585 (0) gridThree_slice_upper_0930 (gridThreePadded_le_zero 701 1725))))
  have hvalues : 42507660254 + (10109303235 + (0 + (39019579585 + (0)))) = 91636543074 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0702 : gridKernelSum 4096 1 [702] ≤ 91365166274 := by
  have hh := gridThree_row_le_padded 702 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 702 702 4 ≤ 42428298460 + (9948989527 + (0 + (38987878287 + (0)))) := by
    exact gridThreePadded_le_step 702 702 3 42428298460 (9948989527 + (0 + (38987878287 + (0)))) gridThree_slice_upper_0931 (gridThreePadded_le_step 702 958 2 9948989527 (0 + (38987878287 + (0))) gridThree_slice_upper_0932 (gridThreePadded_le_step 702 1214 1 0 (38987878287 + (0)) gridThree_slice_upper_0933 (gridThreePadded_le_step 702 1470 0 38987878287 (0) gridThree_slice_upper_0934 (gridThreePadded_le_zero 702 1726))))
  have hvalues : 42428298460 + (9948989527 + (0 + (38987878287 + (0)))) = 91365166274 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0703 : gridKernelSum 4096 1 [703] ≤ 91499545077 := by
  have hh := gridThree_row_le_padded 703 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 703 703 4 ≤ 42349261036 + (9789107486 + (0 + (39361176555 + (0)))) := by
    exact gridThreePadded_le_step 703 703 3 42349261036 (9789107486 + (0 + (39361176555 + (0)))) gridThree_slice_upper_0935 (gridThreePadded_le_step 703 959 2 9789107486 (0 + (39361176555 + (0))) gridThree_slice_upper_0936 (gridThreePadded_le_step 703 1215 1 0 (39361176555 + (0)) gridThree_slice_upper_0937 (gridThreePadded_le_step 703 1471 0 39361176555 (0) gridThree_slice_upper_0938 (gridThreePadded_le_zero 703 1727))))
  have hvalues : 42349261036 + (9789107486 + (0 + (39361176555 + (0)))) = 91499545077 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0704 : gridKernelSum 4096 1 [704] ≤ 91229577910 := by
  have hh := gridThree_row_le_padded 704 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 704 704 4 ≤ 42270546350 + (9629654913 + (0 + (39329376647 + (0)))) := by
    exact gridThreePadded_le_step 704 704 3 42270546350 (9629654913 + (0 + (39329376647 + (0)))) gridThree_slice_upper_0939 (gridThreePadded_le_step 704 960 2 9629654913 (0 + (39329376647 + (0))) gridThree_slice_upper_0940 (gridThreePadded_le_step 704 1216 1 0 (39329376647 + (0)) gridThree_slice_upper_0941 (gridThreePadded_le_step 704 1472 0 39329376647 (0) gridThree_slice_upper_0942 (gridThreePadded_le_zero 704 1728))))
  have hvalues : 42270546350 + (9629654913 + (0 + (39329376647 + (0)))) = 91229577910 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0705 : gridKernelSum 4096 1 [705] ≤ 91364686813 := by
  have hh := gridThree_row_le_padded 705 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 705 705 4 ≤ 42192152767 + (9470629621 + (0 + (39701904425 + (0)))) := by
    exact gridThreePadded_le_step 705 705 3 42192152767 (9470629621 + (0 + (39701904425 + (0)))) gridThree_slice_upper_0943 (gridThreePadded_le_step 705 961 2 9470629621 (0 + (39701904425 + (0))) gridThree_slice_upper_0944 (gridThreePadded_le_step 705 1217 1 0 (39701904425 + (0)) gridThree_slice_upper_0945 (gridThreePadded_le_step 705 1473 0 39701904425 (0) gridThree_slice_upper_0946 (gridThreePadded_le_zero 705 1729))))
  have hvalues : 42192152767 + (9470629621 + (0 + (39701904425 + (0)))) = 91364686813 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0706 : gridKernelSum 4096 1 [706] ≤ 91096117047 := by
  have hh := gridThree_row_le_padded 706 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 706 706 4 ≤ 42114078703 + (9312029449 + (0 + (39670008895 + (0)))) := by
    exact gridThreePadded_le_step 706 706 3 42114078703 (9312029449 + (0 + (39670008895 + (0)))) gridThree_slice_upper_0947 (gridThreePadded_le_step 706 962 2 9312029449 (0 + (39670008895 + (0))) gridThree_slice_upper_0948 (gridThreePadded_le_step 706 1218 1 0 (39670008895 + (0)) gridThree_slice_upper_0949 (gridThreePadded_le_step 706 1474 0 39670008895 (0) gridThree_slice_upper_0950 (gridThreePadded_le_zero 706 1730))))
  have hvalues : 42114078703 + (9312029449 + (0 + (39670008895 + (0)))) = 91096117047 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0707 : gridKernelSum 4096 1 [707] ≤ 91231948604 := by
  have hh := gridThree_row_le_padded 707 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 707 707 4 ≤ 42036322557 + (9153852241 + (0 + (40041773806 + (0)))) := by
    exact gridThreePadded_le_step 707 707 3 42036322557 (9153852241 + (0 + (40041773806 + (0)))) gridThree_slice_upper_0951 (gridThreePadded_le_step 707 963 2 9153852241 (0 + (40041773806 + (0))) gridThree_slice_upper_0952 (gridThreePadded_le_step 707 1219 1 0 (40041773806 + (0)) gridThree_slice_upper_0953 (gridThreePadded_le_step 707 1475 0 40041773806 (0) gridThree_slice_upper_0954 (gridThreePadded_le_zero 707 1731))))
  have hvalues : 42036322557 + (9153852241 + (0 + (40041773806 + (0)))) = 91231948604 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0708 : gridKernelSum 4096 1 [708] ≤ 90964764196 := by
  have hh := gridThree_row_le_padded 708 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 708 708 4 ≤ 41958882744 + (8996095852 + (0 + (40009785600 + (0)))) := by
    exact gridThreePadded_le_step 708 708 3 41958882744 (8996095852 + (0 + (40009785600 + (0)))) gridThree_slice_upper_0955 (gridThreePadded_le_step 708 964 2 8996095852 (0 + (40009785600 + (0))) gridThree_slice_upper_0956 (gridThreePadded_le_step 708 1220 1 0 (40009785600 + (0)) gridThree_slice_upper_0957 (gridThreePadded_le_step 708 1476 0 40009785600 (0) gridThree_slice_upper_0958 (gridThreePadded_le_zero 708 1732))))
  have hvalues : 41958882744 + (8996095852 + (0 + (40009785600 + (0)))) = 90964764196 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0709 : gridKernelSum 4096 1 [709] ≤ 91101311028 := by
  have hh := gridThree_row_le_padded 709 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 709 709 4 ≤ 41881757696 + (8838758151 + (0 + (40380795181 + (0)))) := by
    exact gridThreePadded_le_step 709 709 3 41881757696 (8838758151 + (0 + (40380795181 + (0)))) gridThree_slice_upper_0959 (gridThreePadded_le_step 709 965 2 8838758151 (0 + (40380795181 + (0))) gridThree_slice_upper_0960 (gridThreePadded_le_step 709 1221 1 0 (40380795181 + (0)) gridThree_slice_upper_0961 (gridThreePadded_le_step 709 1477 0 40380795181 (0) gridThree_slice_upper_0962 (gridThreePadded_le_zero 709 1733))))
  have hvalues : 41881757696 + (8838758151 + (0 + (40380795181 + (0)))) = 91101311028 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0710 : gridKernelSum 4096 1 [710] ≤ 90835500096 := by
  have hh := gridThree_row_le_padded 710 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 710 710 4 ≤ 41804945853 + (8681837018 + (0 + (40348717225 + (0)))) := by
    exact gridThreePadded_le_step 710 710 3 41804945853 (8681837018 + (0 + (40348717225 + (0)))) gridThree_slice_upper_0963 (gridThreePadded_le_step 710 966 2 8681837018 (0 + (40348717225 + (0))) gridThree_slice_upper_0964 (gridThreePadded_le_step 710 1222 1 0 (40348717225 + (0)) gridThree_slice_upper_0965 (gridThreePadded_le_step 710 1478 0 40348717225 (0) gridThree_slice_upper_0966 (gridThreePadded_le_zero 710 1734))))
  have hvalues : 41804945853 + (8681837018 + (0 + (40348717225 + (0)))) = 90835500096 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0711 : gridKernelSum 4096 1 [711] ≤ 90972754943 := by
  have hh := gridThree_row_le_padded 711 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 711 711 4 ≤ 41728445642 + (8525330341 + (0 + (40718978960 + (0)))) := by
    exact gridThreePadded_le_step 711 711 3 41728445642 (8525330341 + (0 + (40718978960 + (0)))) gridThree_slice_upper_0967 (gridThreePadded_le_step 711 967 2 8525330341 (0 + (40718978960 + (0))) gridThree_slice_upper_0968 (gridThreePadded_le_step 711 1223 1 0 (40718978960 + (0)) gridThree_slice_upper_0969 (gridThreePadded_le_step 711 1479 0 40718978960 (0) gridThree_slice_upper_0970 (gridThreePadded_le_zero 711 1735))))
  have hvalues : 41728445642 + (8525330341 + (0 + (40718978960 + (0)))) = 90972754943 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0712 : gridKernelSum 4096 1 [712] ≤ 90708305698 := by
  have hh := gridThree_row_le_padded 712 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 712 712 4 ≤ 41652255542 + (8369236031 + (0 + (40686814125 + (0)))) := by
    exact gridThreePadded_le_step 712 712 3 41652255542 (8369236031 + (0 + (40686814125 + (0)))) gridThree_slice_upper_0971 (gridThreePadded_le_step 712 968 2 8369236031 (0 + (40686814125 + (0))) gridThree_slice_upper_0972 (gridThreePadded_le_step 712 1224 1 0 (40686814125 + (0)) gridThree_slice_upper_0973 (gridThreePadded_le_step 712 1480 0 40686814125 (0) gridThree_slice_upper_0974 (gridThreePadded_le_zero 712 1736))))
  have hvalues : 41652255542 + (8369236031 + (0 + (40686814125 + (0)))) = 90708305698 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0713 : gridKernelSum 4096 1 [713] ≤ 90846261436 := by
  have hh := gridThree_row_le_padded 713 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 713 713 4 ≤ 41576374021 + (8213551999 + (0 + (41056335416 + (0)))) := by
    exact gridThreePadded_le_step 713 713 3 41576374021 (8213551999 + (0 + (41056335416 + (0)))) gridThree_slice_upper_0975 (gridThreePadded_le_step 713 969 2 8213551999 (0 + (41056335416 + (0))) gridThree_slice_upper_0976 (gridThreePadded_le_step 713 1225 1 0 (41056335416 + (0)) gridThree_slice_upper_0977 (gridThreePadded_le_step 713 1481 0 41056335416 (0) gridThree_slice_upper_0978 (gridThreePadded_le_zero 713 1737))))
  have hvalues : 41576374021 + (8213551999 + (0 + (41056335416 + (0)))) = 90846261436 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0714 : gridKernelSum 4096 1 [714] ≤ 90583162270 := by
  have hh := gridThree_row_le_padded 714 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 714 714 4 ≤ 41500799534 + (8058276172 + (0 + (41024086564 + (0)))) := by
    exact gridThreePadded_le_step 714 714 3 41500799534 (8058276172 + (0 + (41024086564 + (0)))) gridThree_slice_upper_0979 (gridThreePadded_le_step 714 970 2 8058276172 (0 + (41024086564 + (0))) gridThree_slice_upper_0980 (gridThreePadded_le_step 714 1226 1 0 (41024086564 + (0)) gridThree_slice_upper_0981 (gridThreePadded_le_step 714 1482 0 41024086564 (0) gridThree_slice_upper_0982 (gridThreePadded_le_zero 714 1738))))
  have hvalues : 41500799534 + (8058276172 + (0 + (41024086564 + (0)))) = 90583162270 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0715 : gridKernelSum 4096 1 [715] ≤ 90721811832 := by
  have hh := gridThree_row_le_padded 715 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 715 715 4 ≤ 41425530592 + (7903406492 + (0 + (41392874748 + (0)))) := by
    exact gridThreePadded_le_step 715 715 3 41425530592 (7903406492 + (0 + (41392874748 + (0)))) gridThree_slice_upper_0983 (gridThreePadded_le_step 715 971 2 7903406492 (0 + (41392874748 + (0))) gridThree_slice_upper_0984 (gridThreePadded_le_step 715 1227 1 0 (41392874748 + (0)) gridThree_slice_upper_0985 (gridThreePadded_le_step 715 1483 0 41392874748 (0) gridThree_slice_upper_0986 (gridThreePadded_le_zero 715 1739))))
  have hvalues : 41425530592 + (7903406492 + (0 + (41392874748 + (0)))) = 90721811832 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0716 : gridKernelSum 4096 1 [716] ≤ 90460051277 := by
  have hh := gridThree_row_le_padded 716 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 716 716 4 ≤ 41350565691 + (7748940906 + (0 + (41360544680 + (0)))) := by
    exact gridThreePadded_le_step 716 716 3 41350565691 (7748940906 + (0 + (41360544680 + (0)))) gridThree_slice_upper_0987 (gridThreePadded_le_step 716 972 2 7748940906 (0 + (41360544680 + (0))) gridThree_slice_upper_0988 (gridThreePadded_le_step 716 1228 1 0 (41360544680 + (0)) gridThree_slice_upper_0989 (gridThreePadded_le_step 716 1484 0 41360544680 (0) gridThree_slice_upper_0990 (gridThreePadded_le_zero 716 1740))))
  have hvalues : 41350565691 + (7748940906 + (0 + (41360544680 + (0)))) = 90460051277 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0717 : gridKernelSum 4096 1 [717] ≤ 90599387757 := by
  have hh := gridThree_row_le_padded 717 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 717 717 4 ≤ 41275903333 + (7594877381 + (0 + (41728607043 + (0)))) := by
    exact gridThreePadded_le_step 717 717 3 41275903333 (7594877381 + (0 + (41728607043 + (0)))) gridThree_slice_upper_0991 (gridThreePadded_le_step 717 973 2 7594877381 (0 + (41728607043 + (0))) gridThree_slice_upper_0992 (gridThreePadded_le_step 717 1229 1 0 (41728607043 + (0)) gridThree_slice_upper_0993 (gridThreePadded_le_step 717 1485 0 41728607043 (0) gridThree_slice_upper_0994 (gridThreePadded_le_zero 717 1741))))
  have hvalues : 41275903333 + (7594877381 + (0 + (41728607043 + (0)))) = 90599387757 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0718 : gridKernelSum 4096 1 [718] ≤ 90338954469 := by
  have hh := gridThree_row_le_padded 718 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 718 718 4 ≤ 41201542036 + (7441213893 + (0 + (41696198540 + (0)))) := by
    exact gridThreePadded_le_step 718 718 3 41201542036 (7441213893 + (0 + (41696198540 + (0)))) gridThree_slice_upper_0995 (gridThreePadded_le_step 718 974 2 7441213893 (0 + (41696198540 + (0))) gridThree_slice_upper_0996 (gridThreePadded_le_step 718 1230 1 0 (41696198540 + (0)) gridThree_slice_upper_0997 (gridThreePadded_le_step 718 1486 0 41696198540 (0) gridThree_slice_upper_0998 (gridThreePadded_le_zero 718 1742))))
  have hvalues : 41201542036 + (7441213893 + (0 + (41696198540 + (0)))) = 90338954469 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0719 : gridKernelSum 4096 1 [719] ≤ 90478971015 := by
  have hh := gridThree_row_le_padded 719 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 719 719 4 ≤ 41127480330 + (7287948421 + (0 + (42063542264 + (0)))) := by
    exact gridThreePadded_le_step 719 719 3 41127480330 (7287948421 + (0 + (42063542264 + (0)))) gridThree_slice_upper_0999 (gridThreePadded_le_step 719 975 2 7287948421 (0 + (42063542264 + (0))) gridThree_slice_upper_1000 (gridThreePadded_le_step 719 1231 1 0 (42063542264 + (0)) gridThree_slice_upper_1001 (gridThreePadded_le_step 719 1487 0 42063542264 (0) gridThree_slice_upper_1002 (gridThreePadded_le_zero 719 1743))))
  have hvalues : 41127480330 + (7287948421 + (0 + (42063542264 + (0)))) = 90478971015 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0720 : gridKernelSum 4096 1 [720] ≤ 90219853787 := by
  have hh := gridThree_row_le_padded 720 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 720 720 4 ≤ 41053716737 + (7135078960 + (0 + (42031058090 + (0)))) := by
    exact gridThreePadded_le_step 720 720 3 41053716737 (7135078960 + (0 + (42031058090 + (0)))) gridThree_slice_upper_1003 (gridThreePadded_le_step 720 976 2 7135078960 (0 + (42031058090 + (0))) gridThree_slice_upper_1004 (gridThreePadded_le_step 720 1232 1 0 (42031058090 + (0)) gridThree_slice_upper_1005 (gridThreePadded_le_step 720 1488 0 42031058090 (0) gridThree_slice_upper_1006 (gridThreePadded_le_zero 720 1744))))
  have hvalues : 41053716737 + (7135078960 + (0 + (42031058090 + (0)))) = 90219853787 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0721 : gridKernelSum 4096 1 [721] ≤ 90360543673 := by
  have hh := gridThree_row_le_padded 721 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 721 721 4 ≤ 40980249837 + (6982603514 + (0 + (42397690322 + (0)))) := by
    exact gridThreePadded_le_step 721 721 3 40980249837 (6982603514 + (0 + (42397690322 + (0)))) gridThree_slice_upper_1007 (gridThreePadded_le_step 721 977 2 6982603514 (0 + (42397690322 + (0))) gridThree_slice_upper_1008 (gridThreePadded_le_step 721 1233 1 0 (42397690322 + (0)) gridThree_slice_upper_1009 (gridThreePadded_le_step 721 1489 0 42397690322 (0) gridThree_slice_upper_1010 (gridThreePadded_le_zero 721 1745))))
  have hvalues : 40980249837 + (6982603514 + (0 + (42397690322 + (0)))) = 90360543673 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0722 : gridKernelSum 4096 1 [722] ≤ 90102731447 := by
  have hh := gridThree_row_le_padded 722 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 722 722 4 ≤ 40907078151 + (6830520112 + (0 + (42365133184 + (0)))) := by
    exact gridThreePadded_le_step 722 722 3 40907078151 (6830520112 + (0 + (42365133184 + (0)))) gridThree_slice_upper_1011 (gridThreePadded_le_step 722 978 2 6830520112 (0 + (42365133184 + (0))) gridThree_slice_upper_1012 (gridThreePadded_le_step 722 1234 1 0 (42365133184 + (0)) gridThree_slice_upper_1013 (gridThreePadded_le_step 722 1490 0 42365133184 (0) gridThree_slice_upper_1014 (gridThreePadded_le_zero 722 1746))))
  have hvalues : 40907078151 + (6830520112 + (0 + (42365133184 + (0)))) = 90102731447 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0723 : gridKernelSum 4096 1 [723] ≤ 90244088042 := by
  have hh := gridThree_row_le_padded 723 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 723 723 4 ≤ 40834200264 + (6678826775 + (0 + (42731061003 + (0)))) := by
    exact gridThreePadded_le_step 723 723 3 40834200264 (6678826775 + (0 + (42731061003 + (0)))) gridThree_slice_upper_1015 (gridThreePadded_le_step 723 979 2 6678826775 (0 + (42731061003 + (0))) gridThree_slice_upper_1016 (gridThreePadded_le_step 723 1235 1 0 (42731061003 + (0)) gridThree_slice_upper_1017 (gridThreePadded_le_step 723 1491 0 42731061003 (0) gridThree_slice_upper_1018 (gridThreePadded_le_zero 723 1747))))
  have hvalues : 40834200264 + (6678826775 + (0 + (42731061003 + (0)))) = 90244088042 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0724 : gridKernelSum 4096 1 [724] ≤ 89987569896 := by
  have hh := gridThree_row_le_padded 724 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 724 724 4 ≤ 40761614754 + (6527521545 + (0 + (42698433597 + (0)))) := by
    exact gridThreePadded_le_step 724 724 3 40761614754 (6527521545 + (0 + (42698433597 + (0)))) gridThree_slice_upper_1019 (gridThreePadded_le_step 724 980 2 6527521545 (0 + (42698433597 + (0))) gridThree_slice_upper_1020 (gridThreePadded_le_step 724 1236 1 0 (42698433597 + (0)) gridThree_slice_upper_1021 (gridThreePadded_le_step 724 1492 0 42698433597 (0) gridThree_slice_upper_1022 (gridThreePadded_le_zero 724 1748))))
  have hvalues : 40761614754 + (6527521545 + (0 + (42698433597 + (0)))) = 89987569896 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0725 : gridKernelSum 4096 1 [725] ≤ 90129586644 := by
  have hh := gridThree_row_le_padded 725 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 725 725 4 ≤ 40689320184 + (6376602470 + (0 + (43063663990 + (0)))) := by
    exact gridThreePadded_le_step 725 725 3 40689320184 (6376602470 + (0 + (43063663990 + (0)))) gridThree_slice_upper_1023 (gridThreePadded_le_step 725 981 2 6376602470 (0 + (43063663990 + (0))) gridThree_slice_upper_1024 (gridThreePadded_le_step 725 1237 1 0 (43063663990 + (0)) gridThree_slice_upper_1025 (gridThreePadded_le_step 725 1493 0 43063663990 (0) gridThree_slice_upper_1026 (gridThreePadded_le_zero 725 1749))))
  have hvalues : 40689320184 + (6376602470 + (0 + (43063663990 + (0)))) = 90129586644 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0726 : gridKernelSum 4096 1 [726] ≤ 89874351769 := by
  have hh := gridThree_row_le_padded 726 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 726 726 4 ≤ 40617315166 + (6226067618 + (0 + (43030968985 + (0)))) := by
    exact gridThreePadded_le_step 726 726 3 40617315166 (6226067618 + (0 + (43030968985 + (0)))) gridThree_slice_upper_1027 (gridThreePadded_le_step 726 982 2 6226067618 (0 + (43030968985 + (0))) gridThree_slice_upper_1028 (gridThreePadded_le_step 726 1238 1 0 (43030968985 + (0)) gridThree_slice_upper_1029 (gridThreePadded_le_step 726 1494 0 43030968985 (0) gridThree_slice_upper_1030 (gridThreePadded_le_zero 726 1750))))
  have hvalues : 40617315166 + (6226067618 + (0 + (43030968985 + (0)))) = 89874351769 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0727 : gridKernelSum 4096 1 [727] ≤ 90017022264 := by
  have hh := gridThree_row_le_padded 727 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 727 727 4 ≤ 40545598304 + (6075915058 + (0 + (43395508902 + (0)))) := by
    exact gridThreePadded_le_step 727 727 3 40545598304 (6075915058 + (0 + (43395508902 + (0)))) gridThree_slice_upper_1031 (gridThreePadded_le_step 727 983 2 6075915058 (0 + (43395508902 + (0))) gridThree_slice_upper_1032 (gridThreePadded_le_step 727 1239 1 0 (43395508902 + (0)) gridThree_slice_upper_1033 (gridThreePadded_le_step 727 1495 0 43395508902 (0) gridThree_slice_upper_1034 (gridThreePadded_le_zero 727 1751))))
  have hvalues : 40545598304 + (6075915058 + (0 + (43395508902 + (0)))) = 90017022264 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0728 : gridKernelSum 4096 1 [728] ≤ 89763059973 := by
  have hh := gridThree_row_le_padded 728 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 728 728 4 ≤ 40474168191 + (5926142867 + (0 + (43362748915 + (0)))) := by
    exact gridThreePadded_le_step 728 728 3 40474168191 (5926142867 + (0 + (43362748915 + (0)))) gridThree_slice_upper_1035 (gridThreePadded_le_step 728 984 2 5926142867 (0 + (43362748915 + (0))) gridThree_slice_upper_1036 (gridThreePadded_le_step 728 1240 1 0 (43362748915 + (0)) gridThree_slice_upper_1037 (gridThreePadded_le_step 728 1496 0 43362748915 (0) gridThree_slice_upper_1038 (gridThreePadded_le_zero 728 1752))))
  have hvalues : 40474168191 + (5926142867 + (0 + (43362748915 + (0)))) = 89763059973 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0729 : gridKernelSum 4096 1 [729] ≤ 89906377846 := by
  have hh := gridThree_row_le_padded 729 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 729 729 4 ≤ 40403023457 + (5776749152 + (0 + (43726605237 + (0)))) := by
    exact gridThreePadded_le_step 729 729 3 40403023457 (5776749152 + (0 + (43726605237 + (0)))) gridThree_slice_upper_1039 (gridThreePadded_le_step 729 985 2 5776749152 (0 + (43726605237 + (0))) gridThree_slice_upper_1040 (gridThreePadded_le_step 729 1241 1 0 (43726605237 + (0)) gridThree_slice_upper_1041 (gridThreePadded_le_step 729 1497 0 43726605237 (0) gridThree_slice_upper_1042 (gridThreePadded_le_zero 729 1753))))
  have hvalues : 40403023457 + (5776749152 + (0 + (43726605237 + (0)))) = 89906377846 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0730 : gridKernelSum 4096 1 [730] ≤ 89653677614 := by
  have hh := gridThree_row_le_padded 730 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 730 730 4 ≤ 40332162746 + (5627731998 + (0 + (43693782870 + (0)))) := by
    exact gridThreePadded_le_step 730 730 3 40332162746 (5627731998 + (0 + (43693782870 + (0)))) gridThree_slice_upper_1043 (gridThreePadded_le_step 730 986 2 5627731998 (0 + (43693782870 + (0))) gridThree_slice_upper_1044 (gridThreePadded_le_step 730 1242 1 0 (43693782870 + (0)) gridThree_slice_upper_1045 (gridThreePadded_le_step 730 1498 0 43693782870 (0) gridThree_slice_upper_1046 (gridThreePadded_le_zero 730 1754))))
  have hvalues : 40332162746 + (5627731998 + (0 + (43693782870 + (0)))) = 89653677614 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0731 : gridKernelSum 4096 1 [731] ≤ 89797636632 := by
  have hh := gridThree_row_le_padded 731 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 731 731 4 ≤ 40261584680 + (5479089535 + (0 + (44056962417 + (0)))) := by
    exact gridThreePadded_le_step 731 731 3 40261584680 (5479089535 + (0 + (44056962417 + (0)))) gridThree_slice_upper_1047 (gridThreePadded_le_step 731 987 2 5479089535 (0 + (44056962417 + (0))) gridThree_slice_upper_1048 (gridThreePadded_le_step 731 1243 1 0 (44056962417 + (0)) gridThree_slice_upper_1049 (gridThreePadded_le_step 731 1499 0 44056962417 (0) gridThree_slice_upper_1050 (gridThreePadded_le_zero 731 1755))))
  have hvalues : 40261584680 + (5479089535 + (0 + (44056962417 + (0)))) = 89797636632 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0732 : gridKernelSum 4096 1 [732] ≤ 89546188034 := by
  have hh := gridThree_row_le_padded 732 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 732 732 4 ≤ 40191287915 + (5330819879 + (0 + (44024080240 + (0)))) := by
    exact gridThreePadded_le_step 732 732 3 40191287915 (5330819879 + (0 + (44024080240 + (0)))) gridThree_slice_upper_1051 (gridThreePadded_le_step 732 988 2 5330819879 (0 + (44024080240 + (0))) gridThree_slice_upper_1052 (gridThreePadded_le_step 732 1244 1 0 (44024080240 + (0)) gridThree_slice_upper_1053 (gridThreePadded_le_step 732 1500 0 44024080240 (0) gridThree_slice_upper_1054 (gridThreePadded_le_zero 732 1756))))
  have hvalues : 40191287915 + (5330819879 + (0 + (44024080240 + (0)))) = 89546188034 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0733 : gridKernelSum 4096 1 [733] ≤ 89690782031 := by
  have hh := gridThree_row_le_padded 733 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 733 733 4 ≤ 40121271087 + (5182921165 + (0 + (44386589779 + (0)))) := by
    exact gridThreePadded_le_step 733 733 3 40121271087 (5182921165 + (0 + (44386589779 + (0)))) gridThree_slice_upper_1055 (gridThreePadded_le_step 733 989 2 5182921165 (0 + (44386589779 + (0))) gridThree_slice_upper_1056 (gridThreePadded_le_step 733 1245 1 0 (44386589779 + (0)) gridThree_slice_upper_1057 (gridThreePadded_le_step 733 1501 0 44386589779 (0) gridThree_slice_upper_1058 (gridThreePadded_le_zero 733 1757))))
  have hvalues : 40121271087 + (5182921165 + (0 + (44386589779 + (0)))) = 89690782031 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0734 : gridKernelSum 4096 1 [734] ≤ 89440574755 := by
  have hh := gridThree_row_le_padded 734 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 734 734 4 ≤ 40051532885 + (5035391534 + (0 + (44353650336 + (0)))) := by
    exact gridThreePadded_le_step 734 734 3 40051532885 (5035391534 + (0 + (44353650336 + (0)))) gridThree_slice_upper_1059 (gridThreePadded_le_step 734 990 2 5035391534 (0 + (44353650336 + (0))) gridThree_slice_upper_1060 (gridThreePadded_le_step 734 1246 1 0 (44353650336 + (0)) gridThree_slice_upper_1061 (gridThreePadded_le_step 734 1502 0 44353650336 (0) gridThree_slice_upper_1062 (gridThreePadded_le_zero 734 1758))))
  have hvalues : 40051532885 + (5035391534 + (0 + (44353650336 + (0)))) = 89440574755 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0735 : gridKernelSum 4096 1 [735] ≤ 89585797669 := by
  have hh := gridThree_row_le_padded 735 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 735 735 4 ≤ 39982071964 + (4888229150 + (0 + (44715496555 + (0)))) := by
    exact gridThreePadded_le_step 735 735 3 39982071964 (4888229150 + (0 + (44715496555 + (0)))) gridThree_slice_upper_1063 (gridThreePadded_le_step 735 991 2 4888229150 (0 + (44715496555 + (0))) gridThree_slice_upper_1064 (gridThreePadded_le_step 735 1247 1 0 (44715496555 + (0)) gridThree_slice_upper_1065 (gridThreePadded_le_step 735 1503 0 44715496555 (0) gridThree_slice_upper_1066 (gridThreePadded_le_zero 735 1759))))
  have hvalues : 39982071964 + (4888229150 + (0 + (44715496555 + (0)))) = 89585797669 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0736 : gridKernelSum 4096 1 [736] ≤ 89336821563 := by
  have hh := gridThree_row_le_padded 736 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 736 736 4 ≤ 39912887028 + (4741432168 + (0 + (44682502367 + (0)))) := by
    exact gridThreePadded_le_step 736 736 3 39912887028 (4741432168 + (0 + (44682502367 + (0)))) gridThree_slice_upper_1067 (gridThreePadded_le_step 736 992 2 4741432168 (0 + (44682502367 + (0))) gridThree_slice_upper_1068 (gridThreePadded_le_step 736 1248 1 0 (44682502367 + (0)) gridThree_slice_upper_1069 (gridThreePadded_le_step 736 1504 0 44682502367 (0) gridThree_slice_upper_1070 (gridThreePadded_le_zero 736 1760))))
  have hvalues : 39912887028 + (4741432168 + (0 + (44682502367 + (0)))) = 89336821563 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0737 : gridKernelSum 4096 1 [737] ≤ 89482667407 := by
  have hh := gridThree_row_le_padded 737 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 737 737 4 ≤ 39843976747 + (4594998771 + (0 + (45043691889 + (0)))) := by
    exact gridThreePadded_le_step 737 737 3 39843976747 (4594998771 + (0 + (45043691889 + (0)))) gridThree_slice_upper_1071 (gridThreePadded_le_step 737 993 2 4594998771 (0 + (45043691889 + (0))) gridThree_slice_upper_1072 (gridThreePadded_le_step 737 1249 1 0 (45043691889 + (0)) gridThree_slice_upper_1073 (gridThreePadded_le_step 737 1505 0 45043691889 (0) gridThree_slice_upper_1074 (gridThreePadded_le_zero 737 1761))))
  have hvalues : 39843976747 + (4594998771 + (0 + (45043691889 + (0)))) = 89482667407 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0738 : gridKernelSum 4096 1 [738] ≤ 89234912401 := by
  have hh := gridThree_row_le_padded 738 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 738 738 4 ≤ 39775339820 + (4448927137 + (0 + (45010645444 + (0)))) := by
    exact gridThreePadded_le_step 738 738 3 39775339820 (4448927137 + (0 + (45010645444 + (0)))) gridThree_slice_upper_1075 (gridThreePadded_le_step 738 994 2 4448927137 (0 + (45010645444 + (0))) gridThree_slice_upper_1076 (gridThreePadded_le_step 738 1250 1 0 (45010645444 + (0)) gridThree_slice_upper_1077 (gridThreePadded_le_step 738 1506 0 45010645444 (0) gridThree_slice_upper_1078 (gridThreePadded_le_zero 738 1762))))
  have hvalues : 39775339820 + (4448927137 + (0 + (45010645444 + (0)))) = 89234912401 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0739 : gridKernelSum 4096 1 [739] ≤ 89381375272 := by
  have hh := gridThree_row_le_padded 739 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 739 739 4 ≤ 39706974954 + (4303215460 + (0 + (45371184858 + (0)))) := by
    exact gridThreePadded_le_step 739 739 3 39706974954 (4303215460 + (0 + (45371184858 + (0)))) gridThree_slice_upper_1079 (gridThreePadded_le_step 739 995 2 4303215460 (0 + (45371184858 + (0))) gridThree_slice_upper_1080 (gridThreePadded_le_step 739 1251 1 0 (45371184858 + (0)) gridThree_slice_upper_1081 (gridThreePadded_le_step 739 1507 0 45371184858 (0) gridThree_slice_upper_1082 (gridThreePadded_le_zero 739 1763))))
  have hvalues : 39706974954 + (4303215460 + (0 + (45371184858 + (0)))) = 89381375272 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0740 : gridKernelSum 4096 1 [740] ≤ 89134831447 := by
  have hh := gridThree_row_le_padded 740 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 740 740 4 ≤ 39638880881 + (4157861942 + (0 + (45338088624 + (0)))) := by
    exact gridThreePadded_le_step 740 740 3 39638880881 (4157861942 + (0 + (45338088624 + (0)))) gridThree_slice_upper_1083 (gridThreePadded_le_step 740 996 2 4157861942 (0 + (45338088624 + (0))) gridThree_slice_upper_1084 (gridThreePadded_le_step 740 1252 1 0 (45338088624 + (0)) gridThree_slice_upper_1085 (gridThreePadded_le_step 740 1508 0 45338088624 (0) gridThree_slice_upper_1086 (gridThreePadded_le_zero 740 1764))))
  have hvalues : 39638880881 + (4157861942 + (0 + (45338088624 + (0)))) = 89134831447 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0741 : gridKernelSum 4096 1 [741] ≤ 89281905557 := by
  have hh := gridThree_row_le_padded 741 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 741 741 4 ≤ 39571056297 + (4012864804 + (0 + (45697984456 + (0)))) := by
    exact gridThreePadded_le_step 741 741 3 39571056297 (4012864804 + (0 + (45697984456 + (0)))) gridThree_slice_upper_1087 (gridThreePadded_le_step 741 997 2 4012864804 (0 + (45697984456 + (0))) gridThree_slice_upper_1088 (gridThreePadded_le_step 741 1253 1 0 (45697984456 + (0)) gridThree_slice_upper_1089 (gridThreePadded_le_step 741 1509 0 45697984456 (0) gridThree_slice_upper_1090 (gridThreePadded_le_zero 741 1765))))
  have hvalues : 39571056297 + (4012864804 + (0 + (45697984456 + (0)))) = 89281905557 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0742 : gridKernelSum 4096 1 [742] ≤ 89036563072 := by
  have hh := gridThree_row_le_padded 742 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 742 742 4 ≤ 39503499965 + (3868222260 + (0 + (45664840847 + (0)))) := by
    exact gridThreePadded_le_step 742 742 3 39503499965 (3868222260 + (0 + (45664840847 + (0)))) gridThree_slice_upper_1091 (gridThreePadded_le_step 742 998 2 3868222260 (0 + (45664840847 + (0))) gridThree_slice_upper_1092 (gridThreePadded_le_step 742 1254 1 0 (45664840847 + (0)) gridThree_slice_upper_1093 (gridThreePadded_le_step 742 1510 0 45664840847 (0) gridThree_slice_upper_1094 (gridThreePadded_le_zero 742 1766))))
  have hvalues : 39503499965 + (3868222260 + (0 + (45664840847 + (0)))) = 89036563072 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0743 : gridKernelSum 4096 1 [743] ≤ 89184242721 := by
  have hh := gridThree_row_le_padded 743 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 743 743 4 ≤ 39436210608 + (3723932551 + (0 + (46024099562 + (0)))) := by
    exact gridThreePadded_le_step 743 743 3 39436210608 (3723932551 + (0 + (46024099562 + (0)))) gridThree_slice_upper_1095 (gridThreePadded_le_step 743 999 2 3723932551 (0 + (46024099562 + (0))) gridThree_slice_upper_1096 (gridThreePadded_le_step 743 1255 1 0 (46024099562 + (0)) gridThree_slice_upper_1097 (gridThreePadded_le_step 743 1511 0 46024099562 (0) gridThree_slice_upper_1098 (gridThreePadded_le_zero 743 1767))))
  have hvalues : 39436210608 + (3723932551 + (0 + (46024099562 + (0)))) = 89184242721 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0744 : gridKernelSum 4096 1 [744] ≤ 88940091876 := by
  have hh := gridThree_row_le_padded 744 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 744 744 4 ≤ 39369186965 + (3579993912 + (0 + (45990910999 + (0)))) := by
    exact gridThreePadded_le_step 744 744 3 39369186965 (3579993912 + (0 + (45990910999 + (0)))) gridThree_slice_upper_1099 (gridThreePadded_le_step 744 1000 2 3579993912 (0 + (45990910999 + (0))) gridThree_slice_upper_1100 (gridThreePadded_le_step 744 1256 1 0 (45990910999 + (0)) gridThree_slice_upper_1101 (gridThreePadded_le_step 744 1512 0 45990910999 (0) gridThree_slice_upper_1102 (gridThreePadded_le_zero 744 1768))))
  have hvalues : 39369186965 + (3579993912 + (0 + (45990910999 + (0)))) = 88940091876 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0745 : gridKernelSum 4096 1 [745] ≤ 89088371386 := by
  have hh := gridThree_row_le_padded 745 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 745 745 4 ≤ 39302427800 + (3436404594 + (0 + (46349538992 + (0)))) := by
    exact gridThreePadded_le_step 745 745 3 39302427800 (3436404594 + (0 + (46349538992 + (0)))) gridThree_slice_upper_1103 (gridThreePadded_le_step 745 1001 2 3436404594 (0 + (46349538992 + (0))) gridThree_slice_upper_1104 (gridThreePadded_le_step 745 1257 1 0 (46349538992 + (0)) gridThree_slice_upper_1105 (gridThreePadded_le_step 745 1513 0 46349538992 (0) gridThree_slice_upper_1106 (gridThreePadded_le_zero 745 1769))))
  have hvalues : 39302427800 + (3436404594 + (0 + (46349538992 + (0)))) = 89088371386 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0746 : gridKernelSum 4096 1 [746] ≤ 88845402603 := by
  have hh := gridThree_row_le_padded 746 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 746 746 4 ≤ 39235931874 + (3293162862 + (0 + (46316307867 + (0)))) := by
    exact gridThreePadded_le_step 746 746 3 39235931874 (3293162862 + (0 + (46316307867 + (0)))) gridThree_slice_upper_1107 (gridThreePadded_le_step 746 1002 2 3293162862 (0 + (46316307867 + (0))) gridThree_slice_upper_1108 (gridThreePadded_le_step 746 1258 1 0 (46316307867 + (0)) gridThree_slice_upper_1109 (gridThreePadded_le_step 746 1514 0 46316307867 (0) gridThree_slice_upper_1110 (gridThreePadded_le_zero 746 1770))))
  have hvalues : 39235931874 + (3293162862 + (0 + (46316307867 + (0)))) = 88845402603 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0747 : gridKernelSum 4096 1 [747] ≤ 88994276445 := by
  have hh := gridThree_row_le_padded 747 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 747 747 4 ≤ 39169697967 + (3150266980 + (0 + (46674311498 + (0)))) := by
    exact gridThreePadded_le_step 747 747 3 39169697967 (3150266980 + (0 + (46674311498 + (0)))) gridThree_slice_upper_1111 (gridThreePadded_le_step 747 1003 2 3150266980 (0 + (46674311498 + (0))) gridThree_slice_upper_1112 (gridThreePadded_le_step 747 1259 1 0 (46674311498 + (0)) gridThree_slice_upper_1113 (gridThreePadded_le_step 747 1515 0 46674311498 (0) gridThree_slice_upper_1114 (gridThreePadded_le_zero 747 1771))))
  have hvalues : 39169697967 + (3150266980 + (0 + (46674311498 + (0)))) = 88994276445 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0748 : gridKernelSum 4096 1 [748] ≤ 88752480251 := by
  have hh := gridThree_row_le_padded 748 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 748 748 4 ≤ 39103724854 + (3007715230 + (0 + (46641040167 + (0)))) := by
    exact gridThreePadded_le_step 748 748 3 39103724854 (3007715230 + (0 + (46641040167 + (0)))) gridThree_slice_upper_1115 (gridThreePadded_le_step 748 1004 2 3007715230 (0 + (46641040167 + (0))) gridThree_slice_upper_1116 (gridThreePadded_le_step 748 1260 1 0 (46641040167 + (0)) gridThree_slice_upper_1117 (gridThreePadded_le_step 748 1516 0 46641040167 (0) gridThree_slice_upper_1118 (gridThreePadded_le_zero 748 1772))))
  have hvalues : 39103724854 + (3007715230 + (0 + (46641040167 + (0)))) = 88752480251 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0749 : gridKernelSum 4096 1 [749] ≤ 88901942932 := by
  have hh := gridThree_row_le_padded 749 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 749 749 4 ≤ 39038011314 + (2865505899 + (0 + (46998425719 + (0)))) := by
    exact gridThreePadded_le_step 749 749 3 39038011314 (2865505899 + (0 + (46998425719 + (0)))) gridThree_slice_upper_1119 (gridThreePadded_le_step 749 1005 2 2865505899 (0 + (46998425719 + (0))) gridThree_slice_upper_1120 (gridThreePadded_le_step 749 1261 1 0 (46998425719 + (0)) gridThree_slice_upper_1121 (gridThreePadded_le_step 749 1517 0 46998425719 (0) gridThree_slice_upper_1122 (gridThreePadded_le_zero 749 1773))))
  have hvalues : 39038011314 + (2865505899 + (0 + (46998425719 + (0)))) = 88901942932 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0750 : gridKernelSum 4096 1 [750] ≤ 88661309941 := by
  have hh := gridThree_row_le_padded 750 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 750 750 4 ≤ 38972556145 + (2723637287 + (0 + (46965116509 + (0)))) := by
    exact gridThreePadded_le_step 750 750 3 38972556145 (2723637287 + (0 + (46965116509 + (0)))) gridThree_slice_upper_1123 (gridThreePadded_le_step 750 1006 2 2723637287 (0 + (46965116509 + (0))) gridThree_slice_upper_1124 (gridThreePadded_le_step 750 1262 1 0 (46965116509 + (0)) gridThree_slice_upper_1125 (gridThreePadded_le_step 750 1518 0 46965116509 (0) gridThree_slice_upper_1126 (gridThreePadded_le_zero 750 1774))))
  have hvalues : 38972556145 + (2723637287 + (0 + (46965116509 + (0)))) = 88661309941 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0751 : gridKernelSum 4096 1 [751] ≤ 88811356094 := by
  have hh := gridThree_row_le_padded 751 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 751 751 4 ≤ 38907358158 + (2582107695 + (0 + (47321890241 + (0)))) := by
    exact gridThreePadded_le_step 751 751 3 38907358158 (2582107695 + (0 + (47321890241 + (0)))) gridThree_slice_upper_1127 (gridThreePadded_le_step 751 1007 2 2582107695 (0 + (47321890241 + (0))) gridThree_slice_upper_1128 (gridThreePadded_le_step 751 1263 1 0 (47321890241 + (0)) gridThree_slice_upper_1129 (gridThreePadded_le_step 751 1519 0 47321890241 (0) gridThree_slice_upper_1130 (gridThreePadded_le_zero 751 1775))))
  have hvalues : 38907358158 + (2582107695 + (0 + (47321890241 + (0)))) = 88811356094 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0752 : gridKernelSum 4096 1 [752] ≤ 88571877054 := by
  have hh := gridThree_row_le_padded 752 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 752 752 4 ≤ 38842416152 + (2440915440 + (0 + (47288545462 + (0)))) := by
    exact gridThreePadded_le_step 752 752 3 38842416152 (2440915440 + (0 + (47288545462 + (0)))) gridThree_slice_upper_1131 (gridThreePadded_le_step 752 1008 2 2440915440 (0 + (47288545462 + (0))) gridThree_slice_upper_1132 (gridThreePadded_le_step 752 1264 1 0 (47288545462 + (0)) gridThree_slice_upper_1133 (gridThreePadded_le_step 752 1520 0 47288545462 (0) gridThree_slice_upper_1134 (gridThreePadded_le_zero 752 1776))))
  have hvalues : 38842416152 + (2440915440 + (0 + (47288545462 + (0)))) = 88571877054 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0753 : gridKernelSum 4096 1 [753] ≤ 88722501343 := by
  have hh := gridThree_row_le_padded 753 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 753 753 4 ≤ 38777728949 + (2300058843 + (0 + (47644713551 + (0)))) := by
    exact gridThreePadded_le_step 753 753 3 38777728949 (2300058843 + (0 + (47644713551 + (0)))) gridThree_slice_upper_1135 (gridThreePadded_le_step 753 1009 2 2300058843 (0 + (47644713551 + (0))) gridThree_slice_upper_1136 (gridThreePadded_le_step 753 1265 1 0 (47644713551 + (0)) gridThree_slice_upper_1137 (gridThreePadded_le_step 753 1521 0 47644713551 (0) gridThree_slice_upper_1138 (gridThreePadded_le_zero 753 1777))))
  have hvalues : 38777728949 + (2300058843 + (0 + (47644713551 + (0)))) = 88722501343 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0754 : gridKernelSum 4096 1 [754] ≤ 88484167101 := by
  have hh := gridThree_row_le_padded 754 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 754 754 4 ≤ 38713295367 + (2159536238 + (0 + (47611335496 + (0)))) := by
    exact gridThreePadded_le_step 754 754 3 38713295367 (2159536238 + (0 + (47611335496 + (0)))) gridThree_slice_upper_1139 (gridThreePadded_le_step 754 1010 2 2159536238 (0 + (47611335496 + (0))) gridThree_slice_upper_1140 (gridThreePadded_le_step 754 1266 1 0 (47611335496 + (0)) gridThree_slice_upper_1141 (gridThreePadded_le_step 754 1522 0 47611335496 (0) gridThree_slice_upper_1142 (gridThreePadded_le_zero 754 1778))))
  have hvalues : 38713295367 + (2159536238 + (0 + (47611335496 + (0)))) = 88484167101 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0755 : gridKernelSum 4096 1 [755] ≤ 88635364305 := by
  have hh := gridThree_row_le_padded 755 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 755 755 4 ≤ 38649114255 + (2019345968 + (0 + (47966904082 + (0)))) := by
    exact gridThreePadded_le_step 755 755 3 38649114255 (2019345968 + (0 + (47966904082 + (0)))) gridThree_slice_upper_1143 (gridThreePadded_le_step 755 1011 2 2019345968 (0 + (47966904082 + (0))) gridThree_slice_upper_1144 (gridThreePadded_le_step 755 1267 1 0 (47966904082 + (0)) gridThree_slice_upper_1145 (gridThreePadded_le_step 755 1523 0 47966904082 (0) gridThree_slice_upper_1146 (gridThreePadded_le_zero 755 1779))))
  have hvalues : 38649114255 + (2019345968 + (0 + (47966904082 + (0)))) = 88635364305 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0756 : gridKernelSum 4096 1 [756] ≤ 88398165819 := by
  have hh := gridThree_row_le_padded 756 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 756 756 4 ≤ 38585184437 + (1879486378 + (0 + (47933495004 + (0)))) := by
    exact gridThreePadded_le_step 756 756 3 38585184437 (1879486378 + (0 + (47933495004 + (0)))) gridThree_slice_upper_1147 (gridThreePadded_le_step 756 1012 2 1879486378 (0 + (47933495004 + (0))) gridThree_slice_upper_1148 (gridThreePadded_le_step 756 1268 1 0 (47933495004 + (0)) gridThree_slice_upper_1149 (gridThreePadded_le_step 756 1524 0 47933495004 (0) gridThree_slice_upper_1150 (gridThreePadded_le_zero 756 1780))))
  have hvalues : 38585184437 + (1879486378 + (0 + (47933495004 + (0)))) = 88398165819 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0757 : gridKernelSum 4096 1 [757] ≤ 88549930761 := by
  have hh := gridThree_row_le_padded 757 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 757 757 4 ≤ 38521504757 + (1739955832 + (0 + (48288470172 + (0)))) := by
    exact gridThreePadded_le_step 757 757 3 38521504757 (1739955832 + (0 + (48288470172 + (0)))) gridThree_slice_upper_1151 (gridThreePadded_le_step 757 1013 2 1739955832 (0 + (48288470172 + (0))) gridThree_slice_upper_1152 (gridThreePadded_le_step 757 1269 1 0 (48288470172 + (0)) gridThree_slice_upper_1153 (gridThreePadded_le_step 757 1525 0 48288470172 (0) gridThree_slice_upper_1154 (gridThreePadded_le_zero 757 1781))))
  have hvalues : 38521504757 + (1739955832 + (0 + (48288470172 + (0)))) = 88549930761 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0758 : gridKernelSum 4096 1 [758] ≤ 88313859083 := by
  have hh := gridThree_row_le_padded 758 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 758 758 4 ≤ 38458074080 + (1600752690 + (0 + (48255032313 + (0)))) := by
    exact gridThreePadded_le_step 758 758 3 38458074080 (1600752690 + (0 + (48255032313 + (0)))) gridThree_slice_upper_1155 (gridThreePadded_le_step 758 1014 2 1600752690 (0 + (48255032313 + (0))) gridThree_slice_upper_1156 (gridThreePadded_le_step 758 1270 1 0 (48255032313 + (0)) gridThree_slice_upper_1157 (gridThreePadded_le_step 758 1526 0 48255032313 (0) gridThree_slice_upper_1158 (gridThreePadded_le_zero 758 1782))))
  have hvalues : 38458074080 + (1600752690 + (0 + (48255032313 + (0)))) = 88313859083 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0759 : gridKernelSum 4096 1 [759] ≤ 88466186684 := by
  have hh := gridThree_row_le_padded 759 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 759 759 4 ≤ 38394891252 + (1461875332 + (0 + (48609420100 + (0)))) := by
    exact gridThreePadded_le_step 759 759 3 38394891252 (1461875332 + (0 + (48609420100 + (0)))) gridThree_slice_upper_1159 (gridThreePadded_le_step 759 1015 2 1461875332 (0 + (48609420100 + (0))) gridThree_slice_upper_1160 (gridThreePadded_le_step 759 1271 1 0 (48609420100 + (0)) gridThree_slice_upper_1161 (gridThreePadded_le_step 759 1527 0 48609420100 (0) gridThree_slice_upper_1162 (gridThreePadded_le_zero 759 1783))))
  have hvalues : 38394891252 + (1461875332 + (0 + (48609420100 + (0)))) = 88466186684 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0760 : gridKernelSum 4096 1 [760] ≤ 88231232984 := by
  have hh := gridThree_row_le_padded 760 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 760 760 4 ≤ 38331955162 + (1323322141 + (0 + (48575955681 + (0)))) := by
    exact gridThreePadded_le_step 760 760 3 38331955162 (1323322141 + (0 + (48575955681 + (0)))) gridThree_slice_upper_1163 (gridThreePadded_le_step 760 1016 2 1323322141 (0 + (48575955681 + (0))) gridThree_slice_upper_1164 (gridThreePadded_le_step 760 1272 1 0 (48575955681 + (0)) gridThree_slice_upper_1165 (gridThreePadded_le_step 760 1528 0 48575955681 (0) gridThree_slice_upper_1166 (gridThreePadded_le_zero 760 1784))))
  have hvalues : 38331955162 + (1323322141 + (0 + (48575955681 + (0)))) = 88231232984 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0761 : gridKernelSum 4096 1 [761] ≤ 88384118235 := by
  have hh := gridThree_row_le_padded 761 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 761 761 4 ≤ 38269264672 + (1185091508 + (0 + (48929762055 + (0)))) := by
    exact gridThreePadded_le_step 761 761 3 38269264672 (1185091508 + (0 + (48929762055 + (0)))) gridThree_slice_upper_1167 (gridThreePadded_le_step 761 1017 2 1185091508 (0 + (48929762055 + (0))) gridThree_slice_upper_1168 (gridThreePadded_le_step 761 1273 1 0 (48929762055 + (0)) gridThree_slice_upper_1169 (gridThreePadded_le_step 761 1529 0 48929762055 (0) gridThree_slice_upper_1170 (gridThreePadded_le_zero 761 1785))))
  have hvalues : 38269264672 + (1185091508 + (0 + (48929762055 + (0)))) = 88384118235 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0762 : gridKernelSum 4096 1 [762] ≤ 88150273767 := by
  have hh := gridThree_row_le_padded 762 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 762 762 4 ≤ 38206818672 + (1047181835 + (0 + (48896273260 + (0)))) := by
    exact gridThreePadded_le_step 762 762 3 38206818672 (1047181835 + (0 + (48896273260 + (0)))) gridThree_slice_upper_1171 (gridThreePadded_le_step 762 1018 2 1047181835 (0 + (48896273260 + (0))) gridThree_slice_upper_1172 (gridThreePadded_le_step 762 1274 1 0 (48896273260 + (0)) gridThree_slice_upper_1173 (gridThreePadded_le_step 762 1530 0 48896273260 (0) gridThree_slice_upper_1174 (gridThreePadded_le_zero 762 1786))))
  have hvalues : 38206818672 + (1047181835 + (0 + (48896273260 + (0)))) = 88150273767 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0763 : gridKernelSum 4096 1 [763] ≤ 88303711737 := by
  have hh := gridThree_row_le_padded 763 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 763 763 4 ≤ 38144616047 + (909591528 + (0 + (49249504162 + (0)))) := by
    exact gridThreePadded_le_step 763 763 3 38144616047 (909591528 + (0 + (49249504162 + (0)))) gridThree_slice_upper_1175 (gridThreePadded_le_step 763 1019 2 909591528 (0 + (49249504162 + (0))) gridThree_slice_upper_1176 (gridThreePadded_le_step 763 1275 1 0 (49249504162 + (0)) gridThree_slice_upper_1177 (gridThreePadded_le_step 763 1531 0 49249504162 (0) gridThree_slice_upper_1178 (gridThreePadded_le_zero 763 1787))))
  have hvalues : 38144616047 + (909591528 + (0 + (49249504162 + (0)))) = 88303711737 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0764 : gridKernelSum 4096 1 [764] ≤ 88070967854 := by
  have hh := gridThree_row_le_padded 764 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 764 764 4 ≤ 38082655681 + (772319003 + (0 + (49215993170 + (0)))) := by
    exact gridThreePadded_le_step 764 764 3 38082655681 (772319003 + (0 + (49215993170 + (0)))) gridThree_slice_upper_1179 (gridThreePadded_le_step 764 1020 2 772319003 (0 + (49215993170 + (0))) gridThree_slice_upper_1180 (gridThreePadded_le_step 764 1276 1 0 (49215993170 + (0)) gridThree_slice_upper_1181 (gridThreePadded_le_step 764 1532 0 49215993170 (0) gridThree_slice_upper_1182 (gridThreePadded_le_zero 764 1788))))
  have hvalues : 38082655681 + (772319003 + (0 + (49215993170 + (0)))) = 88070967854 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0765 : gridKernelSum 4096 1 [765] ≤ 88224953669 := by
  have hh := gridThree_row_le_padded 765 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 765 765 4 ≤ 38020936499 + (635362688 + (0 + (49568654482 + (0)))) := by
    exact gridThreePadded_le_step 765 765 3 38020936499 (635362688 + (0 + (49568654482 + (0)))) gridThree_slice_upper_1183 (gridThreePadded_le_step 765 1021 2 635362688 (0 + (49568654482 + (0))) gridThree_slice_upper_1184 (gridThreePadded_le_step 765 1277 1 0 (49568654482 + (0)) gridThree_slice_upper_1185 (gridThreePadded_le_step 765 1533 0 49568654482 (0) gridThree_slice_upper_1186 (gridThreePadded_le_zero 765 1789))))
  have hvalues : 38020936499 + (635362688 + (0 + (49568654482 + (0)))) = 88224953669 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0766 : gridKernelSum 4096 1 [766] ≤ 87993301852 := by
  have hh := gridThree_row_le_padded 766 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 766 766 4 ≤ 37959457402 + (498721015 + (0 + (49535123435 + (0)))) := by
    exact gridThreePadded_le_step 766 766 3 37959457402 (498721015 + (0 + (49535123435 + (0)))) gridThree_slice_upper_1187 (gridThreePadded_le_step 766 1022 2 498721015 (0 + (49535123435 + (0))) gridThree_slice_upper_1188 (gridThreePadded_le_step 766 1278 1 0 (49535123435 + (0)) gridThree_slice_upper_1189 (gridThreePadded_le_step 766 1534 0 49535123435 (0) gridThree_slice_upper_1190 (gridThreePadded_le_zero 766 1790))))
  have hvalues : 37959457402 + (498721015 + (0 + (49535123435 + (0)))) = 87993301852 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0767 : gridKernelSum 4096 1 [767] ≤ 88147830713 := by
  have hh := gridThree_row_le_padded 767 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 767 767 4 ≤ 37898217294 + (362392423 + (0 + (49887220996 + (0)))) := by
    exact gridThreePadded_le_step 767 767 3 37898217294 (362392423 + (0 + (49887220996 + (0)))) gridThree_slice_upper_1191 (gridThreePadded_le_step 767 1023 2 362392423 (0 + (49887220996 + (0))) gridThree_slice_upper_1192 (gridThreePadded_le_step 767 1279 1 0 (49887220996 + (0)) gridThree_slice_upper_1193 (gridThreePadded_le_step 767 1535 0 49887220996 (0) gridThree_slice_upper_1194 (gridThreePadded_le_zero 767 1791))))
  have hvalues : 37898217294 + (362392423 + (0 + (49887220996 + (0)))) = 88147830713 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0768 : gridKernelSum 4096 1 [768] ≤ 87781437287 := by
  have hh := gridThree_row_le_padded 768 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 768 768 4 ≤ 37927765259 + (0 + (387993776 + (49465678252 + (0)))) := by
    exact gridThreePadded_le_step 768 768 3 37927765259 (0 + (387993776 + (49465678252 + (0)))) gridThree_slice_upper_1195 (gridThreePadded_le_step 768 1024 2 0 (387993776 + (49465678252 + (0))) gridThree_slice_upper_1196 (gridThreePadded_le_step 768 1280 1 387993776 (49465678252 + (0)) gridThree_slice_upper_1197 (gridThreePadded_le_step 768 1536 0 49465678252 (0) gridThree_slice_upper_1198 (gridThreePadded_le_zero 768 1792))))
  have hvalues : 37927765259 + (0 + (387993776 + (49465678252 + (0)))) = 87781437287 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0769 : gridKernelSum 4096 1 [769] ≤ 87800840855 := by
  have hh := gridThree_row_le_padded 769 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 769 769 4 ≤ 37595629246 + (0 + (1163117410 + (49042094199 + (0)))) := by
    exact gridThreePadded_le_step 769 769 3 37595629246 (0 + (1163117410 + (49042094199 + (0)))) gridThree_slice_upper_1199 (gridThreePadded_le_step 769 1025 2 0 (1163117410 + (49042094199 + (0))) gridThree_slice_upper_1200 (gridThreePadded_le_step 769 1281 1 1163117410 (49042094199 + (0)) gridThree_slice_upper_1201 (gridThreePadded_le_step 769 1537 0 49042094199 (0) gridThree_slice_upper_1202 (gridThreePadded_le_zero 769 1793))))
  have hvalues : 37595629246 + (0 + (1163117410 + (49042094199 + (0)))) = 87800840855 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0770 : gridKernelSum 4096 1 [770] ≤ 87435844893 := by
  have hh := gridThree_row_le_padded 770 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 770 770 4 ≤ 37264198068 + (0 + (1937094583 + (48234552242 + (0)))) := by
    exact gridThreePadded_le_step 770 770 3 37264198068 (0 + (1937094583 + (48234552242 + (0)))) gridThree_slice_upper_1203 (gridThreePadded_le_step 770 1026 2 0 (1937094583 + (48234552242 + (0))) gridThree_slice_upper_1204 (gridThreePadded_le_step 770 1282 1 1937094583 (48234552242 + (0)) gridThree_slice_upper_1205 (gridThreePadded_le_step 770 1538 0 48234552242 (0) gridThree_slice_upper_1206 (gridThreePadded_le_zero 770 1794))))
  have hvalues : 37264198068 + (0 + (1937094583 + (48234552242 + (0)))) = 87435844893 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0771 : gridKernelSum 4096 1 [771] ≤ 87456102340 := by
  have hh := gridThree_row_le_padded 771 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 771 771 4 ≤ 36933468158 + (0 + (2709931789 + (47812702393 + (0)))) := by
    exact gridThreePadded_le_step 771 771 3 36933468158 (0 + (2709931789 + (47812702393 + (0)))) gridThree_slice_upper_1207 (gridThreePadded_le_step 771 1027 2 0 (2709931789 + (47812702393 + (0))) gridThree_slice_upper_1208 (gridThreePadded_le_step 771 1283 1 2709931789 (47812702393 + (0)) gridThree_slice_upper_1209 (gridThreePadded_le_step 771 1539 0 47812702393 (0) gridThree_slice_upper_1210 (gridThreePadded_le_zero 771 1795))))
  have hvalues : 36933468158 + (0 + (2709931789 + (47812702393 + (0)))) = 87456102340 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0772 : gridKernelSum 4096 1 [772] ≤ 87092491606 := by
  have hh := gridThree_row_le_padded 772 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 772 772 4 ≤ 36603435940 + (0 + (3481635492 + (47007420174 + (0)))) := by
    exact gridThreePadded_le_step 772 772 3 36603435940 (0 + (3481635492 + (47007420174 + (0)))) gridThree_slice_upper_1211 (gridThreePadded_le_step 772 1028 2 0 (3481635492 + (47007420174 + (0))) gridThree_slice_upper_1212 (gridThreePadded_le_step 772 1284 1 3481635492 (47007420174 + (0)) gridThree_slice_upper_1213 (gridThreePadded_le_step 772 1540 0 47007420174 (0) gridThree_slice_upper_1214 (gridThreePadded_le_zero 772 1796))))
  have hvalues : 36603435940 + (0 + (3481635492 + (47007420174 + (0)))) = 87092491606 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0773 : gridKernelSum 4096 1 [773] ≤ 87113594387 := by
  have hh := gridThree_row_le_padded 773 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 773 773 4 ≤ 36274097910 + (0 + (4252212125 + (46587284352 + (0)))) := by
    exact gridThreePadded_le_step 773 773 3 36274097910 (0 + (4252212125 + (46587284352 + (0)))) gridThree_slice_upper_1215 (gridThreePadded_le_step 773 1029 2 0 (4252212125 + (46587284352 + (0))) gridThree_slice_upper_1216 (gridThreePadded_le_step 773 1285 1 4252212125 (46587284352 + (0)) gridThree_slice_upper_1217 (gridThreePadded_le_step 773 1541 0 46587284352 (0) gridThree_slice_upper_1218 (gridThreePadded_le_zero 773 1797))))
  have hvalues : 36274097910 + (0 + (4252212125 + (46587284352 + (0)))) = 87113594387 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0774 : gridKernelSum 4096 1 [774] ≤ 86751356801 := by
  have hh := gridThree_row_le_padded 774 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 774 774 4 ≤ 35945450508 + (0 + (5021668100 + (45784238193 + (0)))) := by
    exact gridThreePadded_le_step 774 774 3 35945450508 (0 + (5021668100 + (45784238193 + (0)))) gridThree_slice_upper_1219 (gridThreePadded_le_step 774 1030 2 0 (5021668100 + (45784238193 + (0))) gridThree_slice_upper_1220 (gridThreePadded_le_step 774 1286 1 5021668100 (45784238193 + (0)) gridThree_slice_upper_1221 (gridThreePadded_le_step 774 1542 0 45784238193 (0) gridThree_slice_upper_1222 (gridThreePadded_le_zero 774 1798))))
  have hvalues : 35945450508 + (0 + (5021668100 + (45784238193 + (0)))) = 86751356801 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0775 : gridKernelSum 4096 1 [775] ≤ 86773296444 := by
  have hh := gridThree_row_le_padded 775 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 775 775 4 ≤ 35617490232 + (0 + (5790009793 + (45365796419 + (0)))) := by
    exact gridThreePadded_le_step 775 775 3 35617490232 (0 + (5790009793 + (45365796419 + (0)))) gridThree_slice_upper_1223 (gridThreePadded_le_step 775 1031 2 0 (5790009793 + (45365796419 + (0))) gridThree_slice_upper_1224 (gridThreePadded_le_step 775 1287 1 5790009793 (45365796419 + (0)) gridThree_slice_upper_1225 (gridThreePadded_le_step 775 1543 0 45365796419 (0) gridThree_slice_upper_1226 (gridThreePadded_le_zero 775 1799))))
  have hvalues : 35617490232 + (0 + (5790009793 + (45365796419 + (0)))) = 86773296444 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0776 : gridKernelSum 4096 1 [776] ≤ 86412420018 := by
  have hh := gridThree_row_le_padded 776 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 776 776 4 ≤ 35290213599 + (0 + (6557243562 + (44564962857 + (0)))) := by
    exact gridThreePadded_le_step 776 776 3 35290213599 (0 + (6557243562 + (44564962857 + (0)))) gridThree_slice_upper_1227 (gridThreePadded_le_step 776 1032 2 0 (6557243562 + (44564962857 + (0))) gridThree_slice_upper_1228 (gridThreePadded_le_step 776 1288 1 6557243562 (44564962857 + (0)) gridThree_slice_upper_1229 (gridThreePadded_le_step 776 1544 0 44564962857 (0) gridThree_slice_upper_1230 (gridThreePadded_le_zero 776 1800))))
  have hvalues : 35290213599 + (0 + (6557243562 + (44564962857 + (0)))) = 86412420018 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0777 : gridKernelSum 4096 1 [777] ≤ 86435188196 := by
  have hh := gridThree_row_le_padded 777 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 777 777 4 ≤ 34963617160 + (0 + (7323375726 + (44148195310 + (0)))) := by
    exact gridThreePadded_le_step 777 777 3 34963617160 (0 + (7323375726 + (44148195310 + (0)))) gridThree_slice_upper_1231 (gridThreePadded_le_step 777 1033 2 0 (7323375726 + (44148195310 + (0))) gridThree_slice_upper_1232 (gridThreePadded_le_step 777 1289 1 7323375726 (44148195310 + (0)) gridThree_slice_upper_1233 (gridThreePadded_le_step 777 1545 0 44148195310 (0) gridThree_slice_upper_1234 (gridThreePadded_le_zero 777 1801))))
  have hvalues : 34963617160 + (0 + (7323375726 + (44148195310 + (0)))) = 86435188196 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0778 : gridKernelSum 4096 1 [778] ≤ 86075661081 := by
  have hh := gridThree_row_le_padded 778 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 778 778 4 ≤ 34637697434 + (0 + (8088412591 + (43349551056 + (0)))) := by
    exact gridThreePadded_le_step 778 778 3 34637697434 (0 + (8088412591 + (43349551056 + (0)))) gridThree_slice_upper_1235 (gridThreePadded_le_step 778 1034 2 0 (8088412591 + (43349551056 + (0))) gridThree_slice_upper_1236 (gridThreePadded_le_step 778 1290 1 8088412591 (43349551056 + (0)) gridThree_slice_upper_1237 (gridThreePadded_le_step 778 1546 0 43349551056 (0) gridThree_slice_upper_1238 (gridThreePadded_le_zero 778 1802))))
  have hvalues : 34637697434 + (0 + (8088412591 + (43349551056 + (0)))) = 86075661081 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0779 : gridKernelSum 4096 1 [779] ≤ 86099249533 := by
  have hh := gridThree_row_le_padded 779 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 779 779 4 ≤ 34312451014 + (0 + (8852360425 + (42934438094 + (0)))) := by
    exact gridThreePadded_le_step 779 779 3 34312451014 (0 + (8852360425 + (42934438094 + (0)))) gridThree_slice_upper_1239 (gridThreePadded_le_step 779 1035 2 0 (8852360425 + (42934438094 + (0))) gridThree_slice_upper_1240 (gridThreePadded_le_step 779 1291 1 8852360425 (42934438094 + (0)) gridThree_slice_upper_1241 (gridThreePadded_le_step 779 1547 0 42934438094 (0) gridThree_slice_upper_1242 (gridThreePadded_le_zero 779 1803))))
  have hvalues : 34312451014 + (0 + (8852360425 + (42934438094 + (0)))) = 86099249533 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0780 : gridKernelSum 4096 1 [780] ≤ 85741059999 := by
  have hh := gridThree_row_le_padded 780 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 780 780 4 ≤ 33987874458 + (0 + (9615225474 + (42137960067 + (0)))) := by
    exact gridThreePadded_le_step 780 780 3 33987874458 (0 + (9615225474 + (42137960067 + (0)))) gridThree_slice_upper_1243 (gridThreePadded_le_step 780 1036 2 0 (9615225474 + (42137960067 + (0))) gridThree_slice_upper_1244 (gridThreePadded_le_step 780 1292 1 9615225474 (42137960067 + (0)) gridThree_slice_upper_1245 (gridThreePadded_le_step 780 1548 0 42137960067 (0) gridThree_slice_upper_1246 (gridThreePadded_le_zero 780 1804))))
  have hvalues : 33987874458 + (0 + (9615225474 + (42137960067 + (0)))) = 85741059999 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0781 : gridKernelSum 4096 1 [781] ≤ 85765460559 := by
  have hh := gridThree_row_le_padded 781 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 781 781 4 ≤ 33663964374 + (0 + (10377013958 + (41724482227 + (0)))) := by
    exact gridThreePadded_le_step 781 781 3 33663964374 (0 + (10377013958 + (41724482227 + (0)))) gridThree_slice_upper_1247 (gridThreePadded_le_step 781 1037 2 0 (10377013958 + (41724482227 + (0))) gridThree_slice_upper_1248 (gridThreePadded_le_step 781 1293 1 10377013958 (41724482227 + (0)) gridThree_slice_upper_1249 (gridThreePadded_le_step 781 1549 0 41724482227 (0) gridThree_slice_upper_1250 (gridThreePadded_le_zero 781 1805))))
  have hvalues : 33663964374 + (0 + (10377013958 + (41724482227 + (0)))) = 85765460559 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0782 : gridKernelSum 4096 1 [782] ≤ 85408596993 := by
  have hh := gridThree_row_le_padded 782 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 782 782 4 ≤ 33340717382 + (0 + (11137732068 + (40930147543 + (0)))) := by
    exact gridThreePadded_le_step 782 782 3 33340717382 (0 + (11137732068 + (40930147543 + (0)))) gridThree_slice_upper_1251 (gridThreePadded_le_step 782 1038 2 0 (11137732068 + (40930147543 + (0))) gridThree_slice_upper_1252 (gridThreePadded_le_step 782 1294 1 11137732068 (40930147543 + (0)) gridThree_slice_upper_1253 (gridThreePadded_le_step 782 1550 0 40930147543 (0) gridThree_slice_upper_1254 (gridThreePadded_le_zero 782 1806))))
  have hvalues : 33340717382 + (0 + (11137732068 + (40930147543 + (0)))) = 85408596993 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0783 : gridKernelSum 4096 1 [783] ≤ 85433801617 := by
  have hh := gridThree_row_le_padded 783 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 783 783 4 ≤ 33018130122 + (0 + (11897385979 + (40518285516 + (0)))) := by
    exact gridThreePadded_le_step 783 783 3 33018130122 (0 + (11897385979 + (40518285516 + (0)))) gridThree_slice_upper_1255 (gridThreePadded_le_step 783 1039 2 0 (11897385979 + (40518285516 + (0))) gridThree_slice_upper_1256 (gridThreePadded_le_step 783 1295 1 11897385979 (40518285516 + (0)) gridThree_slice_upper_1257 (gridThreePadded_le_step 783 1551 0 40518285516 (0) gridThree_slice_upper_1258 (gridThreePadded_le_zero 783 1807))))
  have hvalues : 33018130122 + (0 + (11897385979 + (40518285516 + (0)))) = 85433801617 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0784 : gridKernelSum 4096 1 [784] ≤ 85078252525 := by
  have hh := gridThree_row_le_padded 784 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 784 784 4 ≤ 32696199242 + (0 + (12655981818 + (39726071465 + (0)))) := by
    exact gridThreePadded_le_step 784 784 3 32696199242 (0 + (12655981818 + (39726071465 + (0)))) gridThree_slice_upper_1259 (gridThreePadded_le_step 784 1040 2 0 (12655981818 + (39726071465 + (0))) gridThree_slice_upper_1260 (gridThreePadded_le_step 784 1296 1 12655981818 (39726071465 + (0)) gridThree_slice_upper_1261 (gridThreePadded_le_step 784 1552 0 39726071465 (0) gridThree_slice_upper_1262 (gridThreePadded_le_zero 784 1808))))
  have hvalues : 32696199242 + (0 + (12655981818 + (39726071465 + (0)))) = 85078252525 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0785 : gridKernelSum 4096 1 [785] ≤ 85104253224 := by
  have hh := gridThree_row_le_padded 785 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 785 785 4 ≤ 32374921409 + (0 + (13413525712 + (39315806103 + (0)))) := by
    exact gridThreePadded_le_step 785 785 3 32374921409 (0 + (13413525712 + (39315806103 + (0)))) gridThree_slice_upper_1263 (gridThreePadded_le_step 785 1041 2 0 (13413525712 + (39315806103 + (0))) gridThree_slice_upper_1264 (gridThreePadded_le_step 785 1297 1 13413525712 (39315806103 + (0)) gridThree_slice_upper_1265 (gridThreePadded_le_step 785 1553 0 39315806103 (0) gridThree_slice_upper_1266 (gridThreePadded_le_zero 785 1809))))
  have hvalues : 32374921409 + (0 + (13413525712 + (39315806103 + (0)))) = 85104253224 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0786 : gridKernelSum 4096 1 [786] ≤ 84750007248 := by
  have hh := gridThree_row_le_padded 786 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 786 786 4 ≤ 32054293315 + (0 + (14170023750 + (38525690183 + (0)))) := by
    exact gridThreePadded_le_step 786 786 3 32054293315 (0 + (14170023750 + (38525690183 + (0)))) gridThree_slice_upper_1267 (gridThreePadded_le_step 786 1042 2 0 (14170023750 + (38525690183 + (0))) gridThree_slice_upper_1268 (gridThreePadded_le_step 786 1298 1 14170023750 (38525690183 + (0)) gridThree_slice_upper_1269 (gridThreePadded_le_step 786 1554 0 38525690183 (0) gridThree_slice_upper_1270 (gridThreePadded_le_zero 786 1810))))
  have hvalues : 32054293315 + (0 + (14170023750 + (38525690183 + (0)))) = 84750007248 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0787 : gridKernelSum 4096 1 [787] ≤ 84776796149 := by
  have hh := gridThree_row_le_padded 787 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 787 787 4 ≤ 31734311646 + (0 + (14925481992 + (38117002511 + (0)))) := by
    exact gridThreePadded_le_step 787 787 3 31734311646 (0 + (14925481992 + (38117002511 + (0)))) gridThree_slice_upper_1271 (gridThreePadded_le_step 787 1043 2 0 (14925481992 + (38117002511 + (0))) gridThree_slice_upper_1272 (gridThreePadded_le_step 787 1299 1 14925481992 (38117002511 + (0)) gridThree_slice_upper_1273 (gridThreePadded_le_step 787 1555 0 38117002511 (0) gridThree_slice_upper_1274 (gridThreePadded_le_zero 787 1811))))
  have hvalues : 31734311646 + (0 + (14925481992 + (38117002511 + (0)))) = 84776796149 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0788 : gridKernelSum 4096 1 [788] ≤ 84423841995 := by
  have hh := gridThree_row_le_padded 788 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 788 788 4 ≤ 31414973129 + (0 + (15679906483 + (37328962383 + (0)))) := by
    exact gridThreePadded_le_step 788 788 3 31414973129 (0 + (15679906483 + (37328962383 + (0)))) gridThree_slice_upper_1275 (gridThreePadded_le_step 788 1044 2 0 (15679906483 + (37328962383 + (0))) gridThree_slice_upper_1276 (gridThreePadded_le_step 788 1300 1 15679906483 (37328962383 + (0)) gridThree_slice_upper_1277 (gridThreePadded_le_step 788 1556 0 37328962383 (0) gridThree_slice_upper_1278 (gridThreePadded_le_zero 788 1812))))
  have hvalues : 31414973129 + (0 + (15679906483 + (37328962383 + (0)))) = 84423841995 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0789 : gridKernelSum 4096 1 [789] ≤ 84451411330 := by
  have hh := gridThree_row_le_padded 789 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 789 789 4 ≤ 31096274507 + (0 + (16433303234 + (36921833589 + (0)))) := by
    exact gridThreePadded_le_step 789 789 3 31096274507 (0 + (16433303234 + (36921833589 + (0)))) gridThree_slice_upper_1279 (gridThreePadded_le_step 789 1045 2 0 (16433303234 + (36921833589 + (0))) gridThree_slice_upper_1280 (gridThreePadded_le_step 789 1301 1 16433303234 (36921833589 + (0)) gridThree_slice_upper_1281 (gridThreePadded_le_step 789 1557 0 36921833589 (0) gridThree_slice_upper_1282 (gridThreePadded_le_zero 789 1813))))
  have hvalues : 31096274507 + (0 + (16433303234 + (36921833589 + (0)))) = 84451411330 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0790 : gridKernelSum 4096 1 [790] ≤ 84099737859 := by
  have hh := gridThree_row_le_padded 790 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 790 790 4 ≤ 30778212513 + (0 + (17185678232 + (36135847114 + (0)))) := by
    exact gridThreePadded_le_step 790 790 3 30778212513 (0 + (17185678232 + (36135847114 + (0)))) gridThree_slice_upper_1283 (gridThreePadded_le_step 790 1046 2 0 (17185678232 + (36135847114 + (0))) gridThree_slice_upper_1284 (gridThreePadded_le_step 790 1302 1 17185678232 (36135847114 + (0)) gridThree_slice_upper_1285 (gridThreePadded_le_step 790 1558 0 36135847114 (0) gridThree_slice_upper_1286 (gridThreePadded_le_zero 790 1814))))
  have hvalues : 30778212513 + (0 + (17185678232 + (36135847114 + (0)))) = 84099737859 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0791 : gridKernelSum 4096 1 [791] ≤ 84128079892 := by
  have hh := gridThree_row_le_padded 791 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 791 791 4 ≤ 30460783930 + (0 + (17937037450 + (35730258512 + (0)))) := by
    exact gridThreePadded_le_step 791 791 3 30460783930 (0 + (17937037450 + (35730258512 + (0)))) gridThree_slice_upper_1287 (gridThreePadded_le_step 791 1047 2 0 (17937037450 + (35730258512 + (0))) gridThree_slice_upper_1288 (gridThreePadded_le_step 791 1303 1 17937037450 (35730258512 + (0)) gridThree_slice_upper_1289 (gridThreePadded_le_step 791 1559 0 35730258512 (0) gridThree_slice_upper_1290 (gridThreePadded_le_zero 791 1815))))
  have hvalues : 30460783930 + (0 + (17937037450 + (35730258512 + (0)))) = 84128079892 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0792 : gridKernelSum 4096 1 [792] ≤ 83777676098 := by
  have hh := gridThree_row_le_padded 792 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 792 792 4 ≤ 30143985532 + (0 + (18687386831 + (34946303735 + (0)))) := by
    exact gridThreePadded_le_step 792 792 3 30143985532 (0 + (18687386831 + (34946303735 + (0)))) gridThree_slice_upper_1291 (gridThreePadded_le_step 792 1048 2 0 (18687386831 + (34946303735 + (0))) gridThree_slice_upper_1292 (gridThreePadded_le_step 792 1304 1 18687386831 (34946303735 + (0)) gridThree_slice_upper_1293 (gridThreePadded_le_step 792 1560 0 34946303735 (0) gridThree_slice_upper_1294 (gridThreePadded_le_zero 792 1816))))
  have hvalues : 30143985532 + (0 + (18687386831 + (34946303735 + (0)))) = 83777676098 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0793 : gridKernelSum 4096 1 [793] ≤ 83806783231 := by
  have hh := gridThree_row_le_padded 793 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 793 793 4 ≤ 29827814123 + (0 + (19436732287 + (34542236821 + (0)))) := by
    exact gridThreePadded_le_step 793 793 3 29827814123 (0 + (19436732287 + (34542236821 + (0)))) gridThree_slice_upper_1295 (gridThreePadded_le_step 793 1049 2 0 (19436732287 + (34542236821 + (0))) gridThree_slice_upper_1296 (gridThreePadded_le_step 793 1305 1 19436732287 (34542236821 + (0)) gridThree_slice_upper_1297 (gridThreePadded_le_step 793 1561 0 34542236821 (0) gridThree_slice_upper_1298 (gridThreePadded_le_zero 793 1817))))
  have hvalues : 29827814123 + (0 + (19436732287 + (34542236821 + (0)))) = 83806783231 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0794 : gridKernelSum 4096 1 [794] ≤ 83457638135 := by
  have hh := gridThree_row_le_padded 794 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 794 794 4 ≤ 29512266502 + (0 + (20185079708 + (33760291925 + (0)))) := by
    exact gridThreePadded_le_step 794 794 3 29512266502 (0 + (20185079708 + (33760291925 + (0)))) gridThree_slice_upper_1299 (gridThreePadded_le_step 794 1050 2 0 (20185079708 + (33760291925 + (0))) gridThree_slice_upper_1300 (gridThreePadded_le_step 794 1306 1 20185079708 (33760291925 + (0)) gridThree_slice_upper_1301 (gridThreePadded_le_step 794 1562 0 33760291925 (0) gridThree_slice_upper_1302 (gridThreePadded_le_zero 794 1818))))
  have hvalues : 29512266502 + (0 + (20185079708 + (33760291925 + (0)))) = 83457638135 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0795 : gridKernelSum 4096 1 [795] ≤ 83487502848 := by
  have hh := gridThree_row_le_padded 795 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 795 795 4 ≤ 29197339529 + (0 + (20932434970 + (33357728349 + (0)))) := by
    exact gridThreePadded_le_step 795 795 3 29197339529 (0 + (20932434970 + (33357728349 + (0)))) gridThree_slice_upper_1303 (gridThreePadded_le_step 795 1051 2 0 (20932434970 + (33357728349 + (0))) gridThree_slice_upper_1304 (gridThreePadded_le_step 795 1307 1 20932434970 (33357728349 + (0)) gridThree_slice_upper_1305 (gridThreePadded_le_step 795 1563 0 33357728349 (0) gridThree_slice_upper_1306 (gridThreePadded_le_zero 795 1819))))
  have hvalues : 29197339529 + (0 + (20932434970 + (33357728349 + (0)))) = 83487502848 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0796 : gridKernelSum 4096 1 [796] ≤ 83139605685 := by
  have hh := gridThree_row_le_padded 796 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 796 796 4 ≤ 28883030021 + (0 + (21678803922 + (32577771742 + (0)))) := by
    exact gridThreePadded_le_step 796 796 3 28883030021 (0 + (21678803922 + (32577771742 + (0)))) gridThree_slice_upper_1307 (gridThreePadded_le_step 796 1052 2 0 (21678803922 + (32577771742 + (0))) gridThree_slice_upper_1308 (gridThreePadded_le_step 796 1308 1 21678803922 (32577771742 + (0)) gridThree_slice_upper_1309 (gridThreePadded_le_step 796 1564 0 32577771742 (0) gridThree_slice_upper_1310 (gridThreePadded_le_zero 796 1820))))
  have hvalues : 28883030021 + (0 + (21678803922 + (32577771742 + (0)))) = 83139605685 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0797 : gridKernelSum 4096 1 [797] ≤ 83170220506 := by
  have hh := gridThree_row_le_padded 797 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 797 797 4 ≤ 28569334852 + (0 + (22424192375 + (32176693279 + (0)))) := by
    exact gridThreePadded_le_step 797 797 3 28569334852 (0 + (22424192375 + (32176693279 + (0)))) gridThree_slice_upper_1311 (gridThreePadded_le_step 797 1053 2 0 (22424192375 + (32176693279 + (0))) gridThree_slice_upper_1312 (gridThreePadded_le_step 797 1309 1 22424192375 (32176693279 + (0)) gridThree_slice_upper_1313 (gridThreePadded_le_step 797 1565 0 32176693279 (0) gridThree_slice_upper_1314 (gridThreePadded_le_zero 797 1821))))
  have hvalues : 28569334852 + (0 + (22424192375 + (32176693279 + (0)))) = 83170220506 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0798 : gridKernelSum 4096 1 [798] ≤ 82823560543 := by
  have hh := gridThree_row_le_padded 798 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 798 798 4 ≤ 28256250902 + (0 + (23168606134 + (31398703507 + (0)))) := by
    exact gridThreePadded_le_step 798 798 3 28256250902 (0 + (23168606134 + (31398703507 + (0)))) gridThree_slice_upper_1315 (gridThreePadded_le_step 798 1054 2 0 (23168606134 + (31398703507 + (0))) gridThree_slice_upper_1316 (gridThreePadded_le_step 798 1310 1 23168606134 (31398703507 + (0)) gridThree_slice_upper_1317 (gridThreePadded_le_step 798 1566 0 31398703507 (0) gridThree_slice_upper_1318 (gridThreePadded_le_zero 798 1822))))
  have hvalues : 28256250902 + (0 + (23168606134 + (31398703507 + (0)))) = 82823560543 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0799 : gridKernelSum 4096 1 [799] ≤ 82854918148 := by
  have hh := gridThree_row_le_padded 799 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 799 799 4 ≤ 27943775059 + (0 + (23912050983 + (30999092106 + (0)))) := by
    exact gridThreePadded_le_step 799 799 3 27943775059 (0 + (23912050983 + (30999092106 + (0)))) gridThree_slice_upper_1319 (gridThreePadded_le_step 799 1055 2 0 (23912050983 + (30999092106 + (0))) gridThree_slice_upper_1320 (gridThreePadded_le_step 799 1311 1 23912050983 (30999092106 + (0)) gridThree_slice_upper_1321 (gridThreePadded_le_step 799 1567 0 30999092106 (0) gridThree_slice_upper_1322 (gridThreePadded_le_zero 799 1823))))
  have hvalues : 27943775059 + (0 + (23912050983 + (30999092106 + (0)))) = 82854918148 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0800 : gridKernelSum 4096 1 [800] ≤ 82509484785 := by
  have hh := gridThree_row_le_padded 800 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 800 800 4 ≤ 27631904232 + (0 + (24654532663 + (30223047890 + (0)))) := by
    exact gridThreePadded_le_step 800 800 3 27631904232 (0 + (24654532663 + (30223047890 + (0)))) gridThree_slice_upper_1323 (gridThreePadded_le_step 800 1056 2 0 (24654532663 + (30223047890 + (0))) gridThree_slice_upper_1324 (gridThreePadded_le_step 800 1312 1 24654532663 (30223047890 + (0)) gridThree_slice_upper_1325 (gridThreePadded_le_step 800 1568 0 30223047890 (0) gridThree_slice_upper_1326 (gridThreePadded_le_zero 800 1824))))
  have hvalues : 27631904232 + (0 + (24654532663 + (30223047890 + (0)))) = 82509484785 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0801 : gridKernelSum 4096 1 [801] ≤ 82541577876 := by
  have hh := gridThree_row_le_padded 801 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 801 801 4 ≤ 27320635333 + (0 + (25396056910 + (29824885633 + (0)))) := by
    exact gridThreePadded_le_step 801 801 3 27320635333 (0 + (25396056910 + (29824885633 + (0)))) gridThree_slice_upper_1327 (gridThreePadded_le_step 801 1057 2 0 (25396056910 + (29824885633 + (0))) gridThree_slice_upper_1328 (gridThreePadded_le_step 801 1313 1 25396056910 (29824885633 + (0)) gridThree_slice_upper_1329 (gridThreePadded_le_step 801 1569 0 29824885633 (0) gridThree_slice_upper_1330 (gridThreePadded_le_zero 801 1825))))
  have hvalues : 27320635333 + (0 + (25396056910 + (29824885633 + (0)))) = 82541577876 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0802 : gridKernelSum 4096 1 [802] ≤ 82197360612 := by
  have hh := gridThree_row_le_padded 802 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 802 802 4 ≤ 27009965307 + (0 + (26136629431 + (29050765874 + (0)))) := by
    exact gridThreePadded_le_step 802 802 3 27009965307 (0 + (26136629431 + (29050765874 + (0)))) gridThree_slice_upper_1331 (gridThreePadded_le_step 802 1058 2 0 (26136629431 + (29050765874 + (0))) gridThree_slice_upper_1332 (gridThreePadded_le_step 802 1314 1 26136629431 (29050765874 + (0)) gridThree_slice_upper_1333 (gridThreePadded_le_step 802 1570 0 29050765874 (0) gridThree_slice_upper_1334 (gridThreePadded_le_zero 802 1826))))
  have hvalues : 27009965307 + (0 + (26136629431 + (29050765874 + (0)))) = 82197360612 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0803 : gridKernelSum 4096 1 [803] ≤ 82230182000 := by
  have hh := gridThree_row_le_padded 803 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 803 803 4 ≤ 26699891107 + (0 + (26876255914 + (28654034979 + (0)))) := by
    exact gridThreePadded_le_step 803 803 3 26699891107 (0 + (26876255914 + (28654034979 + (0)))) gridThree_slice_upper_1335 (gridThreePadded_le_step 803 1059 2 0 (26876255914 + (28654034979 + (0))) gridThree_slice_upper_1336 (gridThreePadded_le_step 803 1315 1 26876255914 (28654034979 + (0)) gridThree_slice_upper_1337 (gridThreePadded_le_step 803 1571 0 28654034979 (0) gridThree_slice_upper_1338 (gridThreePadded_le_zero 803 1827))))
  have hvalues : 26699891107 + (0 + (26876255914 + (28654034979 + (0)))) = 82230182000 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0804 : gridKernelSum 4096 1 [804] ≤ 81887170438 := by
  have hh := gridThree_row_le_padded 804 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 804 804 4 ≤ 26390409699 + (0 + (27614942014 + (27881818725 + (0)))) := by
    exact gridThreePadded_le_step 804 804 3 26390409699 (0 + (27614942014 + (27881818725 + (0)))) gridThree_slice_upper_1339 (gridThreePadded_le_step 804 1060 2 0 (27614942014 + (27881818725 + (0))) gridThree_slice_upper_1340 (gridThreePadded_le_step 804 1316 1 27614942014 (27881818725 + (0)) gridThree_slice_upper_1341 (gridThreePadded_le_step 804 1572 0 27881818725 (0) gridThree_slice_upper_1342 (gridThreePadded_le_zero 804 1828))))
  have hvalues : 26390409699 + (0 + (27614942014 + (27881818725 + (0)))) = 81887170438 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0805 : gridKernelSum 4096 1 [805] ≤ 81920712998 := by
  have hh := gridThree_row_le_padded 805 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 805 805 4 ≤ 26081518053 + (0 + (28352693380 + (27486501565 + (0)))) := by
    exact gridThreePadded_le_step 805 805 3 26081518053 (0 + (28352693380 + (27486501565 + (0)))) gridThree_slice_upper_1343 (gridThreePadded_le_step 805 1061 2 0 (28352693380 + (27486501565 + (0))) gridThree_slice_upper_1344 (gridThreePadded_le_step 805 1317 1 28352693380 (27486501565 + (0)) gridThree_slice_upper_1345 (gridThreePadded_le_step 805 1573 0 27486501565 (0) gridThree_slice_upper_1346 (gridThreePadded_le_zero 805 1829))))
  have hvalues : 26081518053 + (0 + (28352693380 + (27486501565 + (0)))) = 81920712998 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0806 : gridKernelSum 4096 1 [806] ≤ 81578896843 := by
  have hh := gridThree_row_le_padded 806 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 806 806 4 ≤ 25773213187 + (0 + (29089515632 + (26716168024 + (0)))) := by
    exact gridThreePadded_le_step 806 806 3 25773213187 (0 + (29089515632 + (26716168024 + (0)))) gridThree_slice_upper_1347 (gridThreePadded_le_step 806 1062 2 0 (29089515632 + (26716168024 + (0))) gridThree_slice_upper_1348 (gridThreePadded_le_step 806 1318 1 29089515632 (26716168024 + (0)) gridThree_slice_upper_1349 (gridThreePadded_le_step 806 1574 0 26716168024 (0) gridThree_slice_upper_1350 (gridThreePadded_le_zero 806 1830))))
  have hvalues : 25773213187 + (0 + (29089515632 + (26716168024 + (0)))) = 81578896843 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0807 : gridKernelSum 4096 1 [807] ≤ 81613153559 := by
  have hh := gridThree_row_le_padded 807 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 807 807 4 ≤ 25465492086 + (0 + (29825414360 + (26322247113 + (0)))) := by
    exact gridThreePadded_le_step 807 807 3 25465492086 (0 + (29825414360 + (26322247113 + (0)))) gridThree_slice_upper_1351 (gridThreePadded_le_step 807 1063 2 0 (29825414360 + (26322247113 + (0))) gridThree_slice_upper_1352 (gridThreePadded_le_step 807 1319 1 29825414360 (26322247113 + (0)) gridThree_slice_upper_1353 (gridThreePadded_le_step 807 1575 0 26322247113 (0) gridThree_slice_upper_1354 (gridThreePadded_le_zero 807 1831))))
  have hvalues : 25465492086 + (0 + (29825414360 + (26322247113 + (0)))) = 81613153559 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0808 : gridKernelSum 4096 1 [808] ≤ 81272522604 := by
  have hh := gridThree_row_le_padded 808 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 808 808 4 ≤ 25158351795 + (0 + (30560395140 + (25553775669 + (0)))) := by
    exact gridThreePadded_le_step 808 808 3 25158351795 (0 + (30560395140 + (25553775669 + (0)))) gridThree_slice_upper_1355 (gridThreePadded_le_step 808 1064 2 0 (30560395140 + (25553775669 + (0))) gridThree_slice_upper_1356 (gridThreePadded_le_step 808 1320 1 30560395140 (25553775669 + (0)) gridThree_slice_upper_1357 (gridThreePadded_le_step 808 1576 0 25553775669 (0) gridThree_slice_upper_1358 (gridThreePadded_le_zero 808 1832))))
  have hvalues : 25158351795 + (0 + (30560395140 + (25553775669 + (0)))) = 81272522604 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0809 : gridKernelSum 4096 1 [809] ≤ 81307486493 := by
  have hh := gridThree_row_le_padded 809 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 809 809 4 ≤ 24851789337 + (0 + (31294463531 + (25161233625 + (0)))) := by
    exact gridThreePadded_le_step 809 809 3 24851789337 (0 + (31294463531 + (25161233625 + (0)))) gridThree_slice_upper_1359 (gridThreePadded_le_step 809 1065 2 0 (31294463531 + (25161233625 + (0))) gridThree_slice_upper_1360 (gridThreePadded_le_step 809 1321 1 31294463531 (25161233625 + (0)) gridThree_slice_upper_1361 (gridThreePadded_le_step 809 1577 0 25161233625 (0) gridThree_slice_upper_1362 (gridThreePadded_le_zero 809 1833))))
  have hvalues : 24851789337 + (0 + (31294463531 + (25161233625 + (0)))) = 81307486493 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0810 : gridKernelSum 4096 1 [810] ≤ 80968030672 := by
  have hh := gridThree_row_le_padded 810 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 810 810 4 ≤ 24545801778 + (0 + (32027625070 + (24394603824 + (0)))) := by
    exact gridThreePadded_le_step 810 810 3 24545801778 (0 + (32027625070 + (24394603824 + (0)))) gridThree_slice_upper_1363 (gridThreePadded_le_step 810 1066 2 0 (32027625070 + (24394603824 + (0))) gridThree_slice_upper_1364 (gridThreePadded_le_step 810 1322 1 32027625070 (24394603824 + (0)) gridThree_slice_upper_1365 (gridThreePadded_le_step 810 1578 0 24394603824 (0) gridThree_slice_upper_1366 (gridThreePadded_le_zero 810 1834))))
  have hvalues : 24545801778 + (0 + (32027625070 + (24394603824 + (0)))) = 80968030672 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0811 : gridKernelSum 4096 1 [811] ≤ 81003694878 := by
  have hh := gridThree_row_le_padded 811 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 811 811 4 ≤ 24240386174 + (0 + (32759885263 + (24003423441 + (0)))) := by
    exact gridThreePadded_le_step 811 811 3 24240386174 (0 + (32759885263 + (24003423441 + (0)))) gridThree_slice_upper_1367 (gridThreePadded_le_step 811 1067 2 0 (32759885263 + (24003423441 + (0))) gridThree_slice_upper_1368 (gridThreePadded_le_step 811 1323 1 32759885263 (24003423441 + (0)) gridThree_slice_upper_1369 (gridThreePadded_le_step 811 1579 0 24003423441 (0) gridThree_slice_upper_1370 (gridThreePadded_le_zero 811 1835))))
  have hvalues : 24240386174 + (0 + (32759885263 + (24003423441 + (0)))) = 81003694878 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0812 : gridKernelSum 4096 1 [812] ≤ 80665404159 := by
  have hh := gridThree_row_le_padded 812 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 812 812 4 ≤ 23935539608 + (0 + (33491249603 + (23238614948 + (0)))) := by
    exact gridThreePadded_le_step 812 812 3 23935539608 (0 + (33491249603 + (23238614948 + (0)))) gridThree_slice_upper_1371 (gridThreePadded_le_step 812 1068 2 0 (33491249603 + (23238614948 + (0))) gridThree_slice_upper_1372 (gridThreePadded_le_step 812 1324 1 33491249603 (23238614948 + (0)) gridThree_slice_upper_1373 (gridThreePadded_le_step 812 1580 0 23238614948 (0) gridThree_slice_upper_1374 (gridThreePadded_le_zero 812 1836))))
  have hvalues : 23935539608 + (0 + (33491249603 + (23238614948 + (0)))) = 80665404159 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0813 : gridKernelSum 4096 1 [813] ≤ 80701761872 := by
  have hh := gridThree_row_le_padded 813 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 813 813 4 ≤ 23631259190 + (0 + (34221723550 + (22848779132 + (0)))) := by
    exact gridThreePadded_le_step 813 813 3 23631259190 (0 + (34221723550 + (22848779132 + (0)))) gridThree_slice_upper_1375 (gridThreePadded_le_step 813 1069 2 0 (34221723550 + (22848779132 + (0))) gridThree_slice_upper_1376 (gridThreePadded_le_step 813 1325 1 34221723550 (22848779132 + (0)) gridThree_slice_upper_1377 (gridThreePadded_le_step 813 1581 0 22848779132 (0) gridThree_slice_upper_1378 (gridThreePadded_le_zero 813 1837))))
  have hvalues : 23631259190 + (0 + (34221723550 + (22848779132 + (0)))) = 80701761872 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0814 : gridKernelSum 4096 1 [814] ≤ 80364626355 := by
  have hh := gridThree_row_le_padded 814 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 814 814 4 ≤ 23327541990 + (0 + (34951312569 + (22085771796 + (0)))) := by
    exact gridThreePadded_le_step 814 814 3 23327541990 (0 + (34951312569 + (22085771796 + (0)))) gridThree_slice_upper_1379 (gridThreePadded_le_step 814 1070 2 0 (34951312569 + (22085771796 + (0))) gridThree_slice_upper_1380 (gridThreePadded_le_step 814 1326 1 34951312569 (22085771796 + (0)) gridThree_slice_upper_1381 (gridThreePadded_le_step 814 1582 0 22085771796 (0) gridThree_slice_upper_1382 (gridThreePadded_le_zero 814 1838))))
  have hvalues : 23327541990 + (0 + (34951312569 + (22085771796 + (0)))) = 80364626355 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0815 : gridKernelSum 4096 1 [815] ≤ 80401670827 := by
  have hh := gridThree_row_le_padded 815 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 815 815 4 ≤ 23024385165 + (0 + (35680022084 + (21697263578 + (0)))) := by
    exact gridThreePadded_le_step 815 815 3 23024385165 (0 + (35680022084 + (21697263578 + (0)))) gridThree_slice_upper_1383 (gridThreePadded_le_step 815 1071 2 0 (35680022084 + (21697263578 + (0))) gridThree_slice_upper_1384 (gridThreePadded_le_step 815 1327 1 35680022084 (21697263578 + (0)) gridThree_slice_upper_1385 (gridThreePadded_le_step 815 1583 0 21697263578 (0) gridThree_slice_upper_1386 (gridThreePadded_le_zero 815 1839))))
  have hvalues : 23024385165 + (0 + (35680022084 + (21697263578 + (0)))) = 80401670827 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0816 : gridKernelSum 4096 1 [816] ≤ 80065680744 := by
  have hh := gridThree_row_le_padded 816 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 816 816 4 ≤ 22721785848 + (0 + (36407857494 + (20936037402 + (0)))) := by
    exact gridThreePadded_le_step 816 816 3 22721785848 (0 + (36407857494 + (20936037402 + (0)))) gridThree_slice_upper_1387 (gridThreePadded_le_step 816 1072 2 0 (36407857494 + (20936037402 + (0))) gridThree_slice_upper_1388 (gridThreePadded_le_step 816 1328 1 36407857494 (20936037402 + (0)) gridThree_slice_upper_1389 (gridThreePadded_le_step 816 1584 0 20936037402 (0) gridThree_slice_upper_1390 (gridThreePadded_le_zero 816 1840))))
  have hvalues : 22721785848 + (0 + (36407857494 + (20936037402 + (0)))) = 80065680744 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0817 : gridKernelSum 4096 1 [817] ≤ 80103405306 := by
  have hh := gridThree_row_le_padded 817 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 817 817 4 ≤ 22419741163 + (0 + (37134824192 + (20548839951 + (0)))) := by
    exact gridThreePadded_le_step 817 817 3 22419741163 (0 + (37134824192 + (20548839951 + (0)))) gridThree_slice_upper_1391 (gridThreePadded_le_step 817 1073 2 0 (37134824192 + (20548839951 + (0))) gridThree_slice_upper_1392 (gridThreePadded_le_step 817 1329 1 37134824192 (20548839951 + (0)) gridThree_slice_upper_1393 (gridThreePadded_le_step 817 1585 0 20548839951 (0) gridThree_slice_upper_1394 (gridThreePadded_le_zero 817 1841))))
  have hvalues : 22419741163 + (0 + (37134824192 + (20548839951 + (0)))) = 80103405306 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0818 : gridKernelSum 4096 1 [818] ≤ 79768550918 := by
  have hh := gridThree_row_le_padded 818 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 818 818 4 ≤ 22118248300 + (0 + (37860927563 + (19789375055 + (0)))) := by
    exact gridThreePadded_le_step 818 818 3 22118248300 (0 + (37860927563 + (19789375055 + (0)))) gridThree_slice_upper_1395 (gridThreePadded_le_step 818 1074 2 0 (37860927563 + (19789375055 + (0))) gridThree_slice_upper_1396 (gridThreePadded_le_step 818 1330 1 37860927563 (19789375055 + (0)) gridThree_slice_upper_1397 (gridThreePadded_le_step 818 1586 0 19789375055 (0) gridThree_slice_upper_1398 (gridThreePadded_le_zero 818 1842))))
  have hvalues : 22118248300 + (0 + (37860927563 + (19789375055 + (0)))) = 79768550918 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0819 : gridKernelSum 4096 1 [819] ≤ 79806949029 := by
  have hh := gridThree_row_le_padded 819 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 819 819 4 ≤ 21817304429 + (0 + (38586172932 + (19403471668 + (0)))) := by
    exact gridThreePadded_le_step 819 819 3 21817304429 (0 + (38586172932 + (19403471668 + (0)))) gridThree_slice_upper_1399 (gridThreePadded_le_step 819 1075 2 0 (38586172932 + (19403471668 + (0))) gridThree_slice_upper_1400 (gridThreePadded_le_step 819 1331 1 38586172932 (19403471668 + (0)) gridThree_slice_upper_1401 (gridThreePadded_le_step 819 1587 0 19403471668 (0) gridThree_slice_upper_1402 (gridThreePadded_le_zero 819 1843))))
  have hvalues : 21817304429 + (0 + (38586172932 + (19403471668 + (0)))) = 79806949029 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0820 : gridKernelSum 4096 1 [820] ≤ 79473220699 := by
  have hh := gridThree_row_le_padded 820 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 820 820 4 ≤ 21516906718 + (0 + (39310565637 + (18645748344 + (0)))) := by
    exact gridThreePadded_le_step 820 820 3 21516906718 (0 + (39310565637 + (18645748344 + (0)))) gridThree_slice_upper_1403 (gridThreePadded_le_step 820 1076 2 0 (39310565637 + (18645748344 + (0))) gridThree_slice_upper_1404 (gridThreePadded_le_step 820 1332 1 39310565637 (18645748344 + (0)) gridThree_slice_upper_1405 (gridThreePadded_le_step 820 1588 0 18645748344 (0) gridThree_slice_upper_1406 (gridThreePadded_le_zero 820 1844))))
  have hvalues : 21516906718 + (0 + (39310565637 + (18645748344 + (0)))) = 79473220699 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0821 : gridKernelSum 4096 1 [821] ≤ 79512285811 := by
  have hh := gridThree_row_le_padded 821 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 821 821 4 ≤ 21217052395 + (0 + (40034110985 + (18261122431 + (0)))) := by
    exact gridThreePadded_le_step 821 821 3 21217052395 (0 + (40034110985 + (18261122431 + (0)))) gridThree_slice_upper_1407 (gridThreePadded_le_step 821 1077 2 0 (40034110985 + (18261122431 + (0))) gridThree_slice_upper_1408 (gridThreePadded_le_step 821 1333 1 40034110985 (18261122431 + (0)) gridThree_slice_upper_1409 (gridThreePadded_le_step 821 1589 0 18261122431 (0) gridThree_slice_upper_1410 (gridThreePadded_le_zero 821 1845))))
  have hvalues : 21217052395 + (0 + (40034110985 + (18261122431 + (0)))) = 79512285811 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0822 : gridKernelSum 4096 1 [822] ≤ 79179674027 := by
  have hh := gridThree_row_le_padded 822 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 822 822 4 ≤ 20917738650 + (0 + (40756814272 + (17505121105 + (0)))) := by
    exact gridThreePadded_le_step 822 822 3 20917738650 (0 + (40756814272 + (17505121105 + (0)))) gridThree_slice_upper_1411 (gridThreePadded_le_step 822 1078 2 0 (40756814272 + (17505121105 + (0))) gridThree_slice_upper_1412 (gridThreePadded_le_step 822 1334 1 40756814272 (17505121105 + (0)) gridThree_slice_upper_1413 (gridThreePadded_le_step 822 1590 0 17505121105 (0) gridThree_slice_upper_1414 (gridThreePadded_le_zero 822 1846))))
  have hvalues : 20917738650 + (0 + (40756814272 + (17505121105 + (0)))) = 79179674027 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0823 : gridKernelSum 4096 1 [823] ≤ 79219399697 := by
  have hh := gridThree_row_le_padded 823 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 823 823 4 ≤ 20618962729 + (0 + (41478680761 + (17121756207 + (0)))) := by
    exact gridThreePadded_le_step 823 823 3 20618962729 (0 + (41478680761 + (17121756207 + (0)))) gridThree_slice_upper_1415 (gridThreePadded_le_step 823 1079 2 0 (41478680761 + (17121756207 + (0))) gridThree_slice_upper_1416 (gridThreePadded_le_step 823 1335 1 41478680761 (17121756207 + (0)) gridThree_slice_upper_1417 (gridThreePadded_le_step 823 1591 0 17121756207 (0) gridThree_slice_upper_1418 (gridThreePadded_le_zero 823 1847))))
  have hvalues : 20618962729 + (0 + (41478680761 + (17121756207 + (0)))) = 79219399697 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0824 : gridKernelSum 4096 1 [824] ≤ 78887895035 := by
  have hh := gridThree_row_le_padded 824 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 824 824 4 ≤ 20320721867 + (0 + (42199715715 + (16367457453 + (0)))) := by
    exact gridThreePadded_le_step 824 824 3 20320721867 (0 + (42199715715 + (16367457453 + (0)))) gridThree_slice_upper_1419 (gridThreePadded_le_step 824 1080 2 0 (42199715715 + (16367457453 + (0))) gridThree_slice_upper_1420 (gridThreePadded_le_step 824 1336 1 42199715715 (16367457453 + (0)) gridThree_slice_upper_1421 (gridThreePadded_le_step 824 1592 0 16367457453 (0) gridThree_slice_upper_1422 (gridThreePadded_le_zero 824 1848))))
  have hvalues : 20320721867 + (0 + (42199715715 + (16367457453 + (0)))) = 78887895035 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0825 : gridKernelSum 4096 1 [825] ≤ 78928274895 := by
  have hh := gridThree_row_le_padded 825 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 825 825 4 ≤ 20023013325 + (0 + (42919924342 + (15985337228 + (0)))) := by
    exact gridThreePadded_le_step 825 825 3 20023013325 (0 + (42919924342 + (15985337228 + (0)))) gridThree_slice_upper_1423 (gridThreePadded_le_step 825 1081 2 0 (42919924342 + (15985337228 + (0))) gridThree_slice_upper_1424 (gridThreePadded_le_step 825 1337 1 42919924342 (15985337228 + (0)) gridThree_slice_upper_1425 (gridThreePadded_le_step 825 1593 0 15985337228 (0) gridThree_slice_upper_1426 (gridThreePadded_le_zero 825 1849))))
  have hvalues : 20023013325 + (0 + (42919924342 + (15985337228 + (0)))) = 78928274895 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0826 : gridKernelSum 4096 1 [826] ≤ 78597867982 := by
  have hh := gridThree_row_le_padded 826 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 826 826 4 ≤ 19725834357 + (0 + (43639311878 + (15232721747 + (0)))) := by
    exact gridThreePadded_le_step 826 826 3 19725834357 (0 + (43639311878 + (15232721747 + (0)))) gridThree_slice_upper_1427 (gridThreePadded_le_step 826 1082 2 0 (43639311878 + (15232721747 + (0))) gridThree_slice_upper_1428 (gridThreePadded_le_step 826 1338 1 43639311878 (15232721747 + (0)) gridThree_slice_upper_1429 (gridThreePadded_le_step 826 1594 0 15232721747 (0) gridThree_slice_upper_1430 (gridThreePadded_le_zero 826 1850))))
  have hvalues : 19725834357 + (0 + (43639311878 + (15232721747 + (0)))) = 78597867982 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0827 : gridKernelSum 4096 1 [827] ≤ 78638895741 := by
  have hh := gridThree_row_le_padded 827 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 827 827 4 ≤ 19429182251 + (0 + (44357883510 + (14851829980 + (0)))) := by
    exact gridThreePadded_le_step 827 827 3 19429182251 (0 + (44357883510 + (14851829980 + (0)))) gridThree_slice_upper_1431 (gridThreePadded_le_step 827 1083 2 0 (44357883510 + (14851829980 + (0))) gridThree_slice_upper_1432 (gridThreePadded_le_step 827 1339 1 44357883510 (14851829980 + (0)) gridThree_slice_upper_1433 (gridThreePadded_le_step 827 1595 0 14851829980 (0) gridThree_slice_upper_1434 (gridThreePadded_le_zero 827 1851))))
  have hvalues : 19429182251 + (0 + (44357883510 + (14851829980 + (0)))) = 78638895741 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0828 : gridKernelSum 4096 1 [828] ≤ 78309577304 := by
  have hh := gridThree_row_le_padded 828 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 828 828 4 ≤ 19133054272 + (0 + (45075644416 + (14100878616 + (0)))) := by
    exact gridThreePadded_le_step 828 828 3 19133054272 (0 + (45075644416 + (14100878616 + (0)))) gridThree_slice_upper_1435 (gridThreePadded_le_step 828 1084 2 0 (45075644416 + (14100878616 + (0))) gridThree_slice_upper_1436 (gridThreePadded_le_step 828 1340 1 45075644416 (14100878616 + (0)) gridThree_slice_upper_1437 (gridThreePadded_le_step 828 1596 0 14100878616 (0) gridThree_slice_upper_1438 (gridThreePadded_le_zero 828 1852))))
  have hvalues : 19133054272 + (0 + (45075644416 + (14100878616 + (0)))) = 78309577304 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0829 : gridKernelSum 4096 1 [829] ≤ 78351246702 := by
  have hh := gridThree_row_le_padded 829 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 829 829 4 ≤ 18837447758 + (0 + (45792599748 + (13721199196 + (0)))) := by
    exact gridThreePadded_le_step 829 829 3 18837447758 (0 + (45792599748 + (13721199196 + (0)))) gridThree_slice_upper_1439 (gridThreePadded_le_step 829 1085 2 0 (45792599748 + (13721199196 + (0))) gridThree_slice_upper_1440 (gridThreePadded_le_step 829 1341 1 45792599748 (13721199196 + (0)) gridThree_slice_upper_1441 (gridThreePadded_le_step 829 1597 0 13721199196 (0) gridThree_slice_upper_1442 (gridThreePadded_le_zero 829 1853))))
  have hvalues : 18837447758 + (0 + (45792599748 + (13721199196 + (0)))) = 78351246702 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0830 : gridKernelSum 4096 1 [830] ≤ 78023007595 := by
  have hh := gridThree_row_le_padded 830 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 830 830 4 ≤ 18542360006 + (0 + (46508754645 + (12971892944 + (0)))) := by
    exact gridThreePadded_le_step 830 830 3 18542360006 (0 + (46508754645 + (12971892944 + (0)))) gridThree_slice_upper_1443 (gridThreePadded_le_step 830 1086 2 0 (46508754645 + (12971892944 + (0))) gridThree_slice_upper_1444 (gridThreePadded_le_step 830 1342 1 46508754645 (12971892944 + (0)) gridThree_slice_upper_1445 (gridThreePadded_le_step 830 1598 0 12971892944 (0) gridThree_slice_upper_1446 (gridThreePadded_le_zero 830 1854))))
  have hvalues : 18542360006 + (0 + (46508754645 + (12971892944 + (0)))) = 78023007595 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0831 : gridKernelSum 4096 1 [831] ≤ 78065312455 := by
  have hh := gridThree_row_le_padded 831 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 831 831 4 ≤ 18247788351 + (0 + (47224114234 + (12593409870 + (0)))) := by
    exact gridThreePadded_le_step 831 831 3 18247788351 (0 + (47224114234 + (12593409870 + (0)))) gridThree_slice_upper_1447 (gridThreePadded_le_step 831 1087 2 0 (47224114234 + (12593409870 + (0))) gridThree_slice_upper_1448 (gridThreePadded_le_step 831 1343 1 47224114234 (12593409870 + (0)) gridThree_slice_upper_1449 (gridThreePadded_le_step 831 1599 0 12593409870 (0) gridThree_slice_upper_1450 (gridThreePadded_le_zero 831 1855))))
  have hvalues : 18247788351 + (0 + (47224114234 + (12593409870 + (0)))) = 78065312455 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0832 : gridKernelSum 4096 1 [832] ≤ 77738143584 := by
  have hh := gridThree_row_le_padded 832 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 832 832 4 ≤ 17953730125 + (0 + (47938683623 + (11845729836 + (0)))) := by
    exact gridThreePadded_le_step 832 832 3 17953730125 (0 + (47938683623 + (11845729836 + (0)))) gridThree_slice_upper_1451 (gridThreePadded_le_step 832 1088 2 0 (47938683623 + (11845729836 + (0))) gridThree_slice_upper_1452 (gridThreePadded_le_step 832 1344 1 47938683623 (11845729836 + (0)) gridThree_slice_upper_1453 (gridThreePadded_le_step 832 1600 0 11845729836 (0) gridThree_slice_upper_1454 (gridThreePadded_le_zero 832 1856))))
  have hvalues : 17953730125 + (0 + (47938683623 + (11845729836 + (0)))) = 77738143584 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0833 : gridKernelSum 4096 1 [833] ≤ 77781077798 := by
  have hh := gridThree_row_le_padded 833 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 833 833 4 ≤ 17660182681 + (0 + (48652467875 + (11468427242 + (0)))) := by
    exact gridThreePadded_le_step 833 833 3 17660182681 (0 + (48652467875 + (11468427242 + (0)))) gridThree_slice_upper_1455 (gridThreePadded_le_step 833 1089 2 0 (48652467875 + (11468427242 + (0))) gridThree_slice_upper_1456 (gridThreePadded_le_step 833 1345 1 48652467875 (11468427242 + (0)) gridThree_slice_upper_1457 (gridThreePadded_le_step 833 1601 0 11468427242 (0) gridThree_slice_upper_1458 (gridThreePadded_le_zero 833 1857))))
  have hvalues : 17660182681 + (0 + (48652467875 + (11468427242 + (0)))) = 77781077798 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0834 : gridKernelSum 4096 1 [834] ≤ 77454970146 := by
  have hh := gridThree_row_le_padded 834 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 834 834 4 ≤ 17367143396 + (0 + (49365472084 + (10722354666 + (0)))) := by
    exact gridThreePadded_le_step 834 834 3 17367143396 (0 + (49365472084 + (10722354666 + (0)))) gridThree_slice_upper_1459 (gridThreePadded_le_step 834 1090 2 0 (49365472084 + (10722354666 + (0))) gridThree_slice_upper_1460 (gridThreePadded_le_step 834 1346 1 49365472084 (10722354666 + (0)) gridThree_slice_upper_1461 (gridThreePadded_le_step 834 1602 0 10722354666 (0) gridThree_slice_upper_1462 (gridThreePadded_le_zero 834 1858))))
  have hvalues : 17367143396 + (0 + (49365472084 + (10722354666 + (0)))) = 77454970146 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0835 : gridKernelSum 4096 1 [835] ≤ 77498527693 := by
  have hh := gridThree_row_le_padded 835 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 835 835 4 ≤ 17074609627 + (0 + (50077701284 + (10346216782 + (0)))) := by
    exact gridThreePadded_le_step 835 835 3 17074609627 (0 + (50077701284 + (10346216782 + (0)))) gridThree_slice_upper_1463 (gridThreePadded_le_step 835 1091 2 0 (50077701284 + (10346216782 + (0))) gridThree_slice_upper_1464 (gridThreePadded_le_step 835 1347 1 50077701284 (10346216782 + (0)) gridThree_slice_upper_1465 (gridThreePadded_le_step 835 1603 0 10346216782 (0) gridThree_slice_upper_1466 (gridThreePadded_le_zero 835 1859))))
  have hvalues : 17074609627 + (0 + (50077701284 + (10346216782 + (0)))) = 77498527693 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0836 : gridKernelSum 4096 1 [836] ≤ 77173472334 := by
  have hh := gridThree_row_le_padded 836 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 836 836 4 ≤ 16782578778 + (0 + (50789160503 + (9601733053 + (0)))) := by
    exact gridThreePadded_le_step 836 836 3 16782578778 (0 + (50789160503 + (9601733053 + (0)))) gridThree_slice_upper_1467 (gridThreePadded_le_step 836 1092 2 0 (50789160503 + (9601733053 + (0))) gridThree_slice_upper_1468 (gridThreePadded_le_step 836 1348 1 50789160503 (9601733053 + (0)) gridThree_slice_upper_1469 (gridThreePadded_le_step 836 1604 0 9601733053 (0) gridThree_slice_upper_1470 (gridThreePadded_le_zero 836 1860))))
  have hvalues : 16782578778 + (0 + (50789160503 + (9601733053 + (0)))) = 77173472334 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0837 : gridKernelSum 4096 1 [837] ≤ 77217647223 := by
  have hh := gridThree_row_le_padded 837 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 837 837 4 ≤ 16491048236 + (0 + (51499854772 + (9226744215 + (0)))) := by
    exact gridThreePadded_le_step 837 837 3 16491048236 (0 + (51499854772 + (9226744215 + (0)))) gridThree_slice_upper_1471 (gridThreePadded_le_step 837 1093 2 0 (51499854772 + (9226744215 + (0))) gridThree_slice_upper_1472 (gridThreePadded_le_step 837 1349 1 51499854772 (9226744215 + (0)) gridThree_slice_upper_1473 (gridThreePadded_le_step 837 1605 0 9226744215 (0) gridThree_slice_upper_1474 (gridThreePadded_le_zero 837 1861))))
  have hvalues : 16491048236 + (0 + (51499854772 + (9226744215 + (0)))) = 77217647223 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0838 : gridKernelSum 4096 1 [838] ≤ 76893635328 := by
  have hh := gridThree_row_le_padded 838 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 838 838 4 ≤ 16200015420 + (0 + (52209789081 + (8483830827 + (0)))) := by
    exact gridThreePadded_le_step 838 838 3 16200015420 (0 + (52209789081 + (8483830827 + (0)))) gridThree_slice_upper_1475 (gridThreePadded_le_step 838 1094 2 0 (52209789081 + (8483830827 + (0))) gridThree_slice_upper_1476 (gridThreePadded_le_step 838 1350 1 52209789081 (8483830827 + (0)) gridThree_slice_upper_1477 (gridThreePadded_le_step 838 1606 0 8483830827 (0) gridThree_slice_upper_1478 (gridThreePadded_le_zero 838 1862))))
  have hvalues : 16200015420 + (0 + (52209789081 + (8483830827 + (0)))) = 76893635328 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0839 : gridKernelSum 4096 1 [839] ≤ 76938421635 := by
  have hh := gridThree_row_le_padded 839 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 839 839 4 ≤ 15909477739 + (0 + (52918968405 + (8109975491 + (0)))) := by
    exact gridThreePadded_le_step 839 839 3 15909477739 (0 + (52918968405 + (8109975491 + (0)))) gridThree_slice_upper_1479 (gridThreePadded_le_step 839 1095 2 0 (52918968405 + (8109975491 + (0))) gridThree_slice_upper_1480 (gridThreePadded_le_step 839 1351 1 52918968405 (8109975491 + (0)) gridThree_slice_upper_1481 (gridThreePadded_le_step 839 1607 0 8109975491 (0) gridThree_slice_upper_1482 (gridThreePadded_le_zero 839 1863))))
  have hvalues : 15909477739 + (0 + (52918968405 + (8109975491 + (0)))) = 76938421635 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0840 : gridKernelSum 4096 1 [840] ≤ 76615444429 := by
  have hh := gridThree_row_le_padded 840 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 840 840 4 ≤ 15619432645 + (0 + (53627397715 + (7368614069 + (0)))) := by
    exact gridThreePadded_le_step 840 840 3 15619432645 (0 + (53627397715 + (7368614069 + (0)))) gridThree_slice_upper_1483 (gridThreePadded_le_step 840 1096 2 0 (53627397715 + (7368614069 + (0))) gridThree_slice_upper_1484 (gridThreePadded_le_step 840 1352 1 53627397715 (7368614069 + (0)) gridThree_slice_upper_1485 (gridThreePadded_le_step 840 1608 0 7368614069 (0) gridThree_slice_upper_1486 (gridThreePadded_le_zero 840 1864))))
  have hvalues : 15619432645 + (0 + (53627397715 + (7368614069 + (0)))) = 76615444429 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0841 : gridKernelSum 4096 1 [841] ≤ 76660836334 := by
  have hh := gridThree_row_le_padded 841 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 841 841 4 ≤ 15329877583 + (0 + (54335081963 + (6995876788 + (0)))) := by
    exact gridThreePadded_le_step 841 841 3 15329877583 (0 + (54335081963 + (6995876788 + (0)))) gridThree_slice_upper_1487 (gridThreePadded_le_step 841 1097 2 0 (54335081963 + (6995876788 + (0))) gridThree_slice_upper_1488 (gridThreePadded_le_step 841 1353 1 54335081963 (6995876788 + (0)) gridThree_slice_upper_1489 (gridThreePadded_le_step 841 1609 0 6995876788 (0) gridThree_slice_upper_1490 (gridThreePadded_le_zero 841 1865))))
  have hvalues : 15329877583 + (0 + (54335081963 + (6995876788 + (0)))) = 76660836334 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0842 : gridKernelSum 4096 1 [842] ≤ 76338885136 := by
  have hh := gridThree_row_le_padded 842 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 842 842 4 ≤ 15040809993 + (0 + (55042026060 + (6256049083 + (0)))) := by
    exact gridThreePadded_le_step 842 842 3 15040809993 (0 + (55042026060 + (6256049083 + (0)))) gridThree_slice_upper_1491 (gridThreePadded_le_step 842 1098 2 0 (55042026060 + (6256049083 + (0))) gridThree_slice_upper_1492 (gridThreePadded_le_step 842 1354 1 55042026060 (6256049083 + (0)) gridThree_slice_upper_1493 (gridThreePadded_le_step 842 1610 0 6256049083 (0) gridThree_slice_upper_1494 (gridThreePadded_le_zero 842 1866))))
  have hvalues : 15040809993 + (0 + (55042026060 + (6256049083 + (0)))) = 76338885136 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0843 : gridKernelSum 4096 1 [843] ≤ 76384876816 := by
  have hh := gridThree_row_le_padded 843 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 843 843 4 ≤ 14752227357 + (0 + (55748234939 + (5884414520 + (0)))) := by
    exact gridThreePadded_le_step 843 843 3 14752227357 (0 + (55748234939 + (5884414520 + (0)))) gridThree_slice_upper_1495 (gridThreePadded_le_step 843 1099 2 0 (55748234939 + (5884414520 + (0))) gridThree_slice_upper_1496 (gridThreePadded_le_step 843 1355 1 55748234939 (5884414520 + (0)) gridThree_slice_upper_1497 (gridThreePadded_le_step 843 1611 0 5884414520 (0) gridThree_slice_upper_1498 (gridThreePadded_le_zero 843 1867))))
  have hvalues : 14752227357 + (0 + (55748234939 + (5884414520 + (0)))) = 76384876816 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0844 : gridKernelSum 4096 1 [844] ≤ 76063943039 := by
  have hh := gridThree_row_le_padded 844 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 844 844 4 ≤ 14464127143 + (0 + (56453713489 + (5146102407 + (0)))) := by
    exact gridThreePadded_le_step 844 844 3 14464127143 (0 + (56453713489 + (5146102407 + (0)))) gridThree_slice_upper_1499 (gridThreePadded_le_step 844 1100 2 0 (56453713489 + (5146102407 + (0))) gridThree_slice_upper_1500 (gridThreePadded_le_step 844 1356 1 56453713489 (5146102407 + (0)) gridThree_slice_upper_1501 (gridThreePadded_le_step 844 1612 0 5146102407 (0) gridThree_slice_upper_1502 (gridThreePadded_le_zero 844 1868))))
  have hvalues : 14464127143 + (0 + (56453713489 + (5146102407 + (0)))) = 76063943039 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0845 : gridKernelSum 4096 1 [845] ≤ 76110528761 := by
  have hh := gridThree_row_le_padded 845 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 845 845 4 ≤ 14176506856 + (0 + (57158466587 + (4775555318 + (0)))) := by
    exact gridThreePadded_le_step 845 845 3 14176506856 (0 + (57158466587 + (4775555318 + (0)))) gridThree_slice_upper_1503 (gridThreePadded_le_step 845 1101 2 0 (57158466587 + (4775555318 + (0))) gridThree_slice_upper_1504 (gridThreePadded_le_step 845 1357 1 57158466587 (4775555318 + (0)) gridThree_slice_upper_1505 (gridThreePadded_le_step 845 1613 0 4775555318 (0) gridThree_slice_upper_1506 (gridThreePadded_le_zero 845 1869))))
  have hvalues : 14176506856 + (0 + (57158466587 + (4775555318 + (0)))) = 76110528761 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0846 : gridKernelSum 4096 1 [846] ≤ 75790603882 := by
  have hh := gridThree_row_le_padded 846 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 846 846 4 ≤ 13889363988 + (0 + (57862499110 + (4038740784 + (0)))) := by
    exact gridThreePadded_le_step 846 846 3 13889363988 (0 + (57862499110 + (4038740784 + (0)))) gridThree_slice_upper_1507 (gridThreePadded_le_step 846 1102 2 0 (57862499110 + (4038740784 + (0))) gridThree_slice_upper_1508 (gridThreePadded_le_step 846 1358 1 57862499110 (4038740784 + (0)) gridThree_slice_upper_1509 (gridThreePadded_le_step 846 1614 0 4038740784 (0) gridThree_slice_upper_1510 (gridThreePadded_le_zero 846 1870))))
  have hvalues : 13889363988 + (0 + (57862499110 + (4038740784 + (0)))) = 75790603882 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0847 : gridKernelSum 4096 1 [847] ≤ 75837777989 := by
  have hh := gridThree_row_le_padded 847 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 847 847 4 ≤ 13602696056 + (0 + (58565815897 + (3669266036 + (0)))) := by
    exact gridThreePadded_le_step 847 847 3 13602696056 (0 + (58565815897 + (3669266036 + (0)))) gridThree_slice_upper_1511 (gridThreePadded_le_step 847 1103 2 0 (58565815897 + (3669266036 + (0))) gridThree_slice_upper_1512 (gridThreePadded_le_step 847 1359 1 58565815897 (3669266036 + (0)) gridThree_slice_upper_1513 (gridThreePadded_le_step 847 1615 0 3669266036 (0) gridThree_slice_upper_1514 (gridThreePadded_le_zero 847 1871))))
  have hvalues : 13602696056 + (0 + (58565815897 + (3669266036 + (0)))) = 75837777989 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0848 : gridKernelSum 4096 1 [848] ≤ 75518853544 := by
  have hh := gridThree_row_le_padded 848 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 848 848 4 ≤ 13316500572 + (0 + (59268421778 + (2933931194 + (0)))) := by
    exact gridThreePadded_le_step 848 848 3 13316500572 (0 + (59268421778 + (2933931194 + (0)))) gridThree_slice_upper_1515 (gridThreePadded_le_step 848 1104 2 0 (59268421778 + (2933931194 + (0))) gridThree_slice_upper_1516 (gridThreePadded_le_step 848 1360 1 59268421778 (2933931194 + (0)) gridThree_slice_upper_1517 (gridThreePadded_le_step 848 1616 0 2933931194 (0) gridThree_slice_upper_1518 (gridThreePadded_le_zero 848 1872))))
  have hvalues : 13316500572 + (0 + (59268421778 + (2933931194 + (0)))) = 75518853544 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0849 : gridKernelSum 4096 1 [849] ≤ 75566610407 := by
  have hh := gridThree_row_le_padded 849 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 849 849 4 ≤ 13030775080 + (0 + (59970321582 + (2565513745 + (0)))) := by
    exact gridThreePadded_le_step 849 849 3 13030775080 (0 + (59970321582 + (2565513745 + (0)))) gridThree_slice_upper_1519 (gridThreePadded_le_step 849 1105 2 0 (59970321582 + (2565513745 + (0))) gridThree_slice_upper_1520 (gridThreePadded_le_step 849 1361 1 59970321582 (2565513745 + (0)) gridThree_slice_upper_1521 (gridThreePadded_le_step 849 1617 0 2565513745 (0) gridThree_slice_upper_1522 (gridThreePadded_le_zero 849 1873))))
  have hvalues : 13030775080 + (0 + (59970321582 + (2565513745 + (0)))) = 75566610407 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0850 : gridKernelSum 4096 1 [850] ≤ 75248678039 := by
  have hh := gridThree_row_le_padded 850 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 850 850 4 ≤ 12745517126 + (0 + (60671520094 + (1831640819 + (0)))) := by
    exact gridThreePadded_le_step 850 850 3 12745517126 (0 + (60671520094 + (1831640819 + (0)))) gridThree_slice_upper_1523 (gridThreePadded_le_step 850 1106 2 0 (60671520094 + (1831640819 + (0))) gridThree_slice_upper_1524 (gridThreePadded_le_step 850 1362 1 60671520094 (1831640819 + (0)) gridThree_slice_upper_1525 (gridThreePadded_le_step 850 1618 0 1831640819 (0) gridThree_slice_upper_1526 (gridThreePadded_le_zero 850 1874))))
  have hvalues : 12745517126 + (0 + (60671520094 + (1831640819 + (0)))) = 75248678039 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0851 : gridKernelSum 4096 1 [851] ≤ 75297012110 := by
  have hh := gridThree_row_le_padded 851 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 851 851 4 ≤ 12460724258 + (0 + (61372022123 + (1464265729 + (0)))) := by
    exact gridThreePadded_le_step 851 851 3 12460724258 (0 + (61372022123 + (1464265729 + (0)))) gridThree_slice_upper_1527 (gridThreePadded_le_step 851 1107 2 0 (61372022123 + (1464265729 + (0))) gridThree_slice_upper_1528 (gridThreePadded_le_step 851 1363 1 61372022123 (1464265729 + (0)) gridThree_slice_upper_1529 (gridThreePadded_le_step 851 1619 0 1464265729 (0) gridThree_slice_upper_1530 (gridThreePadded_le_zero 851 1875))))
  have hvalues : 12460724258 + (0 + (61372022123 + (1464265729 + (0)))) = 75297012110 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0852 : gridKernelSum 4096 1 [852] ≤ 74980063523 := by
  have hh := gridThree_row_le_padded 852 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 852 852 4 ≤ 12176394049 + (0 + (62071832415 + (731837059 + (0)))) := by
    exact gridThreePadded_le_step 852 852 3 12176394049 (0 + (62071832415 + (731837059 + (0)))) gridThree_slice_upper_1531 (gridThreePadded_le_step 852 1108 2 0 (62071832415 + (731837059 + (0))) gridThree_slice_upper_1532 (gridThreePadded_le_step 852 1364 1 62071832415 (731837059 + (0)) gridThree_slice_upper_1533 (gridThreePadded_le_step 852 1620 0 731837059 (0) gridThree_slice_upper_1534 (gridThreePadded_le_zero 852 1876))))
  have hvalues : 12176394049 + (0 + (62071832415 + (731837059 + (0)))) = 74980063523 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0853 : gridKernelSum 4096 1 [853] ≤ 75028969293 := by
  have hh := gridThree_row_le_padded 853 4 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 853 853 4 ≤ 11892524064 + (0 + (62770955747 + (365489482 + (0)))) := by
    exact gridThreePadded_le_step 853 853 3 11892524064 (0 + (62770955747 + (365489482 + (0)))) gridThree_slice_upper_1535 (gridThreePadded_le_step 853 1109 2 0 (62770955747 + (365489482 + (0))) gridThree_slice_upper_1536 (gridThreePadded_le_step 853 1365 1 62770955747 (365489482 + (0)) gridThree_slice_upper_1537 (gridThreePadded_le_step 853 1621 0 365489482 (0) gridThree_slice_upper_1538 (gridThreePadded_le_zero 853 1877))))
  have hvalues : 11892524064 + (0 + (62770955747 + (365489482 + (0)))) = 75028969293 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0854 : gridKernelSum 4096 1 [854] ≤ 74712996259 := by
  have hh := gridThree_row_le_padded 854 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 854 854 3 ≤ 11609111902 + (0 + (63103884357 + (0))) := by
    exact gridThreePadded_le_step 854 854 2 11609111902 (0 + (63103884357 + (0))) gridThree_slice_upper_1539 (gridThreePadded_le_step 854 1110 1 0 (63103884357 + (0)) gridThree_slice_upper_1540 (gridThreePadded_le_step 854 1366 0 63103884357 (0) gridThree_slice_upper_1541 (gridThreePadded_le_zero 854 1622)))
  have hvalues : 11609111902 + (0 + (63103884357 + (0))) = 74712996259 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0855 : gridKernelSum 4096 1 [855] ≤ 74762468288 := by
  have hh := gridThree_row_le_padded 855 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 855 855 3 ≤ 11326155158 + (0 + (63436313130 + (0))) := by
    exact gridThreePadded_le_step 855 855 2 11326155158 (0 + (63436313130 + (0))) gridThree_slice_upper_1542 (gridThreePadded_le_step 855 1111 1 0 (63436313130 + (0)) gridThree_slice_upper_1543 (gridThreePadded_le_step 855 1367 0 63436313130 (0) gridThree_slice_upper_1544 (gridThreePadded_le_zero 855 1623)))
  have hvalues : 11326155158 + (0 + (63436313130 + (0))) = 74762468288 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0856 : gridKernelSum 4096 1 [856] ≤ 74447462671 := by
  have hh := gridThree_row_le_padded 856 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 856 856 3 ≤ 11043651438 + (0 + (63403811233 + (0))) := by
    exact gridThreePadded_le_step 856 856 2 11043651438 (0 + (63403811233 + (0))) gridThree_slice_upper_1545 (gridThreePadded_le_step 856 1112 1 0 (63403811233 + (0)) gridThree_slice_upper_1546 (gridThreePadded_le_step 856 1368 0 63403811233 (0) gridThree_slice_upper_1547 (gridThreePadded_le_zero 856 1624)))
  have hvalues : 11043651438 + (0 + (63403811233 + (0))) = 74447462671 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0857 : gridKernelSum 4096 1 [857] ≤ 74497495575 := by
  have hh := gridThree_row_le_padded 857 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 857 857 3 ≤ 10761598364 + (0 + (63735897211 + (0))) := by
    exact gridThreePadded_le_step 857 857 2 10761598364 (0 + (63735897211 + (0))) gridThree_slice_upper_1548 (gridThreePadded_le_step 857 1113 1 0 (63735897211 + (0)) gridThree_slice_upper_1549 (gridThreePadded_le_step 857 1369 0 63735897211 (0) gridThree_slice_upper_1550 (gridThreePadded_le_zero 857 1625)))
  have hvalues : 10761598364 + (0 + (63735897211 + (0))) = 74497495575 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0858 : gridKernelSum 4096 1 [858] ≤ 74183449288 := by
  have hh := gridThree_row_le_padded 858 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 858 858 3 ≤ 10479993553 + (0 + (63703455735 + (0))) := by
    exact gridThreePadded_le_step 858 858 2 10479993553 (0 + (63703455735 + (0))) gridThree_slice_upper_1551 (gridThreePadded_le_step 858 1114 1 0 (63703455735 + (0)) gridThree_slice_upper_1552 (gridThreePadded_le_step 858 1370 0 63703455735 (0) gridThree_slice_upper_1553 (gridThreePadded_le_zero 858 1626)))
  have hvalues : 10479993553 + (0 + (63703455735 + (0))) = 74183449288 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0859 : gridKernelSum 4096 1 [859] ≤ 74234037726 := by
  have hh := gridThree_row_le_padded 859 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 859 859 3 ≤ 10198834650 + (0 + (64035203076 + (0))) := by
    exact gridThreePadded_le_step 859 859 2 10198834650 (0 + (64035203076 + (0))) gridThree_slice_upper_1554 (gridThreePadded_le_step 859 1115 1 0 (64035203076 + (0)) gridThree_slice_upper_1555 (gridThreePadded_le_step 859 1371 0 64035203076 (0) gridThree_slice_upper_1556 (gridThreePadded_le_zero 859 1627)))
  have hvalues : 10198834650 + (0 + (64035203076 + (0))) = 74234037726 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0860 : gridKernelSum 4096 1 [860] ≤ 73920942755 := by
  have hh := gridThree_row_le_padded 860 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 860 860 3 ≤ 9918119297 + (0 + (64002823458 + (0))) := by
    exact gridThreePadded_le_step 860 860 2 9918119297 (0 + (64002823458 + (0))) gridThree_slice_upper_1557 (gridThreePadded_le_step 860 1116 1 0 (64002823458 + (0)) gridThree_slice_upper_1558 (gridThreePadded_le_step 860 1372 0 64002823458 (0) gridThree_slice_upper_1559 (gridThreePadded_le_zero 860 1628)))
  have hvalues : 9918119297 + (0 + (64002823458 + (0))) = 73920942755 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0861 : gridKernelSum 4096 1 [861] ≤ 73972081432 := by
  have hh := gridThree_row_le_padded 861 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 861 861 3 ≤ 9637845159 + (0 + (64334236273 + (0))) := by
    exact gridThreePadded_le_step 861 861 2 9637845159 (0 + (64334236273 + (0))) gridThree_slice_upper_1560 (gridThreePadded_le_step 861 1117 1 0 (64334236273 + (0)) gridThree_slice_upper_1561 (gridThreePadded_le_step 861 1373 0 64334236273 (0) gridThree_slice_upper_1562 (gridThreePadded_le_zero 861 1629)))
  have hvalues : 9637845159 + (0 + (64334236273 + (0))) = 73972081432 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0862 : gridKernelSum 4096 1 [862] ≤ 73659929856 := by
  have hh := gridThree_row_le_padded 862 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 862 862 3 ≤ 9358009908 + (0 + (64301919948 + (0))) := by
    exact gridThreePadded_le_step 862 862 2 9358009908 (0 + (64301919948 + (0))) gridThree_slice_upper_1563 (gridThreePadded_le_step 862 1118 1 0 (64301919948 + (0)) gridThree_slice_upper_1564 (gridThreePadded_le_step 862 1374 0 64301919948 (0) gridThree_slice_upper_1565 (gridThreePadded_le_zero 862 1630)))
  have hvalues : 9358009908 + (0 + (64301919948 + (0))) = 73659929856 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0863 : gridKernelSum 4096 1 [863] ≤ 73711613580 := by
  have hh := gridThree_row_le_padded 863 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 863 863 3 ≤ 9078611213 + (0 + (64633002367 + (0))) := by
    exact gridThreePadded_le_step 863 863 2 9078611213 (0 + (64633002367 + (0))) gridThree_slice_upper_1566 (gridThreePadded_le_step 863 1119 1 0 (64633002367 + (0)) gridThree_slice_upper_1567 (gridThreePadded_le_step 863 1375 0 64633002367 (0) gridThree_slice_upper_1568 (gridThreePadded_le_zero 863 1631)))
  have hvalues : 9078611213 + (0 + (64633002367 + (0))) = 73711613580 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0864 : gridKernelSum 4096 1 [864] ≤ 73400397531 := by
  have hh := gridThree_row_le_padded 864 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 864 864 3 ≤ 8799646769 + (0 + (64600750762 + (0))) := by
    exact gridThreePadded_le_step 864 864 2 8799646769 (0 + (64600750762 + (0))) gridThree_slice_upper_1569 (gridThreePadded_le_step 864 1120 1 0 (64600750762 + (0)) gridThree_slice_upper_1570 (gridThreePadded_le_step 864 1376 0 64600750762 (0) gridThree_slice_upper_1571 (gridThreePadded_le_zero 864 1632)))
  have hvalues : 8799646769 + (0 + (64600750762 + (0))) = 73400397531 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0865 : gridKernelSum 4096 1 [865] ≤ 73452621101 := by
  have hh := gridThree_row_le_padded 865 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 865 865 3 ≤ 8521114259 + (0 + (64931506842 + (0))) := by
    exact gridThreePadded_le_step 865 865 2 8521114259 (0 + (64931506842 + (0))) gridThree_slice_upper_1572 (gridThreePadded_le_step 865 1121 1 0 (64931506842 + (0)) gridThree_slice_upper_1573 (gridThreePadded_le_step 865 1377 0 64931506842 (0) gridThree_slice_upper_1574 (gridThreePadded_le_zero 865 1633)))
  have hvalues : 8521114259 + (0 + (64931506842 + (0))) = 73452621101 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0866 : gridKernelSum 4096 1 [866] ≤ 73142332771 := by
  have hh := gridThree_row_le_padded 866 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 866 866 3 ≤ 8243011409 + (0 + (64899321362 + (0))) := by
    exact gridThreePadded_le_step 866 866 2 8243011409 (0 + (64899321362 + (0))) gridThree_slice_upper_1575 (gridThreePadded_le_step 866 1122 1 0 (64899321362 + (0)) gridThree_slice_upper_1576 (gridThreePadded_le_step 866 1378 0 64899321362 (0) gridThree_slice_upper_1577 (gridThreePadded_le_zero 866 1634)))
  have hvalues : 8243011409 + (0 + (64899321362 + (0))) = 73142332771 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0867 : gridKernelSum 4096 1 [867] ≤ 73195091071 := by
  have hh := gridThree_row_le_padded 867 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 867 867 3 ≤ 7965335919 + (0 + (65229755152 + (0))) := by
    exact gridThreePadded_le_step 867 867 2 7965335919 (0 + (65229755152 + (0))) gridThree_slice_upper_1578 (gridThreePadded_le_step 867 1123 1 0 (65229755152 + (0)) gridThree_slice_upper_1579 (gridThreePadded_le_step 867 1379 0 65229755152 (0) gridThree_slice_upper_1580 (gridThreePadded_le_zero 867 1635)))
  have hvalues : 7965335919 + (0 + (65229755152 + (0))) = 73195091071 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0868 : gridKernelSum 4096 1 [868] ≤ 72885722731 := by
  have hh := gridThree_row_le_padded 868 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 868 868 3 ≤ 7688085524 + (0 + (65197637207 + (0))) := by
    exact gridThreePadded_le_step 868 868 2 7688085524 (0 + (65197637207 + (0))) gridThree_slice_upper_1581 (gridThreePadded_le_step 868 1124 1 0 (65197637207 + (0)) gridThree_slice_upper_1582 (gridThreePadded_le_step 868 1380 0 65197637207 (0) gridThree_slice_upper_1583 (gridThreePadded_le_zero 868 1636)))
  have hvalues : 7688085524 + (0 + (65197637207 + (0))) = 72885722731 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0869 : gridKernelSum 4096 1 [869] ≤ 72939010695 := by
  have hh := gridThree_row_le_padded 869 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 869 869 3 ≤ 7411257960 + (0 + (65527752735 + (0))) := by
    exact gridThreePadded_le_step 869 869 2 7411257960 (0 + (65527752735 + (0))) gridThree_slice_upper_1584 (gridThreePadded_le_step 869 1125 1 0 (65527752735 + (0)) gridThree_slice_upper_1585 (gridThreePadded_le_step 869 1381 0 65527752735 (0) gridThree_slice_upper_1586 (gridThreePadded_le_zero 869 1637)))
  have hvalues : 7411257960 + (0 + (65527752735 + (0))) = 72939010695 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0870 : gridKernelSum 4096 1 [870] ≤ 72630554688 := by
  have hh := gridThree_row_le_padded 870 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 870 870 3 ≤ 7134850964 + (0 + (65495703724 + (0))) := by
    exact gridThreePadded_le_step 870 870 2 7134850964 (0 + (65495703724 + (0))) gridThree_slice_upper_1587 (gridThreePadded_le_step 870 1126 1 0 (65495703724 + (0)) gridThree_slice_upper_1588 (gridThreePadded_le_step 870 1382 0 65495703724 (0) gridThree_slice_upper_1589 (gridThreePadded_le_zero 870 1638)))
  have hvalues : 7134850964 + (0 + (65495703724 + (0))) = 72630554688 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0871 : gridKernelSum 4096 1 [871] ≤ 72684367265 := by
  have hh := gridThree_row_le_padded 871 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 871 871 3 ≤ 6858862286 + (0 + (65825504979 + (0))) := by
    exact gridThreePadded_le_step 871 871 2 6858862286 (0 + (65825504979 + (0))) gridThree_slice_upper_1590 (gridThreePadded_le_step 871 1127 1 0 (65825504979 + (0)) gridThree_slice_upper_1591 (gridThreePadded_le_step 871 1383 0 65825504979 (0) gridThree_slice_upper_1592 (gridThreePadded_le_zero 871 1639)))
  have hvalues : 6858862286 + (0 + (65825504979 + (0))) = 72684367265 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0872 : gridKernelSum 4096 1 [872] ≤ 72376815991 := by
  have hh := gridThree_row_le_padded 872 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 872 872 3 ≤ 6583289708 + (0 + (65793526283 + (0))) := by
    exact gridThreePadded_le_step 872 872 2 6583289708 (0 + (65793526283 + (0))) gridThree_slice_upper_1593 (gridThreePadded_le_step 872 1128 1 0 (65793526283 + (0)) gridThree_slice_upper_1594 (gridThreePadded_le_step 872 1384 0 65793526283 (0) gridThree_slice_upper_1595 (gridThreePadded_le_zero 872 1640)))
  have hvalues : 6583289708 + (0 + (65793526283 + (0))) = 72376815991 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0873 : gridKernelSum 4096 1 [873] ≤ 72431148238 := by
  have hh := gridThree_row_le_padded 873 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 873 873 3 ≤ 6308130987 + (0 + (66123017251 + (0))) := by
    exact gridThreePadded_le_step 873 873 2 6308130987 (0 + (66123017251 + (0))) gridThree_slice_upper_1596 (gridThreePadded_le_step 873 1129 1 0 (66123017251 + (0)) gridThree_slice_upper_1597 (gridThreePadded_le_step 873 1385 0 66123017251 (0) gridThree_slice_upper_1598 (gridThreePadded_le_zero 873 1641)))
  have hvalues : 6308130987 + (0 + (66123017251 + (0))) = 72431148238 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0874 : gridKernelSum 4096 1 [874] ≤ 72124494160 := by
  have hh := gridThree_row_le_padded 874 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 874 874 3 ≤ 6033383911 + (0 + (66091110249 + (0))) := by
    exact gridThreePadded_le_step 874 874 2 6033383911 (0 + (66091110249 + (0))) gridThree_slice_upper_1599 (gridThreePadded_le_step 874 1130 1 0 (66091110249 + (0)) gridThree_slice_upper_1600 (gridThreePadded_le_step 874 1386 0 66091110249 (0) gridThree_slice_upper_1601 (gridThreePadded_le_zero 874 1642)))
  have hvalues : 6033383911 + (0 + (66091110249 + (0))) = 72124494160 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0875 : gridKernelSum 4096 1 [875] ≤ 72179341156 := by
  have hh := gridThree_row_le_padded 875 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 875 875 3 ≤ 5759046269 + (0 + (66420294887 + (0))) := by
    exact gridThreePadded_le_step 875 875 2 5759046269 (0 + (66420294887 + (0))) gridThree_slice_upper_1602 (gridThreePadded_le_step 875 1131 1 0 (66420294887 + (0)) gridThree_slice_upper_1603 (gridThreePadded_le_step 875 1387 0 66420294887 (0) gridThree_slice_upper_1604 (gridThreePadded_le_zero 875 1643)))
  have hvalues : 5759046269 + (0 + (66420294887 + (0))) = 72179341156 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0876 : gridKernelSum 4096 1 [876] ≤ 71873576791 := by
  have hh := gridThree_row_le_padded 876 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 876 876 3 ≤ 5485115859 + (0 + (66388460932 + (0))) := by
    exact gridThreePadded_le_step 876 876 2 5485115859 (0 + (66388460932 + (0))) gridThree_slice_upper_1605 (gridThreePadded_le_step 876 1132 1 0 (66388460932 + (0)) gridThree_slice_upper_1606 (gridThreePadded_le_step 876 1388 0 66388460932 (0) gridThree_slice_upper_1607 (gridThreePadded_le_zero 876 1644)))
  have hvalues : 5485115859 + (0 + (66388460932 + (0))) = 71873576791 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0877 : gridKernelSum 4096 1 [877] ≤ 71928933630 := by
  have hh := gridThree_row_le_padded 877 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 877 877 3 ≤ 5211590483 + (0 + (66717343147 + (0))) := by
    exact gridThreePadded_le_step 877 877 2 5211590483 (0 + (66717343147 + (0))) gridThree_slice_upper_1608 (gridThreePadded_le_step 877 1133 1 0 (66717343147 + (0)) gridThree_slice_upper_1609 (gridThreePadded_le_step 877 1389 0 66717343147 (0) gridThree_slice_upper_1610 (gridThreePadded_le_zero 877 1645)))
  have hvalues : 5211590483 + (0 + (66717343147 + (0))) = 71928933630 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0878 : gridKernelSum 4096 1 [878] ≤ 71624051595 := by
  have hh := gridThree_row_le_padded 878 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 878 878 3 ≤ 4938467976 + (0 + (66685583619 + (0))) := by
    exact gridThreePadded_le_step 878 878 2 4938467976 (0 + (66685583619 + (0))) gridThree_slice_upper_1611 (gridThreePadded_le_step 878 1134 1 0 (66685583619 + (0)) gridThree_slice_upper_1612 (gridThreePadded_le_step 878 1390 0 66685583619 (0) gridThree_slice_upper_1613 (gridThreePadded_le_zero 878 1646)))
  have hvalues : 4938467976 + (0 + (66685583619 + (0))) = 71624051595 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0879 : gridKernelSum 4096 1 [879] ≤ 71679913461 := by
  have hh := gridThree_row_le_padded 879 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 879 879 3 ≤ 4665746143 + (0 + (67014167318 + (0))) := by
    exact gridThreePadded_le_step 879 879 2 4665746143 (0 + (67014167318 + (0))) gridThree_slice_upper_1614 (gridThreePadded_le_step 879 1135 1 0 (67014167318 + (0)) gridThree_slice_upper_1615 (gridThreePadded_le_step 879 1391 0 67014167318 (0) gridThree_slice_upper_1616 (gridThreePadded_le_zero 879 1647)))
  have hvalues : 4665746143 + (0 + (67014167318 + (0))) = 71679913461 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0880 : gridKernelSum 4096 1 [880] ≤ 71375906396 := by
  have hh := gridThree_row_le_padded 880 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 880 880 3 ≤ 4393422834 + (0 + (66982483562 + (0))) := by
    exact gridThreePadded_le_step 880 880 2 4393422834 (0 + (66982483562 + (0))) gridThree_slice_upper_1617 (gridThreePadded_le_step 880 1136 1 0 (66982483562 + (0)) gridThree_slice_upper_1618 (gridThreePadded_le_step 880 1392 0 66982483562 (0) gridThree_slice_upper_1619 (gridThreePadded_le_zero 880 1648)))
  have hvalues : 4393422834 + (0 + (66982483562 + (0))) = 71375906396 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0881 : gridKernelSum 4096 1 [881] ≤ 71432268506 := by
  have hh := gridThree_row_le_padded 881 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 881 881 3 ≤ 4121495886 + (0 + (67310772620 + (0))) := by
    exact gridThreePadded_le_step 881 881 2 4121495886 (0 + (67310772620 + (0))) gridThree_slice_upper_1620 (gridThreePadded_le_step 881 1137 1 0 (67310772620 + (0)) gridThree_slice_upper_1621 (gridThreePadded_le_step 881 1393 0 67310772620 (0) gridThree_slice_upper_1622 (gridThreePadded_le_zero 881 1649)))
  have hvalues : 4121495886 + (0 + (67310772620 + (0))) = 71432268506 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0882 : gridKernelSum 4096 1 [882] ≤ 71129129130 := by
  have hh := gridThree_row_le_padded 882 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 882 882 3 ≤ 3849963157 + (0 + (67279165973 + (0))) := by
    exact gridThreePadded_le_step 882 882 2 3849963157 (0 + (67279165973 + (0))) gridThree_slice_upper_1623 (gridThreePadded_le_step 882 1138 1 0 (67279165973 + (0)) gridThree_slice_upper_1624 (gridThreePadded_le_step 882 1394 0 67279165973 (0) gridThree_slice_upper_1625 (gridThreePadded_le_zero 882 1650)))
  have hvalues : 3849963157 + (0 + (67279165973 + (0))) = 71129129130 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0883 : gridKernelSum 4096 1 [883] ≤ 71185986762 := by
  have hh := gridThree_row_le_padded 883 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 883 883 3 ≤ 3578822499 + (0 + (67607164263 + (0))) := by
    exact gridThreePadded_le_step 883 883 2 3578822499 (0 + (67607164263 + (0))) gridThree_slice_upper_1626 (gridThreePadded_le_step 883 1139 1 0 (67607164263 + (0)) gridThree_slice_upper_1627 (gridThreePadded_le_step 883 1395 0 67607164263 (0) gridThree_slice_upper_1628 (gridThreePadded_le_zero 883 1651)))
  have hvalues : 3578822499 + (0 + (67607164263 + (0))) = 71185986762 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0884 : gridKernelSum 4096 1 [884] ≤ 70883707851 := by
  have hh := gridThree_row_le_padded 884 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 884 884 3 ≤ 3308071784 + (0 + (67575636067 + (0))) := by
    exact gridThreePadded_le_step 884 884 2 3308071784 (0 + (67575636067 + (0))) gridThree_slice_upper_1629 (gridThreePadded_le_step 884 1140 1 0 (67575636067 + (0)) gridThree_slice_upper_1630 (gridThreePadded_le_step 884 1396 0 67575636067 (0) gridThree_slice_upper_1631 (gridThreePadded_le_zero 884 1652)))
  have hvalues : 3308071784 + (0 + (67575636067 + (0))) = 70883707851 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0885 : gridKernelSum 4096 1 [885] ≤ 70941056295 := by
  have hh := gridThree_row_le_padded 885 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 885 885 3 ≤ 3037708890 + (0 + (67903347405 + (0))) := by
    exact gridThreePadded_le_step 885 885 2 3037708890 (0 + (67903347405 + (0))) gridThree_slice_upper_1632 (gridThreePadded_le_step 885 1141 1 0 (67903347405 + (0)) gridThree_slice_upper_1633 (gridThreePadded_le_step 885 1397 0 67903347405 (0) gridThree_slice_upper_1634 (gridThreePadded_le_zero 885 1653)))
  have hvalues : 3037708890 + (0 + (67903347405 + (0))) = 70941056295 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0886 : gridKernelSum 4096 1 [886] ≤ 70639630694 := by
  have hh := gridThree_row_le_padded 886 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 886 886 3 ≤ 2767731708 + (0 + (67871898986 + (0))) := by
    exact gridThreePadded_le_step 886 886 2 2767731708 (0 + (67871898986 + (0))) gridThree_slice_upper_1635 (gridThreePadded_le_step 886 1142 1 0 (67871898986 + (0)) gridThree_slice_upper_1636 (gridThreePadded_le_step 886 1398 0 67871898986 (0) gridThree_slice_upper_1637 (gridThreePadded_le_zero 886 1654)))
  have hvalues : 2767731708 + (0 + (67871898986 + (0))) = 70639630694 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0887 : gridKernelSum 4096 1 [887] ≤ 70697465301 := by
  have hh := gridThree_row_le_padded 887 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 887 887 3 ≤ 2498138123 + (0 + (68199327178 + (0))) := by
    exact gridThreePadded_le_step 887 887 2 2498138123 (0 + (68199327178 + (0))) gridThree_slice_upper_1638 (gridThreePadded_le_step 887 1143 1 0 (68199327178 + (0)) gridThree_slice_upper_1639 (gridThreePadded_le_step 887 1399 0 68199327178 (0) gridThree_slice_upper_1640 (gridThreePadded_le_zero 887 1655)))
  have hvalues : 2498138123 + (0 + (68199327178 + (0))) = 70697465301 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0888 : gridKernelSum 4096 1 [888] ≤ 70396885905 := by
  have hh := gridThree_row_le_padded 888 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 888 888 3 ≤ 2228926046 + (0 + (68167959859 + (0))) := by
    exact gridThreePadded_le_step 888 888 2 2228926046 (0 + (68167959859 + (0))) gridThree_slice_upper_1641 (gridThreePadded_le_step 888 1144 1 0 (68167959859 + (0)) gridThree_slice_upper_1642 (gridThreePadded_le_step 888 1400 0 68167959859 (0) gridThree_slice_upper_1643 (gridThreePadded_le_zero 888 1656)))
  have hvalues : 2228926046 + (0 + (68167959859 + (0))) = 70396885905 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0889 : gridKernelSum 4096 1 [889] ≤ 70455202082 := by
  have hh := gridThree_row_le_padded 889 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 889 889 3 ≤ 1960093382 + (0 + (68495108700 + (0))) := by
    exact gridThreePadded_le_step 889 889 2 1960093382 (0 + (68495108700 + (0))) gridThree_slice_upper_1644 (gridThreePadded_le_step 889 1145 1 0 (68495108700 + (0)) gridThree_slice_upper_1645 (gridThreePadded_le_step 889 1401 0 68495108700 (0) gridThree_slice_upper_1646 (gridThreePadded_le_zero 889 1657)))
  have hvalues : 1960093382 + (0 + (68495108700 + (0))) = 70455202082 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0890 : gridKernelSum 4096 1 [890] ≤ 70155461848 := by
  have hh := gridThree_row_le_padded 890 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 890 890 3 ≤ 1691638050 + (0 + (68463823798 + (0))) := by
    exact gridThreePadded_le_step 890 890 2 1691638050 (0 + (68463823798 + (0))) gridThree_slice_upper_1647 (gridThreePadded_le_step 890 1146 1 0 (68463823798 + (0)) gridThree_slice_upper_1648 (gridThreePadded_le_step 890 1402 0 68463823798 (0) gridThree_slice_upper_1649 (gridThreePadded_le_zero 890 1658)))
  have hvalues : 1691638050 + (0 + (68463823798 + (0))) = 70155461848 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0891 : gridKernelSum 4096 1 [891] ≤ 70214255036 := by
  have hh := gridThree_row_le_padded 891 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 891 891 3 ≤ 1423557984 + (0 + (68790697052 + (0))) := by
    exact gridThreePadded_le_step 891 891 2 1423557984 (0 + (68790697052 + (0))) gridThree_slice_upper_1650 (gridThreePadded_le_step 891 1147 1 0 (68790697052 + (0)) gridThree_slice_upper_1651 (gridThreePadded_le_step 891 1403 0 68790697052 (0) gridThree_slice_upper_1652 (gridThreePadded_le_zero 891 1659)))
  have hvalues : 1423557984 + (0 + (68790697052 + (0))) = 70214255036 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0892 : gridKernelSum 4096 1 [892] ≤ 69915346965 := by
  have hh := gridThree_row_le_padded 892 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 892 892 3 ≤ 1155851113 + (0 + (68759495852 + (0))) := by
    exact gridThreePadded_le_step 892 892 2 1155851113 (0 + (68759495852 + (0))) gridThree_slice_upper_1653 (gridThreePadded_le_step 892 1148 1 0 (68759495852 + (0)) gridThree_slice_upper_1654 (gridThreePadded_le_step 892 1404 0 68759495852 (0) gridThree_slice_upper_1655 (gridThreePadded_le_zero 892 1660)))
  have hvalues : 1155851113 + (0 + (68759495852 + (0))) = 69915346965 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0893 : gridKernelSum 4096 1 [893] ≤ 69974612647 := by
  have hh := gridThree_row_le_padded 893 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 893 893 3 ≤ 888515381 + (0 + (69086097266 + (0))) := by
    exact gridThreePadded_le_step 893 893 2 888515381 (0 + (69086097266 + (0))) gridThree_slice_upper_1656 (gridThreePadded_le_step 893 1149 1 0 (69086097266 + (0)) gridThree_slice_upper_1657 (gridThreePadded_le_step 893 1405 0 69086097266 (0) gridThree_slice_upper_1658 (gridThreePadded_le_zero 893 1661)))
  have hvalues : 888515381 + (0 + (69086097266 + (0))) = 69974612647 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0894 : gridKernelSum 4096 1 [894] ≤ 69676529816 := by
  have hh := gridThree_row_le_padded 894 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 894 894 3 ≤ 621548739 + (0 + (69054981077 + (0))) := by
    exact gridThreePadded_le_step 894 894 2 621548739 (0 + (69054981077 + (0))) gridThree_slice_upper_1659 (gridThreePadded_le_step 894 1150 1 0 (69054981077 + (0)) gridThree_slice_upper_1660 (gridThreePadded_le_step 894 1406 0 69054981077 (0) gridThree_slice_upper_1661 (gridThreePadded_le_zero 894 1662)))
  have hvalues : 621548739 + (0 + (69054981077 + (0))) = 69676529816 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0895 : gridKernelSum 4096 1 [895] ≤ 69736263506 := by
  have hh := gridThree_row_le_padded 895 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 895 895 3 ≤ 354949147 + (0 + (69381314359 + (0))) := by
    exact gridThreePadded_le_step 895 895 2 354949147 (0 + (69381314359 + (0))) gridThree_slice_upper_1662 (gridThreePadded_le_step 895 1151 1 0 (69381314359 + (0)) gridThree_slice_upper_1663 (gridThreePadded_le_step 895 1407 0 69381314359 (0) gridThree_slice_upper_1664 (gridThreePadded_le_zero 895 1663)))
  have hvalues : 354949147 + (0 + (69381314359 + (0))) = 69736263506 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0896 : gridKernelSum 4096 1 [896] ≤ 69350284482 := by
  have hh := gridThree_row_le_padded 896 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 896 896 3 ≤ 0 + (362820862 + (68987463620 + (0))) := by
    exact gridThreePadded_le_step 896 896 2 0 (362820862 + (68987463620 + (0))) gridThree_slice_upper_1665 (gridThreePadded_le_step 896 1152 1 362820862 (68987463620 + (0)) gridThree_slice_upper_1666 (gridThreePadded_le_step 896 1408 0 68987463620 (0) gridThree_slice_upper_1667 (gridThreePadded_le_zero 896 1664)))
  have hvalues : 0 + (362820862 + (68987463620 + (0))) = 69350284482 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0897 : gridKernelSum 4096 1 [897] ≤ 69676353346 := by
  have hh := gridThree_row_le_padded 897 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 897 897 3 ≤ 0 + (1087856846 + (68588496500 + (0))) := by
    exact gridThreePadded_le_step 897 897 2 0 (1087856846 + (68588496500 + (0))) gridThree_slice_upper_1668 (gridThreePadded_le_step 897 1153 1 1087856846 (68588496500 + (0)) gridThree_slice_upper_1669 (gridThreePadded_le_step 897 1409 0 68588496500 (0) gridThree_slice_upper_1670 (gridThreePadded_le_zero 897 1665)))
  have hvalues : 0 + (1087856846 + (68588496500 + (0))) = 69676353346 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0898 : gridKernelSum 4096 1 [898] ≤ 69645411043 := by
  have hh := gridThree_row_le_padded 898 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 898 898 3 ≤ 0 + (1812089062 + (67833321981 + (0))) := by
    exact gridThreePadded_le_step 898 898 2 0 (1812089062 + (67833321981 + (0))) gridThree_slice_upper_1671 (gridThreePadded_le_step 898 1154 1 1812089062 (67833321981 + (0)) gridThree_slice_upper_1672 (gridThreePadded_le_step 898 1410 0 67833321981 (0) gridThree_slice_upper_1673 (gridThreePadded_le_zero 898 1666)))
  have hvalues : 0 + (1812089062 + (67833321981 + (0))) = 69645411043 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0899 : gridKernelSum 4096 1 [899] ≤ 69971219161 := by
  have hh := gridThree_row_le_padded 899 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 899 899 3 ≤ 0 + (2535522162 + (67435696999 + (0))) := by
    exact gridThreePadded_le_step 899 899 2 0 (2535522162 + (67435696999 + (0))) gridThree_slice_upper_1674 (gridThreePadded_le_step 899 1155 1 2535522162 (67435696999 + (0)) gridThree_slice_upper_1675 (gridThreePadded_le_step 899 1411 0 67435696999 (0) gridThree_slice_upper_1676 (gridThreePadded_le_zero 899 1667)))
  have hvalues : 0 + (2535522162 + (67435696999 + (0))) = 69971219161 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0900 : gridKernelSum 4096 1 [900] ≤ 69940365724 := by
  have hh := gridThree_row_le_padded 900 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 900 900 3 ≤ 0 + (3258160783 + (66682204941 + (0))) := by
    exact gridThreePadded_le_step 900 900 2 0 (3258160783 + (66682204941 + (0))) gridThree_slice_upper_1677 (gridThreePadded_le_step 900 1156 1 3258160783 (66682204941 + (0)) gridThree_slice_upper_1678 (gridThreePadded_le_step 900 1412 0 66682204941 (0) gridThree_slice_upper_1679 (gridThreePadded_le_zero 900 1668)))
  have hvalues : 0 + (3258160783 + (66682204941 + (0))) = 69940365724 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0901 : gridKernelSum 4096 1 [901] ≤ 70265916748 := by
  have hh := gridThree_row_le_padded 901 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 901 901 3 ≤ 0 + (3980009543 + (66285907205 + (0))) := by
    exact gridThreePadded_le_step 901 901 2 0 (3980009543 + (66285907205 + (0))) gridThree_slice_upper_1680 (gridThreePadded_le_step 901 1157 1 3980009543 (66285907205 + (0)) gridThree_slice_upper_1681 (gridThreePadded_le_step 901 1413 0 66285907205 (0) gridThree_slice_upper_1682 (gridThreePadded_le_zero 901 1669)))
  have hvalues : 0 + (3980009543 + (66285907205 + (0))) = 70265916748 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0902 : gridKernelSum 4096 1 [902] ≤ 70235153450 := by
  have hh := gridThree_row_le_padded 902 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 902 902 3 ≤ 0 + (4701073050 + (65534080400 + (0))) := by
    exact gridThreePadded_le_step 902 902 2 0 (4701073050 + (65534080400 + (0))) gridThree_slice_upper_1683 (gridThreePadded_le_step 902 1158 1 4701073050 (65534080400 + (0)) gridThree_slice_upper_1684 (gridThreePadded_le_step 902 1414 0 65534080400 (0) gridThree_slice_upper_1685 (gridThreePadded_le_zero 902 1670)))
  have hvalues : 0 + (4701073050 + (65534080400 + (0))) = 70235153450 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0903 : gridKernelSum 4096 1 [903] ≤ 70560451024 := by
  have hh := gridThree_row_le_padded 903 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 903 903 3 ≤ 0 + (5421355892 + (65139095132 + (0))) := by
    exact gridThreePadded_le_step 903 903 2 0 (5421355892 + (65139095132 + (0))) gridThree_slice_upper_1686 (gridThreePadded_le_step 903 1159 1 5421355892 (65139095132 + (0)) gridThree_slice_upper_1687 (gridThreePadded_le_step 903 1415 0 65139095132 (0) gridThree_slice_upper_1688 (gridThreePadded_le_zero 903 1671)))
  have hvalues : 0 + (5421355892 + (65139095132 + (0))) = 70560451024 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0904 : gridKernelSum 4096 1 [904] ≤ 70529779119 := by
  have hh := gridThree_row_le_padded 904 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 904 904 3 ≤ 0 + (6140862648 + (64388916471 + (0))) := by
    exact gridThreePadded_le_step 904 904 2 0 (6140862648 + (64388916471 + (0))) gridThree_slice_upper_1689 (gridThreePadded_le_step 904 1160 1 6140862648 (64388916471 + (0)) gridThree_slice_upper_1690 (gridThreePadded_le_step 904 1416 0 64388916471 (0) gridThree_slice_upper_1691 (gridThreePadded_le_zero 904 1672)))
  have hvalues : 0 + (6140862648 + (64388916471 + (0))) = 70529779119 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0905 : gridKernelSum 4096 1 [905] ≤ 70854826862 := by
  have hh := gridThree_row_le_padded 905 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 905 905 3 ≤ 0 + (6859597869 + (63995228993 + (0))) := by
    exact gridThreePadded_le_step 905 905 2 0 (6859597869 + (63995228993 + (0))) gridThree_slice_upper_1692 (gridThreePadded_le_step 905 1161 1 6859597869 (63995228993 + (0)) gridThree_slice_upper_1693 (gridThreePadded_le_step 905 1417 0 63995228993 (0) gridThree_slice_upper_1694 (gridThreePadded_le_zero 905 1673)))
  have hvalues : 0 + (6859597869 + (63995228993 + (0))) = 70854826862 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0906 : gridKernelSum 4096 1 [906] ≤ 70824247605 := by
  have hh := gridThree_row_le_padded 906 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 906 906 3 ≤ 0 + (7577566110 + (63246681495 + (0))) := by
    exact gridThreePadded_le_step 906 906 2 0 (7577566110 + (63246681495 + (0))) gridThree_slice_upper_1695 (gridThreePadded_le_step 906 1162 1 7577566110 (63246681495 + (0)) gridThree_slice_upper_1696 (gridThreePadded_le_step 906 1418 0 63246681495 (0) gridThree_slice_upper_1697 (gridThreePadded_le_zero 906 1674)))
  have hvalues : 0 + (7577566110 + (63246681495 + (0))) = 70824247605 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0907 : gridKernelSum 4096 1 [907] ≤ 71149049121 := by
  have hh := gridThree_row_le_padded 907 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 907 907 3 ≤ 0 + (8294771896 + (62854277225 + (0))) := by
    exact gridThreePadded_le_step 907 907 2 0 (8294771896 + (62854277225 + (0))) gridThree_slice_upper_1698 (gridThreePadded_le_step 907 1163 1 8294771896 (62854277225 + (0)) gridThree_slice_upper_1699 (gridThreePadded_le_step 907 1419 0 62854277225 (0) gridThree_slice_upper_1700 (gridThreePadded_le_zero 907 1675)))
  have hvalues : 0 + (8294771896 + (62854277225 + (0))) = 71149049121 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0908 : gridKernelSum 4096 1 [908] ≤ 71118563759 := by
  have hh := gridThree_row_le_padded 908 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 908 908 3 ≤ 0 + (9011219739 + (62107344020 + (0))) := by
    exact gridThreePadded_le_step 908 908 2 0 (9011219739 + (62107344020 + (0))) gridThree_slice_upper_1701 (gridThreePadded_le_step 908 1164 1 9011219739 (62107344020 + (0)) gridThree_slice_upper_1702 (gridThreePadded_le_step 908 1420 0 62107344020 (0) gridThree_slice_upper_1703 (gridThreePadded_le_zero 908 1676)))
  have hvalues : 0 + (9011219739 + (62107344020 + (0))) = 71118563759 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0909 : gridKernelSum 4096 1 [909] ≤ 71443122629 := by
  have hh := gridThree_row_le_padded 909 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 909 909 3 ≤ 0 + (9726914153 + (61716208476 + (0))) := by
    exact gridThreePadded_le_step 909 909 2 0 (9726914153 + (61716208476 + (0))) gridThree_slice_upper_1704 (gridThreePadded_le_step 909 1165 1 9726914153 (61716208476 + (0)) gridThree_slice_upper_1705 (gridThreePadded_le_step 909 1421 0 61716208476 (0) gridThree_slice_upper_1706 (gridThreePadded_le_zero 909 1677)))
  have hvalues : 0 + (9726914153 + (61716208476 + (0))) = 71443122629 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0910 : gridKernelSum 4096 1 [910] ≤ 71412732407 := by
  have hh := gridThree_row_le_padded 910 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 910 910 3 ≤ 0 + (10441859611 + (60970872796 + (0))) := by
    exact gridThreePadded_le_step 910 910 2 0 (10441859611 + (60970872796 + (0))) gridThree_slice_upper_1707 (gridThreePadded_le_step 910 1166 1 10441859611 (60970872796 + (0)) gridThree_slice_upper_1708 (gridThreePadded_le_step 910 1422 0 60970872796 (0) gridThree_slice_upper_1709 (gridThreePadded_le_zero 910 1678)))
  have hvalues : 0 + (10441859611 + (60970872796 + (0))) = 71412732407 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0911 : gridKernelSum 4096 1 [911] ≤ 71737052185 := by
  have hh := gridThree_row_le_padded 911 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 911 911 3 ≤ 0 + (11156060596 + (60580991589 + (0))) := by
    exact gridThreePadded_le_step 911 911 2 0 (11156060596 + (60580991589 + (0))) gridThree_slice_upper_1710 (gridThreePadded_le_step 911 1167 1 11156060596 (60580991589 + (0)) gridThree_slice_upper_1711 (gridThreePadded_le_step 911 1423 0 60580991589 (0) gridThree_slice_upper_1712 (gridThreePadded_le_zero 911 1679)))
  have hvalues : 0 + (11156060596 + (60580991589 + (0))) = 71737052185 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0912 : gridKernelSum 4096 1 [912] ≤ 71706758337 := by
  have hh := gridThree_row_le_padded 912 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 912 912 3 ≤ 0 + (11869521554 + (59837236783 + (0))) := by
    exact gridThreePadded_le_step 912 912 2 0 (11869521554 + (59837236783 + (0))) gridThree_slice_upper_1713 (gridThreePadded_le_step 912 1168 1 11869521554 (59837236783 + (0)) gridThree_slice_upper_1714 (gridThreePadded_le_step 912 1424 0 59837236783 (0) gridThree_slice_upper_1715 (gridThreePadded_le_zero 912 1680)))
  have hvalues : 0 + (11869521554 + (59837236783 + (0))) = 71706758337 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0913 : gridKernelSum 4096 1 [913] ≤ 72030842553 := by
  have hh := gridThree_row_le_padded 913 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 913 913 3 ≤ 0 + (12582246941 + (59448595612 + (0))) := by
    exact gridThreePadded_le_step 913 913 2 0 (12582246941 + (59448595612 + (0))) gridThree_slice_upper_1716 (gridThreePadded_le_step 913 1169 1 12582246941 (59448595612 + (0)) gridThree_slice_upper_1717 (gridThreePadded_le_step 913 1425 0 59448595612 (0) gridThree_slice_upper_1718 (gridThreePadded_le_zero 913 1681)))
  have hvalues : 0 + (12582246941 + (59448595612 + (0))) = 72030842553 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0914 : gridKernelSum 4096 1 [914] ≤ 72000646331 := by
  have hh := gridThree_row_le_padded 914 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 914 914 3 ≤ 0 + (13294241178 + (58706405153 + (0))) := by
    exact gridThreePadded_le_step 914 914 2 0 (13294241178 + (58706405153 + (0))) gridThree_slice_upper_1719 (gridThreePadded_le_step 914 1170 1 13294241178 (58706405153 + (0)) gridThree_slice_upper_1720 (gridThreePadded_le_step 914 1426 0 58706405153 (0) gridThree_slice_upper_1721 (gridThreePadded_le_zero 914 1682)))
  have hvalues : 0 + (13294241178 + (58706405153 + (0))) = 72000646331 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0915 : gridKernelSum 4096 1 [915] ≤ 72324498506 := by
  have hh := gridThree_row_le_padded 915 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 915 915 3 ≤ 0 + (14005508682 + (58318989824 + (0))) := by
    exact gridThreePadded_le_step 915 915 2 0 (14005508682 + (58318989824 + (0))) gridThree_slice_upper_1722 (gridThreePadded_le_step 915 1171 1 14005508682 (58318989824 + (0)) gridThree_slice_upper_1723 (gridThreePadded_le_step 915 1427 0 58318989824 (0) gridThree_slice_upper_1724 (gridThreePadded_le_zero 915 1683)))
  have hvalues : 0 + (14005508682 + (58318989824 + (0))) = 72324498506 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0916 : gridKernelSum 4096 1 [916] ≤ 72294401122 := by
  have hh := gridThree_row_le_padded 916 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 916 916 3 ≤ 0 + (14716053867 + (57578347255 + (0))) := by
    exact gridThreePadded_le_step 916 916 2 0 (14716053867 + (57578347255 + (0))) gridThree_slice_upper_1725 (gridThreePadded_le_step 916 1172 1 14716053867 (57578347255 + (0)) gridThree_slice_upper_1726 (gridThreePadded_le_step 916 1428 0 57578347255 (0) gridThree_slice_upper_1727 (gridThreePadded_le_zero 916 1684)))
  have hvalues : 0 + (14716053867 + (57578347255 + (0))) = 72294401122 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0917 : gridKernelSum 4096 1 [917] ≤ 72618024760 := by
  have hh := gridThree_row_le_padded 917 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 917 917 3 ≤ 0 + (15425881102 + (57192143658 + (0))) := by
    exact gridThreePadded_le_step 917 917 2 0 (15425881102 + (57192143658 + (0))) gridThree_slice_upper_1728 (gridThreePadded_le_step 917 1173 1 15425881102 (57192143658 + (0)) gridThree_slice_upper_1729 (gridThreePadded_le_step 917 1429 0 57192143658 (0) gridThree_slice_upper_1730 (gridThreePadded_le_zero 917 1685)))
  have hvalues : 0 + (15425881102 + (57192143658 + (0))) = 72618024760 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0918 : gridKernelSum 4096 1 [918] ≤ 72588027440 := by
  have hh := gridThree_row_le_padded 918 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 918 918 3 ≤ 0 + (16134994779 + (56453032661 + (0))) := by
    exact gridThreePadded_le_step 918 918 2 0 (16134994779 + (56453032661 + (0))) gridThree_slice_upper_1731 (gridThreePadded_le_step 918 1174 1 16134994779 (56453032661 + (0)) gridThree_slice_upper_1732 (gridThreePadded_le_step 918 1430 0 56453032661 (0) gridThree_slice_upper_1733 (gridThreePadded_le_zero 918 1686)))
  have hvalues : 0 + (16134994779 + (56453032661 + (0))) = 72588027440 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0919 : gridKernelSum 4096 1 [919] ≤ 72911426029 := by
  have hh := gridThree_row_le_padded 919 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 919 919 3 ≤ 0 + (16843399242 + (56068026787 + (0))) := by
    exact gridThreePadded_le_step 919 919 2 0 (16843399242 + (56068026787 + (0))) gridThree_slice_upper_1734 (gridThreePadded_le_step 919 1175 1 16843399242 (56068026787 + (0)) gridThree_slice_upper_1735 (gridThreePadded_le_step 919 1431 0 56068026787 (0) gridThree_slice_upper_1736 (gridThreePadded_le_zero 919 1687)))
  have hvalues : 0 + (16843399242 + (56068026787 + (0))) = 72911426029 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0920 : gridKernelSum 4096 1 [920] ≤ 72881529981 := by
  have hh := gridThree_row_le_padded 920 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 920 920 3 ≤ 0 + (17551098857 + (55330431124 + (0))) := by
    exact gridThreePadded_le_step 920 920 2 0 (17551098857 + (55330431124 + (0))) gridThree_slice_upper_1737 (gridThreePadded_le_step 920 1176 1 17551098857 (55330431124 + (0)) gridThree_slice_upper_1738 (gridThreePadded_le_step 920 1432 0 55330431124 (0) gridThree_slice_upper_1739 (gridThreePadded_le_zero 920 1688)))
  have hvalues : 0 + (17551098857 + (55330431124 + (0))) = 72881529981 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0921 : gridKernelSum 4096 1 [921] ≤ 73204706984 := by
  have hh := gridThree_row_le_padded 921 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 921 921 3 ≤ 0 + (18258097942 + (54946609042 + (0))) := by
    exact gridThreePadded_le_step 921 921 2 0 (18258097942 + (54946609042 + (0))) gridThree_slice_upper_1740 (gridThreePadded_le_step 921 1177 1 18258097942 (54946609042 + (0)) gridThree_slice_upper_1741 (gridThreePadded_le_step 921 1433 0 54946609042 (0) gridThree_slice_upper_1742 (gridThreePadded_le_zero 921 1689)))
  have hvalues : 0 + (18258097942 + (54946609042 + (0))) = 73204706984 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0922 : gridKernelSum 4096 1 [922] ≤ 73174913414 := by
  have hh := gridThree_row_le_padded 922 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 922 922 3 ≤ 0 + (18964400830 + (54210512584 + (0))) := by
    exact gridThreePadded_le_step 922 922 2 0 (18964400830 + (54210512584 + (0))) gridThree_slice_upper_1743 (gridThreePadded_le_step 922 1178 1 18964400830 (54210512584 + (0)) gridThree_slice_upper_1744 (gridThreePadded_le_step 922 1434 0 54210512584 (0) gridThree_slice_upper_1745 (gridThreePadded_le_zero 922 1690)))
  have hvalues : 0 + (18964400830 + (54210512584 + (0))) = 73174913414 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0923 : gridKernelSum 4096 1 [923] ≤ 73497872287 := by
  have hh := gridThree_row_le_padded 923 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 923 923 3 ≤ 0 + (19670011825 + (53827860462 + (0))) := by
    exact gridThreePadded_le_step 923 923 2 0 (19670011825 + (53827860462 + (0))) gridThree_slice_upper_1746 (gridThreePadded_le_step 923 1179 1 19670011825 (53827860462 + (0)) gridThree_slice_upper_1747 (gridThreePadded_le_step 923 1435 0 53827860462 (0) gridThree_slice_upper_1748 (gridThreePadded_le_zero 923 1691)))
  have hvalues : 0 + (19670011825 + (53827860462 + (0))) = 73497872287 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0924 : gridKernelSum 4096 1 [924] ≤ 73468182404 := by
  have hh := gridThree_row_le_padded 924 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 924 924 3 ≤ 0 + (20374935218 + (53093247186 + (0))) := by
    exact gridThreePadded_le_step 924 924 2 0 (20374935218 + (53093247186 + (0))) gridThree_slice_upper_1749 (gridThreePadded_le_step 924 1180 1 20374935218 (53093247186 + (0)) gridThree_slice_upper_1750 (gridThreePadded_le_step 924 1436 0 53093247186 (0) gridThree_slice_upper_1751 (gridThreePadded_le_zero 924 1692)))
  have hvalues : 0 + (20374935218 + (53093247186 + (0))) = 73468182404 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0925 : gridKernelSum 4096 1 [925] ≤ 73790926564 := by
  have hh := gridThree_row_le_padded 925 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 925 925 3 ≤ 0 + (21079175293 + (52711751271 + (0))) := by
    exact gridThreePadded_le_step 925 925 2 0 (21079175293 + (52711751271 + (0))) gridThree_slice_upper_1752 (gridThreePadded_le_step 925 1181 1 21079175293 (52711751271 + (0)) gridThree_slice_upper_1753 (gridThreePadded_le_step 925 1437 0 52711751271 (0) gridThree_slice_upper_1754 (gridThreePadded_le_zero 925 1693)))
  have hvalues : 0 + (21079175293 + (52711751271 + (0))) = 73790926564 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0926 : gridKernelSum 4096 1 [926] ≤ 73761341565 := by
  have hh := gridThree_row_le_padded 926 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 926 926 3 ≤ 0 + (21782736316 + (51978605249 + (0))) := by
    exact gridThreePadded_le_step 926 926 2 0 (21782736316 + (51978605249 + (0))) gridThree_slice_upper_1755 (gridThreePadded_le_step 926 1182 1 21782736316 (51978605249 + (0)) gridThree_slice_upper_1756 (gridThreePadded_le_step 926 1438 0 51978605249 (0) gridThree_slice_upper_1757 (gridThreePadded_le_zero 926 1694)))
  have hvalues : 0 + (21782736316 + (51978605249 + (0))) = 73761341565 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0927 : gridKernelSum 4096 1 [927] ≤ 74083874432 := by
  have hh := gridThree_row_le_padded 927 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 927 927 3 ≤ 0 + (22485622554 + (51598251878 + (0))) := by
    exact gridThreePadded_le_step 927 927 2 0 (22485622554 + (51598251878 + (0))) gridThree_slice_upper_1758 (gridThreePadded_le_step 927 1183 1 22485622554 (51598251878 + (0)) gridThree_slice_upper_1759 (gridThreePadded_le_step 927 1439 0 51598251878 (0) gridThree_slice_upper_1760 (gridThreePadded_le_zero 927 1695)))
  have hvalues : 0 + (22485622554 + (51598251878 + (0))) = 74083874432 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0928 : gridKernelSum 4096 1 [928] ≤ 74054395501 := by
  have hh := gridThree_row_le_padded 928 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 928 928 3 ≤ 0 + (23187838237 + (50866557264 + (0))) := by
    exact gridThreePadded_le_step 928 928 2 0 (23187838237 + (50866557264 + (0))) gridThree_slice_upper_1761 (gridThreePadded_le_step 928 1184 1 23187838237 (50866557264 + (0)) gridThree_slice_upper_1762 (gridThreePadded_le_step 928 1440 0 50866557264 (0) gridThree_slice_upper_1763 (gridThreePadded_le_zero 928 1696)))
  have hvalues : 0 + (23187838237 + (50866557264 + (0))) = 74054395501 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0929 : gridKernelSum 4096 1 [929] ≤ 74376720471 := by
  have hh := gridThree_row_le_padded 929 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 929 929 3 ≤ 0 + (23889387607 + (50487332864 + (0))) := by
    exact gridThreePadded_le_step 929 929 2 0 (23889387607 + (50487332864 + (0))) gridThree_slice_upper_1764 (gridThreePadded_le_step 929 1185 1 23889387607 (50487332864 + (0)) gridThree_slice_upper_1765 (gridThreePadded_le_step 929 1441 0 50487332864 (0) gridThree_slice_upper_1766 (gridThreePadded_le_zero 929 1697)))
  have hvalues : 0 + (23889387607 + (50487332864 + (0))) = 74376720471 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0930 : gridKernelSum 4096 1 [930] ≤ 74347348815 := by
  have hh := gridThree_row_le_padded 930 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 930 930 3 ≤ 0 + (24590274881 + (49757073934 + (0))) := by
    exact gridThreePadded_le_step 930 930 2 0 (24590274881 + (49757073934 + (0))) gridThree_slice_upper_1767 (gridThreePadded_le_step 930 1186 1 24590274881 (49757073934 + (0)) gridThree_slice_upper_1768 (gridThreePadded_le_step 930 1442 0 49757073934 (0) gridThree_slice_upper_1769 (gridThreePadded_le_zero 930 1698)))
  have hvalues : 0 + (24590274881 + (49757073934 + (0))) = 74347348815 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0931 : gridKernelSum 4096 1 [931] ≤ 74669469244 := by
  have hh := gridThree_row_le_padded 931 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 931 931 3 ≤ 0 + (25290504247 + (49378964997 + (0))) := by
    exact gridThreePadded_le_step 931 931 2 0 (25290504247 + (49378964997 + (0))) gridThree_slice_upper_1770 (gridThreePadded_le_step 931 1187 1 25290504247 (49378964997 + (0)) gridThree_slice_upper_1771 (gridThreePadded_le_step 931 1443 0 49378964997 (0) gridThree_slice_upper_1772 (gridThreePadded_le_zero 931 1699)))
  have hvalues : 0 + (25290504247 + (49378964997 + (0))) = 74669469244 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0932 : gridKernelSum 4096 1 [932] ≤ 74640206052 := by
  have hh := gridThree_row_le_padded 932 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 932 932 3 ≤ 0 + (25990079928 + (48650126124 + (0))) := by
    exact gridThreePadded_le_step 932 932 2 0 (25990079928 + (48650126124 + (0))) gridThree_slice_upper_1773 (gridThreePadded_le_step 932 1188 1 25990079928 (48650126124 + (0)) gridThree_slice_upper_1774 (gridThreePadded_le_step 932 1444 0 48650126124 (0) gridThree_slice_upper_1775 (gridThreePadded_le_zero 932 1700)))
  have hvalues : 0 + (25990079928 + (48650126124 + (0))) = 74640206052 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0933 : gridKernelSum 4096 1 [933] ≤ 74962125315 := by
  have hh := gridThree_row_le_padded 933 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 933 933 3 ≤ 0 + (26689006079 + (48273119236 + (0))) := by
    exact gridThreePadded_le_step 933 933 2 0 (26689006079 + (48273119236 + (0))) gridThree_slice_upper_1776 (gridThreePadded_le_step 933 1189 1 26689006079 (48273119236 + (0)) gridThree_slice_upper_1777 (gridThreePadded_le_step 933 1445 0 48273119236 (0) gridThree_slice_upper_1778 (gridThreePadded_le_zero 933 1701)))
  have hvalues : 0 + (26689006079 + (48273119236 + (0))) = 74962125315 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0934 : gridKernelSum 4096 1 [934] ≤ 74932971738 := by
  have hh := gridThree_row_le_padded 934 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 934 934 3 ≤ 0 + (27387286888 + (47545684850 + (0))) := by
    exact gridThreePadded_le_step 934 934 2 0 (27387286888 + (47545684850 + (0))) gridThree_slice_upper_1779 (gridThreePadded_le_step 934 1190 1 27387286888 (47545684850 + (0)) gridThree_slice_upper_1780 (gridThreePadded_le_step 934 1446 0 47545684850 (0) gridThree_slice_upper_1781 (gridThreePadded_le_zero 934 1702)))
  have hvalues : 0 + (27387286888 + (47545684850 + (0))) = 74932971738 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0935 : gridKernelSum 4096 1 [935] ≤ 75254693195 := by
  have hh := gridThree_row_le_padded 935 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 935 935 3 ≤ 0 + (28084926506 + (47169766689 + (0))) := by
    exact gridThreePadded_le_step 935 935 2 0 (28084926506 + (47169766689 + (0))) gridThree_slice_upper_1782 (gridThreePadded_le_step 935 1191 1 28084926506 (47169766689 + (0)) gridThree_slice_upper_1783 (gridThreePadded_le_step 935 1447 0 47169766689 (0) gridThree_slice_upper_1784 (gridThreePadded_le_zero 935 1703)))
  have hvalues : 0 + (28084926506 + (47169766689 + (0))) = 75254693195 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0936 : gridKernelSum 4096 1 [936] ≤ 75225650417 := by
  have hh := gridThree_row_le_padded 936 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 936 936 3 ≤ 0 + (28781929073 + (46443721344 + (0))) := by
    exact gridThreePadded_le_step 936 936 2 0 (28781929073 + (46443721344 + (0))) gridThree_slice_upper_1785 (gridThreePadded_le_step 936 1192 1 28781929073 (46443721344 + (0)) gridThree_slice_upper_1786 (gridThreePadded_le_step 936 1448 0 46443721344 (0) gridThree_slice_upper_1787 (gridThreePadded_le_zero 936 1704)))
  have hvalues : 0 + (28781929073 + (46443721344 + (0))) = 75225650417 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0937 : gridKernelSum 4096 1 [937] ≤ 75547177370 := by
  have hh := gridThree_row_le_padded 937 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 937 937 3 ≤ 0 + (29478298723 + (46068878647 + (0))) := by
    exact gridThreePadded_le_step 937 937 2 0 (29478298723 + (46068878647 + (0))) gridThree_slice_upper_1788 (gridThreePadded_le_step 937 1193 1 29478298723 (46068878647 + (0)) gridThree_slice_upper_1789 (gridThreePadded_le_step 937 1449 0 46068878647 (0) gridThree_slice_upper_1790 (gridThreePadded_le_zero 937 1705)))
  have hvalues : 0 + (29478298723 + (46068878647 + (0))) = 75547177370 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0938 : gridKernelSum 4096 1 [938] ≤ 75518246567 := by
  have hh := gridThree_row_le_padded 938 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 938 938 3 ≤ 0 + (30174039591 + (45344206976 + (0))) := by
    exact gridThreePadded_le_step 938 938 2 0 (30174039591 + (45344206976 + (0))) gridThree_slice_upper_1791 (gridThreePadded_le_step 938 1194 1 30174039591 (45344206976 + (0)) gridThree_slice_upper_1792 (gridThreePadded_le_step 938 1450 0 45344206976 (0) gridThree_slice_upper_1793 (gridThreePadded_le_zero 938 1706)))
  have hvalues : 0 + (30174039591 + (45344206976 + (0))) = 75518246567 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0939 : gridKernelSum 4096 1 [939] ≤ 75839582345 := by
  have hh := gridThree_row_le_padded 939 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 939 939 3 ≤ 0 + (30869155769 + (44970426576 + (0))) := by
    exact gridThreePadded_le_step 939 939 2 0 (30869155769 + (44970426576 + (0))) gridThree_slice_upper_1794 (gridThreePadded_le_step 939 1195 1 30869155769 (44970426576 + (0)) gridThree_slice_upper_1795 (gridThreePadded_le_step 939 1451 0 44970426576 (0) gridThree_slice_upper_1796 (gridThreePadded_le_zero 939 1707)))
  have hvalues : 0 + (30869155769 + (44970426576 + (0))) = 75839582345 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0940 : gridKernelSum 4096 1 [940] ≤ 75810764671 := by
  have hh := gridThree_row_le_padded 940 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 940 940 3 ≤ 0 + (31563651367 + (44247113304 + (0))) := by
    exact gridThreePadded_le_step 940 940 2 0 (31563651367 + (44247113304 + (0))) gridThree_slice_upper_1797 (gridThreePadded_le_step 940 1196 1 31563651367 (44247113304 + (0)) gridThree_slice_upper_1798 (gridThreePadded_le_step 940 1452 0 44247113304 (0) gridThree_slice_upper_1799 (gridThreePadded_le_zero 940 1708)))
  have hvalues : 0 + (31563651367 + (44247113304 + (0))) = 75810764671 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0941 : gridKernelSum 4096 1 [941] ≤ 76131912573 := by
  have hh := gridThree_row_le_padded 941 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 941 941 3 ≤ 0 + (32257530467 + (43874382106 + (0))) := by
    exact gridThreePadded_le_step 941 941 2 0 (32257530467 + (43874382106 + (0))) gridThree_slice_upper_1800 (gridThreePadded_le_step 941 1197 1 32257530467 (43874382106 + (0)) gridThree_slice_upper_1801 (gridThreePadded_le_step 941 1453 0 43874382106 (0) gridThree_slice_upper_1802 (gridThreePadded_le_zero 941 1709)))
  have hvalues : 0 + (32257530467 + (43874382106 + (0))) = 76131912573 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0942 : gridKernelSum 4096 1 [942] ≤ 76103209186 := by
  have hh := gridThree_row_le_padded 942 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 942 942 3 ≤ 0 + (32950797149 + (43152412037 + (0))) := by
    exact gridThreePadded_le_step 942 942 2 0 (32950797149 + (43152412037 + (0))) gridThree_slice_upper_1803 (gridThreePadded_le_step 942 1198 1 32950797149 (43152412037 + (0)) gridThree_slice_upper_1804 (gridThreePadded_le_step 942 1454 0 43152412037 (0) gridThree_slice_upper_1805 (gridThreePadded_le_zero 942 1710)))
  have hvalues : 0 + (32950797149 + (43152412037 + (0))) = 76103209186 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0943 : gridKernelSum 4096 1 [943] ≤ 76424172483 := by
  have hh := gridThree_row_le_padded 943 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 943 943 3 ≤ 0 + (33643455472 + (42780717011 + (0))) := by
    exact gridThreePadded_le_step 943 943 2 0 (33643455472 + (42780717011 + (0))) gridThree_slice_upper_1806 (gridThreePadded_le_step 943 1199 1 33643455472 (42780717011 + (0)) gridThree_slice_upper_1807 (gridThreePadded_le_step 943 1455 0 42780717011 (0) gridThree_slice_upper_1808 (gridThreePadded_le_zero 943 1711)))
  have hvalues : 0 + (33643455472 + (42780717011 + (0))) = 76424172483 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0944 : gridKernelSum 4096 1 [944] ≤ 76395584557 := by
  have hh := gridThree_row_le_padded 944 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 944 944 3 ≤ 0 + (34335509493 + (42060075064 + (0))) := by
    exact gridThreePadded_le_step 944 944 2 0 (34335509493 + (42060075064 + (0))) gridThree_slice_upper_1809 (gridThreePadded_le_step 944 1200 1 34335509493 (42060075064 + (0)) gridThree_slice_upper_1810 (gridThreePadded_le_step 944 1456 0 42060075064 (0) gridThree_slice_upper_1811 (gridThreePadded_le_zero 944 1712)))
  have hvalues : 0 + (34335509493 + (42060075064 + (0))) = 76395584557 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0945 : gridKernelSum 4096 1 [945] ≤ 76716366507 := by
  have hh := gridThree_row_le_padded 945 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 945 945 3 ≤ 0 + (35026963246 + (41689403261 + (0))) := by
    exact gridThreePadded_le_step 945 945 2 0 (35026963246 + (41689403261 + (0))) gridThree_slice_upper_1812 (gridThreePadded_le_step 945 1201 1 35026963246 (41689403261 + (0)) gridThree_slice_upper_1813 (gridThreePadded_le_step 945 1457 0 41689403261 (0) gridThree_slice_upper_1814 (gridThreePadded_le_zero 945 1713)))
  have hvalues : 0 + (35026963246 + (41689403261 + (0))) = 76716366507 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0946 : gridKernelSum 4096 1 [946] ≤ 76687895168 := by
  have hh := gridThree_row_le_padded 946 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 946 946 3 ≤ 0 + (35717820765 + (40970074403 + (0))) := by
    exact gridThreePadded_le_step 946 946 2 0 (35717820765 + (40970074403 + (0))) gridThree_slice_upper_1815 (gridThreePadded_le_step 946 1202 1 35717820765 (40970074403 + (0)) gridThree_slice_upper_1816 (gridThreePadded_le_step 946 1458 0 40970074403 (0) gridThree_slice_upper_1817 (gridThreePadded_le_zero 946 1714)))
  have hvalues : 0 + (35717820765 + (40970074403 + (0))) = 76687895168 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0947 : gridKernelSum 4096 1 [947] ≤ 77008499039 := by
  have hh := gridThree_row_le_padded 947 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 947 947 3 ≤ 0 + (36408086083 + (40600412956 + (0))) := by
    exact gridThreePadded_le_step 947 947 2 0 (36408086083 + (40600412956 + (0))) gridThree_slice_upper_1818 (gridThreePadded_le_step 947 1203 1 36408086083 (40600412956 + (0)) gridThree_slice_upper_1819 (gridThreePadded_le_step 947 1459 0 40600412956 (0) gridThree_slice_upper_1820 (gridThreePadded_le_zero 947 1715)))
  have hvalues : 0 + (36408086083 + (40600412956 + (0))) = 77008499039 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0948 : gridKernelSum 4096 1 [948] ≤ 76980145460 := by
  have hh := gridThree_row_le_padded 948 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 948 948 3 ≤ 0 + (37097763188 + (39882382272 + (0))) := by
    exact gridThreePadded_le_step 948 948 2 0 (37097763188 + (39882382272 + (0))) gridThree_slice_upper_1821 (gridThreePadded_le_step 948 1204 1 37097763188 (39882382272 + (0)) gridThree_slice_upper_1822 (gridThreePadded_le_step 948 1460 0 39882382272 (0) gridThree_slice_upper_1823 (gridThreePadded_le_zero 948 1716)))
  have hvalues : 0 + (37097763188 + (39882382272 + (0))) = 76980145460 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0949 : gridKernelSum 4096 1 [949] ≤ 77300574450 := by
  have hh := gridThree_row_le_padded 949 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 949 949 3 ≤ 0 + (37786856086 + (39513718364 + (0))) := by
    exact gridThreePadded_le_step 949 949 2 0 (37786856086 + (39513718364 + (0))) gridThree_slice_upper_1824 (gridThreePadded_le_step 949 1205 1 37786856086 (39513718364 + (0)) gridThree_slice_upper_1825 (gridThreePadded_le_step 949 1461 0 39513718364 (0) gridThree_slice_upper_1826 (gridThreePadded_le_zero 949 1717)))
  have hvalues : 0 + (37786856086 + (39513718364 + (0))) = 77300574450 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0950 : gridKernelSum 4096 1 [950] ≤ 77272339765 := by
  have hh := gridThree_row_le_padded 950 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 950 950 3 ≤ 0 + (38475368769 + (38796970996 + (0))) := by
    exact gridThreePadded_le_step 950 950 2 0 (38475368769 + (38796970996 + (0))) gridThree_slice_upper_1827 (gridThreePadded_le_step 950 1206 1 38475368769 (38796970996 + (0)) gridThree_slice_upper_1828 (gridThreePadded_le_step 950 1462 0 38796970996 (0) gridThree_slice_upper_1829 (gridThreePadded_le_zero 950 1718)))
  have hvalues : 0 + (38475368769 + (38796970996 + (0))) = 77272339765 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0951 : gridKernelSum 4096 1 [951] ≤ 77592597131 := by
  have hh := gridThree_row_le_padded 951 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 951 951 3 ≤ 0 + (39163305213 + (38429291918 + (0))) := by
    exact gridThreePadded_le_step 951 951 2 0 (39163305213 + (38429291918 + (0))) gridThree_slice_upper_1830 (gridThreePadded_le_step 951 1207 1 39163305213 (38429291918 + (0)) gridThree_slice_upper_1831 (gridThreePadded_le_step 951 1463 0 38429291918 (0) gridThree_slice_upper_1832 (gridThreePadded_le_zero 951 1719)))
  have hvalues : 0 + (39163305213 + (38429291918 + (0))) = 77592597131 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0952 : gridKernelSum 4096 1 [952] ≤ 77564482474 := by
  have hh := gridThree_row_le_padded 952 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 952 952 3 ≤ 0 + (39850669375 + (37713813099 + (0))) := by
    exact gridThreePadded_le_step 952 952 2 0 (39850669375 + (37713813099 + (0))) gridThree_slice_upper_1833 (gridThreePadded_le_step 952 1208 1 39850669375 (37713813099 + (0)) gridThree_slice_upper_1834 (gridThreePadded_le_step 952 1464 0 37713813099 (0) gridThree_slice_upper_1835 (gridThreePadded_le_zero 952 1720)))
  have hvalues : 0 + (39850669375 + (37713813099 + (0))) = 77564482474 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0953 : gridKernelSum 4096 1 [953] ≤ 77884571394 := by
  have hh := gridThree_row_le_padded 953 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 953 953 3 ≤ 0 + (40537465216 + (37347106178 + (0))) := by
    exact gridThreePadded_le_step 953 953 2 0 (40537465216 + (37347106178 + (0))) gridThree_slice_upper_1836 (gridThreePadded_le_step 953 1209 1 40537465216 (37347106178 + (0)) gridThree_slice_upper_1837 (gridThreePadded_le_step 953 1465 0 37347106178 (0) gridThree_slice_upper_1838 (gridThreePadded_le_zero 953 1721)))
  have hvalues : 0 + (40537465216 + (37347106178 + (0))) = 77884571394 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0954 : gridKernelSum 4096 1 [954] ≤ 77856577917 := by
  have hh := gridThree_row_le_padded 954 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 954 954 3 ≤ 0 + (41223696690 + (36632881227 + (0))) := by
    exact gridThreePadded_le_step 954 954 2 0 (41223696690 + (36632881227 + (0))) gridThree_slice_upper_1839 (gridThreePadded_le_step 954 1210 1 41223696690 (36632881227 + (0)) gridThree_slice_upper_1840 (gridThreePadded_le_step 954 1466 0 36632881227 (0) gridThree_slice_upper_1841 (gridThreePadded_le_zero 954 1722)))
  have hvalues : 0 + (41223696690 + (36632881227 + (0))) = 77856577917 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0955 : gridKernelSum 4096 1 [955] ≤ 78176501594 := by
  have hh := gridThree_row_le_padded 955 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 955 955 3 ≤ 0 + (41909367719 + (36267133875 + (0))) := by
    exact gridThreePadded_le_step 955 955 2 0 (41909367719 + (36267133875 + (0))) gridThree_slice_upper_1842 (gridThreePadded_le_step 955 1211 1 41909367719 (36267133875 + (0)) gridThree_slice_upper_1843 (gridThreePadded_le_step 955 1467 0 36267133875 (0) gridThree_slice_upper_1844 (gridThreePadded_le_zero 955 1723)))
  have hvalues : 0 + (41909367719 + (36267133875 + (0))) = 78176501594 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0956 : gridKernelSum 4096 1 [956] ≤ 78148630410 := by
  have hh := gridThree_row_le_padded 956 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 956 956 3 ≤ 0 + (42594482229 + (35554148181 + (0))) := by
    exact gridThreePadded_le_step 956 956 2 0 (42594482229 + (35554148181 + (0))) gridThree_slice_upper_1845 (gridThreePadded_le_step 956 1212 1 42594482229 (35554148181 + (0)) gridThree_slice_upper_1846 (gridThreePadded_le_step 956 1468 0 35554148181 (0) gridThree_slice_upper_1847 (gridThreePadded_le_zero 956 1724)))
  have hvalues : 0 + (42594482229 + (35554148181 + (0))) = 78148630410 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0957 : gridKernelSum 4096 1 [957] ≤ 78468392006 := by
  have hh := gridThree_row_le_padded 957 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 957 957 3 ≤ 0 + (43279044132 + (35189347874 + (0))) := by
    exact gridThreePadded_le_step 957 957 2 0 (43279044132 + (35189347874 + (0))) gridThree_slice_upper_1848 (gridThreePadded_le_step 957 1213 1 43279044132 (35189347874 + (0)) gridThree_slice_upper_1849 (gridThreePadded_le_step 957 1469 0 35189347874 (0) gridThree_slice_upper_1850 (gridThreePadded_le_zero 957 1725)))
  have hvalues : 0 + (43279044132 + (35189347874 + (0))) = 78468392006 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0958 : gridKernelSum 4096 1 [958] ≤ 78440644259 := by
  have hh := gridThree_row_le_padded 958 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 958 958 3 ≤ 0 + (43963057345 + (34477586914 + (0))) := by
    exact gridThreePadded_le_step 958 958 2 0 (43963057345 + (34477586914 + (0))) gridThree_slice_upper_1851 (gridThreePadded_le_step 958 1214 1 43963057345 (34477586914 + (0)) gridThree_slice_upper_1852 (gridThreePadded_le_step 958 1470 0 34477586914 (0) gridThree_slice_upper_1853 (gridThreePadded_le_zero 958 1726)))
  have hvalues : 0 + (43963057345 + (34477586914 + (0))) = 78440644259 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0959 : gridKernelSum 4096 1 [959] ≤ 78760246957 := by
  have hh := gridThree_row_le_padded 959 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 959 959 3 ≤ 0 + (44646525757 + (34113721200 + (0))) := by
    exact gridThreePadded_le_step 959 959 2 0 (44646525757 + (34113721200 + (0))) gridThree_slice_upper_1854 (gridThreePadded_le_step 959 1215 1 44646525757 (34113721200 + (0)) gridThree_slice_upper_1855 (gridThreePadded_le_step 959 1471 0 34113721200 (0) gridThree_slice_upper_1856 (gridThreePadded_le_zero 959 1727)))
  have hvalues : 0 + (44646525757 + (34113721200 + (0))) = 78760246957 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0960 : gridKernelSum 4096 1 [960] ≤ 78732623762 := by
  have hh := gridThree_row_le_padded 960 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 960 960 3 ≤ 0 + (45329453247 + (33403170515 + (0))) := by
    exact gridThreePadded_le_step 960 960 2 0 (45329453247 + (33403170515 + (0))) gridThree_slice_upper_1857 (gridThreePadded_le_step 960 1216 1 45329453247 (33403170515 + (0)) gridThree_slice_upper_1858 (gridThreePadded_le_step 960 1472 0 33403170515 (0) gridThree_slice_upper_1859 (gridThreePadded_le_zero 960 1728)))
  have hvalues : 0 + (45329453247 + (33403170515 + (0))) = 78732623762 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0961 : gridKernelSum 4096 1 [961] ≤ 79052070681 := by
  have hh := gridThree_row_le_padded 961 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 961 961 3 ≤ 0 + (46011843687 + (33040226994 + (0))) := by
    exact gridThreePadded_le_step 961 961 2 0 (46011843687 + (33040226994 + (0))) gridThree_slice_upper_1860 (gridThreePadded_le_step 961 1217 1 46011843687 (33040226994 + (0)) gridThree_slice_upper_1861 (gridThreePadded_le_step 961 1473 0 33040226994 (0) gridThree_slice_upper_1862 (gridThreePadded_le_zero 961 1729)))
  have hvalues : 0 + (46011843687 + (33040226994 + (0))) = 79052070681 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0962 : gridKernelSum 4096 1 [962] ≤ 79024573169 := by
  have hh := gridThree_row_le_padded 962 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 962 962 3 ≤ 0 + (46693700957 + (32330872212 + (0))) := by
    exact gridThreePadded_le_step 962 962 2 0 (46693700957 + (32330872212 + (0))) gridThree_slice_upper_1863 (gridThreePadded_le_step 962 1218 1 46693700957 (32330872212 + (0)) gridThree_slice_upper_1864 (gridThreePadded_le_step 962 1474 0 32330872212 (0) gridThree_slice_upper_1865 (gridThreePadded_le_zero 962 1730)))
  have hvalues : 0 + (46693700957 + (32330872212 + (0))) = 79024573169 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0963 : gridKernelSum 4096 1 [963] ≤ 79343867472 := by
  have hh := gridThree_row_le_padded 963 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 963 963 3 ≤ 0 + (47375028897 + (31968838575 + (0))) := by
    exact gridThreePadded_le_step 963 963 2 0 (47375028897 + (31968838575 + (0))) gridThree_slice_upper_1866 (gridThreePadded_le_step 963 1219 1 47375028897 (31968838575 + (0)) gridThree_slice_upper_1867 (gridThreePadded_le_step 963 1475 0 31968838575 (0) gridThree_slice_upper_1868 (gridThreePadded_le_zero 963 1731)))
  have hvalues : 0 + (47375028897 + (31968838575 + (0))) = 79343867472 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0964 : gridKernelSum 4096 1 [964] ≤ 79316496749 := by
  have hh := gridThree_row_le_padded 964 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 964 964 3 ≤ 0 + (48055831360 + (31260665389 + (0))) := by
    exact gridThreePadded_le_step 964 964 2 0 (48055831360 + (31260665389 + (0))) gridThree_slice_upper_1869 (gridThreePadded_le_step 964 1220 1 48055831360 (31260665389 + (0)) gridThree_slice_upper_1870 (gridThreePadded_le_step 964 1476 0 31260665389 (0) gridThree_slice_upper_1871 (gridThreePadded_le_zero 964 1732)))
  have hvalues : 0 + (48055831360 + (31260665389 + (0))) = 79316496749 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0965 : gridKernelSum 4096 1 [965] ≤ 79635641538 := by
  have hh := gridThree_row_le_padded 965 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 965 965 3 ≤ 0 + (48736112173 + (30899529365 + (0))) := by
    exact gridThreePadded_le_step 965 965 2 0 (48736112173 + (30899529365 + (0))) gridThree_slice_upper_1872 (gridThreePadded_le_step 965 1221 1 48736112173 (30899529365 + (0)) gridThree_slice_upper_1873 (gridThreePadded_le_step 965 1477 0 30899529365 (0) gridThree_slice_upper_1874 (gridThreePadded_le_zero 965 1733)))
  have hvalues : 0 + (48736112173 + (30899529365 + (0))) = 79635641538 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0966 : gridKernelSum 4096 1 [966] ≤ 79608398725 := by
  have hh := gridThree_row_le_padded 966 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 966 966 3 ≤ 0 + (49415875172 + (30192523553 + (0))) := by
    exact gridThreePadded_le_step 966 966 2 0 (49415875172 + (30192523553 + (0))) gridThree_slice_upper_1875 (gridThreePadded_le_step 966 1222 1 49415875172 (30192523553 + (0)) gridThree_slice_upper_1876 (gridThreePadded_le_step 966 1478 0 30192523553 (0) gridThree_slice_upper_1877 (gridThreePadded_le_zero 966 1734)))
  have hvalues : 0 + (49415875172 + (30192523553 + (0))) = 79608398725 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0967 : gridKernelSum 4096 1 [967] ≤ 79927397106 := by
  have hh := gridThree_row_le_padded 967 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 967 967 3 ≤ 0 + (50095124174 + (29832272932 + (0))) := by
    exact gridThreePadded_le_step 967 967 2 0 (50095124174 + (29832272932 + (0))) gridThree_slice_upper_1878 (gridThreePadded_le_step 967 1223 1 50095124174 (29832272932 + (0)) gridThree_slice_upper_1879 (gridThreePadded_le_step 967 1479 0 29832272932 (0) gridThree_slice_upper_1880 (gridThreePadded_le_zero 967 1735)))
  have hvalues : 0 + (50095124174 + (29832272932 + (0))) = 79927397106 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0968 : gridKernelSum 4096 1 [968] ≤ 79900283323 := by
  have hh := gridThree_row_le_padded 968 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 968 968 3 ≤ 0 + (50773862988 + (29126420335 + (0))) := by
    exact gridThreePadded_le_step 968 968 2 0 (50773862988 + (29126420335 + (0))) gridThree_slice_upper_1881 (gridThreePadded_le_step 968 1224 1 50773862988 (29126420335 + (0)) gridThree_slice_upper_1882 (gridThreePadded_le_step 968 1480 0 29126420335 (0) gridThree_slice_upper_1883 (gridThreePadded_le_zero 968 1736)))
  have hvalues : 0 + (50773862988 + (29126420335 + (0))) = 79900283323 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0969 : gridKernelSum 4096 1 [969] ≤ 80219138384 := by
  have hh := gridThree_row_le_padded 969 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 969 969 3 ≤ 0 + (51452095405 + (28767042979 + (0))) := by
    exact gridThreePadded_le_step 969 969 2 0 (51452095405 + (28767042979 + (0))) gridThree_slice_upper_1884 (gridThreePadded_le_step 969 1225 1 51452095405 (28767042979 + (0)) gridThree_slice_upper_1885 (gridThreePadded_le_step 969 1481 0 28767042979 (0) gridThree_slice_upper_1886 (gridThreePadded_le_zero 969 1737)))
  have hvalues : 0 + (51452095405 + (28767042979 + (0))) = 80219138384 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0970 : gridKernelSum 4096 1 [970] ≤ 80192154743 := by
  have hh := gridThree_row_le_padded 970 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 970 970 3 ≤ 0 + (52129825228 + (28062329515 + (0))) := by
    exact gridThreePadded_le_step 970 970 2 0 (52129825228 + (28062329515 + (0))) gridThree_slice_upper_1887 (gridThreePadded_le_step 970 1226 1 52129825228 (28062329515 + (0)) gridThree_slice_upper_1888 (gridThreePadded_le_step 970 1482 0 28062329515 (0) gridThree_slice_upper_1889 (gridThreePadded_le_zero 970 1738)))
  have hvalues : 0 + (52129825228 + (28062329515 + (0))) = 80192154743 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0971 : gridKernelSum 4096 1 [971] ≤ 80510869568 := by
  have hh := gridThree_row_le_padded 971 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 971 971 3 ≤ 0 + (52807056212 + (27703813356 + (0))) := by
    exact gridThreePadded_le_step 971 971 2 0 (52807056212 + (27703813356 + (0))) gridThree_slice_upper_1890 (gridThreePadded_le_step 971 1227 1 52807056212 (27703813356 + (0)) gridThree_slice_upper_1891 (gridThreePadded_le_step 971 1483 0 27703813356 (0) gridThree_slice_upper_1892 (gridThreePadded_le_zero 971 1739)))
  have hvalues : 0 + (52807056212 + (27703813356 + (0))) = 80510869568 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0972 : gridKernelSum 4096 1 [972] ≤ 80484017162 := by
  have hh := gridThree_row_le_padded 972 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 972 972 3 ≤ 0 + (53483792158 + (27000225004 + (0))) := by
    exact gridThreePadded_le_step 972 972 2 0 (53483792158 + (27000225004 + (0))) gridThree_slice_upper_1893 (gridThreePadded_le_step 972 1228 1 53483792158 (27000225004 + (0)) gridThree_slice_upper_1894 (gridThreePadded_le_step 972 1484 0 27000225004 (0) gridThree_slice_upper_1895 (gridThreePadded_le_zero 972 1740)))
  have hvalues : 0 + (53483792158 + (27000225004 + (0))) = 80484017162 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0973 : gridKernelSum 4096 1 [973] ≤ 80802594822 := by
  have hh := gridThree_row_le_padded 973 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 973 973 3 ≤ 0 + (54160036811 + (26642558011 + (0))) := by
    exact gridThreePadded_le_step 973 973 2 0 (54160036811 + (26642558011 + (0))) gridThree_slice_upper_1896 (gridThreePadded_le_step 973 1229 1 54160036811 (26642558011 + (0)) gridThree_slice_upper_1897 (gridThreePadded_le_step 973 1485 0 26642558011 (0) gridThree_slice_upper_1898 (gridThreePadded_le_zero 973 1741)))
  have hvalues : 0 + (54160036811 + (26642558011 + (0))) = 80802594822 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0974 : gridKernelSum 4096 1 [974] ≤ 80775874764 := by
  have hh := gridThree_row_le_padded 974 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 974 974 3 ≤ 0 + (54835793931 + (25940080833 + (0))) := by
    exact gridThreePadded_le_step 974 974 2 0 (54835793931 + (25940080833 + (0))) gridThree_slice_upper_1899 (gridThreePadded_le_step 974 1230 1 54835793931 (25940080833 + (0)) gridThree_slice_upper_1900 (gridThreePadded_le_step 974 1486 0 25940080833 (0) gridThree_slice_upper_1901 (gridThreePadded_le_zero 974 1742)))
  have hvalues : 0 + (54835793931 + (25940080833 + (0))) = 80775874764 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0975 : gridKernelSum 4096 1 [975] ≤ 81094318321 := by
  have hh := gridThree_row_le_padded 975 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 975 975 3 ≤ 0 + (55511067267 + (25583251054 + (0))) := by
    exact gridThreePadded_le_step 975 975 2 0 (55511067267 + (25583251054 + (0))) gridThree_slice_upper_1902 (gridThreePadded_le_step 975 1231 1 55511067267 (25583251054 + (0)) gridThree_slice_upper_1903 (gridThreePadded_le_step 975 1487 0 25583251054 (0) gridThree_slice_upper_1904 (gridThreePadded_le_zero 975 1743)))
  have hvalues : 0 + (55511067267 + (25583251054 + (0))) = 81094318321 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0976 : gridKernelSum 4096 1 [976] ≤ 81067731703 := by
  have hh := gridThree_row_le_padded 976 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 976 976 3 ≤ 0 + (56185860545 + (24881871158 + (0))) := by
    exact gridThreePadded_le_step 976 976 2 0 (56185860545 + (24881871158 + (0))) gridThree_slice_upper_1905 (gridThreePadded_le_step 976 1232 1 56185860545 (24881871158 + (0)) gridThree_slice_upper_1906 (gridThreePadded_le_step 976 1488 0 24881871158 (0) gridThree_slice_upper_1907 (gridThreePadded_le_zero 976 1744)))
  have hvalues : 0 + (56185860545 + (24881871158 + (0))) = 81067731703 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0977 : gridKernelSum 4096 1 [977] ≤ 81386044179 := by
  have hh := gridThree_row_le_padded 977 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 977 977 3 ≤ 0 + (56860177491 + (24525866688 + (0))) := by
    exact gridThreePadded_le_step 977 977 2 0 (56860177491 + (24525866688 + (0))) gridThree_slice_upper_1908 (gridThreePadded_le_step 977 1233 1 56860177491 (24525866688 + (0)) gridThree_slice_upper_1909 (gridThreePadded_le_step 977 1489 0 24525866688 (0) gridThree_slice_upper_1910 (gridThreePadded_le_zero 977 1745)))
  have hvalues : 0 + (56860177491 + (24525866688 + (0))) = 81386044179 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0978 : gridKernelSum 4096 1 [978] ≤ 81359592108 := by
  have hh := gridThree_row_le_padded 978 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 978 978 3 ≤ 0 + (57534021851 + (23825570257 + (0))) := by
    exact gridThreePadded_le_step 978 978 2 0 (57534021851 + (23825570257 + (0))) gridThree_slice_upper_1911 (gridThreePadded_le_step 978 1234 1 57534021851 (23825570257 + (0)) gridThree_slice_upper_1912 (gridThreePadded_le_step 978 1490 0 23825570257 (0) gridThree_slice_upper_1913 (gridThreePadded_le_zero 978 1746)))
  have hvalues : 0 + (57534021851 + (23825570257 + (0))) = 81359592108 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0979 : gridKernelSum 4096 1 [979] ≤ 81677776543 := by
  have hh := gridThree_row_le_padded 979 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 979 979 3 ≤ 0 + (58207397296 + (23470379247 + (0))) := by
    exact gridThreePadded_le_step 979 979 2 0 (58207397296 + (23470379247 + (0))) gridThree_slice_upper_1914 (gridThreePadded_le_step 979 1235 1 58207397296 (23470379247 + (0)) gridThree_slice_upper_1915 (gridThreePadded_le_step 979 1491 0 23470379247 (0) gridThree_slice_upper_1916 (gridThreePadded_le_zero 979 1747)))
  have hvalues : 0 + (58207397296 + (23470379247 + (0))) = 81677776543 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0980 : gridKernelSum 4096 1 [980] ≤ 81651460112 := by
  have hh := gridThree_row_le_padded 980 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 980 980 3 ≤ 0 + (58880307563 + (22771152549 + (0))) := by
    exact gridThreePadded_le_step 980 980 2 0 (58880307563 + (22771152549 + (0))) gridThree_slice_upper_1917 (gridThreePadded_le_step 980 1236 1 58880307563 (22771152549 + (0)) gridThree_slice_upper_1918 (gridThreePadded_le_step 980 1492 0 22771152549 (0) gridThree_slice_upper_1919 (gridThreePadded_le_zero 980 1748)))
  have hvalues : 0 + (58880307563 + (22771152549 + (0))) = 81651460112 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0981 : gridKernelSum 4096 1 [981] ≤ 81969519531 := by
  have hh := gridThree_row_le_padded 981 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 981 981 3 ≤ 0 + (59552756335 + (22416763196 + (0))) := by
    exact gridThreePadded_le_step 981 981 2 0 (59552756335 + (22416763196 + (0))) gridThree_slice_upper_1920 (gridThreePadded_le_step 981 1237 1 59552756335 (22416763196 + (0)) gridThree_slice_upper_1921 (gridThreePadded_le_step 981 1493 0 22416763196 (0) gridThree_slice_upper_1922 (gridThreePadded_le_zero 981 1749)))
  have hvalues : 0 + (59552756335 + (22416763196 + (0))) = 81969519531 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0982 : gridKernelSum 4096 1 [982] ≤ 81943339838 := by
  have hh := gridThree_row_le_padded 982 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 982 982 3 ≤ 0 + (60224747295 + (21718592543 + (0))) := by
    exact gridThreePadded_le_step 982 982 2 0 (60224747295 + (21718592543 + (0))) gridThree_slice_upper_1923 (gridThreePadded_le_step 982 1238 1 60224747295 (21718592543 + (0)) gridThree_slice_upper_1924 (gridThreePadded_le_step 982 1494 0 21718592543 (0) gridThree_slice_upper_1925 (gridThreePadded_le_zero 982 1750)))
  have hvalues : 0 + (60224747295 + (21718592543 + (0))) = 81943339838 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0983 : gridKernelSum 4096 1 [983] ≤ 82261277230 := by
  have hh := gridThree_row_le_padded 983 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 983 983 3 ≤ 0 + (60896284116 + (21364993114 + (0))) := by
    exact gridThreePadded_le_step 983 983 2 0 (60896284116 + (21364993114 + (0))) gridThree_slice_upper_1926 (gridThreePadded_le_step 983 1239 1 60896284116 (21364993114 + (0)) gridThree_slice_upper_1927 (gridThreePadded_le_step 983 1495 0 21364993114 (0) gridThree_slice_upper_1928 (gridThreePadded_le_zero 983 1751)))
  have hvalues : 0 + (60896284116 + (21364993114 + (0))) = 82261277230 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0984 : gridKernelSum 4096 1 [984] ≤ 82235235358 := by
  have hh := gridThree_row_le_padded 984 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 984 984 3 ≤ 0 + (61567370476 + (20667864882 + (0))) := by
    exact gridThreePadded_le_step 984 984 2 0 (61567370476 + (20667864882 + (0))) gridThree_slice_upper_1929 (gridThreePadded_le_step 984 1240 1 61567370476 (20667864882 + (0)) gridThree_slice_upper_1930 (gridThreePadded_le_step 984 1496 0 20667864882 (0) gridThree_slice_upper_1931 (gridThreePadded_le_zero 984 1752)))
  have hvalues : 0 + (61567370476 + (20667864882 + (0))) = 82235235358 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0985 : gridKernelSum 4096 1 [985] ≤ 82553053725 := by
  have hh := gridThree_row_le_padded 985 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 985 985 3 ≤ 0 + (62238010030 + (20315043695 + (0))) := by
    exact gridThreePadded_le_step 985 985 2 0 (62238010030 + (20315043695 + (0))) gridThree_slice_upper_1932 (gridThreePadded_le_step 985 1241 1 62238010030 (20315043695 + (0)) gridThree_slice_upper_1933 (gridThreePadded_le_step 985 1497 0 20315043695 (0) gridThree_slice_upper_1934 (gridThreePadded_le_zero 985 1753)))
  have hvalues : 0 + (62238010030 + (20315043695 + (0))) = 82553053725 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0986 : gridKernelSum 4096 1 [986] ≤ 82527150759 := by
  have hh := gridThree_row_le_padded 986 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 986 986 3 ≤ 0 + (62908206436 + (19618944323 + (0))) := by
    exact gridThreePadded_le_step 986 986 2 0 (62908206436 + (19618944323 + (0))) gridThree_slice_upper_1935 (gridThreePadded_le_step 986 1242 1 62908206436 (19618944323 + (0)) gridThree_slice_upper_1936 (gridThreePadded_le_step 986 1498 0 19618944323 (0) gridThree_slice_upper_1937 (gridThreePadded_le_zero 986 1754)))
  have hvalues : 0 + (62908206436 + (19618944323 + (0))) = 82527150759 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0987 : gridKernelSum 4096 1 [987] ≤ 82844853086 := by
  have hh := gridThree_row_le_padded 987 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 987 987 3 ≤ 0 + (63577963351 + (19266889735 + (0))) := by
    exact gridThreePadded_le_step 987 987 2 0 (63577963351 + (19266889735 + (0))) gridThree_slice_upper_1938 (gridThreePadded_le_step 987 1243 1 63577963351 (19266889735 + (0)) gridThree_slice_upper_1939 (gridThreePadded_le_step 987 1499 0 19266889735 (0) gridThree_slice_upper_1940 (gridThreePadded_le_zero 987 1755)))
  have hvalues : 0 + (63577963351 + (19266889735 + (0))) = 82844853086 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0988 : gridKernelSum 4096 1 [988] ≤ 82819090132 := by
  have hh := gridThree_row_le_padded 988 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 988 988 3 ≤ 0 + (64247284400 + (18571805732 + (0))) := by
    exact gridThreePadded_le_step 988 988 2 0 (64247284400 + (18571805732 + (0))) gridThree_slice_upper_1941 (gridThreePadded_le_step 988 1244 1 64247284400 (18571805732 + (0)) gridThree_slice_upper_1942 (gridThreePadded_le_step 988 1500 0 18571805732 (0) gridThree_slice_upper_1943 (gridThreePadded_le_zero 988 1756)))
  have hvalues : 0 + (64247284400 + (18571805732 + (0))) = 82819090132 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0989 : gridKernelSum 4096 1 [989] ≤ 83136679389 := by
  have hh := gridThree_row_le_padded 989 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 989 989 3 ≤ 0 + (64916173218 + (18220506171 + (0))) := by
    exact gridThreePadded_le_step 989 989 2 0 (64916173218 + (18220506171 + (0))) gridThree_slice_upper_1944 (gridThreePadded_le_step 989 1245 1 64916173218 (18220506171 + (0)) gridThree_slice_upper_1945 (gridThreePadded_le_step 989 1501 0 18220506171 (0) gridThree_slice_upper_1946 (gridThreePadded_le_zero 989 1757)))
  have hvalues : 0 + (64916173218 + (18220506171 + (0))) = 83136679389 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0990 : gridKernelSum 4096 1 [990] ≤ 83111057518 := by
  have hh := gridThree_row_le_padded 990 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 990 990 3 ≤ 0 + (65584633428 + (17526424090 + (0))) := by
    exact gridThreePadded_le_step 990 990 2 0 (65584633428 + (17526424090 + (0))) gridThree_slice_upper_1947 (gridThreePadded_le_step 990 1246 1 65584633428 (17526424090 + (0)) gridThree_slice_upper_1948 (gridThreePadded_le_step 990 1502 0 17526424090 (0) gridThree_slice_upper_1949 (gridThreePadded_le_zero 990 1758)))
  have hvalues : 0 + (65584633428 + (17526424090 + (0))) = 83111057518 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0991 : gridKernelSum 4096 1 [991] ≤ 83428536648 := by
  have hh := gridThree_row_le_padded 991 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 991 991 3 ≤ 0 + (66252668631 + (17175868017 + (0))) := by
    exact gridThreePadded_le_step 991 991 2 0 (66252668631 + (17175868017 + (0))) gridThree_slice_upper_1950 (gridThreePadded_le_step 991 1247 1 66252668631 (17175868017 + (0)) gridThree_slice_upper_1951 (gridThreePadded_le_step 991 1503 0 17175868017 (0) gridThree_slice_upper_1952 (gridThreePadded_le_zero 991 1759)))
  have hvalues : 0 + (66252668631 + (17175868017 + (0))) = 83428536648 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0992 : gridKernelSum 4096 1 [992] ≤ 83403056942 := by
  have hh := gridThree_row_le_padded 992 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 992 992 3 ≤ 0 + (66920282461 + (16482774481 + (0))) := by
    exact gridThreePadded_le_step 992 992 2 0 (66920282461 + (16482774481 + (0))) gridThree_slice_upper_1953 (gridThreePadded_le_step 992 1248 1 66920282461 (16482774481 + (0)) gridThree_slice_upper_1954 (gridThreePadded_le_step 992 1504 0 16482774481 (0) gridThree_slice_upper_1955 (gridThreePadded_le_zero 992 1760)))
  have hvalues : 0 + (66920282461 + (16482774481 + (0))) = 83403056942 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0993 : gridKernelSum 4096 1 [993] ≤ 83720428900 := by
  have hh := gridThree_row_le_padded 993 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 993 993 3 ≤ 0 + (67587478484 + (16132950416 + (0))) := by
    exact gridThreePadded_le_step 993 993 2 0 (67587478484 + (16132950416 + (0))) gridThree_slice_upper_1956 (gridThreePadded_le_step 993 1249 1 67587478484 (16132950416 + (0)) gridThree_slice_upper_1957 (gridThreePadded_le_step 993 1505 0 16132950416 (0) gridThree_slice_upper_1958 (gridThreePadded_le_zero 993 1761)))
  have hvalues : 0 + (67587478484 + (16132950416 + (0))) = 83720428900 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0994 : gridKernelSum 4096 1 [994] ≤ 83695092445 := by
  have hh := gridThree_row_le_padded 994 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 994 994 3 ≤ 0 + (68254260343 + (15440832102 + (0))) := by
    exact gridThreePadded_le_step 994 994 2 0 (68254260343 + (15440832102 + (0))) gridThree_slice_upper_1959 (gridThreePadded_le_step 994 1250 1 68254260343 (15440832102 + (0)) gridThree_slice_upper_1960 (gridThreePadded_le_step 994 1506 0 15440832102 (0) gridThree_slice_upper_1961 (gridThreePadded_le_zero 994 1762)))
  have hvalues : 0 + (68254260343 + (15440832102 + (0))) = 83695092445 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0995 : gridKernelSum 4096 1 [995] ≤ 84012360187 := by
  have hh := gridThree_row_le_padded 995 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 995 995 3 ≤ 0 + (68920631580 + (15091728607 + (0))) := by
    exact gridThreePadded_le_step 995 995 2 0 (68920631580 + (15091728607 + (0))) gridThree_slice_upper_1962 (gridThreePadded_le_step 995 1251 1 68920631580 (15091728607 + (0)) gridThree_slice_upper_1963 (gridThreePadded_le_step 995 1507 0 15091728607 (0) gridThree_slice_upper_1964 (gridThreePadded_le_zero 995 1763)))
  have hvalues : 0 + (68920631580 + (15091728607 + (0))) = 84012360187 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0996 : gridKernelSum 4096 1 [996] ≤ 83987168056 := by
  have hh := gridThree_row_le_padded 996 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 996 996 3 ≤ 0 + (69586595798 + (14400572258 + (0))) := by
    exact gridThreePadded_le_step 996 996 2 0 (69586595798 + (14400572258 + (0))) gridThree_slice_upper_1965 (gridThreePadded_le_step 996 1252 1 69586595798 (14400572258 + (0)) gridThree_slice_upper_1966 (gridThreePadded_le_step 996 1508 0 14400572258 (0) gridThree_slice_upper_1967 (gridThreePadded_le_zero 996 1764)))
  have hvalues : 0 + (69586595798 + (14400572258 + (0))) = 83987168056 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0997 : gridKernelSum 4096 1 [997] ≤ 84304334494 := by
  have hh := gridThree_row_le_padded 997 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 997 997 3 ≤ 0 + (70252156553 + (14052177941 + (0))) := by
    exact gridThreePadded_le_step 997 997 2 0 (70252156553 + (14052177941 + (0))) gridThree_slice_upper_1968 (gridThreePadded_le_step 997 1253 1 70252156553 (14052177941 + (0)) gridThree_slice_upper_1969 (gridThreePadded_le_step 997 1509 0 14052177941 (0) gridThree_slice_upper_1970 (gridThreePadded_le_zero 997 1765)))
  have hvalues : 0 + (70252156553 + (14052177941 + (0))) = 84304334494 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0998 : gridKernelSum 4096 1 [998] ≤ 84279287762 := by
  have hh := gridThree_row_le_padded 998 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 998 998 3 ≤ 0 + (70917317424 + (13361970338 + (0))) := by
    exact gridThreePadded_le_step 998 998 2 0 (70917317424 + (13361970338 + (0))) gridThree_slice_upper_1971 (gridThreePadded_le_step 998 1254 1 70917317424 (13361970338 + (0)) gridThree_slice_upper_1972 (gridThreePadded_le_step 998 1510 0 13361970338 (0) gridThree_slice_upper_1973 (gridThreePadded_le_zero 998 1766)))
  have hvalues : 0 + (70917317424 + (13361970338 + (0))) = 84279287762 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_0999 : gridKernelSum 4096 1 [999] ≤ 84596355819 := by
  have hh := gridThree_row_le_padded 999 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 999 999 3 ≤ 0 + (71582081956 + (13014273863 + (0))) := by
    exact gridThreePadded_le_step 999 999 2 0 (71582081956 + (13014273863 + (0))) gridThree_slice_upper_1974 (gridThreePadded_le_step 999 1255 1 71582081956 (13014273863 + (0)) gridThree_slice_upper_1975 (gridThreePadded_le_step 999 1511 0 13014273863 (0) gridThree_slice_upper_1976 (gridThreePadded_le_zero 999 1767)))
  have hvalues : 0 + (71582081956 + (13014273863 + (0))) = 84596355819 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1000 : gridKernelSum 4096 1 [1000] ≤ 84571455547 := by
  have hh := gridThree_row_le_padded 1000 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1000 1000 3 ≤ 0 + (72246453688 + (12325001859 + (0))) := by
    exact gridThreePadded_le_step 1000 1000 2 0 (72246453688 + (12325001859 + (0))) gridThree_slice_upper_1977 (gridThreePadded_le_step 1000 1256 1 72246453688 (12325001859 + (0)) gridThree_slice_upper_1978 (gridThreePadded_le_step 1000 1512 0 12325001859 (0) gridThree_slice_upper_1979 (gridThreePadded_le_zero 1000 1768)))
  have hvalues : 0 + (72246453688 + (12325001859 + (0))) = 84571455547 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1001 : gridKernelSum 4096 1 [1001] ≤ 84888428134 := by
  have hh := gridThree_row_le_padded 1001 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1001 1001 3 ≤ 0 + (72910436207 + (11977991927 + (0))) := by
    exact gridThreePadded_le_step 1001 1001 2 0 (72910436207 + (11977991927 + (0))) gridThree_slice_upper_1980 (gridThreePadded_le_step 1001 1257 1 72910436207 (11977991927 + (0)) gridThree_slice_upper_1981 (gridThreePadded_le_step 1001 1513 0 11977991927 (0) gridThree_slice_upper_1982 (gridThreePadded_le_zero 1001 1769)))
  have hvalues : 0 + (72910436207 + (11977991927 + (0))) = 84888428134 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1002 : gridKernelSum 4096 1 [1002] ≤ 84863675425 := by
  have hh := gridThree_row_le_padded 1002 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1002 1002 3 ≤ 0 + (73574033009 + (11289642416 + (0))) := by
    exact gridThreePadded_le_step 1002 1002 2 0 (73574033009 + (11289642416 + (0))) gridThree_slice_upper_1983 (gridThreePadded_le_step 1002 1258 1 73574033009 (11289642416 + (0)) gridThree_slice_upper_1984 (gridThreePadded_le_step 1002 1514 0 11289642416 (0) gridThree_slice_upper_1985 (gridThreePadded_le_zero 1002 1770)))
  have hvalues : 0 + (73574033009 + (11289642416 + (0))) = 84863675425 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1003 : gridKernelSum 4096 1 [1003] ≤ 85180555401 := by
  have hh := gridThree_row_le_padded 1003 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1003 1003 3 ≤ 0 + (74237247633 + (10943307768 + (0))) := by
    exact gridThreePadded_le_step 1003 1003 2 0 (74237247633 + (10943307768 + (0))) gridThree_slice_upper_1986 (gridThreePadded_le_step 1003 1259 1 74237247633 (10943307768 + (0)) gridThree_slice_upper_1987 (gridThreePadded_le_step 1003 1515 0 10943307768 (0) gridThree_slice_upper_1988 (gridThreePadded_le_zero 1003 1771)))
  have hvalues : 0 + (74237247633 + (10943307768 + (0))) = 85180555401 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1004 : gridKernelSum 4096 1 [1004] ≤ 85155951324 := by
  have hh := gridThree_row_le_padded 1004 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1004 1004 3 ≤ 0 + (74900083617 + (10255867707 + (0))) := by
    exact gridThreePadded_le_step 1004 1004 2 0 (74900083617 + (10255867707 + (0))) gridThree_slice_upper_1989 (gridThreePadded_le_step 1004 1260 1 74900083617 (10255867707 + (0)) gridThree_slice_upper_1990 (gridThreePadded_le_step 1004 1516 0 10255867707 (0) gridThree_slice_upper_1991 (gridThreePadded_le_zero 1004 1772)))
  have hvalues : 0 + (74900083617 + (10255867707 + (0))) = 85155951324 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1005 : gridKernelSum 4096 1 [1005] ≤ 85472741597 := by
  have hh := gridThree_row_le_padded 1005 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1005 1005 3 ≤ 0 + (75562544461 + (9910197136 + (0))) := by
    exact gridThreePadded_le_step 1005 1005 2 0 (75562544461 + (9910197136 + (0))) gridThree_slice_upper_1992 (gridThreePadded_le_step 1005 1261 1 75562544461 (9910197136 + (0)) gridThree_slice_upper_1993 (gridThreePadded_le_step 1005 1517 0 9910197136 (0) gridThree_slice_upper_1994 (gridThreePadded_le_zero 1005 1773)))
  have hvalues : 0 + (75562544461 + (9910197136 + (0))) = 85472741597 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1006 : gridKernelSum 4096 1 [1006] ≤ 85448287207 := by
  have hh := gridThree_row_le_padded 1006 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1006 1006 3 ≤ 0 + (76224633685 + (9223653522 + (0))) := by
    exact gridThreePadded_le_step 1006 1006 2 0 (76224633685 + (9223653522 + (0))) gridThree_slice_upper_1995 (gridThreePadded_le_step 1006 1262 1 76224633685 (9223653522 + (0)) gridThree_slice_upper_1996 (gridThreePadded_le_step 1006 1518 0 9223653522 (0) gridThree_slice_upper_1997 (gridThreePadded_le_zero 1006 1774)))
  have hvalues : 0 + (76224633685 + (9223653522 + (0))) = 85448287207 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1007 : gridKernelSum 4096 1 [1007] ≤ 85764990655 := by
  have hh := gridThree_row_le_padded 1007 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1007 1007 3 ≤ 0 + (76886354793 + (8878635862 + (0))) := by
    exact gridThreePadded_le_step 1007 1007 2 0 (76886354793 + (8878635862 + (0))) gridThree_slice_upper_1998 (gridThreePadded_le_step 1007 1263 1 76886354793 (8878635862 + (0)) gridThree_slice_upper_1999 (gridThreePadded_le_step 1007 1519 0 8878635862 (0) gridThree_slice_upper_2000 (gridThreePadded_le_zero 1007 1775)))
  have hvalues : 0 + (76886354793 + (8878635862 + (0))) = 85764990655 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1008 : gridKernelSum 4096 1 [1008] ≤ 85740687032 := by
  have hh := gridThree_row_le_padded 1008 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1008 1008 3 ≤ 0 + (77547711278 + (8192975754 + (0))) := by
    exact gridThreePadded_le_step 1008 1008 2 0 (77547711278 + (8192975754 + (0))) gridThree_slice_upper_2001 (gridThreePadded_le_step 1008 1264 1 77547711278 (8192975754 + (0)) gridThree_slice_upper_2002 (gridThreePadded_le_step 1008 1520 0 8192975754 (0) gridThree_slice_upper_2003 (gridThreePadded_le_zero 1008 1776)))
  have hvalues : 0 + (77547711278 + (8192975754 + (0))) = 85740687032 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1009 : gridKernelSum 4096 1 [1009] ≤ 86057306524 := by
  have hh := gridThree_row_le_padded 1009 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1009 1009 3 ≤ 0 + (78208706640 + (7848599884 + (0))) := by
    exact gridThreePadded_le_step 1009 1009 2 0 (78208706640 + (7848599884 + (0))) gridThree_slice_upper_2004 (gridThreePadded_le_step 1009 1265 1 78208706640 (7848599884 + (0)) gridThree_slice_upper_2005 (gridThreePadded_le_step 1009 1521 0 7848599884 (0) gridThree_slice_upper_2006 (gridThreePadded_le_zero 1009 1777)))
  have hvalues : 0 + (78208706640 + (7848599884 + (0))) = 86057306524 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1010 : gridKernelSum 4096 1 [1010] ≤ 86033154730 := by
  have hh := gridThree_row_le_padded 1010 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1010 1010 3 ≤ 0 + (78869344351 + (7163810379 + (0))) := by
    exact gridThreePadded_le_step 1010 1010 2 0 (78869344351 + (7163810379 + (0))) gridThree_slice_upper_2007 (gridThreePadded_le_step 1010 1266 1 78869344351 (7163810379 + (0)) gridThree_slice_upper_2008 (gridThreePadded_le_step 1010 1522 0 7163810379 (0) gridThree_slice_upper_2009 (gridThreePadded_le_zero 1010 1778)))
  have hvalues : 0 + (78869344351 + (7163810379 + (0))) = 86033154730 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1011 : gridKernelSum 4096 1 [1011] ≤ 86349693100 := by
  have hh := gridThree_row_le_padded 1011 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1011 1011 3 ≤ 0 + (79529627894 + (6820065206 + (0))) := by
    exact gridThreePadded_le_step 1011 1011 2 0 (79529627894 + (6820065206 + (0))) gridThree_slice_upper_2010 (gridThreePadded_le_step 1011 1267 1 79529627894 (6820065206 + (0)) gridThree_slice_upper_2011 (gridThreePadded_le_step 1011 1523 0 6820065206 (0) gridThree_slice_upper_2012 (gridThreePadded_le_zero 1011 1779)))
  have hvalues : 0 + (79529627894 + (6820065206 + (0))) = 86349693100 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1012 : gridKernelSum 4096 1 [1012] ≤ 86325694197 := by
  have hh := gridThree_row_le_padded 1012 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1012 1012 3 ≤ 0 + (80189560740 + (6136133457 + (0))) := by
    exact gridThreePadded_le_step 1012 1012 2 0 (80189560740 + (6136133457 + (0))) gridThree_slice_upper_2013 (gridThreePadded_le_step 1012 1268 1 80189560740 (6136133457 + (0)) gridThree_slice_upper_2014 (gridThreePadded_le_step 1012 1524 0 6136133457 (0) gridThree_slice_upper_2015 (gridThreePadded_le_zero 1012 1780)))
  have hvalues : 0 + (80189560740 + (6136133457 + (0))) = 86325694197 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1013 : gridKernelSum 4096 1 [1013] ≤ 86642154319 := by
  have hh := gridThree_row_le_padded 1013 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1013 1013 3 ≤ 0 + (80849146374 + (5793007945 + (0))) := by
    exact gridThreePadded_le_step 1013 1013 2 0 (80849146374 + (5793007945 + (0))) gridThree_slice_upper_2016 (gridThreePadded_le_step 1013 1269 1 80849146374 (5793007945 + (0)) gridThree_slice_upper_2017 (gridThreePadded_le_step 1013 1525 0 5793007945 (0) gridThree_slice_upper_2018 (gridThreePadded_le_zero 1013 1781)))
  have hvalues : 0 + (80849146374 + (5793007945 + (0))) = 86642154319 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1014 : gridKernelSum 4096 1 [1014] ≤ 86618309373 := by
  have hh := gridThree_row_le_padded 1014 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1014 1014 3 ≤ 0 + (81508388226 + (5109921147 + (0))) := by
    exact gridThreePadded_le_step 1014 1014 2 0 (81508388226 + (5109921147 + (0))) gridThree_slice_upper_2019 (gridThreePadded_le_step 1014 1270 1 81508388226 (5109921147 + (0)) gridThree_slice_upper_2020 (gridThreePadded_le_step 1014 1526 0 5109921147 (0) gridThree_slice_upper_2021 (gridThreePadded_le_zero 1014 1782)))
  have hvalues : 0 + (81508388226 + (5109921147 + (0))) = 86618309373 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1015 : gridKernelSum 4096 1 [1015] ≤ 86934694057 := by
  have hh := gridThree_row_le_padded 1015 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1015 1015 3 ≤ 0 + (82167289774 + (4767404283 + (0))) := by
    exact gridThreePadded_le_step 1015 1015 2 0 (82167289774 + (4767404283 + (0))) gridThree_slice_upper_2022 (gridThreePadded_le_step 1015 1271 1 82167289774 (4767404283 + (0)) gridThree_slice_upper_2023 (gridThreePadded_le_step 1015 1527 0 4767404283 (0) gridThree_slice_upper_2024 (gridThreePadded_le_zero 1015 1783)))
  have hvalues : 0 + (82167289774 + (4767404283 + (0))) = 86934694057 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1016 : gridKernelSum 4096 1 [1016] ≤ 86911004150 := by
  have hh := gridThree_row_le_padded 1016 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1016 1016 3 ≤ 0 + (82825854461 + (4085149689 + (0))) := by
    exact gridThreePadded_le_step 1016 1016 2 0 (82825854461 + (4085149689 + (0))) gridThree_slice_upper_2025 (gridThreePadded_le_step 1016 1272 1 82825854461 (4085149689 + (0)) gridThree_slice_upper_2026 (gridThreePadded_le_step 1016 1528 0 4085149689 (0) gridThree_slice_upper_2027 (gridThreePadded_le_zero 1016 1784)))
  have hvalues : 0 + (82825854461 + (4085149689 + (0))) = 86911004150 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1017 : gridKernelSum 4096 1 [1017] ≤ 87227316231 := by
  have hh := gridThree_row_le_padded 1017 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1017 1017 3 ≤ 0 + (83484085726 + (3743230505 + (0))) := by
    exact gridThreePadded_le_step 1017 1017 2 0 (83484085726 + (3743230505 + (0))) gridThree_slice_upper_2028 (gridThreePadded_le_step 1017 1273 1 83484085726 (3743230505 + (0)) gridThree_slice_upper_2029 (gridThreePadded_le_step 1017 1529 0 3743230505 (0) gridThree_slice_upper_2030 (gridThreePadded_le_zero 1017 1785)))
  have hvalues : 0 + (83484085726 + (3743230505 + (0))) = 87227316231 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1018 : gridKernelSum 4096 1 [1018] ≤ 87203782405 := by
  have hh := gridThree_row_le_padded 1018 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1018 1018 3 ≤ 0 + (84141987004 + (3061795401 + (0))) := by
    exact gridThreePadded_le_step 1018 1018 2 0 (84141987004 + (3061795401 + (0))) gridThree_slice_upper_2031 (gridThreePadded_le_step 1018 1274 1 84141987004 (3061795401 + (0)) gridThree_slice_upper_2032 (gridThreePadded_le_step 1018 1530 0 3061795401 (0) gridThree_slice_upper_2033 (gridThreePadded_le_zero 1018 1786)))
  have hvalues : 0 + (84141987004 + (3061795401 + (0))) = 87203782405 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1019 : gridKernelSum 4096 1 [1019] ≤ 87520024709 := by
  have hh := gridThree_row_le_padded 1019 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1019 1019 3 ≤ 0 + (84799561743 + (2720462966 + (0))) := by
    exact gridThreePadded_le_step 1019 1019 2 0 (84799561743 + (2720462966 + (0))) gridThree_slice_upper_2034 (gridThreePadded_le_step 1019 1275 1 84799561743 (2720462966 + (0)) gridThree_slice_upper_2035 (gridThreePadded_le_step 1019 1531 0 2720462966 (0) gridThree_slice_upper_2036 (gridThreePadded_le_zero 1019 1787)))
  have hvalues : 0 + (84799561743 + (2720462966 + (0))) = 87520024709 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1020 : gridKernelSum 4096 1 [1020] ≤ 87496648042 := by
  have hh := gridThree_row_le_padded 1020 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1020 1020 3 ≤ 0 + (85456813352 + (2039834690 + (0))) := by
    exact gridThreePadded_le_step 1020 1020 2 0 (85456813352 + (2039834690 + (0))) gridThree_slice_upper_2037 (gridThreePadded_le_step 1020 1276 1 85456813352 (2039834690 + (0)) gridThree_slice_upper_2038 (gridThreePadded_le_step 1020 1532 0 2039834690 (0) gridThree_slice_upper_2039 (gridThreePadded_le_zero 1020 1788)))
  have hvalues : 0 + (85456813352 + (2039834690 + (0))) = 87496648042 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1021 : gridKernelSum 4096 1 [1021] ≤ 87812823364 := by
  have hh := gridThree_row_le_padded 1021 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1021 1021 3 ≤ 0 + (86113745258 + (1699078106 + (0))) := by
    exact gridThreePadded_le_step 1021 1021 2 0 (86113745258 + (1699078106 + (0))) gridThree_slice_upper_2040 (gridThreePadded_le_step 1021 1277 1 86113745258 (1699078106 + (0)) gridThree_slice_upper_2041 (gridThreePadded_le_step 1021 1533 0 1699078106 (0) gridThree_slice_upper_2042 (gridThreePadded_le_zero 1021 1789)))
  have hvalues : 0 + (86113745258 + (1699078106 + (0))) = 87812823364 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1022 : gridKernelSum 4096 1 [1022] ≤ 87789604915 := by
  have hh := gridThree_row_le_padded 1022 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1022 1022 3 ≤ 0 + (86770360879 + (1019244036 + (0))) := by
    exact gridThreePadded_le_step 1022 1022 2 0 (86770360879 + (1019244036 + (0))) gridThree_slice_upper_2043 (gridThreePadded_le_step 1022 1278 1 86770360879 (1019244036 + (0)) gridThree_slice_upper_2044 (gridThreePadded_le_step 1022 1534 0 1019244036 (0) gridThree_slice_upper_2045 (gridThreePadded_le_zero 1022 1790)))
  have hvalues : 0 + (86770360879 + (1019244036 + (0))) = 87789604915 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1023 : gridKernelSum 4096 1 [1023] ≤ 88105716061 := by
  have hh := gridThree_row_le_padded 1023 3 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1023 1023 3 ≤ 0 + (87426663619 + (679052442 + (0))) := by
    exact gridThreePadded_le_step 1023 1023 2 0 (87426663619 + (679052442 + (0))) gridThree_slice_upper_2046 (gridThreePadded_le_step 1023 1279 1 87426663619 (679052442 + (0)) gridThree_slice_upper_2047 (gridThreePadded_le_step 1023 1535 0 679052442 (0) gridThree_slice_upper_2048 (gridThreePadded_le_zero 1023 1791)))
  have hvalues : 0 + (87426663619 + (679052442 + (0))) = 88105716061 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1024 : gridKernelSum 4096 1 [1024] ≤ 88082656885 := by
  have hh := gridThree_row_le_padded 1024 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1024 1024 2 ≤ 349239902 + (87733416983 + (0)) := by
    exact gridThreePadded_le_step 1024 1024 1 349239902 (87733416983 + (0)) gridThree_slice_upper_2049 (gridThreePadded_le_step 1024 1280 0 87733416983 (0) gridThree_slice_upper_2050 (gridThreePadded_le_zero 1024 1536))
  have hvalues : 349239902 + (87733416983 + (0)) = 88082656885 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1025 : gridKernelSum 4096 1 [1025] ≤ 88398706640 := by
  have hh := gridThree_row_le_padded 1025 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1025 1025 2 ≤ 1047282627 + (87351424013 + (0)) := by
    exact gridThreePadded_le_step 1025 1025 1 1047282627 (87351424013 + (0)) gridThree_slice_upper_2051 (gridThreePadded_le_step 1025 1281 0 87351424013 (0) gridThree_slice_upper_2052 (gridThreePadded_le_zero 1025 1537))
  have hvalues : 1047282627 + (87351424013 + (0)) = 88398706640 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1026 : gridKernelSum 4096 1 [1026] ≤ 88375807807 := by
  have hh := gridThree_row_le_padded 1026 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1026 1026 2 ≤ 1744745654 + (86631062153 + (0)) := by
    exact gridThreePadded_le_step 1026 1026 1 1744745654 (86631062153 + (0)) gridThree_slice_upper_2053 (gridThreePadded_le_step 1026 1282 0 86631062153 (0) gridThree_slice_upper_2054 (gridThreePadded_le_zero 1026 1538))
  have hvalues : 1744745654 + (86631062153 + (0)) = 88375807807 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1027 : gridKernelSum 4096 1 [1027] ≤ 88691798964 := by
  have hh := gridThree_row_le_padded 1027 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1027 1027 2 ≤ 2441632670 + (86250166294 + (0)) := by
    exact gridThreePadded_le_step 1027 1027 1 2441632670 (86250166294 + (0)) gridThree_slice_upper_2055 (gridThreePadded_le_step 1027 1283 0 86250166294 (0) gridThree_slice_upper_2056 (gridThreePadded_le_zero 1027 1539))
  have hvalues : 2441632670 + (86250166294 + (0)) = 88691798964 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1028 : gridKernelSum 4096 1 [1028] ≤ 88669061526 := by
  have hh := gridThree_row_le_padded 1028 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1028 1028 2 ≤ 3137947345 + (85531114181 + (0)) := by
    exact gridThreePadded_le_step 1028 1028 1 3137947345 (85531114181 + (0)) gridThree_slice_upper_2057 (gridThreePadded_le_step 1028 1284 0 85531114181 (0) gridThree_slice_upper_2058 (gridThreePadded_le_zero 1028 1540))
  have hvalues : 3137947345 + (85531114181 + (0)) = 88669061526 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1029 : gridKernelSum 4096 1 [1029] ≤ 88984996852 := by
  have hh := gridThree_row_le_padded 1029 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1029 1029 2 ≤ 3833693344 + (85151303508 + (0)) := by
    exact gridThreePadded_le_step 1029 1029 1 3833693344 (85151303508 + (0)) gridThree_slice_upper_2059 (gridThreePadded_le_step 1029 1285 0 85151303508 (0) gridThree_slice_upper_2060 (gridThreePadded_le_zero 1029 1541))
  have hvalues : 3833693344 + (85151303508 + (0)) = 88984996852 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1030 : gridKernelSum 4096 1 [1030] ≤ 88962421874 := by
  have hh := gridThree_row_le_padded 1030 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1030 1030 2 ≤ 4528874322 + (84433547552 + (0)) := by
    exact gridThreePadded_le_step 1030 1030 1 4528874322 (84433547552 + (0)) gridThree_slice_upper_2061 (gridThreePadded_le_step 1030 1286 0 84433547552 (0) gridThree_slice_upper_2062 (gridThreePadded_le_zero 1030 1542))
  have hvalues : 4528874322 + (84433547552 + (0)) = 88962421874 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1031 : gridKernelSum 4096 1 [1031] ≤ 89278304139 := by
  have hh := gridThree_row_le_padded 1031 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1031 1031 2 ≤ 5223493920 + (84054810219 + (0)) := by
    exact gridThreePadded_le_step 1031 1031 1 5223493920 (84054810219 + (0)) gridThree_slice_upper_2063 (gridThreePadded_le_step 1031 1287 0 84054810219 (0) gridThree_slice_upper_2064 (gridThreePadded_le_zero 1031 1543))
  have hvalues : 5223493920 + (84054810219 + (0)) = 89278304139 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1032 : gridKernelSum 4096 1 [1032] ≤ 89255892661 := by
  have hh := gridThree_row_le_padded 1032 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1032 1032 2 ≤ 5917555782 + (83338336879 + (0)) := by
    exact gridThreePadded_le_step 1032 1032 1 5917555782 (83338336879 + (0)) gridThree_slice_upper_2065 (gridThreePadded_le_step 1032 1288 0 83338336879 (0) gridThree_slice_upper_2066 (gridThreePadded_le_zero 1032 1544))
  have hvalues : 5917555782 + (83338336879 + (0)) = 89255892661 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1033 : gridKernelSum 4096 1 [1033] ≤ 89571724623 := by
  have hh := gridThree_row_le_padded 1033 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1033 1033 2 ≤ 6611063532 + (82960661091 + (0)) := by
    exact gridThreePadded_le_step 1033 1033 1 6611063532 (82960661091 + (0)) gridThree_slice_upper_2067 (gridThreePadded_le_step 1033 1289 0 82960661091 (0) gridThree_slice_upper_2068 (gridThreePadded_le_zero 1033 1545))
  have hvalues : 6611063532 + (82960661091 + (0)) = 89571724623 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1034 : gridKernelSum 4096 1 [1034] ≤ 89549477708 := by
  have hh := gridThree_row_le_padded 1034 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1034 1034 2 ≤ 7304020789 + (82245456919 + (0)) := by
    exact gridThreePadded_le_step 1034 1034 1 7304020789 (82245456919 + (0)) gridThree_slice_upper_2069 (gridThreePadded_le_step 1034 1290 0 82245456919 (0) gridThree_slice_upper_2070 (gridThreePadded_le_zero 1034 1546))
  have hvalues : 7304020789 + (82245456919 + (0)) = 89549477708 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1035 : gridKernelSum 4096 1 [1035] ≤ 89865262128 := by
  have hh := gridThree_row_le_padded 1035 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1035 1035 2 ≤ 7996431161 + (81868830967 + (0)) := by
    exact gridThreePadded_le_step 1035 1035 1 7996431161 (81868830967 + (0)) gridThree_slice_upper_2071 (gridThreePadded_le_step 1035 1291 0 81868830967 (0) gridThree_slice_upper_2072 (gridThreePadded_le_zero 1035 1547))
  have hvalues : 7996431161 + (81868830967 + (0)) = 89865262128 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1036 : gridKernelSum 4096 1 [1036] ≤ 89843180852 := by
  have hh := gridThree_row_le_padded 1036 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1036 1036 2 ≤ 8688298257 + (81154882595 + (0)) := by
    exact gridThreePadded_le_step 1036 1036 1 8688298257 (81154882595 + (0)) gridThree_slice_upper_2073 (gridThreePadded_le_step 1036 1292 0 81154882595 (0) gridThree_slice_upper_2074 (gridThreePadded_le_zero 1036 1548))
  have hvalues : 8688298257 + (81154882595 + (0)) = 89843180852 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1037 : gridKernelSum 4096 1 [1037] ≤ 90158920443 := by
  have hh := gridThree_row_le_padded 1037 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1037 1037 2 ≤ 9379625656 + (80779294787 + (0)) := by
    exact gridThreePadded_le_step 1037 1037 1 9379625656 (80779294787 + (0)) gridThree_slice_upper_2075 (gridThreePadded_le_step 1037 1293 0 80779294787 (0) gridThree_slice_upper_2076 (gridThreePadded_le_zero 1037 1549))
  have hvalues : 9379625656 + (80779294787 + (0)) = 90158920443 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1038 : gridKernelSum 4096 1 [1038] ≤ 90137005851 := by
  have hh := gridThree_row_le_padded 1038 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1038 1038 2 ≤ 10070416958 + (80066588893 + (0)) := by
    exact gridThreePadded_le_step 1038 1038 1 10070416958 (80066588893 + (0)) gridThree_slice_upper_2077 (gridThreePadded_le_step 1038 1294 0 80066588893 (0) gridThree_slice_upper_2078 (gridThreePadded_le_zero 1038 1550))
  have hvalues : 10070416958 + (80066588893 + (0)) = 90137005851 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1039 : gridKernelSum 4096 1 [1039] ≤ 90452703371 := by
  have hh := gridThree_row_le_padded 1039 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1039 1039 2 ≤ 10760675728 + (79692027643 + (0)) := by
    exact gridThreePadded_le_step 1039 1039 1 10760675728 (79692027643 + (0)) gridThree_slice_upper_2079 (gridThreePadded_le_step 1039 1295 0 79692027643 (0) gridThree_slice_upper_2080 (gridThreePadded_le_zero 1039 1551))
  have hvalues : 10760675728 + (79692027643 + (0)) = 90452703371 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1040 : gridKernelSum 4096 1 [1040] ≤ 90430956526 := by
  have hh := gridThree_row_le_padded 1040 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1040 1040 2 ≤ 11450405538 + (78980550988 + (0)) := by
    exact gridThreePadded_le_step 1040 1040 1 11450405538 (78980550988 + (0)) gridThree_slice_upper_2081 (gridThreePadded_le_step 1040 1296 0 78980550988 (0) gridThree_slice_upper_2082 (gridThreePadded_le_zero 1040 1552))
  have hvalues : 11450405538 + (78980550988 + (0)) = 90430956526 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1041 : gridKernelSum 4096 1 [1041] ≤ 90746614691 := by
  have hh := gridThree_row_le_padded 1041 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1041 1041 2 ≤ 12139609942 + (78607004749 + (0)) := by
    exact gridThreePadded_le_step 1041 1041 1 12139609942 (78607004749 + (0)) gridThree_slice_upper_2083 (gridThreePadded_le_step 1041 1297 0 78607004749 (0) gridThree_slice_upper_2084 (gridThreePadded_le_zero 1041 1553))
  have hvalues : 12139609942 + (78607004749 + (0)) = 90746614691 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1042 : gridKernelSum 4096 1 [1042] ≤ 90725036646 := by
  have hh := gridThree_row_le_padded 1042 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1042 1042 2 ≤ 12828292493 + (77896744153 + (0)) := by
    exact gridThreePadded_le_step 1042 1042 1 12828292493 (77896744153 + (0)) gridThree_slice_upper_2085 (gridThreePadded_le_step 1042 1298 0 77896744153 (0) gridThree_slice_upper_2086 (gridThreePadded_le_zero 1042 1554))
  have hvalues : 12828292493 + (77896744153 + (0)) = 90725036646 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1043 : gridKernelSum 4096 1 [1043] ≤ 91040658186 := by
  have hh := gridThree_row_le_padded 1043 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1043 1043 2 ≤ 13516456736 + (77524201450 + (0)) := by
    exact gridThreePadded_le_step 1043 1043 1 13516456736 (77524201450 + (0)) gridThree_slice_upper_2087 (gridThreePadded_le_step 1043 1299 0 77524201450 (0) gridThree_slice_upper_2088 (gridThreePadded_le_zero 1043 1555))
  have hvalues : 13516456736 + (77524201450 + (0)) = 91040658186 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1044 : gridKernelSum 4096 1 [1044] ≤ 91019249994 := by
  have hh := gridThree_row_le_padded 1044 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1044 1044 2 ≤ 14204106198 + (76815143796 + (0)) := by
    exact gridThreePadded_le_step 1044 1044 1 14204106198 (76815143796 + (0)) gridThree_slice_upper_2089 (gridThreePadded_le_step 1044 1300 0 76815143796 (0) gridThree_slice_upper_2090 (gridThreePadded_le_zero 1044 1556))
  have hvalues : 14204106198 + (76815143796 + (0)) = 91019249994 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1045 : gridKernelSum 4096 1 [1045] ≤ 91334837617 := by
  have hh := gridThree_row_le_padded 1045 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1045 1045 2 ≤ 14891244410 + (76443593207 + (0)) := by
    exact gridThreePadded_le_step 1045 1045 1 14891244410 (76443593207 + (0)) gridThree_slice_upper_2091 (gridThreePadded_le_step 1045 1301 0 76443593207 (0) gridThree_slice_upper_2092 (gridThreePadded_le_zero 1045 1557))
  have hvalues : 14891244410 + (76443593207 + (0)) = 91334837617 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1046 : gridKernelSum 4096 1 [1046] ≤ 91313600345 := by
  have hh := gridThree_row_le_padded 1046 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1046 1046 2 ≤ 15577874886 + (75735725459 + (0)) := by
    exact gridThreePadded_le_step 1046 1046 1 15577874886 (75735725459 + (0)) gridThree_slice_upper_2093 (gridThreePadded_le_step 1046 1302 0 75735725459 (0) gridThree_slice_upper_2094 (gridThreePadded_le_zero 1046 1558))
  have hvalues : 15577874886 + (75735725459 + (0)) = 91313600345 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1047 : gridKernelSum 4096 1 [1047] ≤ 91629156745 := by
  have hh := gridThree_row_le_padded 1047 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1047 1047 2 ≤ 16264001138 + (75365155607 + (0)) := by
    exact gridThreePadded_le_step 1047 1047 1 16264001138 (75365155607 + (0)) gridThree_slice_upper_2095 (gridThreePadded_le_step 1047 1303 0 75365155607 (0) gridThree_slice_upper_2096 (gridThreePadded_le_zero 1047 1559))
  have hvalues : 16264001138 + (75365155607 + (0)) = 91629156745 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1048 : gridKernelSum 4096 1 [1048] ≤ 91608091445 := by
  have hh := gridThree_row_le_padded 1048 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1048 1048 2 ≤ 16949626666 + (74658464779 + (0)) := by
    exact gridThreePadded_le_step 1048 1048 1 16949626666 (74658464779 + (0)) gridThree_slice_upper_2097 (gridThreePadded_le_step 1048 1304 0 74658464779 (0) gridThree_slice_upper_2098 (gridThreePadded_le_zero 1048 1560))
  have hvalues : 16949626666 + (74658464779 + (0)) = 91608091445 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1049 : gridKernelSum 4096 1 [1049] ≤ 91923619318 := by
  have hh := gridThree_row_le_padded 1049 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1049 1049 2 ≤ 17634754963 + (74288864355 + (0)) := by
    exact gridThreePadded_le_step 1049 1049 1 17634754963 (74288864355 + (0)) gridThree_slice_upper_2099 (gridThreePadded_le_step 1049 1305 0 74288864355 (0) gridThree_slice_upper_2100 (gridThreePadded_le_zero 1049 1561))
  have hvalues : 17634754963 + (74288864355 + (0)) = 91923619318 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1050 : gridKernelSum 4096 1 [1050] ≤ 91902727059 := by
  have hh := gridThree_row_le_padded 1050 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1050 1050 2 ≤ 18319389520 + (73583337539 + (0)) := by
    exact gridThreePadded_le_step 1050 1050 1 18319389520 (73583337539 + (0)) gridThree_slice_upper_2101 (gridThreePadded_le_step 1050 1306 0 73583337539 (0) gridThree_slice_upper_2102 (gridThreePadded_le_zero 1050 1562))
  have hvalues : 18319389520 + (73583337539 + (0)) = 91902727059 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1051 : gridKernelSum 4096 1 [1051] ≤ 92218229110 := by
  have hh := gridThree_row_le_padded 1051 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1051 1051 2 ≤ 19003533804 + (73214695306 + (0)) := by
    exact gridThreePadded_le_step 1051 1051 1 19003533804 (73214695306 + (0)) gridThree_slice_upper_2103 (gridThreePadded_le_step 1051 1307 0 73214695306 (0) gridThree_slice_upper_2104 (gridThreePadded_le_zero 1051 1563))
  have hvalues : 19003533804 + (73214695306 + (0)) = 92218229110 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1052 : gridKernelSum 4096 1 [1052] ≤ 92197510924 := by
  have hh := gridThree_row_le_padded 1052 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1052 1052 2 ≤ 19687191297 + (72510319627 + (0)) := by
    exact gridThreePadded_le_step 1052 1052 1 19687191297 (72510319627 + (0)) gridThree_slice_upper_2105 (gridThreePadded_le_step 1052 1308 0 72510319627 (0) gridThree_slice_upper_2106 (gridThreePadded_le_zero 1052 1564))
  have hvalues : 19687191297 + (72510319627 + (0)) = 92197510924 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1053 : gridKernelSum 4096 1 [1053] ≤ 92512989847 := by
  have hh := gridThree_row_le_padded 1053 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1053 1053 2 ≤ 20370365452 + (72142624395 + (0)) := by
    exact gridThreePadded_le_step 1053 1053 1 20370365452 (72142624395 + (0)) gridThree_slice_upper_2107 (gridThreePadded_le_step 1053 1309 0 72142624395 (0) gridThree_slice_upper_2108 (gridThreePadded_le_zero 1053 1565))
  have hvalues : 20370365452 + (72142624395 + (0)) = 92512989847 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1054 : gridKernelSum 4096 1 [1054] ≤ 92492446811 := by
  have hh := gridThree_row_le_padded 1054 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1054 1054 2 ≤ 21053059736 + (71439387075 + (0)) := by
    exact gridThreePadded_le_step 1054 1054 1 21053059736 (71439387075 + (0)) gridThree_slice_upper_2109 (gridThreePadded_le_step 1054 1310 0 71439387075 (0) gridThree_slice_upper_2110 (gridThreePadded_le_zero 1054 1566))
  have hvalues : 21053059736 + (71439387075 + (0)) = 92492446811 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1055 : gridKernelSum 4096 1 [1055] ≤ 92807905271 := by
  have hh := gridThree_row_le_padded 1055 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1055 1055 2 ≤ 21735277581 + (71072627690 + (0)) := by
    exact gridThreePadded_le_step 1055 1055 1 21735277581 (71072627690 + (0)) gridThree_slice_upper_2111 (gridThreePadded_le_step 1055 1311 0 71072627690 (0) gridThree_slice_upper_2112 (gridThreePadded_le_zero 1055 1567))
  have hvalues : 21735277581 + (71072627690 + (0)) = 92807905271 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1056 : gridKernelSum 4096 1 [1056] ≤ 92787538425 := by
  have hh := gridThree_row_le_padded 1056 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1056 1056 2 ≤ 22417022442 + (70370515983 + (0)) := by
    exact gridThreePadded_le_step 1056 1056 1 22417022442 (70370515983 + (0)) gridThree_slice_upper_2113 (gridThreePadded_le_step 1056 1312 0 70370515983 (0) gridThree_slice_upper_2114 (gridThreePadded_le_zero 1056 1568))
  have hvalues : 22417022442 + (70370515983 + (0)) = 92787538425 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1057 : gridKernelSum 4096 1 [1057] ≤ 93102979088 := by
  have hh := gridThree_row_le_padded 1057 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1057 1057 2 ≤ 23098297739 + (70004681349 + (0)) := by
    exact gridThreePadded_le_step 1057 1057 1 23098297739 (70004681349 + (0)) gridThree_slice_upper_2115 (gridThreePadded_le_step 1057 1313 0 70004681349 (0) gridThree_slice_upper_2116 (gridThreePadded_le_zero 1057 1569))
  have hvalues : 23098297739 + (70004681349 + (0)) = 93102979088 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1058 : gridKernelSum 4096 1 [1058] ≤ 93082789525 := by
  have hh := gridThree_row_le_padded 1058 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1058 1058 2 ≤ 23779106910 + (69303682615 + (0)) := by
    exact gridThreePadded_le_step 1058 1058 1 23779106910 (69303682615 + (0)) gridThree_slice_upper_2117 (gridThreePadded_le_step 1058 1314 0 69303682615 (0) gridThree_slice_upper_2118 (gridThreePadded_le_zero 1058 1570))
  have hvalues : 23779106910 + (69303682615 + (0)) = 93082789525 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1059 : gridKernelSum 4096 1 [1059] ≤ 93398215041 := by
  have hh := gridThree_row_le_padded 1059 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1059 1059 2 ≤ 24459453348 + (68938761693 + (0)) := by
    exact gridThreePadded_le_step 1059 1059 1 24459453348 (68938761693 + (0)) gridThree_slice_upper_2119 (gridThreePadded_le_step 1059 1315 0 68938761693 (0) gridThree_slice_upper_2120 (gridThreePadded_le_zero 1059 1571))
  have hvalues : 24459453348 + (68938761693 + (0)) = 93398215041 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1060 : gridKernelSum 4096 1 [1060] ≤ 93378203790 := by
  have hh := gridThree_row_le_padded 1060 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1060 1060 2 ≤ 25139340493 + (68238863297 + (0)) := by
    exact gridThreePadded_le_step 1060 1060 1 25139340493 (68238863297 + (0)) gridThree_slice_upper_2121 (gridThreePadded_le_step 1060 1316 0 68238863297 (0) gridThree_slice_upper_2122 (gridThreePadded_le_zero 1060 1572))
  have hvalues : 25139340493 + (68238863297 + (0)) = 93378203790 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1061 : gridKernelSum 4096 1 [1061] ≤ 93693616858 := by
  have hh := gridThree_row_le_padded 1061 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1061 1061 2 ≤ 25818771740 + (67874845118 + (0)) := by
    exact gridThreePadded_le_step 1061 1061 1 25818771740 (67874845118 + (0)) gridThree_slice_upper_2123 (gridThreePadded_le_step 1061 1317 0 67874845118 (0) gridThree_slice_upper_2124 (gridThreePadded_le_zero 1061 1573))
  have hvalues : 25818771740 + (67874845118 + (0)) = 93693616858 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1062 : gridKernelSum 4096 1 [1062] ≤ 93673784983 := by
  have hh := gridThree_row_le_padded 1062 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1062 1062 2 ≤ 26497750479 + (67176034504 + (0)) := by
    exact gridThreePadded_le_step 1062 1062 1 26497750479 (67176034504 + (0)) gridThree_slice_upper_2125 (gridThreePadded_le_step 1062 1318 0 67176034504 (0) gridThree_slice_upper_2126 (gridThreePadded_le_zero 1062 1574))
  have hvalues : 26497750479 + (67176034504 + (0)) = 93673784983 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1063 : gridKernelSum 4096 1 [1063] ≤ 93989188230 := by
  have hh := gridThree_row_le_padded 1063 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1063 1063 2 ≤ 27176280102 + (66812908128 + (0)) := by
    exact gridThreePadded_le_step 1063 1063 1 27176280102 (66812908128 + (0)) gridThree_slice_upper_2127 (gridThreePadded_le_step 1063 1319 0 66812908128 (0) gridThree_slice_upper_2128 (gridThreePadded_le_zero 1063 1575))
  have hvalues : 27176280102 + (66812908128 + (0)) = 93989188230 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1064 : gridKernelSum 4096 1 [1064] ≤ 93969536800 := by
  have hh := gridThree_row_le_padded 1064 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1064 1064 2 ≤ 27854363990 + (66115172810 + (0)) := by
    exact gridThreePadded_le_step 1064 1064 1 27854363990 (66115172810 + (0)) gridThree_slice_upper_2129 (gridThreePadded_le_step 1064 1320 0 66115172810 (0) gridThree_slice_upper_2130 (gridThreePadded_le_zero 1064 1576))
  have hvalues : 27854363990 + (66115172810 + (0)) = 93969536800 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1065 : gridKernelSum 4096 1 [1065] ≤ 94284932869 := by
  have hh := gridThree_row_le_padded 1065 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1065 1065 2 ≤ 28532005523 + (65752927346 + (0)) := by
    exact gridThreePadded_le_step 1065 1065 1 28532005523 (65752927346 + (0)) gridThree_slice_upper_2131 (gridThreePadded_le_step 1065 1321 0 65752927346 (0) gridThree_slice_upper_2132 (gridThreePadded_le_zero 1065 1577))
  have hvalues : 28532005523 + (65752927346 + (0)) = 94284932869 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1066 : gridKernelSum 4096 1 [1066] ≤ 94265462952 := by
  have hh := gridThree_row_le_padded 1066 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1066 1066 2 ≤ 29209208065 + (65056254887 + (0)) := by
    exact gridThreePadded_le_step 1066 1066 1 29209208065 (65056254887 + (0)) gridThree_slice_upper_2133 (gridThreePadded_le_step 1066 1322 0 65056254887 (0) gridThree_slice_upper_2134 (gridThreePadded_le_zero 1066 1578))
  have hvalues : 29209208065 + (65056254887 + (0)) = 94265462952 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1067 : gridKernelSum 4096 1 [1067] ≤ 94580854484 := by
  have hh := gridThree_row_le_padded 1067 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1067 1067 2 ≤ 29885974980 + (64694879504 + (0)) := by
    exact gridThreePadded_le_step 1067 1067 1 29885974980 (64694879504 + (0)) gridThree_slice_upper_2135 (gridThreePadded_le_step 1067 1323 0 64694879504 (0) gridThree_slice_upper_2136 (gridThreePadded_le_zero 1067 1579))
  have hvalues : 29885974980 + (64694879504 + (0)) = 94580854484 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1068 : gridKernelSum 4096 1 [1068] ≤ 94561567134 := by
  have hh := gridThree_row_le_padded 1068 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1068 1068 2 ≤ 30562309622 + (63999257512 + (0)) := by
    exact gridThreePadded_le_step 1068 1068 1 30562309622 (63999257512 + (0)) gridThree_slice_upper_2137 (gridThreePadded_le_step 1068 1324 0 63999257512 (0) gridThree_slice_upper_2138 (gridThreePadded_le_zero 1068 1580))
  have hvalues : 30562309622 + (63999257512 + (0)) = 94561567134 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1069 : gridKernelSum 4096 1 [1069] ≤ 94876956770 := by
  have hh := gridThree_row_le_padded 1069 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1069 1069 2 ≤ 31238215334 + (63638741436 + (0)) := by
    exact gridThreePadded_le_step 1069 1069 1 31238215334 (63638741436 + (0)) gridThree_slice_upper_2139 (gridThreePadded_le_step 1069 1325 0 63638741436 (0) gridThree_slice_upper_2140 (gridThreePadded_le_zero 1069 1581))
  have hvalues : 31238215334 + (63638741436 + (0)) = 94876956770 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1070 : gridKernelSum 4096 1 [1070] ≤ 94857853041 := by
  have hh := gridThree_row_le_padded 1070 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1070 1070 2 ≤ 31913695471 + (62944157570 + (0)) := by
    exact gridThreePadded_le_step 1070 1070 1 31913695471 (62944157570 + (0)) gridThree_slice_upper_2141 (gridThreePadded_le_step 1070 1326 0 62944157570 (0) gridThree_slice_upper_2142 (gridThreePadded_le_zero 1070 1582))
  have hvalues : 31913695471 + (62944157570 + (0)) = 94857853041 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1071 : gridKernelSum 4096 1 [1071] ≤ 95173243427 := by
  have hh := gridThree_row_le_padded 1071 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1071 1071 2 ≤ 32588753361 + (62584490066 + (0)) := by
    exact gridThreePadded_le_step 1071 1071 1 32588753361 (62584490066 + (0)) gridThree_slice_upper_2143 (gridThreePadded_le_step 1071 1327 0 62584490066 (0) gridThree_slice_upper_2144 (gridThreePadded_le_zero 1071 1583))
  have hvalues : 32588753361 + (62584490066 + (0)) = 95173243427 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1072 : gridKernelSum 4096 1 [1072] ≤ 95154324391 := by
  have hh := gridThree_row_le_padded 1072 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1072 1072 2 ≤ 33263392329 + (61890932062 + (0)) := by
    exact gridThreePadded_le_step 1072 1072 1 33263392329 (61890932062 + (0)) gridThree_slice_upper_2145 (gridThreePadded_le_step 1072 1328 0 61890932062 (0) gridThree_slice_upper_2146 (gridThreePadded_le_zero 1072 1584))
  have hvalues : 33263392329 + (61890932062 + (0)) = 95154324391 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1073 : gridKernelSum 4096 1 [1073] ≤ 95469718113 := by
  have hh := gridThree_row_le_padded 1073 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1073 1073 2 ≤ 33937615690 + (61532102423 + (0)) := by
    exact gridThreePadded_le_step 1073 1073 1 33937615690 (61532102423 + (0)) gridThree_slice_upper_2147 (gridThreePadded_le_step 1073 1329 0 61532102423 (0) gridThree_slice_upper_2148 (gridThreePadded_le_zero 1073 1585))
  have hvalues : 33937615690 + (61532102423 + (0)) = 95469718113 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1074 : gridKernelSum 4096 1 [1074] ≤ 95450984827 := by
  have hh := gridThree_row_le_padded 1074 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1074 1074 2 ≤ 34611426773 + (60839558054 + (0)) := by
    exact gridThreePadded_le_step 1074 1074 1 34611426773 (60839558054 + (0)) gridThree_slice_upper_2149 (gridThreePadded_le_step 1074 1330 0 60839558054 (0) gridThree_slice_upper_2150 (gridThreePadded_le_zero 1074 1586))
  have hvalues : 34611426773 + (60839558054 + (0)) = 95450984827 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1075 : gridKernelSum 4096 1 [1075] ≤ 95766384536 := by
  have hh := gridThree_row_le_padded 1075 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1075 1075 2 ≤ 35284828896 + (60481555640 + (0)) := by
    exact gridThreePadded_le_step 1075 1075 1 35284828896 (60481555640 + (0)) gridThree_slice_upper_2151 (gridThreePadded_le_step 1075 1331 0 60481555640 (0) gridThree_slice_upper_2152 (gridThreePadded_le_zero 1075 1587))
  have hvalues : 35284828896 + (60481555640 + (0)) = 95766384536 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1076 : gridKernelSum 4096 1 [1076] ≤ 95747838076 := by
  have hh := gridThree_row_le_padded 1076 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1076 1076 2 ≤ 35957825334 + (59790012742 + (0)) := by
    exact gridThreePadded_le_step 1076 1076 1 35957825334 (59790012742 + (0)) gridThree_slice_upper_2153 (gridThreePadded_le_step 1076 1332 0 59790012742 (0) gridThree_slice_upper_2154 (gridThreePadded_le_zero 1076 1588))
  have hvalues : 35957825334 + (59790012742 + (0)) = 95747838076 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1077 : gridKernelSum 4096 1 [1077] ≤ 96063246372 := by
  have hh := gridThree_row_le_padded 1077 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1077 1077 2 ≤ 36630419408 + (59432826964 + (0)) := by
    exact gridThreePadded_le_step 1077 1077 1 36630419408 (59432826964 + (0)) gridThree_slice_upper_2155 (gridThreePadded_le_step 1077 1333 0 59432826964 (0) gridThree_slice_upper_2156 (gridThreePadded_le_zero 1077 1589))
  have hvalues : 36630419408 + (59432826964 + (0)) = 96063246372 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1078 : gridKernelSum 4096 1 [1078] ≤ 96044887800 := by
  have hh := gridThree_row_le_padded 1078 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1078 1078 2 ≤ 37302614391 + (58742273409 + (0)) := by
    exact gridThreePadded_le_step 1078 1078 1 37302614391 (58742273409 + (0)) gridThree_slice_upper_2157 (gridThreePadded_le_step 1078 1334 0 58742273409 (0) gridThree_slice_upper_2158 (gridThreePadded_le_zero 1078 1590))
  have hvalues : 37302614391 + (58742273409 + (0)) = 96044887800 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1079 : gridKernelSum 4096 1 [1079] ≤ 96360307281 := by
  have hh := gridThree_row_le_padded 1079 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1079 1079 2 ≤ 37974413584 + (58385893697 + (0)) := by
    exact gridThreePadded_le_step 1079 1079 1 37974413584 (58385893697 + (0)) gridThree_slice_upper_2159 (gridThreePadded_le_step 1079 1335 0 58385893697 (0) gridThree_slice_upper_2160 (gridThreePadded_le_zero 1079 1591))
  have hvalues : 37974413584 + (58385893697 + (0)) = 96360307281 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1080 : gridKernelSum 4096 1 [1080] ≤ 96342137676 := by
  have hh := gridThree_row_le_padded 1080 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1080 1080 2 ≤ 38645820255 + (57696317421 + (0)) := by
    exact gridThreePadded_le_step 1080 1080 1 38645820255 (57696317421 + (0)) gridThree_slice_upper_2161 (gridThreePadded_le_step 1080 1336 0 57696317421 (0) gridThree_slice_upper_2162 (gridThreePadded_le_zero 1080 1592))
  have hvalues : 38645820255 + (57696317421 + (0)) = 96342137676 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1081 : gridKernelSum 4096 1 [1081] ≤ 96657570951 := by
  have hh := gridThree_row_le_padded 1081 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1081 1081 2 ≤ 39316837675 + (57340733276 + (0)) := by
    exact gridThreePadded_le_step 1081 1081 1 39316837675 (57340733276 + (0)) gridThree_slice_upper_2163 (gridThreePadded_le_step 1081 1337 0 57340733276 (0) gridThree_slice_upper_2164 (gridThreePadded_le_zero 1081 1593))
  have hvalues : 39316837675 + (57340733276 + (0)) = 96657570951 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1082 : gridKernelSum 4096 1 [1082] ≤ 96639591377 := by
  have hh := gridThree_row_le_padded 1082 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1082 1082 2 ≤ 39987469124 + (56652122253 + (0)) := by
    exact gridThreePadded_le_step 1082 1082 1 39987469124 (56652122253 + (0)) gridThree_slice_upper_2165 (gridThreePadded_le_step 1082 1338 0 56652122253 (0) gridThree_slice_upper_2166 (gridThreePadded_le_zero 1082 1594))
  have hvalues : 39987469124 + (56652122253 + (0)) = 96639591377 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1083 : gridKernelSum 4096 1 [1083] ≤ 96955041052 := by
  have hh := gridThree_row_le_padded 1083 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1083 1083 2 ≤ 40657717845 + (56297323207 + (0)) := by
    exact gridThreePadded_le_step 1083 1083 1 40657717845 (56297323207 + (0)) gridThree_slice_upper_2167 (gridThreePadded_le_step 1083 1339 0 56297323207 (0) gridThree_slice_upper_2168 (gridThreePadded_le_zero 1083 1595))
  have hvalues : 40657717845 + (56297323207 + (0)) = 96955041052 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1084 : gridKernelSum 4096 1 [1084] ≤ 96937252559 := by
  have hh := gridThree_row_le_padded 1084 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1084 1084 2 ≤ 41327587089 + (55609665470 + (0)) := by
    exact gridThreePadded_le_step 1084 1084 1 41327587089 (55609665470 + (0)) gridThree_slice_upper_2169 (gridThreePadded_le_step 1084 1340 0 55609665470 (0) gridThree_slice_upper_2170 (gridThreePadded_le_zero 1084 1596))
  have hvalues : 41327587089 + (55609665470 + (0)) = 96937252559 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1085 : gridKernelSum 4096 1 [1085] ≤ 97252721214 := by
  have hh := gridThree_row_le_padded 1085 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1085 1085 2 ≤ 41997080125 + (55255641089 + (0)) := by
    exact gridThreePadded_le_step 1085 1085 1 41997080125 (55255641089 + (0)) gridThree_slice_upper_2171 (gridThreePadded_le_step 1085 1341 0 55255641089 (0) gridThree_slice_upper_2172 (gridThreePadded_le_zero 1085 1597))
  have hvalues : 41997080125 + (55255641089 + (0)) = 97252721214 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1086 : gridKernelSum 4096 1 [1086] ≤ 97235124899 := by
  have hh := gridThree_row_le_padded 1086 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1086 1086 2 ≤ 42666200190 + (54568924709 + (0)) := by
    exact gridThreePadded_le_step 1086 1086 1 42666200190 (54568924709 + (0)) gridThree_slice_upper_2173 (gridThreePadded_le_step 1086 1342 0 54568924709 (0) gridThree_slice_upper_2174 (gridThreePadded_le_zero 1086 1598))
  have hvalues : 42666200190 + (54568924709 + (0)) = 97235124899 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1087 : gridKernelSum 4096 1 [1087] ≤ 97550615149 := by
  have hh := gridThree_row_le_padded 1087 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1087 1087 2 ≤ 43334950521 + (54215664628 + (0)) := by
    exact gridThreePadded_le_step 1087 1087 1 43334950521 (54215664628 + (0)) gridThree_slice_upper_2175 (gridThreePadded_le_step 1087 1343 0 54215664628 (0) gridThree_slice_upper_2176 (gridThreePadded_le_zero 1087 1599))
  have hvalues : 43334950521 + (54215664628 + (0)) = 97550615149 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1088 : gridKernelSum 4096 1 [1088] ≤ 97533212068 := by
  have hh := gridThree_row_le_padded 1088 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1088 1088 2 ≤ 44003334344 + (53529877724 + (0)) := by
    exact gridThreePadded_le_step 1088 1088 1 44003334344 (53529877724 + (0)) gridThree_slice_upper_2177 (gridThreePadded_le_step 1088 1344 0 53529877724 (0) gridThree_slice_upper_2178 (gridThreePadded_le_zero 1088 1600))
  have hvalues : 44003334344 + (53529877724 + (0)) = 97533212068 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1089 : gridKernelSum 4096 1 [1089] ≤ 97848726459 := by
  have hh := gridThree_row_le_padded 1089 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1089 1089 2 ≤ 44671354879 + (53177371580 + (0)) := by
    exact gridThreePadded_le_step 1089 1089 1 44671354879 (53177371580 + (0)) gridThree_slice_upper_2179 (gridThreePadded_le_step 1089 1345 0 53177371580 (0) gridThree_slice_upper_2180 (gridThreePadded_le_zero 1089 1601))
  have hvalues : 44671354879 + (53177371580 + (0)) = 97848726459 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1090 : gridKernelSum 4096 1 [1090] ≤ 97831517699 := by
  have hh := gridThree_row_le_padded 1090 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1090 1090 2 ≤ 45339015361 + (52492502338 + (0)) := by
    exact gridThreePadded_le_step 1090 1090 1 45339015361 (52492502338 + (0)) gridThree_slice_upper_2181 (gridThreePadded_le_step 1090 1346 0 52492502338 (0) gridThree_slice_upper_2182 (gridThreePadded_le_zero 1090 1602))
  have hvalues : 45339015361 + (52492502338 + (0)) = 97831517699 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1091 : gridKernelSum 4096 1 [1091] ≤ 98147058840 := by
  have hh := gridThree_row_le_padded 1091 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1091 1091 2 ≤ 46006319003 + (52140739837 + (0)) := by
    exact gridThreePadded_le_step 1091 1091 1 46006319003 (52140739837 + (0)) gridThree_slice_upper_2183 (gridThreePadded_le_step 1091 1347 0 52140739837 (0) gridThree_slice_upper_2184 (gridThreePadded_le_zero 1091 1603))
  have hvalues : 46006319003 + (52140739837 + (0)) = 98147058840 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1092 : gridKernelSum 4096 1 [1092] ≤ 98130045471 := by
  have hh := gridThree_row_le_padded 1092 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1092 1092 2 ≤ 46673269004 + (51456776467 + (0)) := by
    exact gridThreePadded_le_step 1092 1092 1 46673269004 (51456776467 + (0)) gridThree_slice_upper_2185 (gridThreePadded_le_step 1092 1348 0 51456776467 (0) gridThree_slice_upper_2186 (gridThreePadded_le_zero 1092 1604))
  have hvalues : 46673269004 + (51456776467 + (0)) = 98130045471 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1093 : gridKernelSum 4096 1 [1093] ≤ 98445615922 := by
  have hh := gridThree_row_le_padded 1093 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1093 1093 2 ≤ 47339868587 + (51105747335 + (0)) := by
    exact gridThreePadded_le_step 1093 1093 1 47339868587 (51105747335 + (0)) gridThree_slice_upper_2187 (gridThreePadded_le_step 1093 1349 0 51105747335 (0) gridThree_slice_upper_2188 (gridThreePadded_le_zero 1093 1605))
  have hvalues : 47339868587 + (51105747335 + (0)) = 98445615922 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1094 : gridKernelSum 4096 1 [1094] ≤ 98428799025 := by
  have hh := gridThree_row_le_padded 1094 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1094 1094 2 ≤ 48006120937 + (50422678088 + (0)) := by
    exact gridThreePadded_le_step 1094 1094 1 48006120937 (50422678088 + (0)) gridThree_slice_upper_2189 (gridThreePadded_le_step 1094 1350 0 50422678088 (0) gridThree_slice_upper_2190 (gridThreePadded_le_zero 1094 1606))
  have hvalues : 48006120937 + (50422678088 + (0)) = 98428799025 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1095 : gridKernelSum 4096 1 [1095] ≤ 98744401370 := by
  have hh := gridThree_row_le_padded 1095 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1095 1095 2 ≤ 48672029244 + (50072372126 + (0)) := by
    exact gridThreePadded_le_step 1095 1095 1 48672029244 (50072372126 + (0)) gridThree_slice_upper_2191 (gridThreePadded_le_step 1095 1351 0 50072372126 (0) gridThree_slice_upper_2192 (gridThreePadded_le_zero 1095 1607))
  have hvalues : 48672029244 + (50072372126 + (0)) = 98744401370 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1096 : gridKernelSum 4096 1 [1096] ≤ 98727782026 := by
  have hh := gridThree_row_le_padded 1096 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1096 1096 2 ≤ 49337596707 + (49390185319 + (0)) := by
    exact gridThreePadded_le_step 1096 1096 1 49337596707 (49390185319 + (0)) gridThree_slice_upper_2193 (gridThreePadded_le_step 1096 1352 0 49390185319 (0) gridThree_slice_upper_2194 (gridThreePadded_le_zero 1096 1608))
  have hvalues : 49337596707 + (49390185319 + (0)) = 98727782026 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1097 : gridKernelSum 4096 1 [1097] ≤ 99043418792 := by
  have hh := gridThree_row_le_padded 1097 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1097 1097 2 ≤ 50002826500 + (49040592292 + (0)) := by
    exact gridThreePadded_le_step 1097 1097 1 50002826500 (49040592292 + (0)) gridThree_slice_upper_2195 (gridThreePadded_le_step 1097 1353 0 49040592292 (0) gridThree_slice_upper_2196 (gridThreePadded_le_zero 1097 1609))
  have hvalues : 50002826500 + (49040592292 + (0)) = 99043418792 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1098 : gridKernelSum 4096 1 [1098] ≤ 99026998094 := by
  have hh := gridThree_row_le_padded 1098 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1098 1098 2 ≤ 50667721821 + (48359276273 + (0)) := by
    exact gridThreePadded_le_step 1098 1098 1 50667721821 (48359276273 + (0)) gridThree_slice_upper_2197 (gridThreePadded_le_step 1098 1354 0 48359276273 (0) gridThree_slice_upper_2198 (gridThreePadded_le_zero 1098 1610))
  have hvalues : 50667721821 + (48359276273 + (0)) = 99026998094 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1099 : gridKernelSum 4096 1 [1099] ≤ 99342671887 := by
  have hh := gridThree_row_le_padded 1099 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1099 1099 2 ≤ 51332285827 + (48010386060 + (0)) := by
    exact gridThreePadded_le_step 1099 1099 1 51332285827 (48010386060 + (0)) gridThree_slice_upper_2199 (gridThreePadded_le_step 1099 1355 0 48010386060 (0) gridThree_slice_upper_2200 (gridThreePadded_le_zero 1099 1611))
  have hvalues : 51332285827 + (48010386060 + (0)) = 99342671887 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1100 : gridKernelSum 4096 1 [1100] ≤ 99326450895 := by
  have hh := gridThree_row_le_padded 1100 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1100 1100 2 ≤ 51996521689 + (47329929206 + (0)) := by
    exact gridThreePadded_le_step 1100 1100 1 51996521689 (47329929206 + (0)) gridThree_slice_upper_2201 (gridThreePadded_le_step 1100 1356 0 47329929206 (0) gridThree_slice_upper_2202 (gridThreePadded_le_zero 1100 1612))
  have hvalues : 51996521689 + (47329929206 + (0)) = 99326450895 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1101 : gridKernelSum 4096 1 [1101] ≤ 99642164267 := by
  have hh := gridThree_row_le_padded 1101 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1101 1101 2 ≤ 52660432570 + (46981731697 + (0)) := by
    exact gridThreePadded_le_step 1101 1101 1 52660432570 (46981731697 + (0)) gridThree_slice_upper_2203 (gridThreePadded_le_step 1101 1357 0 46981731697 (0) gridThree_slice_upper_2204 (gridThreePadded_le_zero 1101 1613))
  have hvalues : 52660432570 + (46981731697 + (0)) = 99642164267 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1102 : gridKernelSum 4096 1 [1102] ≤ 99626144065 := by
  have hh := gridThree_row_le_padded 1102 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1102 1102 2 ≤ 53324021622 + (46302122443 + (0)) := by
    exact gridThreePadded_le_step 1102 1102 1 53324021622 (46302122443 + (0)) gridThree_slice_upper_2205 (gridThreePadded_le_step 1102 1358 0 46302122443 (0) gridThree_slice_upper_2206 (gridThreePadded_le_zero 1102 1614))
  have hvalues : 53324021622 + (46302122443 + (0)) = 99626144065 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1103 : gridKernelSum 4096 1 [1103] ≤ 99941899565 := by
  have hh := gridThree_row_le_padded 1103 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1103 1103 2 ≤ 53987292020 + (45954607545 + (0)) := by
    exact gridThreePadded_le_step 1103 1103 1 53987292020 (45954607545 + (0)) gridThree_slice_upper_2207 (gridThreePadded_le_step 1103 1359 0 45954607545 (0) gridThree_slice_upper_2208 (gridThreePadded_le_zero 1103 1615))
  have hvalues : 53987292020 + (45954607545 + (0)) = 99941899565 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1104 : gridKernelSum 4096 1 [1104] ≤ 99926081261 := by
  have hh := gridThree_row_le_padded 1104 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1104 1104 2 ≤ 54650246891 + (45275834370 + (0)) := by
    exact gridThreePadded_le_step 1104 1104 1 54650246891 (45275834370 + (0)) gridThree_slice_upper_2209 (gridThreePadded_le_step 1104 1360 0 45275834370 (0) gridThree_slice_upper_2210 (gridThreePadded_le_zero 1104 1616))
  have hvalues : 54650246891 + (45275834370 + (0)) = 99926081261 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1105 : gridKernelSum 4096 1 [1105] ≤ 100241881433 := by
  have hh := gridThree_row_le_padded 1105 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1105 1105 2 ≤ 55312889393 + (44928992040 + (0)) := by
    exact gridThreePadded_le_step 1105 1105 1 55312889393 (44928992040 + (0)) gridThree_slice_upper_2211 (gridThreePadded_le_step 1105 1361 0 44928992040 (0) gridThree_slice_upper_2212 (gridThreePadded_le_zero 1105 1617))
  have hvalues : 55312889393 + (44928992040 + (0)) = 100241881433 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1106 : gridKernelSum 4096 1 [1106] ≤ 100226266094 := by
  have hh := gridThree_row_le_padded 1106 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1106 1106 2 ≤ 55975222650 + (44251043444 + (0)) := by
    exact gridThreePadded_le_step 1106 1106 1 55975222650 (44251043444 + (0)) gridThree_slice_upper_2213 (gridThreePadded_le_step 1106 1362 0 44251043444 (0) gridThree_slice_upper_2214 (gridThreePadded_le_zero 1106 1618))
  have hvalues : 55975222650 + (44251043444 + (0)) = 100226266094 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1107 : gridKernelSum 4096 1 [1107] ≤ 100542113499 := by
  have hh := gridThree_row_le_padded 1107 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1107 1107 2 ≤ 56637249819 + (43904863680 + (0)) := by
    exact gridThreePadded_le_step 1107 1107 1 56637249819 (43904863680 + (0)) gridThree_slice_upper_2215 (gridThreePadded_le_step 1107 1363 0 43904863680 (0) gridThree_slice_upper_2216 (gridThreePadded_le_zero 1107 1619))
  have hvalues : 56637249819 + (43904863680 + (0)) = 100542113499 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1108 : gridKernelSum 4096 1 [1108] ≤ 100526702246 := by
  have hh := gridThree_row_le_padded 1108 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1108 1108 2 ≤ 57298974020 + (43227728226 + (0)) := by
    exact gridThreePadded_le_step 1108 1108 1 57298974020 (43227728226 + (0)) gridThree_slice_upper_2217 (gridThreePadded_le_step 1108 1364 0 43227728226 (0) gridThree_slice_upper_2218 (gridThreePadded_le_zero 1108 1620))
  have hvalues : 57298974020 + (43227728226 + (0)) = 100526702246 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1109 : gridKernelSum 4096 1 [1109] ≤ 100842599407 := by
  have hh := gridThree_row_le_padded 1109 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1109 1109 2 ≤ 57960398373 + (42882201034 + (0)) := by
    exact gridThreePadded_le_step 1109 1109 1 57960398373 (42882201034 + (0)) gridThree_slice_upper_2219 (gridThreePadded_le_step 1109 1365 0 42882201034 (0) gridThree_slice_upper_2220 (gridThreePadded_le_zero 1109 1621))
  have hvalues : 57960398373 + (42882201034 + (0)) = 100842599407 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1110 : gridKernelSum 4096 1 [1110] ≤ 100827393311 := by
  have hh := gridThree_row_le_padded 1110 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1110 1110 2 ≤ 58621526012 + (42205867299 + (0)) := by
    exact gridThreePadded_le_step 1110 1110 1 58621526012 (42205867299 + (0)) gridThree_slice_upper_2221 (gridThreePadded_le_step 1110 1366 0 42205867299 (0) gridThree_slice_upper_2222 (gridThreePadded_le_zero 1110 1622))
  have hvalues : 58621526012 + (42205867299 + (0)) = 100827393311 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1111 : gridKernelSum 4096 1 [1111] ≤ 101143342789 := by
  have hh := gridThree_row_le_padded 1111 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1111 1111 2 ≤ 59282360039 + (41860982750 + (0)) := by
    exact gridThreePadded_le_step 1111 1111 1 59282360039 (41860982750 + (0)) gridThree_slice_upper_2223 (gridThreePadded_le_step 1111 1367 0 41860982750 (0) gridThree_slice_upper_2224 (gridThreePadded_le_zero 1111 1623))
  have hvalues : 59282360039 + (41860982750 + (0)) = 101143342789 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1112 : gridKernelSum 4096 1 [1112] ≤ 101128342943 := by
  have hh := gridThree_row_le_padded 1112 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1112 1112 2 ≤ 59942903586 + (41185439357 + (0)) := by
    exact gridThreePadded_le_step 1112 1112 1 59942903586 (41185439357 + (0)) gridThree_slice_upper_2225 (gridThreePadded_le_step 1112 1368 0 41185439357 (0) gridThree_slice_upper_2226 (gridThreePadded_le_zero 1112 1624))
  have hvalues : 59942903586 + (41185439357 + (0)) = 101128342943 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1113 : gridKernelSum 4096 1 [1113] ≤ 101444347278 := by
  have hh := gridThree_row_le_padded 1113 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1113 1113 2 ≤ 60603159740 + (40841187538 + (0)) := by
    exact gridThreePadded_le_step 1113 1113 1 60603159740 (40841187538 + (0)) gridThree_slice_upper_2227 (gridThreePadded_le_step 1113 1369 0 40841187538 (0) gridThree_slice_upper_2228 (gridThreePadded_le_zero 1113 1625))
  have hvalues : 60603159740 + (40841187538 + (0)) = 101444347278 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1114 : gridKernelSum 4096 1 [1114] ≤ 101429554776 := by
  have hh := gridThree_row_le_padded 1114 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1114 1114 2 ≤ 61263131617 + (40166423159 + (0)) := by
    exact gridThreePadded_le_step 1114 1114 1 61263131617 (40166423159 + (0)) gridThree_slice_upper_2229 (gridThreePadded_le_step 1114 1370 0 40166423159 (0) gridThree_slice_upper_2230 (gridThreePadded_le_zero 1114 1626))
  have hvalues : 61263131617 + (40166423159 + (0)) = 101429554776 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1115 : gridKernelSum 4096 1 [1115] ≤ 101745616498 := by
  have hh := gridThree_row_le_padded 1115 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1115 1115 2 ≤ 61922822327 + (39822794171 + (0)) := by
    exact gridThreePadded_le_step 1115 1115 1 61922822327 (39822794171 + (0)) gridThree_slice_upper_2231 (gridThreePadded_le_step 1115 1371 0 39822794171 (0) gridThree_slice_upper_2232 (gridThreePadded_le_zero 1115 1627))
  have hvalues : 61922822327 + (39822794171 + (0)) = 101745616498 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1116 : gridKernelSum 4096 1 [1116] ≤ 101731032448 := by
  have hh := gridThree_row_le_padded 1116 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1116 1116 2 ≤ 62582234944 + (39148797504 + (0)) := by
    exact gridThreePadded_le_step 1116 1116 1 62582234944 (39148797504 + (0)) gridThree_slice_upper_2233 (gridThreePadded_le_step 1116 1372 0 39148797504 (0) gridThree_slice_upper_2234 (gridThreePadded_le_zero 1116 1628))
  have hvalues : 62582234944 + (39148797504 + (0)) = 101731032448 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1117 : gridKernelSum 4096 1 [1117] ≤ 102047154076 := by
  have hh := gridThree_row_le_padded 1117 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1117 1117 2 ≤ 63241372576 + (38805781500 + (0)) := by
    exact gridThreePadded_le_step 1117 1117 1 63241372576 (38805781500 + (0)) gridThree_slice_upper_2235 (gridThreePadded_le_step 1117 1373 0 38805781500 (0) gridThree_slice_upper_2236 (gridThreePadded_le_zero 1117 1629))
  have hvalues : 63241372576 + (38805781500 + (0)) = 102047154076 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1118 : gridKernelSum 4096 1 [1118] ≤ 102032779597 := by
  have hh := gridThree_row_le_padded 1118 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1118 1118 2 ≤ 63900238303 + (38132541294 + (0)) := by
    exact gridThreePadded_le_step 1118 1118 1 63900238303 (38132541294 + (0)) gridThree_slice_upper_2237 (gridThreePadded_le_step 1118 1374 0 38132541294 (0) gridThree_slice_upper_2238 (gridThreePadded_le_zero 1118 1630))
  have hvalues : 63900238303 + (38132541294 + (0)) = 102032779597 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1119 : gridKernelSum 4096 1 [1119] ≤ 102348963658 := by
  have hh := gridThree_row_le_padded 1119 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1119 1119 2 ≤ 64558835208 + (37790128450 + (0)) := by
    exact gridThreePadded_le_step 1119 1119 1 64558835208 (37790128450 + (0)) gridThree_slice_upper_2239 (gridThreePadded_le_step 1119 1375 0 37790128450 (0) gridThree_slice_upper_2240 (gridThreePadded_le_zero 1119 1631))
  have hvalues : 64558835208 + (37790128450 + (0)) = 102348963658 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1120 : gridKernelSum 4096 1 [1120] ≤ 102334799849 := by
  have hh := gridThree_row_le_padded 1120 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1120 1120 2 ≤ 65217166389 + (37117633460 + (0)) := by
    exact gridThreePadded_le_step 1120 1120 1 65217166389 (37117633460 + (0)) gridThree_slice_upper_2241 (gridThreePadded_le_step 1120 1376 0 37117633460 (0) gridThree_slice_upper_2242 (gridThreePadded_le_zero 1120 1632))
  have hvalues : 65217166389 + (37117633460 + (0)) = 102334799849 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1121 : gridKernelSum 4096 1 [1121] ≤ 102651048883 := by
  have hh := gridThree_row_le_padded 1121 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1121 1121 2 ≤ 65875234895 + (36775813988 + (0)) := by
    exact gridThreePadded_le_step 1121 1121 1 65875234895 (36775813988 + (0)) gridThree_slice_upper_2243 (gridThreePadded_le_step 1121 1377 0 36775813988 (0) gridThree_slice_upper_2244 (gridThreePadded_le_zero 1121 1633))
  have hvalues : 65875234895 + (36775813988 + (0)) = 102651048883 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1122 : gridKernelSum 4096 1 [1122] ≤ 102637096832 := by
  have hh := gridThree_row_le_padded 1122 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1122 1122 2 ≤ 66533043818 + (36104053014 + (0)) := by
    exact gridThreePadded_le_step 1122 1122 1 66533043818 (36104053014 + (0)) gridThree_slice_upper_2245 (gridThreePadded_le_step 1122 1378 0 36104053014 (0) gridThree_slice_upper_2246 (gridThreePadded_le_zero 1122 1634))
  have hvalues : 66533043818 + (36104053014 + (0)) = 102637096832 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1123 : gridKernelSum 4096 1 [1123] ≤ 102953413357 := by
  have hh := gridThree_row_le_padded 1123 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1123 1123 2 ≤ 67190596212 + (35762817145 + (0)) := by
    exact gridThreePadded_le_step 1123 1123 1 67190596212 (35762817145 + (0)) gridThree_slice_upper_2247 (gridThreePadded_le_step 1123 1379 0 35762817145 (0) gridThree_slice_upper_2248 (gridThreePadded_le_zero 1123 1635))
  have hvalues : 67190596212 + (35762817145 + (0)) = 102953413357 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1124 : gridKernelSum 4096 1 [1124] ≤ 102939674177 := by
  have hh := gridThree_row_le_padded 1124 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1124 1124 2 ≤ 67847895153 + (35091779024 + (0)) := by
    exact gridThreePadded_le_step 1124 1124 1 67847895153 (35091779024 + (0)) gridThree_slice_upper_2249 (gridThreePadded_le_step 1124 1380 0 35091779024 (0) gridThree_slice_upper_2250 (gridThreePadded_le_zero 1124 1636))
  have hvalues : 67847895153 + (35091779024 + (0)) = 102939674177 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1125 : gridKernelSum 4096 1 [1125] ≤ 103256060730 := by
  have hh := gridThree_row_le_padded 1125 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1125 1125 2 ≤ 68504943704 + (34751117026 + (0)) := by
    exact gridThreePadded_le_step 1125 1125 1 68504943704 (34751117026 + (0)) gridThree_slice_upper_2251 (gridThreePadded_le_step 1125 1381 0 34751117026 (0) gridThree_slice_upper_2252 (gridThreePadded_le_zero 1125 1637))
  have hvalues : 68504943704 + (34751117026 + (0)) = 103256060730 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1126 : gridKernelSum 4096 1 [1126] ≤ 103242535541 := by
  have hh := gridThree_row_le_padded 1126 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1126 1126 2 ≤ 69161744912 + (34080790629 + (0)) := by
    exact gridThreePadded_le_step 1126 1126 1 69161744912 (34080790629 + (0)) gridThree_slice_upper_2253 (gridThreePadded_le_step 1126 1382 0 34080790629 (0) gridThree_slice_upper_2254 (gridThreePadded_le_zero 1126 1638))
  have hvalues : 69161744912 + (34080790629 + (0)) = 103242535541 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1127 : gridKernelSum 4096 1 [1127] ≤ 103558994633 := by
  have hh := gridThree_row_le_padded 1127 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1127 1127 2 ≤ 69818301844 + (33740692789 + (0)) := by
    exact gridThreePadded_le_step 1127 1127 1 69818301844 (33740692789 + (0)) gridThree_slice_upper_2255 (gridThreePadded_le_step 1127 1383 0 33740692789 (0) gridThree_slice_upper_2256 (gridThreePadded_le_zero 1127 1639))
  have hvalues : 69818301844 + (33740692789 + (0)) = 103558994633 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1128 : gridKernelSum 4096 1 [1128] ≤ 103545684541 := by
  have hh := gridThree_row_le_padded 1128 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1128 1128 2 ≤ 70474617532 + (33071067009 + (0)) := by
    exact gridThreePadded_le_step 1128 1128 1 70474617532 (33071067009 + (0)) gridThree_slice_upper_2257 (gridThreePadded_le_step 1128 1384 0 33071067009 (0) gridThree_slice_upper_2258 (gridThreePadded_le_zero 1128 1640))
  have hvalues : 70474617532 + (33071067009 + (0)) = 103545684541 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1129 : gridKernelSum 4096 1 [1129] ≤ 103862218665 := by
  have hh := gridThree_row_le_padded 1129 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1129 1129 2 ≤ 71130695027 + (32731523638 + (0)) := by
    exact gridThreePadded_le_step 1129 1129 1 71130695027 (32731523638 + (0)) gridThree_slice_upper_2259 (gridThreePadded_le_step 1129 1385 0 32731523638 (0) gridThree_slice_upper_2260 (gridThreePadded_le_zero 1129 1641))
  have hvalues : 71130695027 + (32731523638 + (0)) = 103862218665 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1130 : gridKernelSum 4096 1 [1130] ≤ 103849124803 := by
  have hh := gridThree_row_le_padded 1130 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1130 1130 2 ≤ 71786537387 + (32062587416 + (0)) := by
    exact gridThreePadded_le_step 1130 1130 1 71786537387 (32062587416 + (0)) gridThree_slice_upper_2261 (gridThreePadded_le_step 1130 1386 0 32062587416 (0) gridThree_slice_upper_2262 (gridThreePadded_le_zero 1130 1642))
  have hvalues : 71786537387 + (32062587416 + (0)) = 103849124803 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1131 : gridKernelSum 4096 1 [1131] ≤ 104165736498 := by
  have hh := gridThree_row_le_padded 1131 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1131 1131 2 ≤ 72442147647 + (31723588851 + (0)) := by
    exact gridThreePadded_le_step 1131 1131 1 72442147647 (31723588851 + (0)) gridThree_slice_upper_2263 (gridThreePadded_le_step 1131 1387 0 31723588851 (0) gridThree_slice_upper_2264 (gridThreePadded_le_zero 1131 1643))
  have hvalues : 72442147647 + (31723588851 + (0)) = 104165736498 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1132 : gridKernelSum 4096 1 [1132] ≤ 104152859975 := by
  have hh := gridThree_row_le_padded 1132 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1132 1132 2 ≤ 73097528831 + (31055331144 + (0)) := by
    exact gridThreePadded_le_step 1132 1132 1 73097528831 (31055331144 + (0)) gridThree_slice_upper_2265 (gridThreePadded_le_step 1132 1388 0 31055331144 (0) gridThree_slice_upper_2266 (gridThreePadded_le_zero 1132 1644))
  have hvalues : 73097528831 + (31055331144 + (0)) = 104152859975 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1133 : gridKernelSum 4096 1 [1133] ≤ 104469551734 := by
  have hh := gridThree_row_le_padded 1133 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1133 1133 2 ≤ 73752683985 + (30716867749 + (0)) := by
    exact gridThreePadded_le_step 1133 1133 1 73752683985 (30716867749 + (0)) gridThree_slice_upper_2267 (gridThreePadded_le_step 1133 1389 0 30716867749 (0) gridThree_slice_upper_2268 (gridThreePadded_le_zero 1133 1645))
  have hvalues : 73752683985 + (30716867749 + (0)) = 104469551734 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1134 : gridKernelSum 4096 1 [1134] ≤ 104456893684 := by
  have hh := gridThree_row_le_padded 1134 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1134 1134 2 ≤ 74407616131 + (30049277553 + (0)) := by
    exact gridThreePadded_le_step 1134 1134 1 74407616131 (30049277553 + (0)) gridThree_slice_upper_2269 (gridThreePadded_le_step 1134 1390 0 30049277553 (0) gridThree_slice_upper_2270 (gridThreePadded_le_zero 1134 1646))
  have hvalues : 74407616131 + (30049277553 + (0)) = 104456893684 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1135 : gridKernelSum 4096 1 [1135] ≤ 104773668034 := by
  have hh := gridThree_row_le_padded 1135 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1135 1135 2 ≤ 75062328311 + (29711339723 + (0)) := by
    exact gridThreePadded_le_step 1135 1135 1 75062328311 (29711339723 + (0)) gridThree_slice_upper_2271 (gridThreePadded_le_step 1135 1391 0 29711339723 (0) gridThree_slice_upper_2272 (gridThreePadded_le_zero 1135 1647))
  have hvalues : 75062328311 + (29711339723 + (0)) = 104773668034 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1136 : gridKernelSum 4096 1 [1136] ≤ 104761229580 := by
  have hh := gridThree_row_le_padded 1136 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1136 1136 2 ≤ 75716823536 + (29044406044 + (0)) := by
    exact gridThreePadded_le_step 1136 1136 1 75716823536 (29044406044 + (0)) gridThree_slice_upper_2273 (gridThreePadded_le_step 1136 1392 0 29044406044 (0) gridThree_slice_upper_2274 (gridThreePadded_le_zero 1136 1648))
  have hvalues : 75716823536 + (29044406044 + (0)) = 104761229580 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1137 : gridKernelSum 4096 1 [1137] ≤ 105078089017 := by
  have hh := gridThree_row_le_padded 1137 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1137 1137 2 ≤ 76371104828 + (28706984189 + (0)) := by
    exact gridThreePadded_le_step 1137 1137 1 76371104828 (28706984189 + (0)) gridThree_slice_upper_2275 (gridThreePadded_le_step 1137 1393 0 28706984189 (0) gridThree_slice_upper_2276 (gridThreePadded_le_zero 1137 1649))
  have hvalues : 76371104828 + (28706984189 + (0)) = 105078089017 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1138 : gridKernelSum 4096 1 [1138] ≤ 105065871278 := by
  have hh := gridThree_row_le_padded 1138 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1138 1138 2 ≤ 77025175197 + (28040696081 + (0)) := by
    exact gridThreePadded_le_step 1138 1138 1 77025175197 (28040696081 + (0)) gridThree_slice_upper_2277 (gridThreePadded_le_step 1138 1394 0 28040696081 (0) gridThree_slice_upper_2278 (gridThreePadded_le_zero 1138 1650))
  have hvalues : 77025175197 + (28040696081 + (0)) = 105065871278 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1139 : gridKernelSum 4096 1 [1139] ≤ 105382818302 := by
  have hh := gridThree_row_le_padded 1139 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1139 1139 2 ≤ 77679037667 + (27703780635 + (0)) := by
    exact gridThreePadded_le_step 1139 1139 1 77679037667 (27703780635 + (0)) gridThree_slice_upper_2279 (gridThreePadded_le_step 1139 1395 0 27703780635 (0) gridThree_slice_upper_2280 (gridThreePadded_le_zero 1139 1651))
  have hvalues : 77679037667 + (27703780635 + (0)) = 105382818302 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1140 : gridKernelSum 4096 1 [1140] ≤ 105370822425 := by
  have hh := gridThree_row_le_padded 1140 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1140 1140 2 ≤ 78332695257 + (27038127168 + (0)) := by
    exact gridThreePadded_le_step 1140 1140 1 78332695257 (27038127168 + (0)) gridThree_slice_upper_2281 (gridThreePadded_le_step 1140 1396 0 27038127168 (0) gridThree_slice_upper_2282 (gridThreePadded_le_zero 1140 1652))
  have hvalues : 78332695257 + (27038127168 + (0)) = 105370822425 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1141 : gridKernelSum 4096 1 [1141] ≤ 105687859559 := by
  have hh := gridThree_row_le_padded 1141 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1141 1141 2 ≤ 78986150975 + (26701708584 + (0)) := by
    exact gridThreePadded_le_step 1141 1141 1 78986150975 (26701708584 + (0)) gridThree_slice_upper_2283 (gridThreePadded_le_step 1141 1397 0 26701708584 (0) gridThree_slice_upper_2284 (gridThreePadded_le_zero 1141 1653))
  have hvalues : 78986150975 + (26701708584 + (0)) = 105687859559 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1142 : gridKernelSum 4096 1 [1142] ≤ 105676086669 := by
  have hh := gridThree_row_le_padded 1142 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1142 1142 2 ≤ 79639407813 + (26036678856 + (0)) := by
    exact gridThreePadded_le_step 1142 1142 1 79639407813 (26036678856 + (0)) gridThree_slice_upper_2285 (gridThreePadded_le_step 1142 1398 0 26036678856 (0) gridThree_slice_upper_2286 (gridThreePadded_le_zero 1142 1654))
  have hvalues : 79639407813 + (26036678856 + (0)) = 105676086669 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1143 : gridKernelSum 4096 1 [1143] ≤ 105993216406 := by
  have hh := gridThree_row_le_padded 1143 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1143 1143 2 ≤ 80292468781 + (25700747625 + (0)) := by
    exact gridThreePadded_le_step 1143 1143 1 80292468781 (25700747625 + (0)) gridThree_slice_upper_2287 (gridThreePadded_le_step 1143 1399 0 25700747625 (0) gridThree_slice_upper_2288 (gridThreePadded_le_zero 1143 1655))
  have hvalues : 80292468781 + (25700747625 + (0)) = 105993216406 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1144 : gridKernelSum 4096 1 [1144] ≤ 105981667641 := by
  have hh := gridThree_row_le_padded 1144 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1144 1144 2 ≤ 80945336884 + (25036330757 + (0)) := by
    exact gridThreePadded_le_step 1144 1144 1 80945336884 (25036330757 + (0)) gridThree_slice_upper_2289 (gridThreePadded_le_step 1144 1400 0 25036330757 (0) gridThree_slice_upper_2290 (gridThreePadded_le_zero 1144 1656))
  have hvalues : 80945336884 + (25036330757 + (0)) = 105981667641 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1145 : gridKernelSum 4096 1 [1145] ≤ 106298892479 := by
  have hh := gridThree_row_le_padded 1145 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1145 1145 2 ≤ 81598015108 + (24700877371 + (0)) := by
    exact gridThreePadded_le_step 1145 1145 1 81598015108 (24700877371 + (0)) gridThree_slice_upper_2291 (gridThreePadded_le_step 1145 1401 0 24700877371 (0) gridThree_slice_upper_2292 (gridThreePadded_le_zero 1145 1657))
  have hvalues : 81598015108 + (24700877371 + (0)) = 106298892479 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1146 : gridKernelSum 4096 1 [1146] ≤ 106287568992 := by
  have hh := gridThree_row_le_padded 1146 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1146 1146 2 ≤ 82250506472 + (24037062520 + (0)) := by
    exact gridThreePadded_le_step 1146 1146 1 82250506472 (24037062520 + (0)) gridThree_slice_upper_2293 (gridThreePadded_le_step 1146 1402 0 24037062520 (0) gridThree_slice_upper_2294 (gridThreePadded_le_zero 1146 1658))
  have hvalues : 82250506472 + (24037062520 + (0)) = 106287568992 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1147 : gridKernelSum 4096 1 [1147] ≤ 106604891443 := by
  have hh := gridThree_row_le_padded 1147 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1147 1147 2 ≤ 82902813957 + (23702077486 + (0)) := by
    exact gridThreePadded_le_step 1147 1147 1 82902813957 (23702077486 + (0)) gridThree_slice_upper_2295 (gridThreePadded_le_step 1147 1403 0 23702077486 (0) gridThree_slice_upper_2296 (gridThreePadded_le_zero 1147 1659))
  have hvalues : 82902813957 + (23702077486 + (0)) = 106604891443 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1148 : gridKernelSum 4096 1 [1148] ≤ 106593794361 := by
  have hh := gridThree_row_le_padded 1148 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1148 1148 2 ≤ 83554940533 + (23038853828 + (0)) := by
    exact gridThreePadded_le_step 1148 1148 1 83554940533 (23038853828 + (0)) gridThree_slice_upper_2297 (gridThreePadded_le_step 1148 1404 0 23038853828 (0) gridThree_slice_upper_2298 (gridThreePadded_le_zero 1148 1660))
  have hvalues : 83554940533 + (23038853828 + (0)) = 106593794361 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1149 : gridKernelSum 4096 1 [1149] ≤ 106911216912 := by
  have hh := gridThree_row_le_padded 1149 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1149 1149 2 ≤ 84206889219 + (22704327693 + (0)) := by
    exact gridThreePadded_le_step 1149 1149 1 84206889219 (22704327693 + (0)) gridThree_slice_upper_2299 (gridThreePadded_le_step 1149 1405 0 22704327693 (0) gridThree_slice_upper_2300 (gridThreePadded_le_zero 1149 1661))
  have hvalues : 84206889219 + (22704327693 + (0)) = 106911216912 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1150 : gridKernelSum 4096 1 [1150] ≤ 106900347394 := by
  have hh := gridThree_row_le_padded 1150 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1150 1150 2 ≤ 84858662974 + (22041684420 + (0)) := by
    exact gridThreePadded_le_step 1150 1150 1 84858662974 (22041684420 + (0)) gridThree_slice_upper_2301 (gridThreePadded_le_step 1150 1406 0 22041684420 (0) gridThree_slice_upper_2302 (gridThreePadded_le_zero 1150 1662))
  have hvalues : 84858662974 + (22041684420 + (0)) = 106900347394 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1151 : gridKernelSum 4096 1 [1151] ≤ 107217872545 := by
  have hh := gridThree_row_le_padded 1151 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1151 1151 2 ≤ 85510264807 + (21707607738 + (0)) := by
    exact gridThreePadded_le_step 1151 1151 1 85510264807 (21707607738 + (0)) gridThree_slice_upper_2303 (gridThreePadded_le_step 1151 1407 0 21707607738 (0) gridThree_slice_upper_2304 (gridThreePadded_le_zero 1151 1663))
  have hvalues : 85510264807 + (21707607738 + (0)) = 107217872545 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1152 : gridKernelSum 4096 1 [1152] ≤ 106862273478 := by
  have hh := gridThree_row_le_padded 1152 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1152 1152 2 ≤ 85816739404 + (21045534074 + (0)) := by
    exact gridThreePadded_le_step 1152 1152 1 85816739404 (21045534074 + (0)) gridThree_slice_upper_2305 (gridThreePadded_le_step 1152 1408 0 21045534074 (0) gridThree_slice_upper_2306 (gridThreePadded_le_zero 1152 1664))
  have hvalues : 85816739404 + (21045534074 + (0)) = 106862273478 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1153 : gridKernelSum 4096 1 [1153] ≤ 106490306696 := by
  have hh := gridThree_row_le_padded 1153 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1153 1153 2 ≤ 85778409277 + (20711897419 + (0)) := by
    exact gridThreePadded_le_step 1153 1153 1 85778409277 (20711897419 + (0)) gridThree_slice_upper_2307 (gridThreePadded_le_step 1153 1409 0 20711897419 (0) gridThree_slice_upper_2308 (gridThreePadded_le_zero 1153 1665))
  have hvalues : 85778409277 + (20711897419 + (0)) = 106490306696 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1154 : gridKernelSum 4096 1 [1154] ≤ 105790722090 := by
  have hh := gridThree_row_le_padded 1154 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1154 1154 2 ≤ 85740339494 + (20050382596 + (0)) := by
    exact gridThreePadded_le_step 1154 1154 1 85740339494 (20050382596 + (0)) gridThree_slice_upper_2309 (gridThreePadded_le_step 1154 1410 0 20050382596 (0) gridThree_slice_upper_2310 (gridThreePadded_le_zero 1154 1666))
  have hvalues : 85740339494 + (20050382596 + (0)) = 105790722090 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1155 : gridKernelSum 4096 1 [1155] ≤ 105419706394 := by
  have hh := gridThree_row_le_padded 1155 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1155 1155 2 ≤ 85702529831 + (19717176563 + (0)) := by
    exact gridThreePadded_le_step 1155 1155 1 85702529831 (19717176563 + (0)) gridThree_slice_upper_2311 (gridThreePadded_le_step 1155 1411 0 19717176563 (0) gridThree_slice_upper_2312 (gridThreePadded_le_zero 1155 1667))
  have hvalues : 85702529831 + (19717176563 + (0)) = 105419706394 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1156 : gridKernelSum 4096 1 [1156] ≤ 104721189918 := by
  have hh := gridThree_row_le_padded 1156 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1156 1156 2 ≤ 85664980062 + (19056209856 + (0)) := by
    exact gridThreePadded_le_step 1156 1156 1 85664980062 (19056209856 + (0)) gridThree_slice_upper_2313 (gridThreePadded_le_step 1156 1412 0 19056209856 (0) gridThree_slice_upper_2314 (gridThreePadded_le_zero 1156 1668))
  have hvalues : 85664980062 + (19056209856 + (0)) = 104721189918 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1157 : gridKernelSum 4096 1 [1157] ≤ 104351115027 := by
  have hh := gridThree_row_le_padded 1157 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1157 1157 2 ≤ 85627689982 + (18723425045 + (0)) := by
    exact gridThreePadded_le_step 1157 1157 1 85627689982 (18723425045 + (0)) gridThree_slice_upper_2315 (gridThreePadded_le_step 1157 1413 0 18723425045 (0) gridThree_slice_upper_2316 (gridThreePadded_le_zero 1157 1669))
  have hvalues : 85627689982 + (18723425045 + (0)) = 104351115027 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1158 : gridKernelSum 4096 1 [1158] ≤ 103653655115 := by
  have hh := gridThree_row_le_padded 1158 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1158 1158 2 ≤ 85590659382 + (18062995733 + (0)) := by
    exact gridThreePadded_le_step 1158 1158 1 85590659382 (18062995733 + (0)) gridThree_slice_upper_2317 (gridThreePadded_le_step 1158 1414 0 18062995733 (0) gridThree_slice_upper_2318 (gridThreePadded_le_zero 1158 1670))
  have hvalues : 85590659382 + (18062995733 + (0)) = 103653655115 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1159 : gridKernelSum 4096 1 [1159] ≤ 103284510826 := by
  have hh := gridThree_row_le_padded 1159 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1159 1159 2 ≤ 85553888061 + (17730622765 + (0)) := by
    exact gridThreePadded_le_step 1159 1159 1 85553888061 (17730622765 + (0)) gridThree_slice_upper_2319 (gridThreePadded_le_step 1159 1415 0 17730622765 (0) gridThree_slice_upper_2320 (gridThreePadded_le_zero 1159 1671))
  have hvalues : 85553888061 + (17730622765 + (0)) = 103284510826 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1160 : gridKernelSum 4096 1 [1160] ≤ 102588095956 := by
  have hh := gridThree_row_le_padded 1160 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1160 1160 2 ≤ 85517375799 + (17070720157 + (0)) := by
    exact gridThreePadded_le_step 1160 1160 1 85517375799 (17070720157 + (0)) gridThree_slice_upper_2321 (gridThreePadded_le_step 1160 1416 0 17070720157 (0) gridThree_slice_upper_2322 (gridThreePadded_le_zero 1160 1672))
  have hvalues : 85517375799 + (17070720157 + (0)) = 102588095956 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1161 : gridKernelSum 4096 1 [1161] ≤ 102219872071 := by
  have hh := gridThree_row_le_padded 1161 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1161 1161 2 ≤ 85481122402 + (16738749669 + (0)) := by
    exact gridThreePadded_le_step 1161 1161 1 85481122402 (16738749669 + (0)) gridThree_slice_upper_2323 (gridThreePadded_le_step 1161 1417 0 16738749669 (0) gridThree_slice_upper_2324 (gridThreePadded_le_zero 1161 1673))
  have hvalues : 85481122402 + (16738749669 + (0)) = 102219872071 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1162 : gridKernelSum 4096 1 [1162] ≤ 101524490769 := by
  have hh := gridThree_row_le_padded 1162 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1162 1162 2 ≤ 85445127683 + (16079363086 + (0)) := by
    exact gridThreePadded_le_step 1162 1162 1 85445127683 (16079363086 + (0)) gridThree_slice_upper_2325 (gridThreePadded_le_step 1162 1418 0 16079363086 (0) gridThree_slice_upper_2326 (gridThreePadded_le_zero 1162 1674))
  have hvalues : 85445127683 + (16079363086 + (0)) = 101524490769 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1163 : gridKernelSum 4096 1 [1163] ≤ 101157177185 := by
  have hh := gridThree_row_le_padded 1163 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1163 1163 2 ≤ 85409391449 + (15747785736 + (0)) := by
    exact gridThreePadded_le_step 1163 1163 1 85409391449 (15747785736 + (0)) gridThree_slice_upper_2327 (gridThreePadded_le_step 1163 1419 0 15747785736 (0) gridThree_slice_upper_2328 (gridThreePadded_le_zero 1163 1675))
  have hvalues : 85409391449 + (15747785736 + (0)) = 101157177185 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1164 : gridKernelSum 4096 1 [1164] ≤ 100462818000 := by
  have hh := gridThree_row_le_padded 1164 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1164 1164 2 ≤ 85373913494 + (15088904506 + (0)) := by
    exact gridThreePadded_le_step 1164 1164 1 85373913494 (15088904506 + (0)) gridThree_slice_upper_2329 (gridThreePadded_le_step 1164 1420 0 15088904506 (0) gridThree_slice_upper_2330 (gridThreePadded_le_zero 1164 1676))
  have hvalues : 85373913494 + (15088904506 + (0)) = 100462818000 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1165 : gridKernelSum 4096 1 [1165] ≤ 100096404620 := by
  have hh := gridThree_row_le_padded 1165 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1165 1165 2 ≤ 85338693659 + (14757710961 + (0)) := by
    exact gridThreePadded_le_step 1165 1165 1 85338693659 (14757710961 + (0)) gridThree_slice_upper_2331 (gridThreePadded_le_step 1165 1421 0 14757710961 (0) gridThree_slice_upper_2332 (gridThreePadded_le_zero 1165 1677))
  have hvalues : 85338693659 + (14757710961 + (0)) = 100096404620 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1166 : gridKernelSum 4096 1 [1166] ≤ 99403056206 := by
  have hh := gridThree_row_le_padded 1166 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1166 1166 2 ≤ 85303731753 + (14099324453 + (0)) := by
    exact gridThreePadded_le_step 1166 1166 1 85303731753 (14099324453 + (0)) gridThree_slice_upper_2333 (gridThreePadded_le_step 1166 1422 0 14099324453 (0) gridThree_slice_upper_2334 (gridThreePadded_le_zero 1166 1678))
  have hvalues : 85303731753 + (14099324453 + (0)) = 99403056206 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1167 : gridKernelSum 4096 1 [1167] ≤ 99037532985 := by
  have hh := gridThree_row_le_padded 1167 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1167 1167 2 ≤ 85269027595 + (13768505390 + (0)) := by
    exact gridThreePadded_le_step 1167 1167 1 85269027595 (13768505390 + (0)) gridThree_slice_upper_2335 (gridThreePadded_le_step 1167 1423 0 13768505390 (0) gridThree_slice_upper_2336 (gridThreePadded_le_zero 1167 1679))
  have hvalues : 85269027595 + (13768505390 + (0)) = 99037532985 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1168 : gridKernelSum 4096 1 [1168] ≤ 98345183999 := by
  have hh := gridThree_row_le_padded 1168 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1168 1168 2 ≤ 85234581020 + (13110602979 + (0)) := by
    exact gridThreePadded_le_step 1168 1168 1 85234581020 (13110602979 + (0)) gridThree_slice_upper_2337 (gridThreePadded_le_step 1168 1424 0 13110602979 (0) gridThree_slice_upper_2338 (gridThreePadded_le_zero 1168 1680))
  have hvalues : 85234581020 + (13110602979 + (0)) = 98345183999 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1169 : gridKernelSum 4096 1 [1169] ≤ 97980540943 := by
  have hh := gridThree_row_le_padded 1169 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1169 1169 2 ≤ 85200391861 + (12780149082 + (0)) := by
    exact gridThreePadded_le_step 1169 1169 1 85200391861 (12780149082 + (0)) gridThree_slice_upper_2339 (gridThreePadded_le_step 1169 1425 0 12780149082 (0) gridThree_slice_upper_2340 (gridThreePadded_le_zero 1169 1681))
  have hvalues : 85200391861 + (12780149082 + (0)) = 97980540943 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1170 : gridKernelSum 4096 1 [1170] ≤ 97289180091 := by
  have hh := gridThree_row_le_padded 1170 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1170 1170 2 ≤ 85166459927 + (12122720164 + (0)) := by
    exact gridThreePadded_le_step 1170 1170 1 85166459927 (12122720164 + (0)) gridThree_slice_upper_2341 (gridThreePadded_le_step 1170 1426 0 12122720164 (0) gridThree_slice_upper_2342 (gridThreePadded_le_zero 1170 1682))
  have hvalues : 85166459927 + (12122720164 + (0)) = 97289180091 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1171 : gridKernelSum 4096 1 [1171] ≤ 96925407239 := by
  have hh := gridThree_row_le_padded 1171 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1171 1171 2 ≤ 85132785097 + (11792622142 + (0)) := by
    exact gridThreePadded_le_step 1171 1171 1 85132785097 (11792622142 + (0)) gridThree_slice_upper_2343 (gridThreePadded_le_step 1171 1427 0 11792622142 (0) gridThree_slice_upper_2344 (gridThreePadded_le_zero 1171 1683))
  have hvalues : 85132785097 + (11792622142 + (0)) = 96925407239 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1172 : gridKernelSum 4096 1 [1172] ≤ 96235023303 := by
  have hh := gridThree_row_le_padded 1172 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1172 1172 2 ≤ 85099367188 + (11135656115 + (0)) := by
    exact gridThreePadded_le_step 1172 1172 1 85099367188 (11135656115 + (0)) gridThree_slice_upper_2345 (gridThreePadded_le_step 1172 1428 0 11135656115 (0) gridThree_slice_upper_2346 (gridThreePadded_le_zero 1172 1684))
  have hvalues : 85099367188 + (11135656115 + (0)) = 96235023303 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1173 : gridKernelSum 4096 1 [1173] ≤ 95872110715 := by
  have hh := gridThree_row_le_padded 1173 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1173 1173 2 ≤ 85066206038 + (10805904677 + (0)) := by
    exact gridThreePadded_le_step 1173 1173 1 85066206038 (10805904677 + (0)) gridThree_slice_upper_2347 (gridThreePadded_le_step 1173 1429 0 10805904677 (0) gridThree_slice_upper_2348 (gridThreePadded_le_zero 1173 1685))
  have hvalues : 85066206038 + (10805904677 + (0)) = 95872110715 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1174 : gridKernelSum 4096 1 [1174] ≤ 95182692490 := by
  have hh := gridThree_row_le_padded 1174 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1174 1174 2 ≤ 85033301523 + (10149390967 + (0)) := by
    exact gridThreePadded_le_step 1174 1174 1 85033301523 (10149390967 + (0)) gridThree_slice_upper_2349 (gridThreePadded_le_step 1174 1430 0 10149390967 (0) gridThree_slice_upper_2350 (gridThreePadded_le_zero 1174 1686))
  have hvalues : 85033301523 + (10149390967 + (0)) = 95182692490 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1175 : gridKernelSum 4096 1 [1175] ≤ 94820630324 := by
  have hh := gridThree_row_le_padded 1175 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1175 1175 2 ≤ 85000653481 + (9819976843 + (0)) := by
    exact gridThreePadded_le_step 1175 1175 1 85000653481 (9819976843 + (0)) gridThree_slice_upper_2351 (gridThreePadded_le_step 1175 1431 0 9819976843 (0) gridThree_slice_upper_2352 (gridThreePadded_le_zero 1175 1687))
  have hvalues : 85000653481 + (9819976843 + (0)) = 94820630324 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1176 : gridKernelSum 4096 1 [1176] ≤ 94132166659 := by
  have hh := gridThree_row_le_padded 1176 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1176 1176 2 ≤ 84968261771 + (9163904888 + (0)) := by
    exact gridThreePadded_le_step 1176 1176 1 84968261771 (9163904888 + (0)) gridThree_slice_upper_2353 (gridThreePadded_le_step 1176 1432 0 9163904888 (0) gridThree_slice_upper_2354 (gridThreePadded_le_zero 1176 1688))
  have hvalues : 84968261771 + (9163904888 + (0)) = 94132166659 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1177 : gridKernelSum 4096 1 [1177] ≤ 93770945063 := by
  have hh := gridThree_row_le_padded 1177 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1177 1177 2 ≤ 84936126256 + (8834818807 + (0)) := by
    exact gridThreePadded_le_step 1177 1177 1 84936126256 (8834818807 + (0)) gridThree_slice_upper_2355 (gridThreePadded_le_step 1177 1433 0 8834818807 (0) gridThree_slice_upper_2356 (gridThreePadded_le_zero 1177 1689))
  have hvalues : 84936126256 + (8834818807 + (0)) = 93770945063 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1178 : gridKernelSum 4096 1 [1178] ≤ 93083424861 := by
  have hh := gridThree_row_le_padded 1178 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1178 1178 2 ≤ 84904246811 + (8179178050 + (0)) := by
    exact gridThreePadded_le_step 1178 1178 1 84904246811 (8179178050 + (0)) gridThree_slice_upper_2357 (gridThreePadded_le_step 1178 1434 0 8179178050 (0) gridThree_slice_upper_2358 (gridThreePadded_le_zero 1178 1690))
  have hvalues : 84904246811 + (8179178050 + (0)) = 93083424861 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1179 : gridKernelSum 4096 1 [1179] ≤ 92723034036 := by
  have hh := gridThree_row_le_padded 1179 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1179 1179 2 ≤ 84872623281 + (7850410755 + (0)) := by
    exact gridThreePadded_le_step 1179 1179 1 84872623281 (7850410755 + (0)) gridThree_slice_upper_2359 (gridThreePadded_le_step 1179 1435 0 7850410755 (0) gridThree_slice_upper_2360 (gridThreePadded_le_zero 1179 1691))
  have hvalues : 84872623281 + (7850410755 + (0)) = 92723034036 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1180 : gridKernelSum 4096 1 [1180] ≤ 92036446209 := by
  have hh := gridThree_row_le_padded 1180 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1180 1180 2 ≤ 84841255546 + (7195190663 + (0)) := by
    exact gridThreePadded_le_step 1180 1180 1 84841255546 (7195190663 + (0)) gridThree_slice_upper_2361 (gridThreePadded_le_step 1180 1436 0 7195190663 (0) gridThree_slice_upper_2362 (gridThreePadded_le_zero 1180 1692))
  have hvalues : 84841255546 + (7195190663 + (0)) = 92036446209 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1181 : gridKernelSum 4096 1 [1181] ≤ 91676876406 := by
  have hh := gridThree_row_le_padded 1181 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1181 1181 2 ≤ 84810143503 + (6866732903 + (0)) := by
    exact gridThreePadded_le_step 1181 1181 1 84810143503 (6866732903 + (0)) gridThree_slice_upper_2363 (gridThreePadded_le_step 1181 1437 0 6866732903 (0) gridThree_slice_upper_2364 (gridThreePadded_le_zero 1181 1693))
  have hvalues : 84810143503 + (6866732903 + (0)) = 91676876406 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1182 : gridKernelSum 4096 1 [1182] ≤ 90991209962 := by
  have hh := gridThree_row_le_padded 1182 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1182 1182 2 ≤ 84779287015 + (6211922947 + (0)) := by
    exact gridThreePadded_le_step 1182 1182 1 84779287015 (6211922947 + (0)) gridThree_slice_upper_2365 (gridThreePadded_le_step 1182 1438 0 6211922947 (0) gridThree_slice_upper_2366 (gridThreePadded_le_zero 1182 1694))
  have hvalues : 84779287015 + (6211922947 + (0)) = 90991209962 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1183 : gridKernelSum 4096 1 [1183] ≤ 90632451445 := by
  have hh := gridThree_row_le_padded 1183 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1183 1183 2 ≤ 84748685965 + (5883765480 + (0)) := by
    exact gridThreePadded_le_step 1183 1183 1 84748685965 (5883765480 + (0)) gridThree_slice_upper_2367 (gridThreePadded_le_step 1183 1439 0 5883765480 (0) gridThree_slice_upper_2368 (gridThreePadded_le_zero 1183 1695))
  have hvalues : 84748685965 + (5883765480 + (0)) = 90632451445 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1184 : gridKernelSum 4096 1 [1184] ≤ 89947695381 := by
  have hh := gridThree_row_le_padded 1184 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1184 1184 2 ≤ 84718340238 + (5229355143 + (0)) := by
    exact gridThreePadded_le_step 1184 1184 1 84718340238 (5229355143 + (0)) gridThree_slice_upper_2369 (gridThreePadded_le_step 1184 1440 0 5229355143 (0) gridThree_slice_upper_2370 (gridThreePadded_le_zero 1184 1696))
  have hvalues : 84718340238 + (5229355143 + (0)) = 89947695381 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1185 : gridKernelSum 4096 1 [1185] ≤ 89589738480 := by
  have hh := gridThree_row_le_padded 1185 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1185 1185 2 ≤ 84688249746 + (4901488734 + (0)) := by
    exact gridThreePadded_le_step 1185 1185 1 84688249746 (4901488734 + (0)) gridThree_slice_upper_2371 (gridThreePadded_le_step 1185 1441 0 4901488734 (0) gridThree_slice_upper_2372 (gridThreePadded_le_zero 1185 1697))
  have hvalues : 84688249746 + (4901488734 + (0)) = 89589738480 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1186 : gridKernelSum 4096 1 [1186] ≤ 88905881879 := by
  have hh := gridThree_row_le_padded 1186 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1186 1186 2 ≤ 84658414361 + (4247467518 + (0)) := by
    exact gridThreePadded_le_step 1186 1186 1 84658414361 (4247467518 + (0)) gridThree_slice_upper_2373 (gridThreePadded_le_step 1186 1442 0 4247467518 (0) gridThree_slice_upper_2374 (gridThreePadded_le_zero 1186 1698))
  have hvalues : 84658414361 + (4247467518 + (0)) = 88905881879 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1187 : gridKernelSum 4096 1 [1187] ≤ 88548716923 := by
  have hh := gridThree_row_le_padded 1187 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1187 1187 2 ≤ 84628833989 + (3919882934 + (0)) := by
    exact gridThreePadded_le_step 1187 1187 1 84628833989 (3919882934 + (0)) gridThree_slice_upper_2375 (gridThreePadded_le_step 1187 1443 0 3919882934 (0) gridThree_slice_upper_2376 (gridThreePadded_le_zero 1187 1699))
  have hvalues : 84628833989 + (3919882934 + (0)) = 88548716923 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1188 : gridKernelSum 4096 1 [1188] ≤ 87865748887 := by
  have hh := gridThree_row_le_padded 1188 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1188 1188 2 ≤ 84599508551 + (3266240336 + (0)) := by
    exact gridThreePadded_le_step 1188 1188 1 84599508551 (3266240336 + (0)) gridThree_slice_upper_2377 (gridThreePadded_le_step 1188 1444 0 3266240336 (0) gridThree_slice_upper_2378 (gridThreePadded_le_zero 1188 1700))
  have hvalues : 84599508551 + (3266240336 + (0)) = 87865748887 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1189 : gridKernelSum 4096 1 [1189] ≤ 87509366283 := by
  have hh := gridThree_row_le_padded 1189 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1189 1189 2 ≤ 84570437925 + (2938928358 + (0)) := by
    exact gridThreePadded_le_step 1189 1189 1 84570437925 (2938928358 + (0)) gridThree_slice_upper_2379 (gridThreePadded_le_step 1189 1445 0 2938928358 (0) gridThree_slice_upper_2380 (gridThreePadded_le_zero 1189 1701))
  have hvalues : 84570437925 + (2938928358 + (0)) = 87509366283 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1190 : gridKernelSum 4096 1 [1190] ≤ 86827275934 := by
  have hh := gridThree_row_le_padded 1190 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1190 1190 2 ≤ 84541622037 + (2285653897 + (0)) := by
    exact gridThreePadded_le_step 1190 1190 1 84541622037 (2285653897 + (0)) gridThree_slice_upper_2381 (gridThreePadded_le_step 1190 1446 0 2285653897 (0) gridThree_slice_upper_2382 (gridThreePadded_le_zero 1190 1702))
  have hvalues : 84541622037 + (2285653897 + (0)) = 86827275934 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1191 : gridKernelSum 4096 1 [1191] ≤ 86471666104 := by
  have hh := gridThree_row_le_padded 1191 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1191 1191 2 ≤ 84513060801 + (1958605303 + (0)) := by
    exact gridThreePadded_le_step 1191 1191 1 84513060801 (1958605303 + (0)) gridThree_slice_upper_2383 (gridThreePadded_le_step 1191 1447 0 1958605303 (0) gridThree_slice_upper_2384 (gridThreePadded_le_zero 1191 1703))
  have hvalues : 84513060801 + (1958605303 + (0)) = 86471666104 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1192 : gridKernelSum 4096 1 [1192] ≤ 85790442638 := by
  have hh := gridThree_row_le_padded 1192 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1192 1192 2 ≤ 84484754144 + (1305688494 + (0)) := by
    exact gridThreePadded_le_step 1192 1192 1 84484754144 (1305688494 + (0)) gridThree_slice_upper_2385 (gridThreePadded_le_step 1192 1448 0 1305688494 (0) gridThree_slice_upper_2386 (gridThreePadded_le_zero 1192 1704))
  have hvalues : 84484754144 + (1305688494 + (0)) = 85790442638 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1193 : gridKernelSum 4096 1 [1193] ≤ 85435596038 := by
  have hh := gridThree_row_le_padded 1193 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1193 1193 2 ≤ 84456701967 + (978894071 + (0)) := by
    exact gridThreePadded_le_step 1193 1193 1 84456701967 (978894071 + (0)) gridThree_slice_upper_2387 (gridThreePadded_le_step 1193 1449 0 978894071 (0) gridThree_slice_upper_2388 (gridThreePadded_le_zero 1193 1705))
  have hvalues : 84456701967 + (978894071 + (0)) = 85435596038 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1194 : gridKernelSum 4096 1 [1194] ≤ 84755228663 := by
  have hh := gridThree_row_le_padded 1194 2 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1194 1194 2 ≤ 84428904214 + (326324449 + (0)) := by
    exact gridThreePadded_le_step 1194 1194 1 84428904214 (326324449 + (0)) gridThree_slice_upper_2389 (gridThreePadded_le_step 1194 1450 0 326324449 (0) gridThree_slice_upper_2390 (gridThreePadded_le_zero 1194 1706))
  have hvalues : 84428904214 + (326324449 + (0)) = 84755228663 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1195 : gridKernelSum 4096 1 [1195] ≤ 84401135783 := by
  have hh := gridThree_row_le_padded 1195 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1195 1195 1 ≤ 84401135783 + (0) := by
    exact gridThreePadded_le_step 1195 1195 0 84401135783 (0) gridThree_slice_upper_2391 (gridThreePadded_le_zero 1195 1451)
  have hvalues : 84401135783 + (0) = 84401135783 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1196 : gridKernelSum 4096 1 [1196] ≤ 83721613764 := by
  have hh := gridThree_row_le_padded 1196 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1196 1196 1 ≤ 83721613764 + (0) := by
    exact gridThreePadded_le_step 1196 1196 0 83721613764 (0) gridThree_slice_upper_2392 (gridThreePadded_le_zero 1196 1452)
  have hvalues : 83721613764 + (0) = 83721613764 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1197 : gridKernelSum 4096 1 [1197] ≤ 83368265137 := by
  have hh := gridThree_row_le_padded 1197 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1197 1197 1 ≤ 83368265137 + (0) := by
    exact gridThreePadded_le_step 1197 1197 0 83368265137 (0) gridThree_slice_upper_2393 (gridThreePadded_le_zero 1197 1453)
  have hvalues : 83368265137 + (0) = 83368265137 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1198 : gridKernelSum 4096 1 [1198] ≤ 82689577754 := by
  have hh := gridThree_row_le_padded 1198 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1198 1198 1 ≤ 82689577754 + (0) := by
    exact gridThreePadded_le_step 1198 1198 0 82689577754 (0) gridThree_slice_upper_2394 (gridThreePadded_le_zero 1198 1454)
  have hvalues : 82689577754 + (0) = 82689577754 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1199 : gridKernelSum 4096 1 [1199] ≤ 82336963932 := by
  have hh := gridThree_row_le_padded 1199 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1199 1199 1 ≤ 82336963932 + (0) := by
    exact gridThreePadded_le_step 1199 1199 0 82336963932 (0) gridThree_slice_upper_2395 (gridThreePadded_le_zero 1199 1455)
  have hvalues : 82336963932 + (0) = 82336963932 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1200 : gridKernelSum 4096 1 [1200] ≤ 81659100524 := by
  have hh := gridThree_row_le_padded 1200 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1200 1200 1 ≤ 81659100524 + (0) := by
    exact gridThreePadded_le_step 1200 1200 0 81659100524 (0) gridThree_slice_upper_2396 (gridThreePadded_le_zero 1200 1456)
  have hvalues : 81659100524 + (0) = 81659100524 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1201 : gridKernelSum 4096 1 [1201] ≤ 81307212105 := by
  have hh := gridThree_row_le_padded 1201 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1201 1201 1 ≤ 81307212105 + (0) := by
    exact gridThreePadded_le_step 1201 1201 0 81307212105 (0) gridThree_slice_upper_2397 (gridThreePadded_le_zero 1201 1457)
  have hvalues : 81307212105 + (0) = 81307212105 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1202 : gridKernelSum 4096 1 [1202] ≤ 80630162025 := by
  have hh := gridThree_row_le_padded 1202 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1202 1202 1 ≤ 80630162025 + (0) := by
    exact gridThreePadded_le_step 1202 1202 0 80630162025 (0) gridThree_slice_upper_2398 (gridThreePadded_le_zero 1202 1458)
  have hvalues : 80630162025 + (0) = 80630162025 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1203 : gridKernelSum 4096 1 [1203] ≤ 80278989617 := by
  have hh := gridThree_row_le_padded 1203 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1203 1203 1 ≤ 80278989617 + (0) := by
    exact gridThreePadded_le_step 1203 1203 0 80278989617 (0) gridThree_slice_upper_2399 (gridThreePadded_le_zero 1203 1459)
  have hvalues : 80278989617 + (0) = 80278989617 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1204 : gridKernelSum 4096 1 [1204] ≤ 79602742274 := by
  have hh := gridThree_row_le_padded 1204 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1204 1204 1 ≤ 79602742274 + (0) := by
    exact gridThreePadded_le_step 1204 1204 0 79602742274 (0) gridThree_slice_upper_2400 (gridThreePadded_le_zero 1204 1460)
  have hvalues : 79602742274 + (0) = 79602742274 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1205 : gridKernelSum 4096 1 [1205] ≤ 79252276553 := by
  have hh := gridThree_row_le_padded 1205 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1205 1205 1 ≤ 79252276553 + (0) := by
    exact gridThreePadded_le_step 1205 1205 0 79252276553 (0) gridThree_slice_upper_2401 (gridThreePadded_le_zero 1205 1461)
  have hvalues : 79252276553 + (0) = 79252276553 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1206 : gridKernelSum 4096 1 [1206] ≤ 78576821368 := by
  have hh := gridThree_row_le_padded 1206 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1206 1206 1 ≤ 78576821368 + (0) := by
    exact gridThreePadded_le_step 1206 1206 0 78576821368 (0) gridThree_slice_upper_2402 (gridThreePadded_le_zero 1206 1462)
  have hvalues : 78576821368 + (0) = 78576821368 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1207 : gridKernelSum 4096 1 [1207] ≤ 78227053007 := by
  have hh := gridThree_row_le_padded 1207 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1207 1207 1 ≤ 78227053007 + (0) := by
    exact gridThreePadded_le_step 1207 1207 0 78227053007 (0) gridThree_slice_upper_2403 (gridThreePadded_le_zero 1207 1463)
  have hvalues : 78227053007 + (0) = 78227053007 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1208 : gridKernelSum 4096 1 [1208] ≤ 77552379447 := by
  have hh := gridThree_row_le_padded 1208 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1208 1208 1 ≤ 77552379447 + (0) := by
    exact gridThreePadded_le_step 1208 1208 0 77552379447 (0) gridThree_slice_upper_2404 (gridThreePadded_le_zero 1208 1464)
  have hvalues : 77552379447 + (0) = 77552379447 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1209 : gridKernelSum 4096 1 [1209] ≤ 77203299149 := by
  have hh := gridThree_row_le_padded 1209 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1209 1209 1 ≤ 77203299149 + (0) := by
    exact gridThreePadded_le_step 1209 1209 0 77203299149 (0) gridThree_slice_upper_2405 (gridThreePadded_le_zero 1209 1465)
  have hvalues : 77203299149 + (0) = 77203299149 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1210 : gridKernelSum 4096 1 [1210] ≤ 76529396740 := by
  have hh := gridThree_row_le_padded 1210 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1210 1210 1 ≤ 76529396740 + (0) := by
    exact gridThreePadded_le_step 1210 1210 0 76529396740 (0) gridThree_slice_upper_2406 (gridThreePadded_le_zero 1210 1466)
  have hvalues : 76529396740 + (0) = 76529396740 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1211 : gridKernelSum 4096 1 [1211] ≤ 76180995243 := by
  have hh := gridThree_row_le_padded 1211 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1211 1211 1 ≤ 76180995243 + (0) := by
    exact gridThreePadded_le_step 1211 1211 0 76180995243 (0) gridThree_slice_upper_2407 (gridThreePadded_le_zero 1211 1467)
  have hvalues : 76180995243 + (0) = 76180995243 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1212 : gridKernelSum 4096 1 [1212] ≤ 75507853502 := by
  have hh := gridThree_row_le_padded 1212 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1212 1212 1 ≤ 75507853502 + (0) := by
    exact gridThreePadded_le_step 1212 1212 0 75507853502 (0) gridThree_slice_upper_2408 (gridThreePadded_le_zero 1212 1468)
  have hvalues : 75507853502 + (0) = 75507853502 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1213 : gridKernelSum 4096 1 [1213] ≤ 75160121589 := by
  have hh := gridThree_row_le_padded 1213 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1213 1213 1 ≤ 75160121589 + (0) := by
    exact gridThreePadded_le_step 1213 1213 0 75160121589 (0) gridThree_slice_upper_2409 (gridThreePadded_le_zero 1213 1469)
  have hvalues : 75160121589 + (0) = 75160121589 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1214 : gridKernelSum 4096 1 [1214] ≤ 74487730074 := by
  have hh := gridThree_row_le_padded 1214 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1214 1214 1 ≤ 74487730074 + (0) := by
    exact gridThreePadded_le_step 1214 1214 0 74487730074 (0) gridThree_slice_upper_2410 (gridThreePadded_le_zero 1214 1470)
  have hvalues : 74487730074 + (0) = 74487730074 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1215 : gridKernelSum 4096 1 [1215] ≤ 74140658542 := by
  have hh := gridThree_row_le_padded 1215 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1215 1215 1 ≤ 74140658542 + (0) := by
    exact gridThreePadded_le_step 1215 1215 0 74140658542 (0) gridThree_slice_upper_2411 (gridThreePadded_le_zero 1215 1471)
  have hvalues : 74140658542 + (0) = 74140658542 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1216 : gridKernelSum 4096 1 [1216] ≤ 73469006852 := by
  have hh := gridThree_row_le_padded 1216 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1216 1216 1 ≤ 73469006852 + (0) := by
    exact gridThreePadded_le_step 1216 1216 0 73469006852 (0) gridThree_slice_upper_2412 (gridThreePadded_le_zero 1216 1472)
  have hvalues : 73469006852 + (0) = 73469006852 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1217 : gridKernelSum 4096 1 [1217] ≤ 73122586523 := by
  have hh := gridThree_row_le_padded 1217 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1217 1217 1 ≤ 73122586523 + (0) := by
    exact gridThreePadded_le_step 1217 1217 0 73122586523 (0) gridThree_slice_upper_2413 (gridThreePadded_le_zero 1217 1473)
  have hvalues : 73122586523 + (0) = 73122586523 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1218 : gridKernelSum 4096 1 [1218] ≤ 72451664266 := by
  have hh := gridThree_row_le_padded 1218 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1218 1218 1 ≤ 72451664266 + (0) := by
    exact gridThreePadded_le_step 1218 1218 0 72451664266 (0) gridThree_slice_upper_2414 (gridThreePadded_le_zero 1218 1474)
  have hvalues : 72451664266 + (0) = 72451664266 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1219 : gridKernelSum 4096 1 [1219] ≤ 72105886001 := by
  have hh := gridThree_row_le_padded 1219 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1219 1219 1 ≤ 72105886001 + (0) := by
    exact gridThreePadded_le_step 1219 1219 0 72105886001 (0) gridThree_slice_upper_2415 (gridThreePadded_le_zero 1219 1475)
  have hvalues : 72105886001 + (0) = 72105886001 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1220 : gridKernelSum 4096 1 [1220] ≤ 71435682852 := by
  have hh := gridThree_row_le_padded 1220 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1220 1220 1 ≤ 71435682852 + (0) := by
    exact gridThreePadded_le_step 1220 1220 0 71435682852 (0) gridThree_slice_upper_2416 (gridThreePadded_le_zero 1220 1476)
  have hvalues : 71435682852 + (0) = 71435682852 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1221 : gridKernelSum 4096 1 [1221] ≤ 71090537525 := by
  have hh := gridThree_row_le_padded 1221 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1221 1221 1 ≤ 71090537525 + (0) := by
    exact gridThreePadded_le_step 1221 1221 0 71090537525 (0) gridThree_slice_upper_2417 (gridThreePadded_le_zero 1221 1477)
  have hvalues : 71090537525 + (0) = 71090537525 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1222 : gridKernelSum 4096 1 [1222] ≤ 70421043157 := by
  have hh := gridThree_row_le_padded 1222 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1222 1222 1 ≤ 70421043157 + (0) := by
    exact gridThreePadded_le_step 1222 1222 0 70421043157 (0) gridThree_slice_upper_2418 (gridThreePadded_le_zero 1222 1478)
  have hvalues : 70421043157 + (0) = 70421043157 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1223 : gridKernelSum 4096 1 [1223] ≤ 70076521662 := by
  have hh := gridThree_row_le_padded 1223 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1223 1223 1 ≤ 70076521662 + (0) := by
    exact gridThreePadded_le_step 1223 1223 0 70076521662 (0) gridThree_slice_upper_2419 (gridThreePadded_le_zero 1223 1479)
  have hvalues : 70076521662 + (0) = 70076521662 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1224 : gridKernelSum 4096 1 [1224] ≤ 69407725793 := by
  have hh := gridThree_row_le_padded 1224 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1224 1224 1 ≤ 69407725793 + (0) := by
    exact gridThreePadded_le_step 1224 1224 0 69407725793 (0) gridThree_slice_upper_2420 (gridThreePadded_le_zero 1224 1480)
  have hvalues : 69407725793 + (0) = 69407725793 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1225 : gridKernelSum 4096 1 [1225] ≤ 69063819075 := by
  have hh := gridThree_row_le_padded 1225 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1225 1225 1 ≤ 69063819075 + (0) := by
    exact gridThreePadded_le_step 1225 1225 0 69063819075 (0) gridThree_slice_upper_2421 (gridThreePadded_le_zero 1225 1481)
  have hvalues : 69063819075 + (0) = 69063819075 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1226 : gridKernelSum 4096 1 [1226] ≤ 68395711435 := by
  have hh := gridThree_row_le_padded 1226 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1226 1226 1 ≤ 68395711435 + (0) := by
    exact gridThreePadded_le_step 1226 1226 0 68395711435 (0) gridThree_slice_upper_2422 (gridThreePadded_le_zero 1226 1482)
  have hvalues : 68395711435 + (0) = 68395711435 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1227 : gridKernelSum 4096 1 [1227] ≤ 68052410429 := by
  have hh := gridThree_row_le_padded 1227 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1227 1227 1 ≤ 68052410429 + (0) := by
    exact gridThreePadded_le_step 1227 1227 0 68052410429 (0) gridThree_slice_upper_2423 (gridThreePadded_le_zero 1227 1483)
  have hvalues : 68052410429 + (0) = 68052410429 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1228 : gridKernelSum 4096 1 [1228] ≤ 67384980795 := by
  have hh := gridThree_row_le_padded 1228 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1228 1228 1 ≤ 67384980795 + (0) := by
    exact gridThreePadded_le_step 1228 1228 0 67384980795 (0) gridThree_slice_upper_2424 (gridThreePadded_le_zero 1228 1484)
  have hvalues : 67384980795 + (0) = 67384980795 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1229 : gridKernelSum 4096 1 [1229] ≤ 67042276491 := by
  have hh := gridThree_row_le_padded 1229 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1229 1229 1 ≤ 67042276491 + (0) := by
    exact gridThreePadded_le_step 1229 1229 0 67042276491 (0) gridThree_slice_upper_2425 (gridThreePadded_le_zero 1229 1485)
  have hvalues : 67042276491 + (0) = 67042276491 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1230 : gridKernelSum 4096 1 [1230] ≤ 66375514654 := by
  have hh := gridThree_row_le_padded 1230 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1230 1230 1 ≤ 66375514654 + (0) := by
    exact gridThreePadded_le_step 1230 1230 0 66375514654 (0) gridThree_slice_upper_2426 (gridThreePadded_le_zero 1230 1486)
  have hvalues : 66375514654 + (0) = 66375514654 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1231 : gridKernelSum 4096 1 [1231] ≤ 66033398052 := by
  have hh := gridThree_row_le_padded 1231 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1231 1231 1 ≤ 66033398052 + (0) := by
    exact gridThreePadded_le_step 1231 1231 0 66033398052 (0) gridThree_slice_upper_2427 (gridThreePadded_le_zero 1231 1487)
  have hvalues : 66033398052 + (0) = 66033398052 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1232 : gridKernelSum 4096 1 [1232] ≤ 65367293824 := by
  have hh := gridThree_row_le_padded 1232 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1232 1232 1 ≤ 65367293824 + (0) := by
    exact gridThreePadded_le_step 1232 1232 0 65367293824 (0) gridThree_slice_upper_2428 (gridThreePadded_le_zero 1232 1488)
  have hvalues : 65367293824 + (0) = 65367293824 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1233 : gridKernelSum 4096 1 [1233] ≤ 65025755934 := by
  have hh := gridThree_row_le_padded 1233 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1233 1233 1 ≤ 65025755934 + (0) := by
    exact gridThreePadded_le_step 1233 1233 0 65025755934 (0) gridThree_slice_upper_2429 (gridThreePadded_le_zero 1233 1489)
  have hvalues : 65025755934 + (0) = 65025755934 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1234 : gridKernelSum 4096 1 [1234] ≤ 64360299167 := by
  have hh := gridThree_row_le_padded 1234 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1234 1234 1 ≤ 64360299167 + (0) := by
    exact gridThreePadded_le_step 1234 1234 0 64360299167 (0) gridThree_slice_upper_2430 (gridThreePadded_le_zero 1234 1490)
  have hvalues : 64360299167 + (0) = 64360299167 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1235 : gridKernelSum 4096 1 [1235] ≤ 64019331044 := by
  have hh := gridThree_row_le_padded 1235 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1235 1235 1 ≤ 64019331044 + (0) := by
    exact gridThreePadded_le_step 1235 1235 0 64019331044 (0) gridThree_slice_upper_2431 (gridThreePadded_le_zero 1235 1491)
  have hvalues : 64019331044 + (0) = 64019331044 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1236 : gridKernelSum 4096 1 [1236] ≤ 63354511609 := by
  have hh := gridThree_row_le_padded 1236 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1236 1236 1 ≤ 63354511609 + (0) := by
    exact gridThreePadded_le_step 1236 1236 0 63354511609 (0) gridThree_slice_upper_2432 (gridThreePadded_le_zero 1236 1492)
  have hvalues : 63354511609 + (0) = 63354511609 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1237 : gridKernelSum 4096 1 [1237] ≤ 63014104308 := by
  have hh := gridThree_row_le_padded 1237 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1237 1237 1 ≤ 63014104308 + (0) := by
    exact gridThreePadded_le_step 1237 1237 0 63014104308 (0) gridThree_slice_upper_2433 (gridThreePadded_le_zero 1237 1493)
  have hvalues : 63014104308 + (0) = 63014104308 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1238 : gridKernelSum 4096 1 [1238] ≤ 62349912097 := by
  have hh := gridThree_row_le_padded 1238 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1238 1238 1 ≤ 62349912097 + (0) := by
    exact gridThreePadded_le_step 1238 1238 0 62349912097 (0) gridThree_slice_upper_2434 (gridThreePadded_le_zero 1238 1494)
  have hvalues : 62349912097 + (0) = 62349912097 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1239 : gridKernelSum 4096 1 [1239] ≤ 62010056703 := by
  have hh := gridThree_row_le_padded 1239 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1239 1239 1 ≤ 62010056703 + (0) := by
    exact gridThreePadded_le_step 1239 1239 0 62010056703 (0) gridThree_slice_upper_2435 (gridThreePadded_le_zero 1239 1495)
  have hvalues : 62010056703 + (0) = 62010056703 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1240 : gridKernelSum 4096 1 [1240] ≤ 61346481640 := by
  have hh := gridThree_row_le_padded 1240 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1240 1240 1 ≤ 61346481640 + (0) := by
    exact gridThreePadded_le_step 1240 1240 0 61346481640 (0) gridThree_slice_upper_2436 (gridThreePadded_le_zero 1240 1496)
  have hvalues : 61346481640 + (0) = 61346481640 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1241 : gridKernelSum 4096 1 [1241] ≤ 61007169260 := by
  have hh := gridThree_row_le_padded 1241 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1241 1241 1 ≤ 61007169260 + (0) := by
    exact gridThreePadded_le_step 1241 1241 0 61007169260 (0) gridThree_slice_upper_2437 (gridThreePadded_le_zero 1241 1497)
  have hvalues : 61007169260 + (0) = 61007169260 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1242 : gridKernelSum 4096 1 [1242] ≤ 60344201270 := by
  have hh := gridThree_row_le_padded 1242 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1242 1242 1 ≤ 60344201270 + (0) := by
    exact gridThreePadded_le_step 1242 1242 0 60344201270 (0) gridThree_slice_upper_2438 (gridThreePadded_le_zero 1242 1498)
  have hvalues : 60344201270 + (0) = 60344201270 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1243 : gridKernelSum 4096 1 [1243] ≤ 60005423039 := by
  have hh := gridThree_row_le_padded 1243 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1243 1243 1 ≤ 60005423039 + (0) := by
    exact gridThreePadded_le_step 1243 1243 0 60005423039 (0) gridThree_slice_upper_2439 (gridThreePadded_le_zero 1243 1499)
  have hvalues : 60005423039 + (0) = 60005423039 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1244 : gridKernelSum 4096 1 [1244] ≤ 59343052094 := by
  have hh := gridThree_row_le_padded 1244 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1244 1244 1 ≤ 59343052094 + (0) := by
    exact gridThreePadded_le_step 1244 1244 0 59343052094 (0) gridThree_slice_upper_2440 (gridThreePadded_le_zero 1244 1500)
  have hvalues : 59343052094 + (0) = 59343052094 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1245 : gridKernelSum 4096 1 [1245] ≤ 59004799152 := by
  have hh := gridThree_row_le_padded 1245 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1245 1245 1 ≤ 59004799152 + (0) := by
    exact gridThreePadded_le_step 1245 1245 0 59004799152 (0) gridThree_slice_upper_2441 (gridThreePadded_le_zero 1245 1501)
  have hvalues : 59004799152 + (0) = 59004799152 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1246 : gridKernelSum 4096 1 [1246] ≤ 58343015238 := by
  have hh := gridThree_row_le_padded 1246 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1246 1246 1 ≤ 58343015238 + (0) := by
    exact gridThreePadded_le_step 1246 1246 0 58343015238 (0) gridThree_slice_upper_2442 (gridThreePadded_le_zero 1246 1502)
  have hvalues : 58343015238 + (0) = 58343015238 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1247 : gridKernelSum 4096 1 [1247] ≤ 58005278727 := by
  have hh := gridThree_row_le_padded 1247 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1247 1247 1 ≤ 58005278727 + (0) := by
    exact gridThreePadded_le_step 1247 1247 0 58005278727 (0) gridThree_slice_upper_2443 (gridThreePadded_le_zero 1247 1503)
  have hvalues : 58005278727 + (0) = 58005278727 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1248 : gridKernelSum 4096 1 [1248] ≤ 57344071838 := by
  have hh := gridThree_row_le_padded 1248 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1248 1248 1 ≤ 57344071838 + (0) := by
    exact gridThreePadded_le_step 1248 1248 0 57344071838 (0) gridThree_slice_upper_2444 (gridThreePadded_le_zero 1248 1504)
  have hvalues : 57344071838 + (0) = 57344071838 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1249 : gridKernelSum 4096 1 [1249] ≤ 57006842978 := by
  have hh := gridThree_row_le_padded 1249 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1249 1249 1 ≤ 57006842978 + (0) := by
    exact gridThreePadded_le_step 1249 1249 0 57006842978 (0) gridThree_slice_upper_2445 (gridThreePadded_le_zero 1249 1505)
  have hvalues : 57006842978 + (0) = 57006842978 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1250 : gridKernelSum 4096 1 [1250] ≤ 56346203140 := by
  have hh := gridThree_row_le_padded 1250 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1250 1250 1 ≤ 56346203140 + (0) := by
    exact gridThreePadded_le_step 1250 1250 0 56346203140 (0) gridThree_slice_upper_2446 (gridThreePadded_le_zero 1250 1506)
  have hvalues : 56346203140 + (0) = 56346203140 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1251 : gridKernelSum 4096 1 [1251] ≤ 56009473104 := by
  have hh := gridThree_row_le_padded 1251 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1251 1251 1 ≤ 56009473104 + (0) := by
    exact gridThreePadded_le_step 1251 1251 0 56009473104 (0) gridThree_slice_upper_2447 (gridThreePadded_le_zero 1251 1507)
  have hvalues : 56009473104 + (0) = 56009473104 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1252 : gridKernelSum 4096 1 [1252] ≤ 55349390362 := by
  have hh := gridThree_row_le_padded 1252 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1252 1252 1 ≤ 55349390362 + (0) := by
    exact gridThreePadded_le_step 1252 1252 0 55349390362 (0) gridThree_slice_upper_2448 (gridThreePadded_le_zero 1252 1508)
  have hvalues : 55349390362 + (0) = 55349390362 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1253 : gridKernelSum 4096 1 [1253] ≤ 55013150371 := by
  have hh := gridThree_row_le_padded 1253 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1253 1253 1 ≤ 55013150371 + (0) := by
    exact gridThreePadded_le_step 1253 1253 0 55013150371 (0) gridThree_slice_upper_2449 (gridThreePadded_le_zero 1253 1509)
  have hvalues : 55013150371 + (0) = 55013150371 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1254 : gridKernelSum 4096 1 [1254] ≤ 54353614792 := by
  have hh := gridThree_row_le_padded 1254 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1254 1254 1 ≤ 54353614792 + (0) := by
    exact gridThreePadded_le_step 1254 1254 0 54353614792 (0) gridThree_slice_upper_2450 (gridThreePadded_le_zero 1254 1510)
  have hvalues : 54353614792 + (0) = 54353614792 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1255 : gridKernelSum 4096 1 [1255] ≤ 54017856076 := by
  have hh := gridThree_row_le_padded 1255 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1255 1255 1 ≤ 54017856076 + (0) := by
    exact gridThreePadded_le_step 1255 1255 0 54017856076 (0) gridThree_slice_upper_2451 (gridThreePadded_le_zero 1255 1511)
  have hvalues : 54017856076 + (0) = 54017856076 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1256 : gridKernelSum 4096 1 [1256] ≤ 53358857754 := by
  have hh := gridThree_row_le_padded 1256 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1256 1256 1 ≤ 53358857754 + (0) := by
    exact gridThreePadded_le_step 1256 1256 0 53358857754 (0) gridThree_slice_upper_2452 (gridThreePadded_le_zero 1256 1512)
  have hvalues : 53358857754 + (0) = 53358857754 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1257 : gridKernelSum 4096 1 [1257] ≤ 53023571549 := by
  have hh := gridThree_row_le_padded 1257 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1257 1257 1 ≤ 53023571549 + (0) := by
    exact gridThreePadded_le_step 1257 1257 0 53023571549 (0) gridThree_slice_upper_2453 (gridThreePadded_le_zero 1257 1513)
  have hvalues : 53023571549 + (0) = 53023571549 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1258 : gridKernelSum 4096 1 [1258] ≤ 52365100566 := by
  have hh := gridThree_row_le_padded 1258 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1258 1258 1 ≤ 52365100566 + (0) := by
    exact gridThreePadded_le_step 1258 1258 0 52365100566 (0) gridThree_slice_upper_2454 (gridThreePadded_le_zero 1258 1514)
  have hvalues : 52365100566 + (0) = 52365100566 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1259 : gridKernelSum 4096 1 [1259] ≤ 52030278149 := by
  have hh := gridThree_row_le_padded 1259 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1259 1259 1 ≤ 52030278149 + (0) := by
    exact gridThreePadded_le_step 1259 1259 0 52030278149 (0) gridThree_slice_upper_2455 (gridThreePadded_le_zero 1259 1515)
  have hvalues : 52030278149 + (0) = 52030278149 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1260 : gridKernelSum 4096 1 [1260] ≤ 51372324625 := by
  have hh := gridThree_row_le_padded 1260 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1260 1260 1 ≤ 51372324625 + (0) := by
    exact gridThreePadded_le_step 1260 1260 0 51372324625 (0) gridThree_slice_upper_2456 (gridThreePadded_le_zero 1260 1516)
  have hvalues : 51372324625 + (0) = 51372324625 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1261 : gridKernelSum 4096 1 [1261] ≤ 51037957259 := by
  have hh := gridThree_row_le_padded 1261 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1261 1261 1 ≤ 51037957259 + (0) := by
    exact gridThreePadded_le_step 1261 1261 0 51037957259 (0) gridThree_slice_upper_2457 (gridThreePadded_le_zero 1261 1517)
  have hvalues : 51037957259 + (0) = 51037957259 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1262 : gridKernelSum 4096 1 [1262] ≤ 50380511339 := by
  have hh := gridThree_row_le_padded 1262 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1262 1262 1 ≤ 50380511339 + (0) := by
    exact gridThreePadded_le_step 1262 1262 0 50380511339 (0) gridThree_slice_upper_2458 (gridThreePadded_le_zero 1262 1518)
  have hvalues : 50380511339 + (0) = 50380511339 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1263 : gridKernelSum 4096 1 [1263] ≤ 50046590311 := by
  have hh := gridThree_row_le_padded 1263 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1263 1263 1 ≤ 50046590311 + (0) := by
    exact gridThreePadded_le_step 1263 1263 0 50046590311 (0) gridThree_slice_upper_2459 (gridThreePadded_le_zero 1263 1519)
  have hvalues : 50046590311 + (0) = 50046590311 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1264 : gridKernelSum 4096 1 [1264] ≤ 49389642148 := by
  have hh := gridThree_row_le_padded 1264 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1264 1264 1 ≤ 49389642148 + (0) := by
    exact gridThreePadded_le_step 1264 1264 0 49389642148 (0) gridThree_slice_upper_2460 (gridThreePadded_le_zero 1264 1520)
  have hvalues : 49389642148 + (0) = 49389642148 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1265 : gridKernelSum 4096 1 [1265] ≤ 49056158765 := by
  have hh := gridThree_row_le_padded 1265 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1265 1265 1 ≤ 49056158765 + (0) := by
    exact gridThreePadded_le_step 1265 1265 0 49056158765 (0) gridThree_slice_upper_2461 (gridThreePadded_le_zero 1265 1521)
  have hvalues : 49056158765 + (0) = 49056158765 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1266 : gridKernelSum 4096 1 [1266] ≤ 48399698510 := by
  have hh := gridThree_row_le_padded 1266 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1266 1266 1 ≤ 48399698510 + (0) := by
    exact gridThreePadded_le_step 1266 1266 0 48399698510 (0) gridThree_slice_upper_2462 (gridThreePadded_le_zero 1266 1522)
  have hvalues : 48399698510 + (0) = 48399698510 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1267 : gridKernelSum 4096 1 [1267] ≤ 48066644082 := by
  have hh := gridThree_row_le_padded 1267 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1267 1267 1 ≤ 48066644082 + (0) := by
    exact gridThreePadded_le_step 1267 1267 0 48066644082 (0) gridThree_slice_upper_2463 (gridThreePadded_le_zero 1267 1523)
  have hvalues : 48066644082 + (0) = 48066644082 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1268 : gridKernelSum 4096 1 [1268] ≤ 47410661932 := by
  have hh := gridThree_row_le_padded 1268 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1268 1268 1 ≤ 47410661932 + (0) := by
    exact gridThreePadded_le_step 1268 1268 0 47410661932 (0) gridThree_slice_upper_2464 (gridThreePadded_le_zero 1268 1524)
  have hvalues : 47410661932 + (0) = 47410661932 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1269 : gridKernelSum 4096 1 [1269] ≤ 47078027793 := by
  have hh := gridThree_row_le_padded 1269 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1269 1269 1 ≤ 47078027793 + (0) := by
    exact gridThreePadded_le_step 1269 1269 0 47078027793 (0) gridThree_slice_upper_2465 (gridThreePadded_le_zero 1269 1525)
  have hvalues : 47078027793 + (0) = 47078027793 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1270 : gridKernelSum 4096 1 [1270] ≤ 46422513931 := by
  have hh := gridThree_row_le_padded 1270 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1270 1270 1 ≤ 46422513931 + (0) := by
    exact gridThreePadded_le_step 1270 1270 0 46422513931 (0) gridThree_slice_upper_2466 (gridThreePadded_le_zero 1270 1526)
  have hvalues : 46422513931 + (0) = 46422513931 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1271 : gridKernelSum 4096 1 [1271] ≤ 46090291419 := by
  have hh := gridThree_row_le_padded 1271 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1271 1271 1 ≤ 46090291419 + (0) := by
    exact gridThreePadded_le_step 1271 1271 0 46090291419 (0) gridThree_slice_upper_2467 (gridThreePadded_le_zero 1271 1527)
  have hvalues : 46090291419 + (0) = 46090291419 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1272 : gridKernelSum 4096 1 [1272] ≤ 45435236054 := by
  have hh := gridThree_row_le_padded 1272 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1272 1272 1 ≤ 45435236054 + (0) := by
    exact gridThreePadded_le_step 1272 1272 0 45435236054 (0) gridThree_slice_upper_2468 (gridThreePadded_le_zero 1272 1528)
  have hvalues : 45435236054 + (0) = 45435236054 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1273 : gridKernelSum 4096 1 [1273] ≤ 45103416512 := by
  have hh := gridThree_row_le_padded 1273 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1273 1273 1 ≤ 45103416512 + (0) := by
    exact gridThreePadded_le_step 1273 1273 0 45103416512 (0) gridThree_slice_upper_2469 (gridThreePadded_le_zero 1273 1529)
  have hvalues : 45103416512 + (0) = 45103416512 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1274 : gridKernelSum 4096 1 [1274] ≤ 44448809874 := by
  have hh := gridThree_row_le_padded 1274 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1274 1274 1 ≤ 44448809874 + (0) := by
    exact gridThreePadded_le_step 1274 1274 0 44448809874 (0) gridThree_slice_upper_2470 (gridThreePadded_le_zero 1274 1530)
  have hvalues : 44448809874 + (0) = 44448809874 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1275 : gridKernelSum 4096 1 [1275] ≤ 44117384660 := by
  have hh := gridThree_row_le_padded 1275 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1275 1275 1 ≤ 44117384660 + (0) := by
    exact gridThreePadded_le_step 1275 1275 0 44117384660 (0) gridThree_slice_upper_2471 (gridThreePadded_le_zero 1275 1531)
  have hvalues : 44117384660 + (0) = 44117384660 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1276 : gridKernelSum 4096 1 [1276] ≤ 43463216984 := by
  have hh := gridThree_row_le_padded 1276 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1276 1276 1 ≤ 43463216984 + (0) := by
    exact gridThreePadded_le_step 1276 1276 0 43463216984 (0) gridThree_slice_upper_2472 (gridThreePadded_le_zero 1276 1532)
  have hvalues : 43463216984 + (0) = 43463216984 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1277 : gridKernelSum 4096 1 [1277] ≤ 43132177460 := by
  have hh := gridThree_row_le_padded 1277 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1277 1277 1 ≤ 43132177460 + (0) := by
    exact gridThreePadded_le_step 1277 1277 0 43132177460 (0) gridThree_slice_upper_2473 (gridThreePadded_le_zero 1277 1533)
  have hvalues : 43132177460 + (0) = 43132177460 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1278 : gridKernelSum 4096 1 [1278] ≤ 42478439000 := by
  have hh := gridThree_row_le_padded 1278 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1278 1278 1 ≤ 42478439000 + (0) := by
    exact gridThreePadded_le_step 1278 1278 0 42478439000 (0) gridThree_slice_upper_2474 (gridThreePadded_le_zero 1278 1534)
  have hvalues : 42478439000 + (0) = 42478439000 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1279 : gridKernelSum 4096 1 [1279] ≤ 42147776558 := by
  have hh := gridThree_row_le_padded 1279 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1279 1279 1 ≤ 42147776558 + (0) := by
    exact gridThreePadded_le_step 1279 1279 0 42147776558 (0) gridThree_slice_upper_2475 (gridThreePadded_le_zero 1279 1535)
  have hvalues : 42147776558 + (0) = 42147776558 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1280 : gridKernelSum 4096 1 [1280] ≤ 41494457549 := by
  have hh := gridThree_row_le_padded 1280 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1280 1280 1 ≤ 41494457549 + (0) := by
    exact gridThreePadded_le_step 1280 1280 0 41494457549 (0) gridThree_slice_upper_2476 (gridThreePadded_le_zero 1280 1536)
  have hvalues : 41494457549 + (0) = 41494457549 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1281 : gridKernelSum 4096 1 [1281] ≤ 41164163567 := by
  have hh := gridThree_row_le_padded 1281 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1281 1281 1 ≤ 41164163567 + (0) := by
    exact gridThreePadded_le_step 1281 1281 0 41164163567 (0) gridThree_slice_upper_2477 (gridThreePadded_le_zero 1281 1537)
  have hvalues : 41164163567 + (0) = 41164163567 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1282 : gridKernelSum 4096 1 [1282] ≤ 40511254297 := by
  have hh := gridThree_row_le_padded 1282 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1282 1282 1 ≤ 40511254297 + (0) := by
    exact gridThreePadded_le_step 1282 1282 0 40511254297 (0) gridThree_slice_upper_2478 (gridThreePadded_le_zero 1282 1538)
  have hvalues : 40511254297 + (0) = 40511254297 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1283 : gridKernelSum 4096 1 [1283] ≤ 40181320168 := by
  have hh := gridThree_row_le_padded 1283 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1283 1283 1 ≤ 40181320168 + (0) := by
    exact gridThreePadded_le_step 1283 1283 0 40181320168 (0) gridThree_slice_upper_2479 (gridThreePadded_le_zero 1283 1539)
  have hvalues : 40181320168 + (0) = 40181320168 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1284 : gridKernelSum 4096 1 [1284] ≤ 39528810911 := by
  have hh := gridThree_row_le_padded 1284 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1284 1284 1 ≤ 39528810911 + (0) := by
    exact gridThreePadded_le_step 1284 1284 0 39528810911 (0) gridThree_slice_upper_2480 (gridThreePadded_le_zero 1284 1540)
  have hvalues : 39528810911 + (0) = 39528810911 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1285 : gridKernelSum 4096 1 [1285] ≤ 39199228040 := by
  have hh := gridThree_row_le_padded 1285 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1285 1285 1 ≤ 39199228040 + (0) := by
    exact gridThreePadded_le_step 1285 1285 0 39199228040 (0) gridThree_slice_upper_2481 (gridThreePadded_le_zero 1285 1541)
  have hvalues : 39199228040 + (0) = 39199228040 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1286 : gridKernelSum 4096 1 [1286] ≤ 38547109088 := by
  have hh := gridThree_row_le_padded 1286 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1286 1286 1 ≤ 38547109088 + (0) := by
    exact gridThreePadded_le_step 1286 1286 0 38547109088 (0) gridThree_slice_upper_2482 (gridThreePadded_le_zero 1286 1542)
  have hvalues : 38547109088 + (0) = 38547109088 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1287 : gridKernelSum 4096 1 [1287] ≤ 38217868878 := by
  have hh := gridThree_row_le_padded 1287 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1287 1287 1 ≤ 38217868878 + (0) := by
    exact gridThreePadded_le_step 1287 1287 0 38217868878 (0) gridThree_slice_upper_2483 (gridThreePadded_le_zero 1287 1543)
  have hvalues : 38217868878 + (0) = 38217868878 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1288 : gridKernelSum 4096 1 [1288] ≤ 37566130516 := by
  have hh := gridThree_row_le_padded 1288 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1288 1288 1 ≤ 37566130516 + (0) := by
    exact gridThreePadded_le_step 1288 1288 0 37566130516 (0) gridThree_slice_upper_2484 (gridThreePadded_le_zero 1288 1544)
  have hvalues : 37566130516 + (0) = 37566130516 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1289 : gridKernelSum 4096 1 [1289] ≤ 37237224389 := by
  have hh := gridThree_row_le_padded 1289 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1289 1289 1 ≤ 37237224389 + (0) := by
    exact gridThreePadded_le_step 1289 1289 0 37237224389 (0) gridThree_slice_upper_2485 (gridThreePadded_le_zero 1289 1545)
  have hvalues : 37237224389 + (0) = 37237224389 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1290 : gridKernelSum 4096 1 [1290] ≤ 36585856930 := by
  have hh := gridThree_row_le_padded 1290 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1290 1290 1 ≤ 36585856930 + (0) := by
    exact gridThreePadded_le_step 1290 1290 0 36585856930 (0) gridThree_slice_upper_2486 (gridThreePadded_le_zero 1290 1546)
  have hvalues : 36585856930 + (0) = 36585856930 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1291 : gridKernelSum 4096 1 [1291] ≤ 36257276304 := by
  have hh := gridThree_row_le_padded 1291 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1291 1291 1 ≤ 36257276304 + (0) := by
    exact gridThreePadded_le_step 1291 1291 0 36257276304 (0) gridThree_slice_upper_2487 (gridThreePadded_le_zero 1291 1547)
  have hvalues : 36257276304 + (0) = 36257276304 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1292 : gridKernelSum 4096 1 [1292] ≤ 35606270063 := by
  have hh := gridThree_row_le_padded 1292 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1292 1292 1 ≤ 35606270063 + (0) := by
    exact gridThreePadded_le_step 1292 1292 0 35606270063 (0) gridThree_slice_upper_2488 (gridThreePadded_le_zero 1292 1548)
  have hvalues : 35606270063 + (0) = 35606270063 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1293 : gridKernelSum 4096 1 [1293] ≤ 35278006351 := by
  have hh := gridThree_row_le_padded 1293 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1293 1293 1 ≤ 35278006351 + (0) := by
    exact gridThreePadded_le_step 1293 1293 0 35278006351 (0) gridThree_slice_upper_2489 (gridThreePadded_le_zero 1293 1549)
  have hvalues : 35278006351 + (0) = 35278006351 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1294 : gridKernelSum 4096 1 [1294] ≤ 34627351648 := by
  have hh := gridThree_row_le_padded 1294 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1294 1294 1 ≤ 34627351648 + (0) := by
    exact gridThreePadded_le_step 1294 1294 0 34627351648 (0) gridThree_slice_upper_2490 (gridThreePadded_le_zero 1294 1550)
  have hvalues : 34627351648 + (0) = 34627351648 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1295 : gridKernelSum 4096 1 [1295] ≤ 34299396286 := by
  have hh := gridThree_row_le_padded 1295 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1295 1295 1 ≤ 34299396286 + (0) := by
    exact gridThreePadded_le_step 1295 1295 0 34299396286 (0) gridThree_slice_upper_2491 (gridThreePadded_le_zero 1295 1551)
  have hvalues : 34299396286 + (0) = 34299396286 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1296 : gridKernelSum 4096 1 [1296] ≤ 33649083447 := by
  have hh := gridThree_row_le_padded 1296 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1296 1296 1 ≤ 33649083447 + (0) := by
    exact gridThreePadded_le_step 1296 1296 0 33649083447 (0) gridThree_slice_upper_2492 (gridThreePadded_le_zero 1296 1552)
  have hvalues : 33649083447 + (0) = 33649083447 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1297 : gridKernelSum 4096 1 [1297] ≤ 33321427868 := by
  have hh := gridThree_row_le_padded 1297 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1297 1297 1 ≤ 33321427868 + (0) := by
    exact gridThreePadded_le_step 1297 1297 0 33321427868 (0) gridThree_slice_upper_2493 (gridThreePadded_le_zero 1297 1553)
  have hvalues : 33321427868 + (0) = 33321427868 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1298 : gridKernelSum 4096 1 [1298] ≤ 32671447231 := by
  have hh := gridThree_row_le_padded 1298 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1298 1298 1 ≤ 32671447231 + (0) := by
    exact gridThreePadded_le_step 1298 1298 0 32671447231 (0) gridThree_slice_upper_2494 (gridThreePadded_le_zero 1298 1554)
  have hvalues : 32671447231 + (0) = 32671447231 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1299 : gridKernelSum 4096 1 [1299] ≤ 32344082873 := by
  have hh := gridThree_row_le_padded 1299 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1299 1299 1 ≤ 32344082873 + (0) := by
    exact gridThreePadded_le_step 1299 1299 0 32344082873 (0) gridThree_slice_upper_2495 (gridThreePadded_le_zero 1299 1555)
  have hvalues : 32344082873 + (0) = 32344082873 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1300 : gridKernelSum 4096 1 [1300] ≤ 31694424766 := by
  have hh := gridThree_row_le_padded 1300 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1300 1300 1 ≤ 31694424766 + (0) := by
    exact gridThreePadded_le_step 1300 1300 0 31694424766 (0) gridThree_slice_upper_2496 (gridThreePadded_le_zero 1300 1556)
  have hvalues : 31694424766 + (0) = 31694424766 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1301 : gridKernelSum 4096 1 [1301] ≤ 31367343062 := by
  have hh := gridThree_row_le_padded 1301 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1301 1301 1 ≤ 31367343062 + (0) := by
    exact gridThreePadded_le_step 1301 1301 0 31367343062 (0) gridThree_slice_upper_2497 (gridThreePadded_le_zero 1301 1557)
  have hvalues : 31367343062 + (0) = 31367343062 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1302 : gridKernelSum 4096 1 [1302] ≤ 30717997835 := by
  have hh := gridThree_row_le_padded 1302 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1302 1302 1 ≤ 30717997835 + (0) := by
    exact gridThreePadded_le_step 1302 1302 0 30717997835 (0) gridThree_slice_upper_2498 (gridThreePadded_le_zero 1302 1558)
  have hvalues : 30717997835 + (0) = 30717997835 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1303 : gridKernelSum 4096 1 [1303] ≤ 30391190232 := by
  have hh := gridThree_row_le_padded 1303 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1303 1303 1 ≤ 30391190232 + (0) := by
    exact gridThreePadded_le_step 1303 1303 0 30391190232 (0) gridThree_slice_upper_2499 (gridThreePadded_le_zero 1303 1559)
  have hvalues : 30391190232 + (0) = 30391190232 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1304 : gridKernelSum 4096 1 [1304] ≤ 29742148223 := by
  have hh := gridThree_row_le_padded 1304 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1304 1304 1 ≤ 29742148223 + (0) := by
    exact gridThreePadded_le_step 1304 1304 0 29742148223 (0) gridThree_slice_upper_2500 (gridThreePadded_le_zero 1304 1560)
  have hvalues : 29742148223 + (0) = 29742148223 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1305 : gridKernelSum 4096 1 [1305] ≤ 29415606153 := by
  have hh := gridThree_row_le_padded 1305 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1305 1305 1 ≤ 29415606153 + (0) := by
    exact gridThreePadded_le_step 1305 1305 0 29415606153 (0) gridThree_slice_upper_2501 (gridThreePadded_le_zero 1305 1561)
  have hvalues : 29415606153 + (0) = 29415606153 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1306 : gridKernelSum 4096 1 [1306] ≤ 28766857718 := by
  have hh := gridThree_row_le_padded 1306 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1306 1306 1 ≤ 28766857718 + (0) := by
    exact gridThreePadded_le_step 1306 1306 0 28766857718 (0) gridThree_slice_upper_2502 (gridThreePadded_le_zero 1306 1562)
  have hvalues : 28766857718 + (0) = 28766857718 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1307 : gridKernelSum 4096 1 [1307] ≤ 28440572637 := by
  have hh := gridThree_row_le_padded 1307 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1307 1307 1 ≤ 28440572637 + (0) := by
    exact gridThreePadded_le_step 1307 1307 0 28440572637 (0) gridThree_slice_upper_2503 (gridThreePadded_le_zero 1307 1563)
  have hvalues : 28440572637 + (0) = 28440572637 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1308 : gridKernelSum 4096 1 [1308] ≤ 27792108126 := by
  have hh := gridThree_row_le_padded 1308 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1308 1308 1 ≤ 27792108126 + (0) := by
    exact gridThreePadded_le_step 1308 1308 0 27792108126 (0) gridThree_slice_upper_2504 (gridThreePadded_le_zero 1308 1564)
  have hvalues : 27792108126 + (0) = 27792108126 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1309 : gridKernelSum 4096 1 [1309] ≤ 27466071470 := by
  have hh := gridThree_row_le_padded 1309 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1309 1309 1 ≤ 27466071470 + (0) := by
    exact gridThreePadded_le_step 1309 1309 0 27466071470 (0) gridThree_slice_upper_2505 (gridThreePadded_le_zero 1309 1565)
  have hvalues : 27466071470 + (0) = 27466071470 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1310 : gridKernelSum 4096 1 [1310] ≤ 26817881232 := by
  have hh := gridThree_row_le_padded 1310 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1310 1310 1 ≤ 26817881232 + (0) := by
    exact gridThreePadded_le_step 1310 1310 0 26817881232 (0) gridThree_slice_upper_2506 (gridThreePadded_le_zero 1310 1566)
  have hvalues : 26817881232 + (0) = 26817881232 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1311 : gridKernelSum 4096 1 [1311] ≤ 26492084440 := by
  have hh := gridThree_row_le_padded 1311 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1311 1311 1 ≤ 26492084440 + (0) := by
    exact gridThreePadded_le_step 1311 1311 0 26492084440 (0) gridThree_slice_upper_2507 (gridThreePadded_le_zero 1311 1567)
  have hvalues : 26492084440 + (0) = 26492084440 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1312 : gridKernelSum 4096 1 [1312] ≤ 25844158839 := by
  have hh := gridThree_row_le_padded 1312 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1312 1312 1 ≤ 25844158839 + (0) := by
    exact gridThreePadded_le_step 1312 1312 0 25844158839 (0) gridThree_slice_upper_2508 (gridThreePadded_le_zero 1312 1568)
  have hvalues : 25844158839 + (0) = 25844158839 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1313 : gridKernelSum 4096 1 [1313] ≤ 25518593365 := by
  have hh := gridThree_row_le_padded 1313 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1313 1313 1 ≤ 25518593365 + (0) := by
    exact gridThreePadded_le_step 1313 1313 0 25518593365 (0) gridThree_slice_upper_2509 (gridThreePadded_le_zero 1313 1569)
  have hvalues : 25518593365 + (0) = 25518593365 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1314 : gridKernelSum 4096 1 [1314] ≤ 24870922752 := by
  have hh := gridThree_row_le_padded 1314 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1314 1314 1 ≤ 24870922752 + (0) := by
    exact gridThreePadded_le_step 1314 1314 0 24870922752 (0) gridThree_slice_upper_2510 (gridThreePadded_le_zero 1314 1570)
  have hvalues : 24870922752 + (0) = 24870922752 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1315 : gridKernelSum 4096 1 [1315] ≤ 24545580022 := by
  have hh := gridThree_row_le_padded 1315 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1315 1315 1 ≤ 24545580022 + (0) := by
    exact gridThreePadded_le_step 1315 1315 0 24545580022 (0) gridThree_slice_upper_2511 (gridThreePadded_le_zero 1315 1571)
  have hvalues : 24545580022 + (0) = 24545580022 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1316 : gridKernelSum 4096 1 [1316] ≤ 23898154758 := by
  have hh := gridThree_row_le_padded 1316 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1316 1316 1 ≤ 23898154758 + (0) := by
    exact gridThreePadded_le_step 1316 1316 0 23898154758 (0) gridThree_slice_upper_2512 (gridThreePadded_le_zero 1316 1572)
  have hvalues : 23898154758 + (0) = 23898154758 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1317 : gridKernelSum 4096 1 [1317] ≤ 23573026218 := by
  have hh := gridThree_row_le_padded 1317 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1317 1317 1 ≤ 23573026218 + (0) := by
    exact gridThreePadded_le_step 1317 1317 0 23573026218 (0) gridThree_slice_upper_2513 (gridThreePadded_le_zero 1317 1573)
  have hvalues : 23573026218 + (0) = 23573026218 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1318 : gridKernelSum 4096 1 [1318] ≤ 22925836652 := by
  have hh := gridThree_row_le_padded 1318 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1318 1318 1 ≤ 22925836652 + (0) := by
    exact gridThreePadded_le_step 1318 1318 0 22925836652 (0) gridThree_slice_upper_2514 (gridThreePadded_le_zero 1318 1574)
  have hvalues : 22925836652 + (0) = 22925836652 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1319 : gridKernelSum 4096 1 [1319] ≤ 22600913731 := by
  have hh := gridThree_row_le_padded 1319 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1319 1319 1 ≤ 22600913731 + (0) := by
    exact gridThreePadded_le_step 1319 1319 0 22600913731 (0) gridThree_slice_upper_2515 (gridThreePadded_le_zero 1319 1575)
  have hvalues : 22600913731 + (0) = 22600913731 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1320 : gridKernelSum 4096 1 [1320] ≤ 21953950228 := by
  have hh := gridThree_row_le_padded 1320 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1320 1320 1 ≤ 21953950228 + (0) := by
    exact gridThreePadded_le_step 1320 1320 0 21953950228 (0) gridThree_slice_upper_2516 (gridThreePadded_le_zero 1320 1576)
  have hvalues : 21953950228 + (0) = 21953950228 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1321 : gridKernelSum 4096 1 [1321] ≤ 21629224363 := by
  have hh := gridThree_row_le_padded 1321 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1321 1321 1 ≤ 21629224363 + (0) := by
    exact gridThreePadded_le_step 1321 1321 0 21629224363 (0) gridThree_slice_upper_2517 (gridThreePadded_le_zero 1321 1577)
  have hvalues : 21629224363 + (0) = 21629224363 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1322 : gridKernelSum 4096 1 [1322] ≤ 20982477269 := by
  have hh := gridThree_row_le_padded 1322 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1322 1322 1 ≤ 20982477269 + (0) := by
    exact gridThreePadded_le_step 1322 1322 0 20982477269 (0) gridThree_slice_upper_2518 (gridThreePadded_le_zero 1322 1578)
  have hvalues : 20982477269 + (0) = 20982477269 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1323 : gridKernelSum 4096 1 [1323] ≤ 20657939885 := by
  have hh := gridThree_row_le_padded 1323 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1323 1323 1 ≤ 20657939885 + (0) := by
    exact gridThreePadded_le_step 1323 1323 0 20657939885 (0) gridThree_slice_upper_2519 (gridThreePadded_le_zero 1323 1579)
  have hvalues : 20657939885 + (0) = 20657939885 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1324 : gridKernelSum 4096 1 [1324] ≤ 20011399560 := by
  have hh := gridThree_row_le_padded 1324 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1324 1324 1 ≤ 20011399560 + (0) := by
    exact gridThreePadded_le_step 1324 1324 0 20011399560 (0) gridThree_slice_upper_2520 (gridThreePadded_le_zero 1324 1580)
  have hvalues : 20011399560 + (0) = 20011399560 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1325 : gridKernelSum 4096 1 [1325] ≤ 19687042074 := by
  have hh := gridThree_row_le_padded 1325 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1325 1325 1 ≤ 19687042074 + (0) := by
    exact gridThreePadded_le_step 1325 1325 0 19687042074 (0) gridThree_slice_upper_2521 (gridThreePadded_le_zero 1325 1581)
  have hvalues : 19687042074 + (0) = 19687042074 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1326 : gridKernelSum 4096 1 [1326] ≤ 19040698860 := by
  have hh := gridThree_row_le_padded 1326 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1326 1326 1 ≤ 19040698860 + (0) := by
    exact gridThreePadded_le_step 1326 1326 0 19040698860 (0) gridThree_slice_upper_2522 (gridThreePadded_le_zero 1326 1582)
  have hvalues : 19040698860 + (0) = 19040698860 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1327 : gridKernelSum 4096 1 [1327] ≤ 18716512700 := by
  have hh := gridThree_row_le_padded 1327 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1327 1327 1 ≤ 18716512700 + (0) := by
    exact gridThreePadded_le_step 1327 1327 0 18716512700 (0) gridThree_slice_upper_2523 (gridThreePadded_le_zero 1327 1583)
  have hvalues : 18716512700 + (0) = 18716512700 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1328 : gridKernelSum 4096 1 [1328] ≤ 18070356942 := by
  have hh := gridThree_row_le_padded 1328 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1328 1328 1 ≤ 18070356942 + (0) := by
    exact gridThreePadded_le_step 1328 1328 0 18070356942 (0) gridThree_slice_upper_2524 (gridThreePadded_le_zero 1328 1584)
  have hvalues : 18070356942 + (0) = 18070356942 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1329 : gridKernelSum 4096 1 [1329] ≤ 17746333510 := by
  have hh := gridThree_row_le_padded 1329 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1329 1329 1 ≤ 17746333510 + (0) := by
    exact gridThreePadded_le_step 1329 1329 0 17746333510 (0) gridThree_slice_upper_2525 (gridThreePadded_le_zero 1329 1585)
  have hvalues : 17746333510 + (0) = 17746333510 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1330 : gridKernelSum 4096 1 [1330] ≤ 17100355543 := by
  have hh := gridThree_row_le_padded 1330 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1330 1330 1 ≤ 17100355543 + (0) := by
    exact gridThreePadded_le_step 1330 1330 0 17100355543 (0) gridThree_slice_upper_2526 (gridThreePadded_le_zero 1330 1586)
  have hvalues : 17100355543 + (0) = 17100355543 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1331 : gridKernelSum 4096 1 [1331] ≤ 16776486256 := by
  have hh := gridThree_row_le_padded 1331 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1331 1331 1 ≤ 16776486256 + (0) := by
    exact gridThreePadded_le_step 1331 1331 0 16776486256 (0) gridThree_slice_upper_2527 (gridThreePadded_le_zero 1331 1587)
  have hvalues : 16776486256 + (0) = 16776486256 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1332 : gridKernelSum 4096 1 [1332] ≤ 16130676422 := by
  have hh := gridThree_row_le_padded 1332 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1332 1332 1 ≤ 16130676422 + (0) := by
    exact gridThreePadded_le_step 1332 1332 0 16130676422 (0) gridThree_slice_upper_2528 (gridThreePadded_le_zero 1332 1588)
  have hvalues : 16130676422 + (0) = 16130676422 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1333 : gridKernelSum 4096 1 [1333] ≤ 15806952672 := by
  have hh := gridThree_row_le_padded 1333 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1333 1333 1 ≤ 15806952672 + (0) := by
    exact gridThreePadded_le_step 1333 1333 0 15806952672 (0) gridThree_slice_upper_2529 (gridThreePadded_le_zero 1333 1589)
  have hvalues : 15806952672 + (0) = 15806952672 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1334 : gridKernelSum 4096 1 [1334] ≤ 15161301296 := by
  have hh := gridThree_row_le_padded 1334 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1334 1334 1 ≤ 15161301296 + (0) := by
    exact gridThreePadded_le_step 1334 1334 0 15161301296 (0) gridThree_slice_upper_2530 (gridThreePadded_le_zero 1334 1590)
  have hvalues : 15161301296 + (0) = 15161301296 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1335 : gridKernelSum 4096 1 [1335] ≤ 14837714469 := by
  have hh := gridThree_row_le_padded 1335 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1335 1335 1 ≤ 14837714469 + (0) := by
    exact gridThreePadded_le_step 1335 1335 0 14837714469 (0) gridThree_slice_upper_2531 (gridThreePadded_le_zero 1335 1591)
  have hvalues : 14837714469 + (0) = 14837714469 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1336 : gridKernelSum 4096 1 [1336] ≤ 14192211877 := by
  have hh := gridThree_row_le_padded 1336 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1336 1336 1 ≤ 14192211877 + (0) := by
    exact gridThreePadded_le_step 1336 1336 0 14192211877 (0) gridThree_slice_upper_2532 (gridThreePadded_le_zero 1336 1592)
  have hvalues : 14192211877 + (0) = 14192211877 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1337 : gridKernelSum 4096 1 [1337] ≤ 13868753360 := by
  have hh := gridThree_row_le_padded 1337 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1337 1337 1 ≤ 13868753360 + (0) := by
    exact gridThreePadded_le_step 1337 1337 0 13868753360 (0) gridThree_slice_upper_2533 (gridThreePadded_le_zero 1337 1593)
  have hvalues : 13868753360 + (0) = 13868753360 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1338 : gridKernelSum 4096 1 [1338] ≤ 13223389869 := by
  have hh := gridThree_row_le_padded 1338 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1338 1338 1 ≤ 13223389869 + (0) := by
    exact gridThreePadded_le_step 1338 1338 0 13223389869 (0) gridThree_slice_upper_2534 (gridThreePadded_le_zero 1338 1594)
  have hvalues : 13223389869 + (0) = 13223389869 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1339 : gridKernelSum 4096 1 [1339] ≤ 12900051032 := by
  have hh := gridThree_row_le_padded 1339 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1339 1339 1 ≤ 12900051032 + (0) := by
    exact gridThreePadded_le_step 1339 1339 0 12900051032 (0) gridThree_slice_upper_2535 (gridThreePadded_le_zero 1339 1595)
  have hvalues : 12900051032 + (0) = 12900051032 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1340 : gridKernelSum 4096 1 [1340] ≤ 12254816949 := by
  have hh := gridThree_row_le_padded 1340 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1340 1340 1 ≤ 12254816949 + (0) := by
    exact gridThreePadded_le_step 1340 1340 0 12254816949 (0) gridThree_slice_upper_2536 (gridThreePadded_le_zero 1340 1596)
  have hvalues : 12254816949 + (0) = 12254816949 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1341 : gridKernelSum 4096 1 [1341] ≤ 11931589153 := by
  have hh := gridThree_row_le_padded 1341 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1341 1341 1 ≤ 11931589153 + (0) := by
    exact gridThreePadded_le_step 1341 1341 0 11931589153 (0) gridThree_slice_upper_2537 (gridThreePadded_le_zero 1341 1597)
  have hvalues : 11931589153 + (0) = 11931589153 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1342 : gridKernelSum 4096 1 [1342] ≤ 11286474783 := by
  have hh := gridThree_row_le_padded 1342 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1342 1342 1 ≤ 11286474783 + (0) := by
    exact gridThreePadded_le_step 1342 1342 0 11286474783 (0) gridThree_slice_upper_2538 (gridThreePadded_le_zero 1342 1598)
  have hvalues : 11286474783 + (0) = 11286474783 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1343 : gridKernelSum 4096 1 [1343] ≤ 10963349388 := by
  have hh := gridThree_row_le_padded 1343 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1343 1343 1 ≤ 10963349388 + (0) := by
    exact gridThreePadded_le_step 1343 1343 0 10963349388 (0) gridThree_slice_upper_2539 (gridThreePadded_le_zero 1343 1599)
  have hvalues : 10963349388 + (0) = 10963349388 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1344 : gridKernelSum 4096 1 [1344] ≤ 10318345011 := by
  have hh := gridThree_row_le_padded 1344 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1344 1344 1 ≤ 10318345011 + (0) := by
    exact gridThreePadded_le_step 1344 1344 0 10318345011 (0) gridThree_slice_upper_2540 (gridThreePadded_le_zero 1344 1600)
  have hvalues : 10318345011 + (0) = 10318345011 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1345 : gridKernelSum 4096 1 [1345] ≤ 9995313353 := by
  have hh := gridThree_row_le_padded 1345 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1345 1345 1 ≤ 9995313353 + (0) := by
    exact gridThreePadded_le_step 1345 1345 0 9995313353 (0) gridThree_slice_upper_2541 (gridThreePadded_le_zero 1345 1601)
  have hvalues : 9995313353 + (0) = 9995313353 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1346 : gridKernelSum 4096 1 [1346] ≤ 9350409261 := by
  have hh := gridThree_row_le_padded 1346 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1346 1346 1 ≤ 9350409261 + (0) := by
    exact gridThreePadded_le_step 1346 1346 0 9350409261 (0) gridThree_slice_upper_2542 (gridThreePadded_le_zero 1346 1602)
  have hvalues : 9350409261 + (0) = 9350409261 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1347 : gridKernelSum 4096 1 [1347] ≤ 9027462672 := by
  have hh := gridThree_row_le_padded 1347 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1347 1347 1 ≤ 9027462672 + (0) := by
    exact gridThreePadded_le_step 1347 1347 0 9027462672 (0) gridThree_slice_upper_2543 (gridThreePadded_le_zero 1347 1603)
  have hvalues : 9027462672 + (0) = 9027462672 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1348 : gridKernelSum 4096 1 [1348] ≤ 8382649130 := by
  have hh := gridThree_row_le_padded 1348 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1348 1348 1 ≤ 8382649130 + (0) := by
    exact gridThreePadded_le_step 1348 1348 0 8382649130 (0) gridThree_slice_upper_2544 (gridThreePadded_le_zero 1348 1604)
  have hvalues : 8382649130 + (0) = 8382649130 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1349 : gridKernelSum 4096 1 [1349] ≤ 8059778930 := by
  have hh := gridThree_row_le_padded 1349 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1349 1349 1 ≤ 8059778930 + (0) := by
    exact gridThreePadded_le_step 1349 1349 0 8059778930 (0) gridThree_slice_upper_2545 (gridThreePadded_le_zero 1349 1605)
  have hvalues : 8059778930 + (0) = 8059778930 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1350 : gridKernelSum 4096 1 [1350] ≤ 7415046204 := by
  have hh := gridThree_row_le_padded 1350 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1350 1350 1 ≤ 7415046204 + (0) := by
    exact gridThreePadded_le_step 1350 1350 0 7415046204 (0) gridThree_slice_upper_2546 (gridThreePadded_le_zero 1350 1606)
  have hvalues : 7415046204 + (0) = 7415046204 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1351 : gridKernelSum 4096 1 [1351] ≤ 7092243690 := by
  have hh := gridThree_row_le_padded 1351 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1351 1351 1 ≤ 7092243690 + (0) := by
    exact gridThreePadded_le_step 1351 1351 0 7092243690 (0) gridThree_slice_upper_2547 (gridThreePadded_le_zero 1351 1607)
  have hvalues : 7092243690 + (0) = 7092243690 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1352 : gridKernelSum 4096 1 [1352] ≤ 6447582032 := by
  have hh := gridThree_row_le_padded 1352 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1352 1352 1 ≤ 6447582032 + (0) := by
    exact gridThreePadded_le_step 1352 1352 0 6447582032 (0) gridThree_slice_upper_2548 (gridThreePadded_le_zero 1352 1608)
  have hvalues : 6447582032 + (0) = 6447582032 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1353 : gridKernelSum 4096 1 [1353] ≤ 6124838497 := by
  have hh := gridThree_row_le_padded 1353 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1353 1353 1 ≤ 6124838497 + (0) := by
    exact gridThreePadded_le_step 1353 1353 0 6124838497 (0) gridThree_slice_upper_2549 (gridThreePadded_le_zero 1353 1609)
  have hvalues : 6124838497 + (0) = 6124838497 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1354 : gridKernelSum 4096 1 [1354] ≤ 5480238136 := by
  have hh := gridThree_row_le_padded 1354 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1354 1354 1 ≤ 5480238136 + (0) := by
    exact gridThreePadded_le_step 1354 1354 0 5480238136 (0) gridThree_slice_upper_2550 (gridThreePadded_le_zero 1354 1610)
  have hvalues : 5480238136 + (0) = 5480238136 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1355 : gridKernelSum 4096 1 [1355] ≤ 5157544859 := by
  have hh := gridThree_row_le_padded 1355 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1355 1355 1 ≤ 5157544859 + (0) := by
    exact gridThreePadded_le_step 1355 1355 0 5157544859 (0) gridThree_slice_upper_2551 (gridThreePadded_le_zero 1355 1611)
  have hvalues : 5157544859 + (0) = 5157544859 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1356 : gridKernelSum 4096 1 [1356] ≤ 4512996020 := by
  have hh := gridThree_row_le_padded 1356 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1356 1356 1 ≤ 4512996020 + (0) := by
    exact gridThreePadded_le_step 1356 1356 0 4512996020 (0) gridThree_slice_upper_2552 (gridThreePadded_le_zero 1356 1612)
  have hvalues : 4512996020 + (0) = 4512996020 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1357 : gridKernelSum 4096 1 [1357] ≤ 4190344262 := by
  have hh := gridThree_row_le_padded 1357 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1357 1357 1 ≤ 4190344262 + (0) := by
    exact gridThreePadded_le_step 1357 1357 0 4190344262 (0) gridThree_slice_upper_2553 (gridThreePadded_le_zero 1357 1613)
  have hvalues : 4190344262 + (0) = 4190344262 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1358 : gridKernelSum 4096 1 [1358] ≤ 3545837161 := by
  have hh := gridThree_row_le_padded 1358 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1358 1358 1 ≤ 3545837161 + (0) := by
    exact gridThreePadded_le_step 1358 1358 0 3545837161 (0) gridThree_slice_upper_2554 (gridThreePadded_le_zero 1358 1614)
  have hvalues : 3545837161 + (0) = 3545837161 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1359 : gridKernelSum 4096 1 [1359] ≤ 3223218167 := by
  have hh := gridThree_row_le_padded 1359 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1359 1359 1 ≤ 3223218167 + (0) := by
    exact gridThreePadded_le_step 1359 1359 0 3223218167 (0) gridThree_slice_upper_2555 (gridThreePadded_le_zero 1359 1615)
  have hvalues : 3223218167 + (0) = 3223218167 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1360 : gridKernelSum 4096 1 [1360] ≤ 2578742992 := by
  have hh := gridThree_row_le_padded 1360 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1360 1360 1 ≤ 2578742992 + (0) := by
    exact gridThreePadded_le_step 1360 1360 0 2578742992 (0) gridThree_slice_upper_2556 (gridThreePadded_le_zero 1360 1616)
  have hvalues : 2578742992 + (0) = 2578742992 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1361 : gridKernelSum 4096 1 [1361] ≤ 2256147990 := by
  have hh := gridThree_row_le_padded 1361 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1361 1361 1 ≤ 2256147990 + (0) := by
    exact gridThreePadded_le_step 1361 1361 0 2256147990 (0) gridThree_slice_upper_2557 (gridThreePadded_le_zero 1361 1617)
  have hvalues : 2256147990 + (0) = 2256147990 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1362 : gridKernelSum 4096 1 [1362] ≤ 1611694928 := by
  have hh := gridThree_row_le_padded 1362 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1362 1362 1 ≤ 1611694928 + (0) := by
    exact gridThreePadded_le_step 1362 1362 0 1611694928 (0) gridThree_slice_upper_2558 (gridThreePadded_le_zero 1362 1618)
  have hvalues : 1611694928 + (0) = 1611694928 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1363 : gridKernelSum 4096 1 [1363] ≤ 1289115127 := by
  have hh := gridThree_row_le_padded 1363 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1363 1363 1 ≤ 1289115127 + (0) := by
    exact gridThreePadded_le_step 1363 1363 0 1289115127 (0) gridThree_slice_upper_2559 (gridThreePadded_le_zero 1363 1619)
  have hvalues : 1289115127 + (0) = 1289115127 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1364 : gridKernelSum 4096 1 [1364] ≤ 644674339 := by
  have hh := gridThree_row_le_padded 1364 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1364 1364 1 ≤ 644674339 + (0) := by
    exact gridThreePadded_le_step 1364 1364 0 644674339 (0) gridThree_slice_upper_2560 (gridThreePadded_le_zero 1364 1620)
  have hvalues : 644674339 + (0) = 644674339 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

theorem gridThree_row_1365 : gridKernelSum 4096 1 [1365] ≤ 322100938 := by
  have hh := gridThree_row_le_padded 1365 1 (by decide +kernel) (by decide +kernel)
  have hp : gridThreePadded 1365 1365 1 ≤ 322100938 + (0) := by
    exact gridThreePadded_le_step 1365 1365 0 322100938 (0) gridThree_slice_upper_2561 (gridThreePadded_le_zero 1365 1621)
  have hvalues : 322100938 + (0) = 322100938 := by decide +kernel
  exact hh.trans (hp.trans (le_of_eq hvalues))

end GoldbachChowla.Certificate
