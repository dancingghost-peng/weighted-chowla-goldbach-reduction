import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_2304 :
    gridThreeBaseSlice 1151 1407 256 = 21707607738 := by
  decide +kernel

theorem gridThree_slice_upper_2304 :
    gridThreeSlice 1151 1407 256 ≤ 21707607738 := by
  have h := gridThreeSlice_le_base 1151 1407 256
  rw [gridThree_base_slice_2304] at h
  exact h

theorem gridThree_base_slice_2305 :
    gridThreeBaseSlice 1152 1152 256 = 85816739404 := by
  decide +kernel

theorem gridThree_slice_upper_2305 :
    gridThreeSlice 1152 1152 256 ≤ 85816739404 := by
  have h := gridThreeSlice_le_base 1152 1152 256
  rw [gridThree_base_slice_2305] at h
  exact h

theorem gridThree_base_slice_2306 :
    gridThreeBaseSlice 1152 1408 256 = 21045534074 := by
  decide +kernel

theorem gridThree_slice_upper_2306 :
    gridThreeSlice 1152 1408 256 ≤ 21045534074 := by
  have h := gridThreeSlice_le_base 1152 1408 256
  rw [gridThree_base_slice_2306] at h
  exact h

theorem gridThree_base_slice_2307 :
    gridThreeBaseSlice 1153 1153 256 = 85778409277 := by
  decide +kernel

theorem gridThree_slice_upper_2307 :
    gridThreeSlice 1153 1153 256 ≤ 85778409277 := by
  have h := gridThreeSlice_le_base 1153 1153 256
  rw [gridThree_base_slice_2307] at h
  exact h

theorem gridThree_base_slice_2308 :
    gridThreeBaseSlice 1153 1409 256 = 20711897419 := by
  decide +kernel

theorem gridThree_slice_upper_2308 :
    gridThreeSlice 1153 1409 256 ≤ 20711897419 := by
  have h := gridThreeSlice_le_base 1153 1409 256
  rw [gridThree_base_slice_2308] at h
  exact h

theorem gridThree_base_slice_2309 :
    gridThreeBaseSlice 1154 1154 256 = 85740339494 := by
  decide +kernel

theorem gridThree_slice_upper_2309 :
    gridThreeSlice 1154 1154 256 ≤ 85740339494 := by
  have h := gridThreeSlice_le_base 1154 1154 256
  rw [gridThree_base_slice_2309] at h
  exact h

theorem gridThree_base_slice_2310 :
    gridThreeBaseSlice 1154 1410 256 = 20050382596 := by
  decide +kernel

theorem gridThree_slice_upper_2310 :
    gridThreeSlice 1154 1410 256 ≤ 20050382596 := by
  have h := gridThreeSlice_le_base 1154 1410 256
  rw [gridThree_base_slice_2310] at h
  exact h

theorem gridThree_base_slice_2311 :
    gridThreeBaseSlice 1155 1155 256 = 85702529831 := by
  decide +kernel

theorem gridThree_slice_upper_2311 :
    gridThreeSlice 1155 1155 256 ≤ 85702529831 := by
  have h := gridThreeSlice_le_base 1155 1155 256
  rw [gridThree_base_slice_2311] at h
  exact h

theorem gridThree_base_slice_2312 :
    gridThreeBaseSlice 1155 1411 256 = 19717176563 := by
  decide +kernel

theorem gridThree_slice_upper_2312 :
    gridThreeSlice 1155 1411 256 ≤ 19717176563 := by
  have h := gridThreeSlice_le_base 1155 1411 256
  rw [gridThree_base_slice_2312] at h
  exact h

theorem gridThree_base_slice_2313 :
    gridThreeBaseSlice 1156 1156 256 = 85664980062 := by
  decide +kernel

theorem gridThree_slice_upper_2313 :
    gridThreeSlice 1156 1156 256 ≤ 85664980062 := by
  have h := gridThreeSlice_le_base 1156 1156 256
  rw [gridThree_base_slice_2313] at h
  exact h

theorem gridThree_base_slice_2314 :
    gridThreeBaseSlice 1156 1412 256 = 19056209856 := by
  decide +kernel

theorem gridThree_slice_upper_2314 :
    gridThreeSlice 1156 1412 256 ≤ 19056209856 := by
  have h := gridThreeSlice_le_base 1156 1412 256
  rw [gridThree_base_slice_2314] at h
  exact h

theorem gridThree_base_slice_2315 :
    gridThreeBaseSlice 1157 1157 256 = 85627689982 := by
  decide +kernel

theorem gridThree_slice_upper_2315 :
    gridThreeSlice 1157 1157 256 ≤ 85627689982 := by
  have h := gridThreeSlice_le_base 1157 1157 256
  rw [gridThree_base_slice_2315] at h
  exact h

theorem gridThree_base_slice_2316 :
    gridThreeBaseSlice 1157 1413 256 = 18723425045 := by
  decide +kernel

theorem gridThree_slice_upper_2316 :
    gridThreeSlice 1157 1413 256 ≤ 18723425045 := by
  have h := gridThreeSlice_le_base 1157 1413 256
  rw [gridThree_base_slice_2316] at h
  exact h

theorem gridThree_base_slice_2317 :
    gridThreeBaseSlice 1158 1158 256 = 85590659382 := by
  decide +kernel

theorem gridThree_slice_upper_2317 :
    gridThreeSlice 1158 1158 256 ≤ 85590659382 := by
  have h := gridThreeSlice_le_base 1158 1158 256
  rw [gridThree_base_slice_2317] at h
  exact h

theorem gridThree_base_slice_2318 :
    gridThreeBaseSlice 1158 1414 256 = 18062995733 := by
  decide +kernel

theorem gridThree_slice_upper_2318 :
    gridThreeSlice 1158 1414 256 ≤ 18062995733 := by
  have h := gridThreeSlice_le_base 1158 1414 256
  rw [gridThree_base_slice_2318] at h
  exact h

theorem gridThree_base_slice_2319 :
    gridThreeBaseSlice 1159 1159 256 = 85553888061 := by
  decide +kernel

theorem gridThree_slice_upper_2319 :
    gridThreeSlice 1159 1159 256 ≤ 85553888061 := by
  have h := gridThreeSlice_le_base 1159 1159 256
  rw [gridThree_base_slice_2319] at h
  exact h

theorem gridThree_base_slice_2320 :
    gridThreeBaseSlice 1159 1415 256 = 17730622765 := by
  decide +kernel

theorem gridThree_slice_upper_2320 :
    gridThreeSlice 1159 1415 256 ≤ 17730622765 := by
  have h := gridThreeSlice_le_base 1159 1415 256
  rw [gridThree_base_slice_2320] at h
  exact h

theorem gridThree_base_slice_2321 :
    gridThreeBaseSlice 1160 1160 256 = 85517375799 := by
  decide +kernel

theorem gridThree_slice_upper_2321 :
    gridThreeSlice 1160 1160 256 ≤ 85517375799 := by
  have h := gridThreeSlice_le_base 1160 1160 256
  rw [gridThree_base_slice_2321] at h
  exact h

theorem gridThree_base_slice_2322 :
    gridThreeBaseSlice 1160 1416 256 = 17070720157 := by
  decide +kernel

theorem gridThree_slice_upper_2322 :
    gridThreeSlice 1160 1416 256 ≤ 17070720157 := by
  have h := gridThreeSlice_le_base 1160 1416 256
  rw [gridThree_base_slice_2322] at h
  exact h

theorem gridThree_base_slice_2323 :
    gridThreeBaseSlice 1161 1161 256 = 85481122402 := by
  decide +kernel

theorem gridThree_slice_upper_2323 :
    gridThreeSlice 1161 1161 256 ≤ 85481122402 := by
  have h := gridThreeSlice_le_base 1161 1161 256
  rw [gridThree_base_slice_2323] at h
  exact h

theorem gridThree_base_slice_2324 :
    gridThreeBaseSlice 1161 1417 256 = 16738749669 := by
  decide +kernel

theorem gridThree_slice_upper_2324 :
    gridThreeSlice 1161 1417 256 ≤ 16738749669 := by
  have h := gridThreeSlice_le_base 1161 1417 256
  rw [gridThree_base_slice_2324] at h
  exact h

theorem gridThree_base_slice_2325 :
    gridThreeBaseSlice 1162 1162 256 = 85445127683 := by
  decide +kernel

theorem gridThree_slice_upper_2325 :
    gridThreeSlice 1162 1162 256 ≤ 85445127683 := by
  have h := gridThreeSlice_le_base 1162 1162 256
  rw [gridThree_base_slice_2325] at h
  exact h

theorem gridThree_base_slice_2326 :
    gridThreeBaseSlice 1162 1418 256 = 16079363086 := by
  decide +kernel

theorem gridThree_slice_upper_2326 :
    gridThreeSlice 1162 1418 256 ≤ 16079363086 := by
  have h := gridThreeSlice_le_base 1162 1418 256
  rw [gridThree_base_slice_2326] at h
  exact h

theorem gridThree_base_slice_2327 :
    gridThreeBaseSlice 1163 1163 256 = 85409391449 := by
  decide +kernel

theorem gridThree_slice_upper_2327 :
    gridThreeSlice 1163 1163 256 ≤ 85409391449 := by
  have h := gridThreeSlice_le_base 1163 1163 256
  rw [gridThree_base_slice_2327] at h
  exact h

theorem gridThree_base_slice_2328 :
    gridThreeBaseSlice 1163 1419 256 = 15747785736 := by
  decide +kernel

theorem gridThree_slice_upper_2328 :
    gridThreeSlice 1163 1419 256 ≤ 15747785736 := by
  have h := gridThreeSlice_le_base 1163 1419 256
  rw [gridThree_base_slice_2328] at h
  exact h

theorem gridThree_base_slice_2329 :
    gridThreeBaseSlice 1164 1164 256 = 85373913494 := by
  decide +kernel

theorem gridThree_slice_upper_2329 :
    gridThreeSlice 1164 1164 256 ≤ 85373913494 := by
  have h := gridThreeSlice_le_base 1164 1164 256
  rw [gridThree_base_slice_2329] at h
  exact h

theorem gridThree_base_slice_2330 :
    gridThreeBaseSlice 1164 1420 256 = 15088904506 := by
  decide +kernel

theorem gridThree_slice_upper_2330 :
    gridThreeSlice 1164 1420 256 ≤ 15088904506 := by
  have h := gridThreeSlice_le_base 1164 1420 256
  rw [gridThree_base_slice_2330] at h
  exact h

theorem gridThree_base_slice_2331 :
    gridThreeBaseSlice 1165 1165 256 = 85338693659 := by
  decide +kernel

theorem gridThree_slice_upper_2331 :
    gridThreeSlice 1165 1165 256 ≤ 85338693659 := by
  have h := gridThreeSlice_le_base 1165 1165 256
  rw [gridThree_base_slice_2331] at h
  exact h

theorem gridThree_base_slice_2332 :
    gridThreeBaseSlice 1165 1421 256 = 14757710961 := by
  decide +kernel

theorem gridThree_slice_upper_2332 :
    gridThreeSlice 1165 1421 256 ≤ 14757710961 := by
  have h := gridThreeSlice_le_base 1165 1421 256
  rw [gridThree_base_slice_2332] at h
  exact h

theorem gridThree_base_slice_2333 :
    gridThreeBaseSlice 1166 1166 256 = 85303731753 := by
  decide +kernel

theorem gridThree_slice_upper_2333 :
    gridThreeSlice 1166 1166 256 ≤ 85303731753 := by
  have h := gridThreeSlice_le_base 1166 1166 256
  rw [gridThree_base_slice_2333] at h
  exact h

theorem gridThree_base_slice_2334 :
    gridThreeBaseSlice 1166 1422 256 = 14099324453 := by
  decide +kernel

theorem gridThree_slice_upper_2334 :
    gridThreeSlice 1166 1422 256 ≤ 14099324453 := by
  have h := gridThreeSlice_le_base 1166 1422 256
  rw [gridThree_base_slice_2334] at h
  exact h

theorem gridThree_base_slice_2335 :
    gridThreeBaseSlice 1167 1167 256 = 85269027595 := by
  decide +kernel

theorem gridThree_slice_upper_2335 :
    gridThreeSlice 1167 1167 256 ≤ 85269027595 := by
  have h := gridThreeSlice_le_base 1167 1167 256
  rw [gridThree_base_slice_2335] at h
  exact h

theorem gridThree_base_slice_2336 :
    gridThreeBaseSlice 1167 1423 256 = 13768505390 := by
  decide +kernel

theorem gridThree_slice_upper_2336 :
    gridThreeSlice 1167 1423 256 ≤ 13768505390 := by
  have h := gridThreeSlice_le_base 1167 1423 256
  rw [gridThree_base_slice_2336] at h
  exact h

theorem gridThree_base_slice_2337 :
    gridThreeBaseSlice 1168 1168 256 = 85234581020 := by
  decide +kernel

theorem gridThree_slice_upper_2337 :
    gridThreeSlice 1168 1168 256 ≤ 85234581020 := by
  have h := gridThreeSlice_le_base 1168 1168 256
  rw [gridThree_base_slice_2337] at h
  exact h

theorem gridThree_base_slice_2338 :
    gridThreeBaseSlice 1168 1424 256 = 13110602979 := by
  decide +kernel

theorem gridThree_slice_upper_2338 :
    gridThreeSlice 1168 1424 256 ≤ 13110602979 := by
  have h := gridThreeSlice_le_base 1168 1424 256
  rw [gridThree_base_slice_2338] at h
  exact h

theorem gridThree_base_slice_2339 :
    gridThreeBaseSlice 1169 1169 256 = 85200391861 := by
  decide +kernel

theorem gridThree_slice_upper_2339 :
    gridThreeSlice 1169 1169 256 ≤ 85200391861 := by
  have h := gridThreeSlice_le_base 1169 1169 256
  rw [gridThree_base_slice_2339] at h
  exact h

theorem gridThree_base_slice_2340 :
    gridThreeBaseSlice 1169 1425 256 = 12780149082 := by
  decide +kernel

theorem gridThree_slice_upper_2340 :
    gridThreeSlice 1169 1425 256 ≤ 12780149082 := by
  have h := gridThreeSlice_le_base 1169 1425 256
  rw [gridThree_base_slice_2340] at h
  exact h

theorem gridThree_base_slice_2341 :
    gridThreeBaseSlice 1170 1170 256 = 85166459927 := by
  decide +kernel

theorem gridThree_slice_upper_2341 :
    gridThreeSlice 1170 1170 256 ≤ 85166459927 := by
  have h := gridThreeSlice_le_base 1170 1170 256
  rw [gridThree_base_slice_2341] at h
  exact h

theorem gridThree_base_slice_2342 :
    gridThreeBaseSlice 1170 1426 256 = 12122720164 := by
  decide +kernel

theorem gridThree_slice_upper_2342 :
    gridThreeSlice 1170 1426 256 ≤ 12122720164 := by
  have h := gridThreeSlice_le_base 1170 1426 256
  rw [gridThree_base_slice_2342] at h
  exact h

theorem gridThree_base_slice_2343 :
    gridThreeBaseSlice 1171 1171 256 = 85132785097 := by
  decide +kernel

theorem gridThree_slice_upper_2343 :
    gridThreeSlice 1171 1171 256 ≤ 85132785097 := by
  have h := gridThreeSlice_le_base 1171 1171 256
  rw [gridThree_base_slice_2343] at h
  exact h

theorem gridThree_base_slice_2344 :
    gridThreeBaseSlice 1171 1427 256 = 11792622142 := by
  decide +kernel

theorem gridThree_slice_upper_2344 :
    gridThreeSlice 1171 1427 256 ≤ 11792622142 := by
  have h := gridThreeSlice_le_base 1171 1427 256
  rw [gridThree_base_slice_2344] at h
  exact h

theorem gridThree_base_slice_2345 :
    gridThreeBaseSlice 1172 1172 256 = 85099367188 := by
  decide +kernel

theorem gridThree_slice_upper_2345 :
    gridThreeSlice 1172 1172 256 ≤ 85099367188 := by
  have h := gridThreeSlice_le_base 1172 1172 256
  rw [gridThree_base_slice_2345] at h
  exact h

theorem gridThree_base_slice_2346 :
    gridThreeBaseSlice 1172 1428 256 = 11135656115 := by
  decide +kernel

theorem gridThree_slice_upper_2346 :
    gridThreeSlice 1172 1428 256 ≤ 11135656115 := by
  have h := gridThreeSlice_le_base 1172 1428 256
  rw [gridThree_base_slice_2346] at h
  exact h

theorem gridThree_base_slice_2347 :
    gridThreeBaseSlice 1173 1173 256 = 85066206038 := by
  decide +kernel

theorem gridThree_slice_upper_2347 :
    gridThreeSlice 1173 1173 256 ≤ 85066206038 := by
  have h := gridThreeSlice_le_base 1173 1173 256
  rw [gridThree_base_slice_2347] at h
  exact h

theorem gridThree_base_slice_2348 :
    gridThreeBaseSlice 1173 1429 256 = 10805904677 := by
  decide +kernel

theorem gridThree_slice_upper_2348 :
    gridThreeSlice 1173 1429 256 ≤ 10805904677 := by
  have h := gridThreeSlice_le_base 1173 1429 256
  rw [gridThree_base_slice_2348] at h
  exact h

theorem gridThree_base_slice_2349 :
    gridThreeBaseSlice 1174 1174 256 = 85033301523 := by
  decide +kernel

theorem gridThree_slice_upper_2349 :
    gridThreeSlice 1174 1174 256 ≤ 85033301523 := by
  have h := gridThreeSlice_le_base 1174 1174 256
  rw [gridThree_base_slice_2349] at h
  exact h

theorem gridThree_base_slice_2350 :
    gridThreeBaseSlice 1174 1430 256 = 10149390967 := by
  decide +kernel

theorem gridThree_slice_upper_2350 :
    gridThreeSlice 1174 1430 256 ≤ 10149390967 := by
  have h := gridThreeSlice_le_base 1174 1430 256
  rw [gridThree_base_slice_2350] at h
  exact h

theorem gridThree_base_slice_2351 :
    gridThreeBaseSlice 1175 1175 256 = 85000653481 := by
  decide +kernel

theorem gridThree_slice_upper_2351 :
    gridThreeSlice 1175 1175 256 ≤ 85000653481 := by
  have h := gridThreeSlice_le_base 1175 1175 256
  rw [gridThree_base_slice_2351] at h
  exact h

theorem gridThree_base_slice_2352 :
    gridThreeBaseSlice 1175 1431 256 = 9819976843 := by
  decide +kernel

theorem gridThree_slice_upper_2352 :
    gridThreeSlice 1175 1431 256 ≤ 9819976843 := by
  have h := gridThreeSlice_le_base 1175 1431 256
  rw [gridThree_base_slice_2352] at h
  exact h

theorem gridThree_base_slice_2353 :
    gridThreeBaseSlice 1176 1176 256 = 84968261771 := by
  decide +kernel

theorem gridThree_slice_upper_2353 :
    gridThreeSlice 1176 1176 256 ≤ 84968261771 := by
  have h := gridThreeSlice_le_base 1176 1176 256
  rw [gridThree_base_slice_2353] at h
  exact h

theorem gridThree_base_slice_2354 :
    gridThreeBaseSlice 1176 1432 256 = 9163904888 := by
  decide +kernel

theorem gridThree_slice_upper_2354 :
    gridThreeSlice 1176 1432 256 ≤ 9163904888 := by
  have h := gridThreeSlice_le_base 1176 1432 256
  rw [gridThree_base_slice_2354] at h
  exact h

theorem gridThree_base_slice_2355 :
    gridThreeBaseSlice 1177 1177 256 = 84936126256 := by
  decide +kernel

theorem gridThree_slice_upper_2355 :
    gridThreeSlice 1177 1177 256 ≤ 84936126256 := by
  have h := gridThreeSlice_le_base 1177 1177 256
  rw [gridThree_base_slice_2355] at h
  exact h

theorem gridThree_base_slice_2356 :
    gridThreeBaseSlice 1177 1433 256 = 8834818807 := by
  decide +kernel

theorem gridThree_slice_upper_2356 :
    gridThreeSlice 1177 1433 256 ≤ 8834818807 := by
  have h := gridThreeSlice_le_base 1177 1433 256
  rw [gridThree_base_slice_2356] at h
  exact h

theorem gridThree_base_slice_2357 :
    gridThreeBaseSlice 1178 1178 256 = 84904246811 := by
  decide +kernel

theorem gridThree_slice_upper_2357 :
    gridThreeSlice 1178 1178 256 ≤ 84904246811 := by
  have h := gridThreeSlice_le_base 1178 1178 256
  rw [gridThree_base_slice_2357] at h
  exact h

theorem gridThree_base_slice_2358 :
    gridThreeBaseSlice 1178 1434 256 = 8179178050 := by
  decide +kernel

theorem gridThree_slice_upper_2358 :
    gridThreeSlice 1178 1434 256 ≤ 8179178050 := by
  have h := gridThreeSlice_le_base 1178 1434 256
  rw [gridThree_base_slice_2358] at h
  exact h

theorem gridThree_base_slice_2359 :
    gridThreeBaseSlice 1179 1179 256 = 84872623281 := by
  decide +kernel

theorem gridThree_slice_upper_2359 :
    gridThreeSlice 1179 1179 256 ≤ 84872623281 := by
  have h := gridThreeSlice_le_base 1179 1179 256
  rw [gridThree_base_slice_2359] at h
  exact h

theorem gridThree_base_slice_2360 :
    gridThreeBaseSlice 1179 1435 256 = 7850410755 := by
  decide +kernel

theorem gridThree_slice_upper_2360 :
    gridThreeSlice 1179 1435 256 ≤ 7850410755 := by
  have h := gridThreeSlice_le_base 1179 1435 256
  rw [gridThree_base_slice_2360] at h
  exact h

theorem gridThree_base_slice_2361 :
    gridThreeBaseSlice 1180 1180 256 = 84841255546 := by
  decide +kernel

theorem gridThree_slice_upper_2361 :
    gridThreeSlice 1180 1180 256 ≤ 84841255546 := by
  have h := gridThreeSlice_le_base 1180 1180 256
  rw [gridThree_base_slice_2361] at h
  exact h

theorem gridThree_base_slice_2362 :
    gridThreeBaseSlice 1180 1436 256 = 7195190663 := by
  decide +kernel

theorem gridThree_slice_upper_2362 :
    gridThreeSlice 1180 1436 256 ≤ 7195190663 := by
  have h := gridThreeSlice_le_base 1180 1436 256
  rw [gridThree_base_slice_2362] at h
  exact h

theorem gridThree_base_slice_2363 :
    gridThreeBaseSlice 1181 1181 256 = 84810143503 := by
  decide +kernel

theorem gridThree_slice_upper_2363 :
    gridThreeSlice 1181 1181 256 ≤ 84810143503 := by
  have h := gridThreeSlice_le_base 1181 1181 256
  rw [gridThree_base_slice_2363] at h
  exact h

theorem gridThree_base_slice_2364 :
    gridThreeBaseSlice 1181 1437 256 = 6866732903 := by
  decide +kernel

theorem gridThree_slice_upper_2364 :
    gridThreeSlice 1181 1437 256 ≤ 6866732903 := by
  have h := gridThreeSlice_le_base 1181 1437 256
  rw [gridThree_base_slice_2364] at h
  exact h

theorem gridThree_base_slice_2365 :
    gridThreeBaseSlice 1182 1182 256 = 84779287015 := by
  decide +kernel

theorem gridThree_slice_upper_2365 :
    gridThreeSlice 1182 1182 256 ≤ 84779287015 := by
  have h := gridThreeSlice_le_base 1182 1182 256
  rw [gridThree_base_slice_2365] at h
  exact h

theorem gridThree_base_slice_2366 :
    gridThreeBaseSlice 1182 1438 256 = 6211922947 := by
  decide +kernel

theorem gridThree_slice_upper_2366 :
    gridThreeSlice 1182 1438 256 ≤ 6211922947 := by
  have h := gridThreeSlice_le_base 1182 1438 256
  rw [gridThree_base_slice_2366] at h
  exact h

theorem gridThree_base_slice_2367 :
    gridThreeBaseSlice 1183 1183 256 = 84748685965 := by
  decide +kernel

theorem gridThree_slice_upper_2367 :
    gridThreeSlice 1183 1183 256 ≤ 84748685965 := by
  have h := gridThreeSlice_le_base 1183 1183 256
  rw [gridThree_base_slice_2367] at h
  exact h

theorem gridThree_base_slice_2368 :
    gridThreeBaseSlice 1183 1439 256 = 5883765480 := by
  decide +kernel

theorem gridThree_slice_upper_2368 :
    gridThreeSlice 1183 1439 256 ≤ 5883765480 := by
  have h := gridThreeSlice_le_base 1183 1439 256
  rw [gridThree_base_slice_2368] at h
  exact h

theorem gridThree_base_slice_2369 :
    gridThreeBaseSlice 1184 1184 256 = 84718340238 := by
  decide +kernel

theorem gridThree_slice_upper_2369 :
    gridThreeSlice 1184 1184 256 ≤ 84718340238 := by
  have h := gridThreeSlice_le_base 1184 1184 256
  rw [gridThree_base_slice_2369] at h
  exact h

theorem gridThree_base_slice_2370 :
    gridThreeBaseSlice 1184 1440 256 = 5229355143 := by
  decide +kernel

theorem gridThree_slice_upper_2370 :
    gridThreeSlice 1184 1440 256 ≤ 5229355143 := by
  have h := gridThreeSlice_le_base 1184 1440 256
  rw [gridThree_base_slice_2370] at h
  exact h

theorem gridThree_base_slice_2371 :
    gridThreeBaseSlice 1185 1185 256 = 84688249746 := by
  decide +kernel

theorem gridThree_slice_upper_2371 :
    gridThreeSlice 1185 1185 256 ≤ 84688249746 := by
  have h := gridThreeSlice_le_base 1185 1185 256
  rw [gridThree_base_slice_2371] at h
  exact h

theorem gridThree_base_slice_2372 :
    gridThreeBaseSlice 1185 1441 256 = 4901488734 := by
  decide +kernel

theorem gridThree_slice_upper_2372 :
    gridThreeSlice 1185 1441 256 ≤ 4901488734 := by
  have h := gridThreeSlice_le_base 1185 1441 256
  rw [gridThree_base_slice_2372] at h
  exact h

theorem gridThree_base_slice_2373 :
    gridThreeBaseSlice 1186 1186 256 = 84658414361 := by
  decide +kernel

theorem gridThree_slice_upper_2373 :
    gridThreeSlice 1186 1186 256 ≤ 84658414361 := by
  have h := gridThreeSlice_le_base 1186 1186 256
  rw [gridThree_base_slice_2373] at h
  exact h

theorem gridThree_base_slice_2374 :
    gridThreeBaseSlice 1186 1442 256 = 4247467518 := by
  decide +kernel

theorem gridThree_slice_upper_2374 :
    gridThreeSlice 1186 1442 256 ≤ 4247467518 := by
  have h := gridThreeSlice_le_base 1186 1442 256
  rw [gridThree_base_slice_2374] at h
  exact h

theorem gridThree_base_slice_2375 :
    gridThreeBaseSlice 1187 1187 256 = 84628833989 := by
  decide +kernel

theorem gridThree_slice_upper_2375 :
    gridThreeSlice 1187 1187 256 ≤ 84628833989 := by
  have h := gridThreeSlice_le_base 1187 1187 256
  rw [gridThree_base_slice_2375] at h
  exact h

theorem gridThree_base_slice_2376 :
    gridThreeBaseSlice 1187 1443 256 = 3919882934 := by
  decide +kernel

theorem gridThree_slice_upper_2376 :
    gridThreeSlice 1187 1443 256 ≤ 3919882934 := by
  have h := gridThreeSlice_le_base 1187 1443 256
  rw [gridThree_base_slice_2376] at h
  exact h

theorem gridThree_base_slice_2377 :
    gridThreeBaseSlice 1188 1188 256 = 84599508551 := by
  decide +kernel

theorem gridThree_slice_upper_2377 :
    gridThreeSlice 1188 1188 256 ≤ 84599508551 := by
  have h := gridThreeSlice_le_base 1188 1188 256
  rw [gridThree_base_slice_2377] at h
  exact h

theorem gridThree_base_slice_2378 :
    gridThreeBaseSlice 1188 1444 256 = 3266240336 := by
  decide +kernel

theorem gridThree_slice_upper_2378 :
    gridThreeSlice 1188 1444 256 ≤ 3266240336 := by
  have h := gridThreeSlice_le_base 1188 1444 256
  rw [gridThree_base_slice_2378] at h
  exact h

theorem gridThree_base_slice_2379 :
    gridThreeBaseSlice 1189 1189 256 = 84570437925 := by
  decide +kernel

theorem gridThree_slice_upper_2379 :
    gridThreeSlice 1189 1189 256 ≤ 84570437925 := by
  have h := gridThreeSlice_le_base 1189 1189 256
  rw [gridThree_base_slice_2379] at h
  exact h

theorem gridThree_base_slice_2380 :
    gridThreeBaseSlice 1189 1445 256 = 2938928358 := by
  decide +kernel

theorem gridThree_slice_upper_2380 :
    gridThreeSlice 1189 1445 256 ≤ 2938928358 := by
  have h := gridThreeSlice_le_base 1189 1445 256
  rw [gridThree_base_slice_2380] at h
  exact h

theorem gridThree_base_slice_2381 :
    gridThreeBaseSlice 1190 1190 256 = 84541622037 := by
  decide +kernel

theorem gridThree_slice_upper_2381 :
    gridThreeSlice 1190 1190 256 ≤ 84541622037 := by
  have h := gridThreeSlice_le_base 1190 1190 256
  rw [gridThree_base_slice_2381] at h
  exact h

theorem gridThree_base_slice_2382 :
    gridThreeBaseSlice 1190 1446 256 = 2285653897 := by
  decide +kernel

theorem gridThree_slice_upper_2382 :
    gridThreeSlice 1190 1446 256 ≤ 2285653897 := by
  have h := gridThreeSlice_le_base 1190 1446 256
  rw [gridThree_base_slice_2382] at h
  exact h

theorem gridThree_base_slice_2383 :
    gridThreeBaseSlice 1191 1191 256 = 84513060801 := by
  decide +kernel

theorem gridThree_slice_upper_2383 :
    gridThreeSlice 1191 1191 256 ≤ 84513060801 := by
  have h := gridThreeSlice_le_base 1191 1191 256
  rw [gridThree_base_slice_2383] at h
  exact h

theorem gridThree_base_slice_2384 :
    gridThreeBaseSlice 1191 1447 256 = 1958605303 := by
  decide +kernel

theorem gridThree_slice_upper_2384 :
    gridThreeSlice 1191 1447 256 ≤ 1958605303 := by
  have h := gridThreeSlice_le_base 1191 1447 256
  rw [gridThree_base_slice_2384] at h
  exact h

theorem gridThree_base_slice_2385 :
    gridThreeBaseSlice 1192 1192 256 = 84484754144 := by
  decide +kernel

theorem gridThree_slice_upper_2385 :
    gridThreeSlice 1192 1192 256 ≤ 84484754144 := by
  have h := gridThreeSlice_le_base 1192 1192 256
  rw [gridThree_base_slice_2385] at h
  exact h

theorem gridThree_base_slice_2386 :
    gridThreeBaseSlice 1192 1448 256 = 1305688494 := by
  decide +kernel

theorem gridThree_slice_upper_2386 :
    gridThreeSlice 1192 1448 256 ≤ 1305688494 := by
  have h := gridThreeSlice_le_base 1192 1448 256
  rw [gridThree_base_slice_2386] at h
  exact h

theorem gridThree_base_slice_2387 :
    gridThreeBaseSlice 1193 1193 256 = 84456701967 := by
  decide +kernel

theorem gridThree_slice_upper_2387 :
    gridThreeSlice 1193 1193 256 ≤ 84456701967 := by
  have h := gridThreeSlice_le_base 1193 1193 256
  rw [gridThree_base_slice_2387] at h
  exact h

theorem gridThree_base_slice_2388 :
    gridThreeBaseSlice 1193 1449 256 = 978894071 := by
  decide +kernel

theorem gridThree_slice_upper_2388 :
    gridThreeSlice 1193 1449 256 ≤ 978894071 := by
  have h := gridThreeSlice_le_base 1193 1449 256
  rw [gridThree_base_slice_2388] at h
  exact h

theorem gridThree_base_slice_2389 :
    gridThreeBaseSlice 1194 1194 256 = 84428904214 := by
  decide +kernel

theorem gridThree_slice_upper_2389 :
    gridThreeSlice 1194 1194 256 ≤ 84428904214 := by
  have h := gridThreeSlice_le_base 1194 1194 256
  rw [gridThree_base_slice_2389] at h
  exact h

theorem gridThree_base_slice_2390 :
    gridThreeBaseSlice 1194 1450 256 = 326324449 := by
  decide +kernel

theorem gridThree_slice_upper_2390 :
    gridThreeSlice 1194 1450 256 ≤ 326324449 := by
  have h := gridThreeSlice_le_base 1194 1450 256
  rw [gridThree_base_slice_2390] at h
  exact h

theorem gridThree_base_slice_2391 :
    gridThreeBaseSlice 1195 1195 256 = 84401135783 := by
  decide +kernel

theorem gridThree_slice_upper_2391 :
    gridThreeSlice 1195 1195 256 ≤ 84401135783 := by
  have h := gridThreeSlice_le_base 1195 1195 256
  rw [gridThree_base_slice_2391] at h
  exact h

theorem gridThree_base_slice_2392 :
    gridThreeBaseSlice 1196 1196 256 = 83721613764 := by
  decide +kernel

theorem gridThree_slice_upper_2392 :
    gridThreeSlice 1196 1196 256 ≤ 83721613764 := by
  have h := gridThreeSlice_le_base 1196 1196 256
  rw [gridThree_base_slice_2392] at h
  exact h

theorem gridThree_base_slice_2393 :
    gridThreeBaseSlice 1197 1197 256 = 83368265137 := by
  decide +kernel

theorem gridThree_slice_upper_2393 :
    gridThreeSlice 1197 1197 256 ≤ 83368265137 := by
  have h := gridThreeSlice_le_base 1197 1197 256
  rw [gridThree_base_slice_2393] at h
  exact h

theorem gridThree_base_slice_2394 :
    gridThreeBaseSlice 1198 1198 256 = 82689577754 := by
  decide +kernel

theorem gridThree_slice_upper_2394 :
    gridThreeSlice 1198 1198 256 ≤ 82689577754 := by
  have h := gridThreeSlice_le_base 1198 1198 256
  rw [gridThree_base_slice_2394] at h
  exact h

theorem gridThree_base_slice_2395 :
    gridThreeBaseSlice 1199 1199 256 = 82336963932 := by
  decide +kernel

theorem gridThree_slice_upper_2395 :
    gridThreeSlice 1199 1199 256 ≤ 82336963932 := by
  have h := gridThreeSlice_le_base 1199 1199 256
  rw [gridThree_base_slice_2395] at h
  exact h

theorem gridThree_base_slice_2396 :
    gridThreeBaseSlice 1200 1200 256 = 81659100524 := by
  decide +kernel

theorem gridThree_slice_upper_2396 :
    gridThreeSlice 1200 1200 256 ≤ 81659100524 := by
  have h := gridThreeSlice_le_base 1200 1200 256
  rw [gridThree_base_slice_2396] at h
  exact h

theorem gridThree_base_slice_2397 :
    gridThreeBaseSlice 1201 1201 256 = 81307212105 := by
  decide +kernel

theorem gridThree_slice_upper_2397 :
    gridThreeSlice 1201 1201 256 ≤ 81307212105 := by
  have h := gridThreeSlice_le_base 1201 1201 256
  rw [gridThree_base_slice_2397] at h
  exact h

theorem gridThree_base_slice_2398 :
    gridThreeBaseSlice 1202 1202 256 = 80630162025 := by
  decide +kernel

theorem gridThree_slice_upper_2398 :
    gridThreeSlice 1202 1202 256 ≤ 80630162025 := by
  have h := gridThreeSlice_le_base 1202 1202 256
  rw [gridThree_base_slice_2398] at h
  exact h

theorem gridThree_base_slice_2399 :
    gridThreeBaseSlice 1203 1203 256 = 80278989617 := by
  decide +kernel

theorem gridThree_slice_upper_2399 :
    gridThreeSlice 1203 1203 256 ≤ 80278989617 := by
  have h := gridThreeSlice_le_base 1203 1203 256
  rw [gridThree_base_slice_2399] at h
  exact h

theorem gridThree_base_slice_2400 :
    gridThreeBaseSlice 1204 1204 256 = 79602742274 := by
  decide +kernel

theorem gridThree_slice_upper_2400 :
    gridThreeSlice 1204 1204 256 ≤ 79602742274 := by
  have h := gridThreeSlice_le_base 1204 1204 256
  rw [gridThree_base_slice_2400] at h
  exact h

theorem gridThree_base_slice_2401 :
    gridThreeBaseSlice 1205 1205 256 = 79252276553 := by
  decide +kernel

theorem gridThree_slice_upper_2401 :
    gridThreeSlice 1205 1205 256 ≤ 79252276553 := by
  have h := gridThreeSlice_le_base 1205 1205 256
  rw [gridThree_base_slice_2401] at h
  exact h

theorem gridThree_base_slice_2402 :
    gridThreeBaseSlice 1206 1206 256 = 78576821368 := by
  decide +kernel

theorem gridThree_slice_upper_2402 :
    gridThreeSlice 1206 1206 256 ≤ 78576821368 := by
  have h := gridThreeSlice_le_base 1206 1206 256
  rw [gridThree_base_slice_2402] at h
  exact h

theorem gridThree_base_slice_2403 :
    gridThreeBaseSlice 1207 1207 256 = 78227053007 := by
  decide +kernel

theorem gridThree_slice_upper_2403 :
    gridThreeSlice 1207 1207 256 ≤ 78227053007 := by
  have h := gridThreeSlice_le_base 1207 1207 256
  rw [gridThree_base_slice_2403] at h
  exact h

theorem gridThree_base_slice_2404 :
    gridThreeBaseSlice 1208 1208 256 = 77552379447 := by
  decide +kernel

theorem gridThree_slice_upper_2404 :
    gridThreeSlice 1208 1208 256 ≤ 77552379447 := by
  have h := gridThreeSlice_le_base 1208 1208 256
  rw [gridThree_base_slice_2404] at h
  exact h

theorem gridThree_base_slice_2405 :
    gridThreeBaseSlice 1209 1209 256 = 77203299149 := by
  decide +kernel

theorem gridThree_slice_upper_2405 :
    gridThreeSlice 1209 1209 256 ≤ 77203299149 := by
  have h := gridThreeSlice_le_base 1209 1209 256
  rw [gridThree_base_slice_2405] at h
  exact h

theorem gridThree_base_slice_2406 :
    gridThreeBaseSlice 1210 1210 256 = 76529396740 := by
  decide +kernel

theorem gridThree_slice_upper_2406 :
    gridThreeSlice 1210 1210 256 ≤ 76529396740 := by
  have h := gridThreeSlice_le_base 1210 1210 256
  rw [gridThree_base_slice_2406] at h
  exact h

theorem gridThree_base_slice_2407 :
    gridThreeBaseSlice 1211 1211 256 = 76180995243 := by
  decide +kernel

theorem gridThree_slice_upper_2407 :
    gridThreeSlice 1211 1211 256 ≤ 76180995243 := by
  have h := gridThreeSlice_le_base 1211 1211 256
  rw [gridThree_base_slice_2407] at h
  exact h

theorem gridThree_base_slice_2408 :
    gridThreeBaseSlice 1212 1212 256 = 75507853502 := by
  decide +kernel

theorem gridThree_slice_upper_2408 :
    gridThreeSlice 1212 1212 256 ≤ 75507853502 := by
  have h := gridThreeSlice_le_base 1212 1212 256
  rw [gridThree_base_slice_2408] at h
  exact h

theorem gridThree_base_slice_2409 :
    gridThreeBaseSlice 1213 1213 256 = 75160121589 := by
  decide +kernel

theorem gridThree_slice_upper_2409 :
    gridThreeSlice 1213 1213 256 ≤ 75160121589 := by
  have h := gridThreeSlice_le_base 1213 1213 256
  rw [gridThree_base_slice_2409] at h
  exact h

theorem gridThree_base_slice_2410 :
    gridThreeBaseSlice 1214 1214 256 = 74487730074 := by
  decide +kernel

theorem gridThree_slice_upper_2410 :
    gridThreeSlice 1214 1214 256 ≤ 74487730074 := by
  have h := gridThreeSlice_le_base 1214 1214 256
  rw [gridThree_base_slice_2410] at h
  exact h

theorem gridThree_base_slice_2411 :
    gridThreeBaseSlice 1215 1215 256 = 74140658542 := by
  decide +kernel

theorem gridThree_slice_upper_2411 :
    gridThreeSlice 1215 1215 256 ≤ 74140658542 := by
  have h := gridThreeSlice_le_base 1215 1215 256
  rw [gridThree_base_slice_2411] at h
  exact h

theorem gridThree_base_slice_2412 :
    gridThreeBaseSlice 1216 1216 256 = 73469006852 := by
  decide +kernel

theorem gridThree_slice_upper_2412 :
    gridThreeSlice 1216 1216 256 ≤ 73469006852 := by
  have h := gridThreeSlice_le_base 1216 1216 256
  rw [gridThree_base_slice_2412] at h
  exact h

theorem gridThree_base_slice_2413 :
    gridThreeBaseSlice 1217 1217 256 = 73122586523 := by
  decide +kernel

theorem gridThree_slice_upper_2413 :
    gridThreeSlice 1217 1217 256 ≤ 73122586523 := by
  have h := gridThreeSlice_le_base 1217 1217 256
  rw [gridThree_base_slice_2413] at h
  exact h

theorem gridThree_base_slice_2414 :
    gridThreeBaseSlice 1218 1218 256 = 72451664266 := by
  decide +kernel

theorem gridThree_slice_upper_2414 :
    gridThreeSlice 1218 1218 256 ≤ 72451664266 := by
  have h := gridThreeSlice_le_base 1218 1218 256
  rw [gridThree_base_slice_2414] at h
  exact h

theorem gridThree_base_slice_2415 :
    gridThreeBaseSlice 1219 1219 256 = 72105886001 := by
  decide +kernel

theorem gridThree_slice_upper_2415 :
    gridThreeSlice 1219 1219 256 ≤ 72105886001 := by
  have h := gridThreeSlice_le_base 1219 1219 256
  rw [gridThree_base_slice_2415] at h
  exact h

theorem gridThree_base_slice_2416 :
    gridThreeBaseSlice 1220 1220 256 = 71435682852 := by
  decide +kernel

theorem gridThree_slice_upper_2416 :
    gridThreeSlice 1220 1220 256 ≤ 71435682852 := by
  have h := gridThreeSlice_le_base 1220 1220 256
  rw [gridThree_base_slice_2416] at h
  exact h

theorem gridThree_base_slice_2417 :
    gridThreeBaseSlice 1221 1221 256 = 71090537525 := by
  decide +kernel

theorem gridThree_slice_upper_2417 :
    gridThreeSlice 1221 1221 256 ≤ 71090537525 := by
  have h := gridThreeSlice_le_base 1221 1221 256
  rw [gridThree_base_slice_2417] at h
  exact h

theorem gridThree_base_slice_2418 :
    gridThreeBaseSlice 1222 1222 256 = 70421043157 := by
  decide +kernel

theorem gridThree_slice_upper_2418 :
    gridThreeSlice 1222 1222 256 ≤ 70421043157 := by
  have h := gridThreeSlice_le_base 1222 1222 256
  rw [gridThree_base_slice_2418] at h
  exact h

theorem gridThree_base_slice_2419 :
    gridThreeBaseSlice 1223 1223 256 = 70076521662 := by
  decide +kernel

theorem gridThree_slice_upper_2419 :
    gridThreeSlice 1223 1223 256 ≤ 70076521662 := by
  have h := gridThreeSlice_le_base 1223 1223 256
  rw [gridThree_base_slice_2419] at h
  exact h

theorem gridThree_base_slice_2420 :
    gridThreeBaseSlice 1224 1224 256 = 69407725793 := by
  decide +kernel

theorem gridThree_slice_upper_2420 :
    gridThreeSlice 1224 1224 256 ≤ 69407725793 := by
  have h := gridThreeSlice_le_base 1224 1224 256
  rw [gridThree_base_slice_2420] at h
  exact h

theorem gridThree_base_slice_2421 :
    gridThreeBaseSlice 1225 1225 256 = 69063819075 := by
  decide +kernel

theorem gridThree_slice_upper_2421 :
    gridThreeSlice 1225 1225 256 ≤ 69063819075 := by
  have h := gridThreeSlice_le_base 1225 1225 256
  rw [gridThree_base_slice_2421] at h
  exact h

theorem gridThree_base_slice_2422 :
    gridThreeBaseSlice 1226 1226 256 = 68395711435 := by
  decide +kernel

theorem gridThree_slice_upper_2422 :
    gridThreeSlice 1226 1226 256 ≤ 68395711435 := by
  have h := gridThreeSlice_le_base 1226 1226 256
  rw [gridThree_base_slice_2422] at h
  exact h

theorem gridThree_base_slice_2423 :
    gridThreeBaseSlice 1227 1227 256 = 68052410429 := by
  decide +kernel

theorem gridThree_slice_upper_2423 :
    gridThreeSlice 1227 1227 256 ≤ 68052410429 := by
  have h := gridThreeSlice_le_base 1227 1227 256
  rw [gridThree_base_slice_2423] at h
  exact h

theorem gridThree_base_slice_2424 :
    gridThreeBaseSlice 1228 1228 256 = 67384980795 := by
  decide +kernel

theorem gridThree_slice_upper_2424 :
    gridThreeSlice 1228 1228 256 ≤ 67384980795 := by
  have h := gridThreeSlice_le_base 1228 1228 256
  rw [gridThree_base_slice_2424] at h
  exact h

theorem gridThree_base_slice_2425 :
    gridThreeBaseSlice 1229 1229 256 = 67042276491 := by
  decide +kernel

theorem gridThree_slice_upper_2425 :
    gridThreeSlice 1229 1229 256 ≤ 67042276491 := by
  have h := gridThreeSlice_le_base 1229 1229 256
  rw [gridThree_base_slice_2425] at h
  exact h

theorem gridThree_base_slice_2426 :
    gridThreeBaseSlice 1230 1230 256 = 66375514654 := by
  decide +kernel

theorem gridThree_slice_upper_2426 :
    gridThreeSlice 1230 1230 256 ≤ 66375514654 := by
  have h := gridThreeSlice_le_base 1230 1230 256
  rw [gridThree_base_slice_2426] at h
  exact h

theorem gridThree_base_slice_2427 :
    gridThreeBaseSlice 1231 1231 256 = 66033398052 := by
  decide +kernel

theorem gridThree_slice_upper_2427 :
    gridThreeSlice 1231 1231 256 ≤ 66033398052 := by
  have h := gridThreeSlice_le_base 1231 1231 256
  rw [gridThree_base_slice_2427] at h
  exact h

theorem gridThree_base_slice_2428 :
    gridThreeBaseSlice 1232 1232 256 = 65367293824 := by
  decide +kernel

theorem gridThree_slice_upper_2428 :
    gridThreeSlice 1232 1232 256 ≤ 65367293824 := by
  have h := gridThreeSlice_le_base 1232 1232 256
  rw [gridThree_base_slice_2428] at h
  exact h

theorem gridThree_base_slice_2429 :
    gridThreeBaseSlice 1233 1233 256 = 65025755934 := by
  decide +kernel

theorem gridThree_slice_upper_2429 :
    gridThreeSlice 1233 1233 256 ≤ 65025755934 := by
  have h := gridThreeSlice_le_base 1233 1233 256
  rw [gridThree_base_slice_2429] at h
  exact h

theorem gridThree_base_slice_2430 :
    gridThreeBaseSlice 1234 1234 256 = 64360299167 := by
  decide +kernel

theorem gridThree_slice_upper_2430 :
    gridThreeSlice 1234 1234 256 ≤ 64360299167 := by
  have h := gridThreeSlice_le_base 1234 1234 256
  rw [gridThree_base_slice_2430] at h
  exact h

theorem gridThree_base_slice_2431 :
    gridThreeBaseSlice 1235 1235 256 = 64019331044 := by
  decide +kernel

theorem gridThree_slice_upper_2431 :
    gridThreeSlice 1235 1235 256 ≤ 64019331044 := by
  have h := gridThreeSlice_le_base 1235 1235 256
  rw [gridThree_base_slice_2431] at h
  exact h

theorem gridThree_base_slice_2432 :
    gridThreeBaseSlice 1236 1236 256 = 63354511609 := by
  decide +kernel

theorem gridThree_slice_upper_2432 :
    gridThreeSlice 1236 1236 256 ≤ 63354511609 := by
  have h := gridThreeSlice_le_base 1236 1236 256
  rw [gridThree_base_slice_2432] at h
  exact h

theorem gridThree_base_slice_2433 :
    gridThreeBaseSlice 1237 1237 256 = 63014104308 := by
  decide +kernel

theorem gridThree_slice_upper_2433 :
    gridThreeSlice 1237 1237 256 ≤ 63014104308 := by
  have h := gridThreeSlice_le_base 1237 1237 256
  rw [gridThree_base_slice_2433] at h
  exact h

theorem gridThree_base_slice_2434 :
    gridThreeBaseSlice 1238 1238 256 = 62349912097 := by
  decide +kernel

theorem gridThree_slice_upper_2434 :
    gridThreeSlice 1238 1238 256 ≤ 62349912097 := by
  have h := gridThreeSlice_le_base 1238 1238 256
  rw [gridThree_base_slice_2434] at h
  exact h

theorem gridThree_base_slice_2435 :
    gridThreeBaseSlice 1239 1239 256 = 62010056703 := by
  decide +kernel

theorem gridThree_slice_upper_2435 :
    gridThreeSlice 1239 1239 256 ≤ 62010056703 := by
  have h := gridThreeSlice_le_base 1239 1239 256
  rw [gridThree_base_slice_2435] at h
  exact h

theorem gridThree_base_slice_2436 :
    gridThreeBaseSlice 1240 1240 256 = 61346481640 := by
  decide +kernel

theorem gridThree_slice_upper_2436 :
    gridThreeSlice 1240 1240 256 ≤ 61346481640 := by
  have h := gridThreeSlice_le_base 1240 1240 256
  rw [gridThree_base_slice_2436] at h
  exact h

theorem gridThree_base_slice_2437 :
    gridThreeBaseSlice 1241 1241 256 = 61007169260 := by
  decide +kernel

theorem gridThree_slice_upper_2437 :
    gridThreeSlice 1241 1241 256 ≤ 61007169260 := by
  have h := gridThreeSlice_le_base 1241 1241 256
  rw [gridThree_base_slice_2437] at h
  exact h

theorem gridThree_base_slice_2438 :
    gridThreeBaseSlice 1242 1242 256 = 60344201270 := by
  decide +kernel

theorem gridThree_slice_upper_2438 :
    gridThreeSlice 1242 1242 256 ≤ 60344201270 := by
  have h := gridThreeSlice_le_base 1242 1242 256
  rw [gridThree_base_slice_2438] at h
  exact h

theorem gridThree_base_slice_2439 :
    gridThreeBaseSlice 1243 1243 256 = 60005423039 := by
  decide +kernel

theorem gridThree_slice_upper_2439 :
    gridThreeSlice 1243 1243 256 ≤ 60005423039 := by
  have h := gridThreeSlice_le_base 1243 1243 256
  rw [gridThree_base_slice_2439] at h
  exact h

theorem gridThree_base_slice_2440 :
    gridThreeBaseSlice 1244 1244 256 = 59343052094 := by
  decide +kernel

theorem gridThree_slice_upper_2440 :
    gridThreeSlice 1244 1244 256 ≤ 59343052094 := by
  have h := gridThreeSlice_le_base 1244 1244 256
  rw [gridThree_base_slice_2440] at h
  exact h

theorem gridThree_base_slice_2441 :
    gridThreeBaseSlice 1245 1245 256 = 59004799152 := by
  decide +kernel

theorem gridThree_slice_upper_2441 :
    gridThreeSlice 1245 1245 256 ≤ 59004799152 := by
  have h := gridThreeSlice_le_base 1245 1245 256
  rw [gridThree_base_slice_2441] at h
  exact h

theorem gridThree_base_slice_2442 :
    gridThreeBaseSlice 1246 1246 256 = 58343015238 := by
  decide +kernel

theorem gridThree_slice_upper_2442 :
    gridThreeSlice 1246 1246 256 ≤ 58343015238 := by
  have h := gridThreeSlice_le_base 1246 1246 256
  rw [gridThree_base_slice_2442] at h
  exact h

theorem gridThree_base_slice_2443 :
    gridThreeBaseSlice 1247 1247 256 = 58005278727 := by
  decide +kernel

theorem gridThree_slice_upper_2443 :
    gridThreeSlice 1247 1247 256 ≤ 58005278727 := by
  have h := gridThreeSlice_le_base 1247 1247 256
  rw [gridThree_base_slice_2443] at h
  exact h

theorem gridThree_base_slice_2444 :
    gridThreeBaseSlice 1248 1248 256 = 57344071838 := by
  decide +kernel

theorem gridThree_slice_upper_2444 :
    gridThreeSlice 1248 1248 256 ≤ 57344071838 := by
  have h := gridThreeSlice_le_base 1248 1248 256
  rw [gridThree_base_slice_2444] at h
  exact h

theorem gridThree_base_slice_2445 :
    gridThreeBaseSlice 1249 1249 256 = 57006842978 := by
  decide +kernel

theorem gridThree_slice_upper_2445 :
    gridThreeSlice 1249 1249 256 ≤ 57006842978 := by
  have h := gridThreeSlice_le_base 1249 1249 256
  rw [gridThree_base_slice_2445] at h
  exact h

theorem gridThree_base_slice_2446 :
    gridThreeBaseSlice 1250 1250 256 = 56346203140 := by
  decide +kernel

theorem gridThree_slice_upper_2446 :
    gridThreeSlice 1250 1250 256 ≤ 56346203140 := by
  have h := gridThreeSlice_le_base 1250 1250 256
  rw [gridThree_base_slice_2446] at h
  exact h

theorem gridThree_base_slice_2447 :
    gridThreeBaseSlice 1251 1251 256 = 56009473104 := by
  decide +kernel

theorem gridThree_slice_upper_2447 :
    gridThreeSlice 1251 1251 256 ≤ 56009473104 := by
  have h := gridThreeSlice_le_base 1251 1251 256
  rw [gridThree_base_slice_2447] at h
  exact h

theorem gridThree_base_slice_2448 :
    gridThreeBaseSlice 1252 1252 256 = 55349390362 := by
  decide +kernel

theorem gridThree_slice_upper_2448 :
    gridThreeSlice 1252 1252 256 ≤ 55349390362 := by
  have h := gridThreeSlice_le_base 1252 1252 256
  rw [gridThree_base_slice_2448] at h
  exact h

theorem gridThree_base_slice_2449 :
    gridThreeBaseSlice 1253 1253 256 = 55013150371 := by
  decide +kernel

theorem gridThree_slice_upper_2449 :
    gridThreeSlice 1253 1253 256 ≤ 55013150371 := by
  have h := gridThreeSlice_le_base 1253 1253 256
  rw [gridThree_base_slice_2449] at h
  exact h

theorem gridThree_base_slice_2450 :
    gridThreeBaseSlice 1254 1254 256 = 54353614792 := by
  decide +kernel

theorem gridThree_slice_upper_2450 :
    gridThreeSlice 1254 1254 256 ≤ 54353614792 := by
  have h := gridThreeSlice_le_base 1254 1254 256
  rw [gridThree_base_slice_2450] at h
  exact h

theorem gridThree_base_slice_2451 :
    gridThreeBaseSlice 1255 1255 256 = 54017856076 := by
  decide +kernel

theorem gridThree_slice_upper_2451 :
    gridThreeSlice 1255 1255 256 ≤ 54017856076 := by
  have h := gridThreeSlice_le_base 1255 1255 256
  rw [gridThree_base_slice_2451] at h
  exact h

theorem gridThree_base_slice_2452 :
    gridThreeBaseSlice 1256 1256 256 = 53358857754 := by
  decide +kernel

theorem gridThree_slice_upper_2452 :
    gridThreeSlice 1256 1256 256 ≤ 53358857754 := by
  have h := gridThreeSlice_le_base 1256 1256 256
  rw [gridThree_base_slice_2452] at h
  exact h

theorem gridThree_base_slice_2453 :
    gridThreeBaseSlice 1257 1257 256 = 53023571549 := by
  decide +kernel

theorem gridThree_slice_upper_2453 :
    gridThreeSlice 1257 1257 256 ≤ 53023571549 := by
  have h := gridThreeSlice_le_base 1257 1257 256
  rw [gridThree_base_slice_2453] at h
  exact h

theorem gridThree_base_slice_2454 :
    gridThreeBaseSlice 1258 1258 256 = 52365100566 := by
  decide +kernel

theorem gridThree_slice_upper_2454 :
    gridThreeSlice 1258 1258 256 ≤ 52365100566 := by
  have h := gridThreeSlice_le_base 1258 1258 256
  rw [gridThree_base_slice_2454] at h
  exact h

theorem gridThree_base_slice_2455 :
    gridThreeBaseSlice 1259 1259 256 = 52030278149 := by
  decide +kernel

theorem gridThree_slice_upper_2455 :
    gridThreeSlice 1259 1259 256 ≤ 52030278149 := by
  have h := gridThreeSlice_le_base 1259 1259 256
  rw [gridThree_base_slice_2455] at h
  exact h

theorem gridThree_base_slice_2456 :
    gridThreeBaseSlice 1260 1260 256 = 51372324625 := by
  decide +kernel

theorem gridThree_slice_upper_2456 :
    gridThreeSlice 1260 1260 256 ≤ 51372324625 := by
  have h := gridThreeSlice_le_base 1260 1260 256
  rw [gridThree_base_slice_2456] at h
  exact h

theorem gridThree_base_slice_2457 :
    gridThreeBaseSlice 1261 1261 256 = 51037957259 := by
  decide +kernel

theorem gridThree_slice_upper_2457 :
    gridThreeSlice 1261 1261 256 ≤ 51037957259 := by
  have h := gridThreeSlice_le_base 1261 1261 256
  rw [gridThree_base_slice_2457] at h
  exact h

theorem gridThree_base_slice_2458 :
    gridThreeBaseSlice 1262 1262 256 = 50380511339 := by
  decide +kernel

theorem gridThree_slice_upper_2458 :
    gridThreeSlice 1262 1262 256 ≤ 50380511339 := by
  have h := gridThreeSlice_le_base 1262 1262 256
  rw [gridThree_base_slice_2458] at h
  exact h

theorem gridThree_base_slice_2459 :
    gridThreeBaseSlice 1263 1263 256 = 50046590311 := by
  decide +kernel

theorem gridThree_slice_upper_2459 :
    gridThreeSlice 1263 1263 256 ≤ 50046590311 := by
  have h := gridThreeSlice_le_base 1263 1263 256
  rw [gridThree_base_slice_2459] at h
  exact h

theorem gridThree_base_slice_2460 :
    gridThreeBaseSlice 1264 1264 256 = 49389642148 := by
  decide +kernel

theorem gridThree_slice_upper_2460 :
    gridThreeSlice 1264 1264 256 ≤ 49389642148 := by
  have h := gridThreeSlice_le_base 1264 1264 256
  rw [gridThree_base_slice_2460] at h
  exact h

theorem gridThree_base_slice_2461 :
    gridThreeBaseSlice 1265 1265 256 = 49056158765 := by
  decide +kernel

theorem gridThree_slice_upper_2461 :
    gridThreeSlice 1265 1265 256 ≤ 49056158765 := by
  have h := gridThreeSlice_le_base 1265 1265 256
  rw [gridThree_base_slice_2461] at h
  exact h

theorem gridThree_base_slice_2462 :
    gridThreeBaseSlice 1266 1266 256 = 48399698510 := by
  decide +kernel

theorem gridThree_slice_upper_2462 :
    gridThreeSlice 1266 1266 256 ≤ 48399698510 := by
  have h := gridThreeSlice_le_base 1266 1266 256
  rw [gridThree_base_slice_2462] at h
  exact h

theorem gridThree_base_slice_2463 :
    gridThreeBaseSlice 1267 1267 256 = 48066644082 := by
  decide +kernel

theorem gridThree_slice_upper_2463 :
    gridThreeSlice 1267 1267 256 ≤ 48066644082 := by
  have h := gridThreeSlice_le_base 1267 1267 256
  rw [gridThree_base_slice_2463] at h
  exact h

theorem gridThree_base_slice_2464 :
    gridThreeBaseSlice 1268 1268 256 = 47410661932 := by
  decide +kernel

theorem gridThree_slice_upper_2464 :
    gridThreeSlice 1268 1268 256 ≤ 47410661932 := by
  have h := gridThreeSlice_le_base 1268 1268 256
  rw [gridThree_base_slice_2464] at h
  exact h

theorem gridThree_base_slice_2465 :
    gridThreeBaseSlice 1269 1269 256 = 47078027793 := by
  decide +kernel

theorem gridThree_slice_upper_2465 :
    gridThreeSlice 1269 1269 256 ≤ 47078027793 := by
  have h := gridThreeSlice_le_base 1269 1269 256
  rw [gridThree_base_slice_2465] at h
  exact h

theorem gridThree_base_slice_2466 :
    gridThreeBaseSlice 1270 1270 256 = 46422513931 := by
  decide +kernel

theorem gridThree_slice_upper_2466 :
    gridThreeSlice 1270 1270 256 ≤ 46422513931 := by
  have h := gridThreeSlice_le_base 1270 1270 256
  rw [gridThree_base_slice_2466] at h
  exact h

theorem gridThree_base_slice_2467 :
    gridThreeBaseSlice 1271 1271 256 = 46090291419 := by
  decide +kernel

theorem gridThree_slice_upper_2467 :
    gridThreeSlice 1271 1271 256 ≤ 46090291419 := by
  have h := gridThreeSlice_le_base 1271 1271 256
  rw [gridThree_base_slice_2467] at h
  exact h

theorem gridThree_base_slice_2468 :
    gridThreeBaseSlice 1272 1272 256 = 45435236054 := by
  decide +kernel

theorem gridThree_slice_upper_2468 :
    gridThreeSlice 1272 1272 256 ≤ 45435236054 := by
  have h := gridThreeSlice_le_base 1272 1272 256
  rw [gridThree_base_slice_2468] at h
  exact h

theorem gridThree_base_slice_2469 :
    gridThreeBaseSlice 1273 1273 256 = 45103416512 := by
  decide +kernel

theorem gridThree_slice_upper_2469 :
    gridThreeSlice 1273 1273 256 ≤ 45103416512 := by
  have h := gridThreeSlice_le_base 1273 1273 256
  rw [gridThree_base_slice_2469] at h
  exact h

theorem gridThree_base_slice_2470 :
    gridThreeBaseSlice 1274 1274 256 = 44448809874 := by
  decide +kernel

theorem gridThree_slice_upper_2470 :
    gridThreeSlice 1274 1274 256 ≤ 44448809874 := by
  have h := gridThreeSlice_le_base 1274 1274 256
  rw [gridThree_base_slice_2470] at h
  exact h

theorem gridThree_base_slice_2471 :
    gridThreeBaseSlice 1275 1275 256 = 44117384660 := by
  decide +kernel

theorem gridThree_slice_upper_2471 :
    gridThreeSlice 1275 1275 256 ≤ 44117384660 := by
  have h := gridThreeSlice_le_base 1275 1275 256
  rw [gridThree_base_slice_2471] at h
  exact h

theorem gridThree_base_slice_2472 :
    gridThreeBaseSlice 1276 1276 256 = 43463216984 := by
  decide +kernel

theorem gridThree_slice_upper_2472 :
    gridThreeSlice 1276 1276 256 ≤ 43463216984 := by
  have h := gridThreeSlice_le_base 1276 1276 256
  rw [gridThree_base_slice_2472] at h
  exact h

theorem gridThree_base_slice_2473 :
    gridThreeBaseSlice 1277 1277 256 = 43132177460 := by
  decide +kernel

theorem gridThree_slice_upper_2473 :
    gridThreeSlice 1277 1277 256 ≤ 43132177460 := by
  have h := gridThreeSlice_le_base 1277 1277 256
  rw [gridThree_base_slice_2473] at h
  exact h

theorem gridThree_base_slice_2474 :
    gridThreeBaseSlice 1278 1278 256 = 42478439000 := by
  decide +kernel

theorem gridThree_slice_upper_2474 :
    gridThreeSlice 1278 1278 256 ≤ 42478439000 := by
  have h := gridThreeSlice_le_base 1278 1278 256
  rw [gridThree_base_slice_2474] at h
  exact h

theorem gridThree_base_slice_2475 :
    gridThreeBaseSlice 1279 1279 256 = 42147776558 := by
  decide +kernel

theorem gridThree_slice_upper_2475 :
    gridThreeSlice 1279 1279 256 ≤ 42147776558 := by
  have h := gridThreeSlice_le_base 1279 1279 256
  rw [gridThree_base_slice_2475] at h
  exact h

theorem gridThree_base_slice_2476 :
    gridThreeBaseSlice 1280 1280 256 = 41494457549 := by
  decide +kernel

theorem gridThree_slice_upper_2476 :
    gridThreeSlice 1280 1280 256 ≤ 41494457549 := by
  have h := gridThreeSlice_le_base 1280 1280 256
  rw [gridThree_base_slice_2476] at h
  exact h

theorem gridThree_base_slice_2477 :
    gridThreeBaseSlice 1281 1281 256 = 41164163567 := by
  decide +kernel

theorem gridThree_slice_upper_2477 :
    gridThreeSlice 1281 1281 256 ≤ 41164163567 := by
  have h := gridThreeSlice_le_base 1281 1281 256
  rw [gridThree_base_slice_2477] at h
  exact h

theorem gridThree_base_slice_2478 :
    gridThreeBaseSlice 1282 1282 256 = 40511254297 := by
  decide +kernel

theorem gridThree_slice_upper_2478 :
    gridThreeSlice 1282 1282 256 ≤ 40511254297 := by
  have h := gridThreeSlice_le_base 1282 1282 256
  rw [gridThree_base_slice_2478] at h
  exact h

theorem gridThree_base_slice_2479 :
    gridThreeBaseSlice 1283 1283 256 = 40181320168 := by
  decide +kernel

theorem gridThree_slice_upper_2479 :
    gridThreeSlice 1283 1283 256 ≤ 40181320168 := by
  have h := gridThreeSlice_le_base 1283 1283 256
  rw [gridThree_base_slice_2479] at h
  exact h

theorem gridThree_base_slice_2480 :
    gridThreeBaseSlice 1284 1284 256 = 39528810911 := by
  decide +kernel

theorem gridThree_slice_upper_2480 :
    gridThreeSlice 1284 1284 256 ≤ 39528810911 := by
  have h := gridThreeSlice_le_base 1284 1284 256
  rw [gridThree_base_slice_2480] at h
  exact h

theorem gridThree_base_slice_2481 :
    gridThreeBaseSlice 1285 1285 256 = 39199228040 := by
  decide +kernel

theorem gridThree_slice_upper_2481 :
    gridThreeSlice 1285 1285 256 ≤ 39199228040 := by
  have h := gridThreeSlice_le_base 1285 1285 256
  rw [gridThree_base_slice_2481] at h
  exact h

theorem gridThree_base_slice_2482 :
    gridThreeBaseSlice 1286 1286 256 = 38547109088 := by
  decide +kernel

theorem gridThree_slice_upper_2482 :
    gridThreeSlice 1286 1286 256 ≤ 38547109088 := by
  have h := gridThreeSlice_le_base 1286 1286 256
  rw [gridThree_base_slice_2482] at h
  exact h

theorem gridThree_base_slice_2483 :
    gridThreeBaseSlice 1287 1287 256 = 38217868878 := by
  decide +kernel

theorem gridThree_slice_upper_2483 :
    gridThreeSlice 1287 1287 256 ≤ 38217868878 := by
  have h := gridThreeSlice_le_base 1287 1287 256
  rw [gridThree_base_slice_2483] at h
  exact h

theorem gridThree_base_slice_2484 :
    gridThreeBaseSlice 1288 1288 256 = 37566130516 := by
  decide +kernel

theorem gridThree_slice_upper_2484 :
    gridThreeSlice 1288 1288 256 ≤ 37566130516 := by
  have h := gridThreeSlice_le_base 1288 1288 256
  rw [gridThree_base_slice_2484] at h
  exact h

theorem gridThree_base_slice_2485 :
    gridThreeBaseSlice 1289 1289 256 = 37237224389 := by
  decide +kernel

theorem gridThree_slice_upper_2485 :
    gridThreeSlice 1289 1289 256 ≤ 37237224389 := by
  have h := gridThreeSlice_le_base 1289 1289 256
  rw [gridThree_base_slice_2485] at h
  exact h

theorem gridThree_base_slice_2486 :
    gridThreeBaseSlice 1290 1290 256 = 36585856930 := by
  decide +kernel

theorem gridThree_slice_upper_2486 :
    gridThreeSlice 1290 1290 256 ≤ 36585856930 := by
  have h := gridThreeSlice_le_base 1290 1290 256
  rw [gridThree_base_slice_2486] at h
  exact h

theorem gridThree_base_slice_2487 :
    gridThreeBaseSlice 1291 1291 256 = 36257276304 := by
  decide +kernel

theorem gridThree_slice_upper_2487 :
    gridThreeSlice 1291 1291 256 ≤ 36257276304 := by
  have h := gridThreeSlice_le_base 1291 1291 256
  rw [gridThree_base_slice_2487] at h
  exact h

theorem gridThree_base_slice_2488 :
    gridThreeBaseSlice 1292 1292 256 = 35606270063 := by
  decide +kernel

theorem gridThree_slice_upper_2488 :
    gridThreeSlice 1292 1292 256 ≤ 35606270063 := by
  have h := gridThreeSlice_le_base 1292 1292 256
  rw [gridThree_base_slice_2488] at h
  exact h

theorem gridThree_base_slice_2489 :
    gridThreeBaseSlice 1293 1293 256 = 35278006351 := by
  decide +kernel

theorem gridThree_slice_upper_2489 :
    gridThreeSlice 1293 1293 256 ≤ 35278006351 := by
  have h := gridThreeSlice_le_base 1293 1293 256
  rw [gridThree_base_slice_2489] at h
  exact h

theorem gridThree_base_slice_2490 :
    gridThreeBaseSlice 1294 1294 256 = 34627351648 := by
  decide +kernel

theorem gridThree_slice_upper_2490 :
    gridThreeSlice 1294 1294 256 ≤ 34627351648 := by
  have h := gridThreeSlice_le_base 1294 1294 256
  rw [gridThree_base_slice_2490] at h
  exact h

theorem gridThree_base_slice_2491 :
    gridThreeBaseSlice 1295 1295 256 = 34299396286 := by
  decide +kernel

theorem gridThree_slice_upper_2491 :
    gridThreeSlice 1295 1295 256 ≤ 34299396286 := by
  have h := gridThreeSlice_le_base 1295 1295 256
  rw [gridThree_base_slice_2491] at h
  exact h

theorem gridThree_base_slice_2492 :
    gridThreeBaseSlice 1296 1296 256 = 33649083447 := by
  decide +kernel

theorem gridThree_slice_upper_2492 :
    gridThreeSlice 1296 1296 256 ≤ 33649083447 := by
  have h := gridThreeSlice_le_base 1296 1296 256
  rw [gridThree_base_slice_2492] at h
  exact h

theorem gridThree_base_slice_2493 :
    gridThreeBaseSlice 1297 1297 256 = 33321427868 := by
  decide +kernel

theorem gridThree_slice_upper_2493 :
    gridThreeSlice 1297 1297 256 ≤ 33321427868 := by
  have h := gridThreeSlice_le_base 1297 1297 256
  rw [gridThree_base_slice_2493] at h
  exact h

theorem gridThree_base_slice_2494 :
    gridThreeBaseSlice 1298 1298 256 = 32671447231 := by
  decide +kernel

theorem gridThree_slice_upper_2494 :
    gridThreeSlice 1298 1298 256 ≤ 32671447231 := by
  have h := gridThreeSlice_le_base 1298 1298 256
  rw [gridThree_base_slice_2494] at h
  exact h

theorem gridThree_base_slice_2495 :
    gridThreeBaseSlice 1299 1299 256 = 32344082873 := by
  decide +kernel

theorem gridThree_slice_upper_2495 :
    gridThreeSlice 1299 1299 256 ≤ 32344082873 := by
  have h := gridThreeSlice_le_base 1299 1299 256
  rw [gridThree_base_slice_2495] at h
  exact h

theorem gridThree_base_slice_2496 :
    gridThreeBaseSlice 1300 1300 256 = 31694424766 := by
  decide +kernel

theorem gridThree_slice_upper_2496 :
    gridThreeSlice 1300 1300 256 ≤ 31694424766 := by
  have h := gridThreeSlice_le_base 1300 1300 256
  rw [gridThree_base_slice_2496] at h
  exact h

theorem gridThree_base_slice_2497 :
    gridThreeBaseSlice 1301 1301 256 = 31367343062 := by
  decide +kernel

theorem gridThree_slice_upper_2497 :
    gridThreeSlice 1301 1301 256 ≤ 31367343062 := by
  have h := gridThreeSlice_le_base 1301 1301 256
  rw [gridThree_base_slice_2497] at h
  exact h

theorem gridThree_base_slice_2498 :
    gridThreeBaseSlice 1302 1302 256 = 30717997835 := by
  decide +kernel

theorem gridThree_slice_upper_2498 :
    gridThreeSlice 1302 1302 256 ≤ 30717997835 := by
  have h := gridThreeSlice_le_base 1302 1302 256
  rw [gridThree_base_slice_2498] at h
  exact h

theorem gridThree_base_slice_2499 :
    gridThreeBaseSlice 1303 1303 256 = 30391190232 := by
  decide +kernel

theorem gridThree_slice_upper_2499 :
    gridThreeSlice 1303 1303 256 ≤ 30391190232 := by
  have h := gridThreeSlice_le_base 1303 1303 256
  rw [gridThree_base_slice_2499] at h
  exact h

theorem gridThree_base_slice_2500 :
    gridThreeBaseSlice 1304 1304 256 = 29742148223 := by
  decide +kernel

theorem gridThree_slice_upper_2500 :
    gridThreeSlice 1304 1304 256 ≤ 29742148223 := by
  have h := gridThreeSlice_le_base 1304 1304 256
  rw [gridThree_base_slice_2500] at h
  exact h

theorem gridThree_base_slice_2501 :
    gridThreeBaseSlice 1305 1305 256 = 29415606153 := by
  decide +kernel

theorem gridThree_slice_upper_2501 :
    gridThreeSlice 1305 1305 256 ≤ 29415606153 := by
  have h := gridThreeSlice_le_base 1305 1305 256
  rw [gridThree_base_slice_2501] at h
  exact h

theorem gridThree_base_slice_2502 :
    gridThreeBaseSlice 1306 1306 256 = 28766857718 := by
  decide +kernel

theorem gridThree_slice_upper_2502 :
    gridThreeSlice 1306 1306 256 ≤ 28766857718 := by
  have h := gridThreeSlice_le_base 1306 1306 256
  rw [gridThree_base_slice_2502] at h
  exact h

theorem gridThree_base_slice_2503 :
    gridThreeBaseSlice 1307 1307 256 = 28440572637 := by
  decide +kernel

theorem gridThree_slice_upper_2503 :
    gridThreeSlice 1307 1307 256 ≤ 28440572637 := by
  have h := gridThreeSlice_le_base 1307 1307 256
  rw [gridThree_base_slice_2503] at h
  exact h

theorem gridThree_base_slice_2504 :
    gridThreeBaseSlice 1308 1308 256 = 27792108126 := by
  decide +kernel

theorem gridThree_slice_upper_2504 :
    gridThreeSlice 1308 1308 256 ≤ 27792108126 := by
  have h := gridThreeSlice_le_base 1308 1308 256
  rw [gridThree_base_slice_2504] at h
  exact h

theorem gridThree_base_slice_2505 :
    gridThreeBaseSlice 1309 1309 256 = 27466071470 := by
  decide +kernel

theorem gridThree_slice_upper_2505 :
    gridThreeSlice 1309 1309 256 ≤ 27466071470 := by
  have h := gridThreeSlice_le_base 1309 1309 256
  rw [gridThree_base_slice_2505] at h
  exact h

theorem gridThree_base_slice_2506 :
    gridThreeBaseSlice 1310 1310 256 = 26817881232 := by
  decide +kernel

theorem gridThree_slice_upper_2506 :
    gridThreeSlice 1310 1310 256 ≤ 26817881232 := by
  have h := gridThreeSlice_le_base 1310 1310 256
  rw [gridThree_base_slice_2506] at h
  exact h

theorem gridThree_base_slice_2507 :
    gridThreeBaseSlice 1311 1311 256 = 26492084440 := by
  decide +kernel

theorem gridThree_slice_upper_2507 :
    gridThreeSlice 1311 1311 256 ≤ 26492084440 := by
  have h := gridThreeSlice_le_base 1311 1311 256
  rw [gridThree_base_slice_2507] at h
  exact h

theorem gridThree_base_slice_2508 :
    gridThreeBaseSlice 1312 1312 256 = 25844158839 := by
  decide +kernel

theorem gridThree_slice_upper_2508 :
    gridThreeSlice 1312 1312 256 ≤ 25844158839 := by
  have h := gridThreeSlice_le_base 1312 1312 256
  rw [gridThree_base_slice_2508] at h
  exact h

theorem gridThree_base_slice_2509 :
    gridThreeBaseSlice 1313 1313 256 = 25518593365 := by
  decide +kernel

theorem gridThree_slice_upper_2509 :
    gridThreeSlice 1313 1313 256 ≤ 25518593365 := by
  have h := gridThreeSlice_le_base 1313 1313 256
  rw [gridThree_base_slice_2509] at h
  exact h

theorem gridThree_base_slice_2510 :
    gridThreeBaseSlice 1314 1314 256 = 24870922752 := by
  decide +kernel

theorem gridThree_slice_upper_2510 :
    gridThreeSlice 1314 1314 256 ≤ 24870922752 := by
  have h := gridThreeSlice_le_base 1314 1314 256
  rw [gridThree_base_slice_2510] at h
  exact h

theorem gridThree_base_slice_2511 :
    gridThreeBaseSlice 1315 1315 256 = 24545580022 := by
  decide +kernel

theorem gridThree_slice_upper_2511 :
    gridThreeSlice 1315 1315 256 ≤ 24545580022 := by
  have h := gridThreeSlice_le_base 1315 1315 256
  rw [gridThree_base_slice_2511] at h
  exact h

theorem gridThree_base_slice_2512 :
    gridThreeBaseSlice 1316 1316 256 = 23898154758 := by
  decide +kernel

theorem gridThree_slice_upper_2512 :
    gridThreeSlice 1316 1316 256 ≤ 23898154758 := by
  have h := gridThreeSlice_le_base 1316 1316 256
  rw [gridThree_base_slice_2512] at h
  exact h

theorem gridThree_base_slice_2513 :
    gridThreeBaseSlice 1317 1317 256 = 23573026218 := by
  decide +kernel

theorem gridThree_slice_upper_2513 :
    gridThreeSlice 1317 1317 256 ≤ 23573026218 := by
  have h := gridThreeSlice_le_base 1317 1317 256
  rw [gridThree_base_slice_2513] at h
  exact h

theorem gridThree_base_slice_2514 :
    gridThreeBaseSlice 1318 1318 256 = 22925836652 := by
  decide +kernel

theorem gridThree_slice_upper_2514 :
    gridThreeSlice 1318 1318 256 ≤ 22925836652 := by
  have h := gridThreeSlice_le_base 1318 1318 256
  rw [gridThree_base_slice_2514] at h
  exact h

theorem gridThree_base_slice_2515 :
    gridThreeBaseSlice 1319 1319 256 = 22600913731 := by
  decide +kernel

theorem gridThree_slice_upper_2515 :
    gridThreeSlice 1319 1319 256 ≤ 22600913731 := by
  have h := gridThreeSlice_le_base 1319 1319 256
  rw [gridThree_base_slice_2515] at h
  exact h

theorem gridThree_base_slice_2516 :
    gridThreeBaseSlice 1320 1320 256 = 21953950228 := by
  decide +kernel

theorem gridThree_slice_upper_2516 :
    gridThreeSlice 1320 1320 256 ≤ 21953950228 := by
  have h := gridThreeSlice_le_base 1320 1320 256
  rw [gridThree_base_slice_2516] at h
  exact h

theorem gridThree_base_slice_2517 :
    gridThreeBaseSlice 1321 1321 256 = 21629224363 := by
  decide +kernel

theorem gridThree_slice_upper_2517 :
    gridThreeSlice 1321 1321 256 ≤ 21629224363 := by
  have h := gridThreeSlice_le_base 1321 1321 256
  rw [gridThree_base_slice_2517] at h
  exact h

theorem gridThree_base_slice_2518 :
    gridThreeBaseSlice 1322 1322 256 = 20982477269 := by
  decide +kernel

theorem gridThree_slice_upper_2518 :
    gridThreeSlice 1322 1322 256 ≤ 20982477269 := by
  have h := gridThreeSlice_le_base 1322 1322 256
  rw [gridThree_base_slice_2518] at h
  exact h

theorem gridThree_base_slice_2519 :
    gridThreeBaseSlice 1323 1323 256 = 20657939885 := by
  decide +kernel

theorem gridThree_slice_upper_2519 :
    gridThreeSlice 1323 1323 256 ≤ 20657939885 := by
  have h := gridThreeSlice_le_base 1323 1323 256
  rw [gridThree_base_slice_2519] at h
  exact h

theorem gridThree_base_slice_2520 :
    gridThreeBaseSlice 1324 1324 256 = 20011399560 := by
  decide +kernel

theorem gridThree_slice_upper_2520 :
    gridThreeSlice 1324 1324 256 ≤ 20011399560 := by
  have h := gridThreeSlice_le_base 1324 1324 256
  rw [gridThree_base_slice_2520] at h
  exact h

theorem gridThree_base_slice_2521 :
    gridThreeBaseSlice 1325 1325 256 = 19687042074 := by
  decide +kernel

theorem gridThree_slice_upper_2521 :
    gridThreeSlice 1325 1325 256 ≤ 19687042074 := by
  have h := gridThreeSlice_le_base 1325 1325 256
  rw [gridThree_base_slice_2521] at h
  exact h

theorem gridThree_base_slice_2522 :
    gridThreeBaseSlice 1326 1326 256 = 19040698860 := by
  decide +kernel

theorem gridThree_slice_upper_2522 :
    gridThreeSlice 1326 1326 256 ≤ 19040698860 := by
  have h := gridThreeSlice_le_base 1326 1326 256
  rw [gridThree_base_slice_2522] at h
  exact h

theorem gridThree_base_slice_2523 :
    gridThreeBaseSlice 1327 1327 256 = 18716512700 := by
  decide +kernel

theorem gridThree_slice_upper_2523 :
    gridThreeSlice 1327 1327 256 ≤ 18716512700 := by
  have h := gridThreeSlice_le_base 1327 1327 256
  rw [gridThree_base_slice_2523] at h
  exact h

theorem gridThree_base_slice_2524 :
    gridThreeBaseSlice 1328 1328 256 = 18070356942 := by
  decide +kernel

theorem gridThree_slice_upper_2524 :
    gridThreeSlice 1328 1328 256 ≤ 18070356942 := by
  have h := gridThreeSlice_le_base 1328 1328 256
  rw [gridThree_base_slice_2524] at h
  exact h

theorem gridThree_base_slice_2525 :
    gridThreeBaseSlice 1329 1329 256 = 17746333510 := by
  decide +kernel

theorem gridThree_slice_upper_2525 :
    gridThreeSlice 1329 1329 256 ≤ 17746333510 := by
  have h := gridThreeSlice_le_base 1329 1329 256
  rw [gridThree_base_slice_2525] at h
  exact h

theorem gridThree_base_slice_2526 :
    gridThreeBaseSlice 1330 1330 256 = 17100355543 := by
  decide +kernel

theorem gridThree_slice_upper_2526 :
    gridThreeSlice 1330 1330 256 ≤ 17100355543 := by
  have h := gridThreeSlice_le_base 1330 1330 256
  rw [gridThree_base_slice_2526] at h
  exact h

theorem gridThree_base_slice_2527 :
    gridThreeBaseSlice 1331 1331 256 = 16776486256 := by
  decide +kernel

theorem gridThree_slice_upper_2527 :
    gridThreeSlice 1331 1331 256 ≤ 16776486256 := by
  have h := gridThreeSlice_le_base 1331 1331 256
  rw [gridThree_base_slice_2527] at h
  exact h

theorem gridThree_base_slice_2528 :
    gridThreeBaseSlice 1332 1332 256 = 16130676422 := by
  decide +kernel

theorem gridThree_slice_upper_2528 :
    gridThreeSlice 1332 1332 256 ≤ 16130676422 := by
  have h := gridThreeSlice_le_base 1332 1332 256
  rw [gridThree_base_slice_2528] at h
  exact h

theorem gridThree_base_slice_2529 :
    gridThreeBaseSlice 1333 1333 256 = 15806952672 := by
  decide +kernel

theorem gridThree_slice_upper_2529 :
    gridThreeSlice 1333 1333 256 ≤ 15806952672 := by
  have h := gridThreeSlice_le_base 1333 1333 256
  rw [gridThree_base_slice_2529] at h
  exact h

theorem gridThree_base_slice_2530 :
    gridThreeBaseSlice 1334 1334 256 = 15161301296 := by
  decide +kernel

theorem gridThree_slice_upper_2530 :
    gridThreeSlice 1334 1334 256 ≤ 15161301296 := by
  have h := gridThreeSlice_le_base 1334 1334 256
  rw [gridThree_base_slice_2530] at h
  exact h

theorem gridThree_base_slice_2531 :
    gridThreeBaseSlice 1335 1335 256 = 14837714469 := by
  decide +kernel

theorem gridThree_slice_upper_2531 :
    gridThreeSlice 1335 1335 256 ≤ 14837714469 := by
  have h := gridThreeSlice_le_base 1335 1335 256
  rw [gridThree_base_slice_2531] at h
  exact h

theorem gridThree_base_slice_2532 :
    gridThreeBaseSlice 1336 1336 256 = 14192211877 := by
  decide +kernel

theorem gridThree_slice_upper_2532 :
    gridThreeSlice 1336 1336 256 ≤ 14192211877 := by
  have h := gridThreeSlice_le_base 1336 1336 256
  rw [gridThree_base_slice_2532] at h
  exact h

theorem gridThree_base_slice_2533 :
    gridThreeBaseSlice 1337 1337 256 = 13868753360 := by
  decide +kernel

theorem gridThree_slice_upper_2533 :
    gridThreeSlice 1337 1337 256 ≤ 13868753360 := by
  have h := gridThreeSlice_le_base 1337 1337 256
  rw [gridThree_base_slice_2533] at h
  exact h

theorem gridThree_base_slice_2534 :
    gridThreeBaseSlice 1338 1338 256 = 13223389869 := by
  decide +kernel

theorem gridThree_slice_upper_2534 :
    gridThreeSlice 1338 1338 256 ≤ 13223389869 := by
  have h := gridThreeSlice_le_base 1338 1338 256
  rw [gridThree_base_slice_2534] at h
  exact h

theorem gridThree_base_slice_2535 :
    gridThreeBaseSlice 1339 1339 256 = 12900051032 := by
  decide +kernel

theorem gridThree_slice_upper_2535 :
    gridThreeSlice 1339 1339 256 ≤ 12900051032 := by
  have h := gridThreeSlice_le_base 1339 1339 256
  rw [gridThree_base_slice_2535] at h
  exact h

theorem gridThree_base_slice_2536 :
    gridThreeBaseSlice 1340 1340 256 = 12254816949 := by
  decide +kernel

theorem gridThree_slice_upper_2536 :
    gridThreeSlice 1340 1340 256 ≤ 12254816949 := by
  have h := gridThreeSlice_le_base 1340 1340 256
  rw [gridThree_base_slice_2536] at h
  exact h

theorem gridThree_base_slice_2537 :
    gridThreeBaseSlice 1341 1341 256 = 11931589153 := by
  decide +kernel

theorem gridThree_slice_upper_2537 :
    gridThreeSlice 1341 1341 256 ≤ 11931589153 := by
  have h := gridThreeSlice_le_base 1341 1341 256
  rw [gridThree_base_slice_2537] at h
  exact h

theorem gridThree_base_slice_2538 :
    gridThreeBaseSlice 1342 1342 256 = 11286474783 := by
  decide +kernel

theorem gridThree_slice_upper_2538 :
    gridThreeSlice 1342 1342 256 ≤ 11286474783 := by
  have h := gridThreeSlice_le_base 1342 1342 256
  rw [gridThree_base_slice_2538] at h
  exact h

theorem gridThree_base_slice_2539 :
    gridThreeBaseSlice 1343 1343 256 = 10963349388 := by
  decide +kernel

theorem gridThree_slice_upper_2539 :
    gridThreeSlice 1343 1343 256 ≤ 10963349388 := by
  have h := gridThreeSlice_le_base 1343 1343 256
  rw [gridThree_base_slice_2539] at h
  exact h

theorem gridThree_base_slice_2540 :
    gridThreeBaseSlice 1344 1344 256 = 10318345011 := by
  decide +kernel

theorem gridThree_slice_upper_2540 :
    gridThreeSlice 1344 1344 256 ≤ 10318345011 := by
  have h := gridThreeSlice_le_base 1344 1344 256
  rw [gridThree_base_slice_2540] at h
  exact h

theorem gridThree_base_slice_2541 :
    gridThreeBaseSlice 1345 1345 256 = 9995313353 := by
  decide +kernel

theorem gridThree_slice_upper_2541 :
    gridThreeSlice 1345 1345 256 ≤ 9995313353 := by
  have h := gridThreeSlice_le_base 1345 1345 256
  rw [gridThree_base_slice_2541] at h
  exact h

theorem gridThree_base_slice_2542 :
    gridThreeBaseSlice 1346 1346 256 = 9350409261 := by
  decide +kernel

theorem gridThree_slice_upper_2542 :
    gridThreeSlice 1346 1346 256 ≤ 9350409261 := by
  have h := gridThreeSlice_le_base 1346 1346 256
  rw [gridThree_base_slice_2542] at h
  exact h

theorem gridThree_base_slice_2543 :
    gridThreeBaseSlice 1347 1347 256 = 9027462672 := by
  decide +kernel

theorem gridThree_slice_upper_2543 :
    gridThreeSlice 1347 1347 256 ≤ 9027462672 := by
  have h := gridThreeSlice_le_base 1347 1347 256
  rw [gridThree_base_slice_2543] at h
  exact h

theorem gridThree_base_slice_2544 :
    gridThreeBaseSlice 1348 1348 256 = 8382649130 := by
  decide +kernel

theorem gridThree_slice_upper_2544 :
    gridThreeSlice 1348 1348 256 ≤ 8382649130 := by
  have h := gridThreeSlice_le_base 1348 1348 256
  rw [gridThree_base_slice_2544] at h
  exact h

theorem gridThree_base_slice_2545 :
    gridThreeBaseSlice 1349 1349 256 = 8059778930 := by
  decide +kernel

theorem gridThree_slice_upper_2545 :
    gridThreeSlice 1349 1349 256 ≤ 8059778930 := by
  have h := gridThreeSlice_le_base 1349 1349 256
  rw [gridThree_base_slice_2545] at h
  exact h

theorem gridThree_base_slice_2546 :
    gridThreeBaseSlice 1350 1350 256 = 7415046204 := by
  decide +kernel

theorem gridThree_slice_upper_2546 :
    gridThreeSlice 1350 1350 256 ≤ 7415046204 := by
  have h := gridThreeSlice_le_base 1350 1350 256
  rw [gridThree_base_slice_2546] at h
  exact h

theorem gridThree_base_slice_2547 :
    gridThreeBaseSlice 1351 1351 256 = 7092243690 := by
  decide +kernel

theorem gridThree_slice_upper_2547 :
    gridThreeSlice 1351 1351 256 ≤ 7092243690 := by
  have h := gridThreeSlice_le_base 1351 1351 256
  rw [gridThree_base_slice_2547] at h
  exact h

theorem gridThree_base_slice_2548 :
    gridThreeBaseSlice 1352 1352 256 = 6447582032 := by
  decide +kernel

theorem gridThree_slice_upper_2548 :
    gridThreeSlice 1352 1352 256 ≤ 6447582032 := by
  have h := gridThreeSlice_le_base 1352 1352 256
  rw [gridThree_base_slice_2548] at h
  exact h

theorem gridThree_base_slice_2549 :
    gridThreeBaseSlice 1353 1353 256 = 6124838497 := by
  decide +kernel

theorem gridThree_slice_upper_2549 :
    gridThreeSlice 1353 1353 256 ≤ 6124838497 := by
  have h := gridThreeSlice_le_base 1353 1353 256
  rw [gridThree_base_slice_2549] at h
  exact h

theorem gridThree_base_slice_2550 :
    gridThreeBaseSlice 1354 1354 256 = 5480238136 := by
  decide +kernel

theorem gridThree_slice_upper_2550 :
    gridThreeSlice 1354 1354 256 ≤ 5480238136 := by
  have h := gridThreeSlice_le_base 1354 1354 256
  rw [gridThree_base_slice_2550] at h
  exact h

theorem gridThree_base_slice_2551 :
    gridThreeBaseSlice 1355 1355 256 = 5157544859 := by
  decide +kernel

theorem gridThree_slice_upper_2551 :
    gridThreeSlice 1355 1355 256 ≤ 5157544859 := by
  have h := gridThreeSlice_le_base 1355 1355 256
  rw [gridThree_base_slice_2551] at h
  exact h

theorem gridThree_base_slice_2552 :
    gridThreeBaseSlice 1356 1356 256 = 4512996020 := by
  decide +kernel

theorem gridThree_slice_upper_2552 :
    gridThreeSlice 1356 1356 256 ≤ 4512996020 := by
  have h := gridThreeSlice_le_base 1356 1356 256
  rw [gridThree_base_slice_2552] at h
  exact h

theorem gridThree_base_slice_2553 :
    gridThreeBaseSlice 1357 1357 256 = 4190344262 := by
  decide +kernel

theorem gridThree_slice_upper_2553 :
    gridThreeSlice 1357 1357 256 ≤ 4190344262 := by
  have h := gridThreeSlice_le_base 1357 1357 256
  rw [gridThree_base_slice_2553] at h
  exact h

theorem gridThree_base_slice_2554 :
    gridThreeBaseSlice 1358 1358 256 = 3545837161 := by
  decide +kernel

theorem gridThree_slice_upper_2554 :
    gridThreeSlice 1358 1358 256 ≤ 3545837161 := by
  have h := gridThreeSlice_le_base 1358 1358 256
  rw [gridThree_base_slice_2554] at h
  exact h

theorem gridThree_base_slice_2555 :
    gridThreeBaseSlice 1359 1359 256 = 3223218167 := by
  decide +kernel

theorem gridThree_slice_upper_2555 :
    gridThreeSlice 1359 1359 256 ≤ 3223218167 := by
  have h := gridThreeSlice_le_base 1359 1359 256
  rw [gridThree_base_slice_2555] at h
  exact h

theorem gridThree_base_slice_2556 :
    gridThreeBaseSlice 1360 1360 256 = 2578742992 := by
  decide +kernel

theorem gridThree_slice_upper_2556 :
    gridThreeSlice 1360 1360 256 ≤ 2578742992 := by
  have h := gridThreeSlice_le_base 1360 1360 256
  rw [gridThree_base_slice_2556] at h
  exact h

theorem gridThree_base_slice_2557 :
    gridThreeBaseSlice 1361 1361 256 = 2256147990 := by
  decide +kernel

theorem gridThree_slice_upper_2557 :
    gridThreeSlice 1361 1361 256 ≤ 2256147990 := by
  have h := gridThreeSlice_le_base 1361 1361 256
  rw [gridThree_base_slice_2557] at h
  exact h

theorem gridThree_base_slice_2558 :
    gridThreeBaseSlice 1362 1362 256 = 1611694928 := by
  decide +kernel

theorem gridThree_slice_upper_2558 :
    gridThreeSlice 1362 1362 256 ≤ 1611694928 := by
  have h := gridThreeSlice_le_base 1362 1362 256
  rw [gridThree_base_slice_2558] at h
  exact h

theorem gridThree_base_slice_2559 :
    gridThreeBaseSlice 1363 1363 256 = 1289115127 := by
  decide +kernel

theorem gridThree_slice_upper_2559 :
    gridThreeSlice 1363 1363 256 ≤ 1289115127 := by
  have h := gridThreeSlice_le_base 1363 1363 256
  rw [gridThree_base_slice_2559] at h
  exact h

end GoldbachChowla.Certificate
