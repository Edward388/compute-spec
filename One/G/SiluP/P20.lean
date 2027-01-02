import One.G.SiluP.P19   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 40960 .. 43007 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1280 : chkP 40960 32 = true := by decide +kernel
theorem p1281 : chkP 40992 32 = true := by decide +kernel
theorem p1282 : chkP 41024 32 = true := by decide +kernel
theorem p1283 : chkP 41056 32 = true := by decide +kernel
theorem p1284 : chkP 41088 32 = true := by decide +kernel
theorem p1285 : chkP 41120 32 = true := by decide +kernel
theorem p1286 : chkP 41152 32 = true := by decide +kernel
theorem p1287 : chkP 41184 32 = true := by decide +kernel
theorem p1288 : chkP 41216 32 = true := by decide +kernel
theorem p1289 : chkP 41248 32 = true := by decide +kernel
theorem p1290 : chkP 41280 32 = true := by decide +kernel
theorem p1291 : chkP 41312 32 = true := by decide +kernel
theorem p1292 : chkP 41344 32 = true := by decide +kernel
theorem p1293 : chkP 41376 32 = true := by decide +kernel
theorem p1294 : chkP 41408 32 = true := by decide +kernel
theorem p1295 : chkP 41440 32 = true := by decide +kernel
theorem p1296 : chkP 41472 32 = true := by decide +kernel
theorem p1297 : chkP 41504 32 = true := by decide +kernel
theorem p1298 : chkP 41536 32 = true := by decide +kernel
theorem p1299 : chkP 41568 32 = true := by decide +kernel
theorem p1300 : chkP 41600 32 = true := by decide +kernel
theorem p1301 : chkP 41632 32 = true := by decide +kernel
theorem p1302 : chkP 41664 32 = true := by decide +kernel
theorem p1303 : chkP 41696 32 = true := by decide +kernel
theorem p1304 : chkP 41728 32 = true := by decide +kernel
theorem p1305 : chkP 41760 32 = true := by decide +kernel
theorem p1306 : chkP 41792 32 = true := by decide +kernel
theorem p1307 : chkP 41824 32 = true := by decide +kernel
theorem p1308 : chkP 41856 32 = true := by decide +kernel
theorem p1309 : chkP 41888 32 = true := by decide +kernel
theorem p1310 : chkP 41920 32 = true := by decide +kernel
theorem p1311 : chkP 41952 32 = true := by decide +kernel
theorem p1312 : chkP 41984 32 = true := by decide +kernel
theorem p1313 : chkP 42016 32 = true := by decide +kernel
theorem p1314 : chkP 42048 32 = true := by decide +kernel
theorem p1315 : chkP 42080 32 = true := by decide +kernel
theorem p1316 : chkP 42112 32 = true := by decide +kernel
theorem p1317 : chkP 42144 32 = true := by decide +kernel
theorem p1318 : chkP 42176 32 = true := by decide +kernel
theorem p1319 : chkP 42208 32 = true := by decide +kernel
theorem p1320 : chkP 42240 32 = true := by decide +kernel
theorem p1321 : chkP 42272 32 = true := by decide +kernel
theorem p1322 : chkP 42304 32 = true := by decide +kernel
theorem p1323 : chkP 42336 32 = true := by decide +kernel
theorem p1324 : chkP 42368 32 = true := by decide +kernel
theorem p1325 : chkP 42400 32 = true := by decide +kernel
theorem p1326 : chkP 42432 32 = true := by decide +kernel
theorem p1327 : chkP 42464 32 = true := by decide +kernel
theorem p1328 : chkP 42496 32 = true := by decide +kernel
theorem p1329 : chkP 42528 32 = true := by decide +kernel
theorem p1330 : chkP 42560 32 = true := by decide +kernel
theorem p1331 : chkP 42592 32 = true := by decide +kernel
theorem p1332 : chkP 42624 32 = true := by decide +kernel
theorem p1333 : chkP 42656 32 = true := by decide +kernel
theorem p1334 : chkP 42688 32 = true := by decide +kernel
theorem p1335 : chkP 42720 32 = true := by decide +kernel
theorem p1336 : chkP 42752 32 = true := by decide +kernel
theorem p1337 : chkP 42784 32 = true := by decide +kernel
theorem p1338 : chkP 42816 32 = true := by decide +kernel
theorem p1339 : chkP 42848 32 = true := by decide +kernel
theorem p1340 : chkP 42880 32 = true := by decide +kernel
theorem p1341 : chkP 42912 32 = true := by decide +kernel
theorem p1342 : chkP 42944 32 = true := by decide +kernel
theorem p1343 : chkP 42976 32 = true := by decide +kernel

end One.G.SLP
