import One.G.SiluP.P20   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 43008 .. 45055 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1344 : chkP 43008 32 = true := by decide +kernel
theorem p1345 : chkP 43040 32 = true := by decide +kernel
theorem p1346 : chkP 43072 32 = true := by decide +kernel
theorem p1347 : chkP 43104 32 = true := by decide +kernel
theorem p1348 : chkP 43136 32 = true := by decide +kernel
theorem p1349 : chkP 43168 32 = true := by decide +kernel
theorem p1350 : chkP 43200 32 = true := by decide +kernel
theorem p1351 : chkP 43232 32 = true := by decide +kernel
theorem p1352 : chkP 43264 32 = true := by decide +kernel
theorem p1353 : chkP 43296 32 = true := by decide +kernel
theorem p1354 : chkP 43328 32 = true := by decide +kernel
theorem p1355 : chkP 43360 32 = true := by decide +kernel
theorem p1356 : chkP 43392 32 = true := by decide +kernel
theorem p1357 : chkP 43424 32 = true := by decide +kernel
theorem p1358 : chkP 43456 32 = true := by decide +kernel
theorem p1359 : chkP 43488 32 = true := by decide +kernel
theorem p1360 : chkP 43520 32 = true := by decide +kernel
theorem p1361 : chkP 43552 32 = true := by decide +kernel
theorem p1362 : chkP 43584 32 = true := by decide +kernel
theorem p1363 : chkP 43616 32 = true := by decide +kernel
theorem p1364 : chkP 43648 32 = true := by decide +kernel
theorem p1365 : chkP 43680 32 = true := by decide +kernel
theorem p1366 : chkP 43712 32 = true := by decide +kernel
theorem p1367 : chkP 43744 32 = true := by decide +kernel
theorem p1368 : chkP 43776 32 = true := by decide +kernel
theorem p1369 : chkP 43808 32 = true := by decide +kernel
theorem p1370 : chkP 43840 32 = true := by decide +kernel
theorem p1371 : chkP 43872 32 = true := by decide +kernel
theorem p1372 : chkP 43904 32 = true := by decide +kernel
theorem p1373 : chkP 43936 32 = true := by decide +kernel
theorem p1374 : chkP 43968 32 = true := by decide +kernel
theorem p1375 : chkP 44000 32 = true := by decide +kernel
theorem p1376 : chkP 44032 32 = true := by decide +kernel
theorem p1377 : chkP 44064 32 = true := by decide +kernel
theorem p1378 : chkP 44096 32 = true := by decide +kernel
theorem p1379 : chkP 44128 32 = true := by decide +kernel
theorem p1380 : chkP 44160 32 = true := by decide +kernel
theorem p1381 : chkP 44192 32 = true := by decide +kernel
theorem p1382 : chkP 44224 32 = true := by decide +kernel
theorem p1383 : chkP 44256 32 = true := by decide +kernel
theorem p1384 : chkP 44288 32 = true := by decide +kernel
theorem p1385 : chkP 44320 32 = true := by decide +kernel
theorem p1386 : chkP 44352 32 = true := by decide +kernel
theorem p1387 : chkP 44384 32 = true := by decide +kernel
theorem p1388 : chkP 44416 32 = true := by decide +kernel
theorem p1389 : chkP 44448 32 = true := by decide +kernel
theorem p1390 : chkP 44480 32 = true := by decide +kernel
theorem p1391 : chkP 44512 32 = true := by decide +kernel
theorem p1392 : chkP 44544 32 = true := by decide +kernel
theorem p1393 : chkP 44576 32 = true := by decide +kernel
theorem p1394 : chkP 44608 32 = true := by decide +kernel
theorem p1395 : chkP 44640 32 = true := by decide +kernel
theorem p1396 : chkP 44672 32 = true := by decide +kernel
theorem p1397 : chkP 44704 32 = true := by decide +kernel
theorem p1398 : chkP 44736 32 = true := by decide +kernel
theorem p1399 : chkP 44768 32 = true := by decide +kernel
theorem p1400 : chkP 44800 32 = true := by decide +kernel
theorem p1401 : chkP 44832 32 = true := by decide +kernel
theorem p1402 : chkP 44864 32 = true := by decide +kernel
theorem p1403 : chkP 44896 32 = true := by decide +kernel
theorem p1404 : chkP 44928 32 = true := by decide +kernel
theorem p1405 : chkP 44960 32 = true := by decide +kernel
theorem p1406 : chkP 44992 32 = true := by decide +kernel
theorem p1407 : chkP 45024 32 = true := by decide +kernel

end One.G.SLP
