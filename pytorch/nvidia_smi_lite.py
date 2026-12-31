"""Clock and power of the card while something runs, read by the driver's own library (NVML) every 5 ms in a second thread. (0, 0): no reading."""
import ctypes, statistics as st, threading, time
L = H = None; go = False; S = []; T = None
try:
    L = ctypes.CDLL("libnvidia-ml.so.1"); L.nvmlInit_v2(); H = ctypes.c_void_p(); import os; L.nvmlDeviceGetHandleByIndex_v2(int((os.environ.get("CUDA_VISIBLE_DEVICES") or "0").split(",")[0]) if (os.environ.get("CUDA_VISIBLE_DEVICES") or "0")[0].isdigit() else 0, ctypes.byref(H))
except OSError: L = None
def loop():
    c, p = ctypes.c_uint(), ctypes.c_uint()
    while go:
        if L.nvmlDeviceGetClockInfo(H, 1, ctypes.byref(c)) == 0 and L.nvmlDeviceGetPowerUsage(H, ctypes.byref(p)) == 0: S.append((c.value, p.value / 1000))
        time.sleep(.005)
def start():
    global go, T
    S.clear()
    if L: go = True; T = threading.Thread(target=loop, daemon=True); T.start()
def stop():
    global go
    go = False
    if T: T.join()
    return (st.median(a for a, _ in S), st.median(b for _, b in S)) if S else (0, 0)
