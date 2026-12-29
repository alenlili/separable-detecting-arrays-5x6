"""Run one local job at lowered priority on one allowed CPU."""
import ctypes
import os
import subprocess
import sys

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
if sys.platform == "win32":
    from ctypes import wintypes
    api = ctypes.WinDLL("kernel32", use_last_error=True)
    self_process = wintypes.HANDLE(-1)
    allowed = ctypes.c_size_t()
    machine = ctypes.c_size_t()
    if not api.GetProcessAffinityMask(self_process, ctypes.byref(allowed), ctypes.byref(machine)):
        raise ctypes.WinError(ctypes.get_last_error())
    bit = 1 << (allowed.value.bit_length() - 1)
    if not api.SetProcessAffinityMask(self_process, ctypes.c_size_t(bit)):
        raise ctypes.WinError(ctypes.get_last_error())
    if not api.SetPriorityClass(self_process, subprocess.BELOW_NORMAL_PRIORITY_CLASS):
        raise ctypes.WinError(ctypes.get_last_error())
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
else:
    os.nice(10)
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    flags = 0
with subprocess.Popen(sys.argv[1:], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                      creationflags=flags) as proc:
    for line in proc.stdout:
        sys.stdout.buffer.write(line)
        sys.stdout.buffer.flush()
    sys.exit(proc.wait())
