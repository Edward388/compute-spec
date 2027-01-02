"""Runs tpu/int_model.py unchanged, with `import jax` going to the Apple-GPU stand-in (apple/mpsjax). At the end: how many results of our arrays were on the CPU while computing (must be 0)."""
import atexit, os, runpy, sys
sys.path.insert(0, os.environ["JAXSITE"]); import jax
atexit.register(lambda: print(f"MPS_CPU_RESULTS {jax.CPU_RESULTS[0]} (results on the CPU while computing; 0 means every whole-number step ran on the Apple GPU)", flush=True))
sys.argv = ["int_model.py"] + sys.argv[1:]; runpy.run_path("int_model.py", run_name="__main__")
