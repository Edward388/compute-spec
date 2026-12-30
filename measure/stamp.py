"""First log line of every measurement: which code, which software, which GPU."""
import glob, hashlib, importlib.metadata as im, os, subprocess, sys
import torch
def stamp():
    w = os.path.dirname(os.path.abspath(__file__)); sha = lambda f: hashlib.sha256(open(f, "rb").read()).hexdigest()[:12]
    ver = open(w + "/VERSION").read().strip() if os.path.exists(w + "/VERSION") else "unknown"
    pk = {x.metadata["Name"]: x.version for x in im.distributions() if x.metadata["Name"]}
    gpu = torch.cuda.get_device_name() if torch.cuda.is_available() else "cpu"
    drv = subprocess.run("nvidia-smi --query-gpu=driver_version --format=csv,noheader || true", shell=True, capture_output=True, text=True).stdout.strip().split("\n")[0]
    s = (f"STAMP commit {ver} | files " + " ".join(f"{os.path.basename(f)}={sha(f)}" for f in sorted(glob.glob(w + "/*.py"))) +
         f" | torch {torch.__version__} cuda {torch.version.cuda} cublas {next((v for k, v in pk.items() if 'cublas' in k.lower()), 'not found')} transformers {pk.get('transformers')} driver {drv} | gpu {gpu}"
         f" | job {os.environ.get('SLURM_JOB_ID')} | argv {' '.join(sys.argv)}")
    print(s, flush=True); return s
