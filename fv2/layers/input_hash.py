"""The hash of the inputs of the layer kit: sha256 over every input's name and bits, in sorted order (the same as in inputs.sha256). usage: input_hash.py q0.6B_x.npz"""
import hashlib, sys, numpy as np
z = np.load(sys.argv[1]); h = hashlib.sha256()
for k in sorted(z.files): h.update(k.encode()); h.update(z[k].tobytes())
print(len(z.files), "inputs, hash of names and bits:", h.hexdigest())
