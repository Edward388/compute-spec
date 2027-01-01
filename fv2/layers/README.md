# The layer kit of fv2

Every linear layer of Qwen3-0.6B and Qwen3-1.7B (196 each), computed with fv2 on the same inputs, one hash a layer, compared with the hashes a CPU gave (`q0.6B_refs.json`, `q1.7B_refs.json`).

## The text

`text.txt` is the first 4,000 characters of WikiText-2 (raw), test part: Stephen Merity, Caiming Xiong, James Bradbury and Richard Socher, "Pointer Sentinel Mixture Models", 2016, https://huggingface.co/datasets/Salesforce/wikitext. WikiText is made of Wikipedia articles and is under the Creative Commons Attribution-ShareAlike license (CC BY-SA 3.0); so is this excerpt. Its first 256 tokens are the same as those of the whole text for both models (checked).

## Steps: download, check the hash, compare the layers

```
cd fv2/layers
curl -LO https://github.com/Edward388/compute-spec/releases/download/fv2-layer-inputs-2027-01-01/q0.6B_x.npz          # 83 MB; q1.7B_x.npz is 143 MB
shasum -a 256 -c inputs.sha256 --ignore-missing     # or: python input_hash.py q0.6B_x.npz
python layers_run.py fastcpu MODEL_FOLDER q0.6B out.json     # every layer against q0.6B_refs.json; MODEL_FOLDER: Qwen/Qwen3-0.6B at the commit in ../../pytorch/models.json
```

Instead of `fastcpu`, `layers_run.py` takes `jax` (32-bit whole numbers only, as on a TPU), `mfma` (our AMD kernel), `fast` (NVIDIA) or `torch` (the plain definition, `fv2.py`).

## Why the inputs are files, and why making them again gives another hash

The inputs are what the plain bf16 model, with ordinary PyTorch, passes to each linear layer on the first 256 tokens of `text.txt` (`layers_make.py`). We made them on an Intel Xeon 6760P CPU. Ordinary PyTorch does not give the same bits on every chip: made again on an Apple M4 CPU with the same steps, 43,045,034 of the 51,380,224 numbers differ for Qwen3-0.6B. The inputs of layer 0's attention are the same; at the input of layer 0's last MLP product 65,272 of 786,432 differ, most by about one step of bf16 (median relative difference 0.66 %); the differences then grow from layer to layer (median 2.3 % over all inputs, a few numbers much more). These are different bits, not a worse answer on either chip. So a hash made from your own inputs will differ from ours, and `q*_refs.json` only fits the inputs we used: download them. Our definition gives the two CPUs the same bits (14,777 of 14,777 operations for whole texts, `../../pytorch/results/apple_m4_cpu_2027-01-01/`); the next version of this kit makes its inputs with our definition, so that any chip can make them from `text.txt`.
