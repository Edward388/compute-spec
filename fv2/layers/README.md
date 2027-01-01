# The layer kit of fv2

Every linear layer of Qwen3-0.6B and Qwen3-1.7B (196 each), computed with fv2 on the same inputs, one hash a layer, compared with the hashes a CPU gave (`q0.6B_refs.json`, `q1.7B_refs.json`).

## The text

`text.txt` is the first 4,000 characters of WikiText-2 (raw), test part: Stephen Merity, Caiming Xiong, James Bradbury and Richard Socher, "Pointer Sentinel Mixture Models", 2016, https://huggingface.co/datasets/Salesforce/wikitext. WikiText is made of Wikipedia articles and is under the Creative Commons Attribution-ShareAlike license (CC BY-SA 3.0); so is this excerpt. Its first 256 tokens are the same as those of the whole text for both models (checked).

## Steps

```
cd fv2/layers
python layers_make.py MODEL_FOLDER text.txt 256 mine0.6B      # makes mine0.6B_x.npz (the inputs) and mine0.6B_refs.json
python input_hash.py mine0.6B_x.npz                           # compare with the hash in inputs.sha256
python layers_run.py fastcpu MODEL_FOLDER mine0.6B out.json   # every layer, against the hashes in mine0.6B_refs.json
```

The inputs are what the plain bf16 model passes to each linear layer. **The inputs we used were made with ordinary PyTorch (plain bf16) on one x86 CPU of a shared cluster; on another chip they can differ.** We tried it: on an Apple M4 CPU the same steps gave other inputs (43,045,034 of 51,380,224 numbers differ for Qwen3-0.6B; the inputs of layer 0's attention are the same, those of layer 0's MLP output onward are not). So on another chip the hash in `inputs.sha256` will most likely not match, and `q*_refs.json` does not apply to inputs made there (your own `mine*_refs.json` does). Our results on the TPU, the MI300X and the Apple M4 all used the same input files, the ones of `inputs.sha256`; those files (83 MB and 143 MB) are not in this repository.

Next version: the inputs are made with our definition instead of ordinary PyTorch, so that every chip makes the same inputs from `text.txt`, with new reference hashes.
