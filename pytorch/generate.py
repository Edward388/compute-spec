# An ordinary Hugging Face script. It knows nothing about the unit.
import sys, time, torch
from transformers import AutoModelForCausalLM, AutoTokenizer
name, device, tokens = sys.argv[1], sys.argv[2], int(sys.argv[3])
tok = AutoTokenizer.from_pretrained(name); model = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).to(device).eval()
ids = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True).to(device)
if device == "cuda": torch.cuda.synchronize()
t = time.time(); out = model.generate(**ids, max_new_tokens=tokens, do_sample=False)
if device == "cuda": torch.cuda.synchronize()
new = out[0, ids["input_ids"].shape[1]:]; print(f"{len(new)} new tokens after {ids['input_ids'].shape[1]}, {time.time() - t:.2f} s on {device}"); print("ids", new.tolist()); print(tok.decode(new, skip_special_tokens=True))
