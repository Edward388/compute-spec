"""Point 3 of the fv2 rule: two bits.py files (FV2=1), CPU and card. Every operation output and every score of every step compared, paired by place and name;
ends FAILED unless all are equal and the counts are those expected. Also says how many operations are outputs of the seven fv2 linear layers.  usage: fv2_compare.py CPU.json CARD.json"""
import json, sys
a, b = (json.load(open(f)) for f in sys.argv[1:3]); bad = []
k = b.get("prompts done")      # a partial record of the card (BITS_PARTIAL): compare only the prompts it finished, and never call that a pass
if k is not None:
    b.setdefault("model", a["model"]); a = dict(a, ops=[x for x in a["ops"] if x[0] == "model made" or int(x[0].split(":")[0].split()[1]) < k], texts=a["texts"][:k], steps=a["steps"][:len(b["steps"])])
    print(f"PARTIAL: the card finished {k} of 8 prompts; only those are compared")
print("A:", a["what"]); print("B:", b["what"])
if a["model"] != b["model"] or "fv2" not in a["what"] or "fv2" not in b["what"]: bad.append("not two fv2 runs of one model")
na, nb = len(a["ops"]), len(b["ops"]); same = sum(1 for x, y in zip(a["ops"], b["ops"]) if x == y); first = next((i for i, (x, y) in enumerate(zip(a["ops"], b["ops"])) if x != y), None)
lin = sum(1 for x, y in zip(a["ops"], b["ops"]) if x == y and x[0].split(": ")[-1].split(".")[-1] in ("q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"))
print(f"operations: A {na}, B {nb}, same {same}" + ("" if first is None else f", first different at {first}: {a['ops'][first][:2]} / {b['ops'][first][:2]}"))
print(f"of them inside the seven fv2 linear layers: {lin}")
ss = sum(1 for x, y in zip(a["steps"], b["steps"]) if x == y); print(f"scores of steps: A {len(a['steps'])}, B {len(b['steps'])}, same {ss}")
print(f"generated texts: same {sum(1 for x, y in zip(a['texts'], b['texts']) if x == y)} of {len(a['texts'])}")
if na != nb or same != na or na == 0: bad.append("operations")
if len(a["steps"]) != len(b["steps"]) or ss != len(a["steps"]) or not ss: bad.append("scores")
if a["texts"] != b["texts"] or len(a["texts"]) != (8 if k is None else k): bad.append("texts")
if lin == 0: bad.append("no operation inside the fv2 layers was compared")
if k is not None and not bad: print(f"FV2 SAME BITS: PARTIAL, SAME IN THE {k} PROMPTS COMPARED (not a pass)"); sys.exit(2)
print("FV2 SAME BITS:", "ALL SAME" if not bad else "FAILED: " + ", ".join(bad)); sys.exit(bool(bad))
