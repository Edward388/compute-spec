"""Compares what bits.py wrote with the published records. usage: records.py 0.6B|1.7B ATTENTION GOT.json"""
import json, sys, check_chip as c
m, a, g = sys.argv[1:]; M = json.load(open("models.json"))[m]; r = M["reference"]; r = r if a == "1" else r.replace(".json", "-attention2.json"); c.test_itself(r, 8, M["expected"]["full"])
l, n = c.compare(json.load(open(r)), json.load(open(g)), 8, M["expected"]["full"]); print("RECORDS", m, "attention", a, "|", l, "|", n, flush=True); sys.exit(not l.startswith("SAME"))
