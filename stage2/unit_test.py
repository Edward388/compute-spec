"""The printed unit (tile, control, output register, output circuit) against Lean clock by clock, and every printed answer against exact arithmetic worked out from the wires alone.
usage: unit_test.py stim KIND SEED T R C S limit        > words, one line per clock: reset valid last wa0 .. wb0 ..
         polite: the next last step waits until all results are read, as the signal `room` tells; long matrices followed at once by matrices of ONE step, matrices without any valid step, pauses, resets in the middle
         rude:   the same without waiting: a last step comes while results of the matrix before are still being read, or right after another one
         mixed:  between two resets: two matrices as they should be, then ONE fault in the marks (in the clock of the last answer, too early, one place missing, or one step late, in turn), then two matrices as they should be
         wild:   marks and valid bits anywhere
       unit_test.py bench R C S limit                   > tb.v
       unit_test.py check STIM LEAN SIM R C S limit NAME same|must|may
What a run needs, fixed before the runs: every register and output equal, nothing undefined, no wrong answer, the warning on exactly from the first fault to the next reset (worked out from the wires alone); and
         polite: at least 40 sure answers with products     rude: at least 1 sure answer and 1 with the warning
         mixed: at least 2 pieces, and in every complete piece sure answers with products before the fault and only "not sure" after it     wild: no number asked for, only told
       must: a circuit broken on purpose that has to be noticed here; may: one that need not (told either way)"""
import collections, random, sys
from fractions import Fraction as Q
m, a = sys.argv[1], sys.argv[2:]; NAMES = "ready room v bad n_matrix n_result T r ans ph cnt bad_now q line".split(); P, X, N = 8, 8, 8; W = N * 16
def num(r, k): e = (lambda: r.randint(0, 254), lambda: 127 + r.randint(-3, 3), lambda: r.choice([0, 0, 1, 127, 254]), lambda: 100 + r.randint(0, 40))[k](); return r.getrandbits(1) << 15 | e << 7 | r.getrandbits(7)
if m == "stim":
    kind, seed, T, R, C, S, limit = a[0], *map(int, a[1:]); r = random.Random(f"{kind}{seed}"); word = lambda v: sum(z << (16 * i) for i, z in enumerate(v)); say = lambda rst, v, l, w: print(rst, int(v), int(l), " ".join(f"{z:x}" for z in w)); junk = lambda: [r.getrandbits(W) for _ in range(R + C)]
    results = R * C * S; now = turn = 0
    while now < T:
        for z in range(R + C + S + 1): say(int(z == 0), r.getrandbits(1), r.getrandbits(1), junk()); now += 1
        calm = 0          # up to this clock ordinary numbers only (no infinity, no cancelling), so that there are sure answers before the first fault
        steps = []; free = 0          # steps: (valid bit per place, mark); free: first step that may be a last one
        need = -(-(2 * S + results) // S)
        if kind == "wild": piece = [(int(r.random() < .85), int(r.random() < .02)) for _ in range(500)]
        elif kind == "mixed":
            for q in range(4):
                for s in range(r.choice([1, 4, 9] if q > 1 else [1, 4]) - 1): steps.append(([int(r.random() < .9) for _ in range(S)], 0))
                while len(steps) < free: steps.append(([0] * S, 0))
                steps.append(([1] * S, 1)); free = len(steps) - 1 + need
            piece = [(v[h], l) for v, l in steps + [([0] * S, 0)] * (need + 1) for h in range(S)]; first = [u for u in range(0, len(piece), S) if piece[u][1]]; f = lambda u, l: piece.__setitem__(u, (piece[u][0], l)); kinds = ["edge", "early", "missing", "late"] if S > 1 else ["edge", "early"]; z = kinds[(seed + turn) % len(kinds)]; turn += 1; calm = first[1] + S          # edge: a mark in the very clock in which the last answer of a matrix is taken, one clock too early
            if z == "edge": f(first[1] + 2 * S + results - 1, 1)
            elif z == "early": f(first[1] + S * r.randint(1, need - 1), 1)
            elif z == "missing": f(first[2] + r.randrange(S), 0)
            else: f(first[2], 0); f(first[2] + S, 1)
        else:
            for q in range(r.randint(3, 7)):
                K = 1 if q % 2 else r.choice([2, 9, 23, 40]); z = r.random() < .15; own = kind == "rude" and q == 0; K, z = (2, False) if own else (K, z)          # every second matrix has one step only; some have no valid step
                for s in range(K - 1): steps.append(([int(not z and r.random() < .9) for _ in range(S)], 0))
                if kind == "polite" or q == 1 or r.random() < .4:
                    while len(steps) < free: steps.append(([0] * S, 0))
                steps.append(([int(not z and r.random() < .95) for _ in range(S)], 1)); free = len(steps) - 1 + need
                if own: calm = 2 * S
            steps += [([0] * S, 0)] * (free - len(steps) + 2 if r.random() < .8 else r.randint(1, 8)); piece = [(v[h], l) for v, l in steps for h in range(S)]
        k = r.randrange(4)
        for t, (v, l) in enumerate(piece):
            w = [[num(r, 1 if t < calm else k) for _ in range(N)] for _ in range(R + C)]
            if r.random() < .01 and t >= calm: w[r.randrange(R + C)][0] = 0x7f80 | r.getrandbits(1)
            if t >= S and r.random() < .25 and t >= calm: w = [[z ^ 0x8000 for z in x] if g < R else x for g, x in enumerate(old[t - S])]          # the same products with the other sign
            old = (old if t else []) + [w]; say(0, v, l, [word(x) for x in w] if v else junk()); now += 1
elif m == "bench":
    R, C, S, limit = map(int, a); sb = 51; tb = (limit + 1).bit_length(); n = R * C * S; kb = (2 * S + n).bit_length(); w = dict(ready=1, room=1, o_v=1, o_bad=1, o_q=8, o_n=max(1, (n - 1).bit_length()), o_T=tb, o_r=sb, ans=17, ph=S.bit_length(), cnt=kb, bad=1, q=8, line=(R + C - 1) * S * tb)
    i = [f"wa{k}" for k in range(R)] + [f"wb{k}" for k in range(C)]; nl = "\n"
    print(f"`timescale 1ns/1ns\nmodule tb;\n  reg clk = 0, rst, valid, last; reg [{W - 1}:0] {', '.join(i)}; integer f, c;\n" + nl.join(f"  wire [{b - 1}:0] {k};" for k, b in w.items()) + f"\n  whole u(.clk(clk), .rst(rst), .valid(valid), .last(last), {', '.join(f'.{k}({k})' for k in i + list(w))});\n  initial begin f = $fopen(\"stim.txt\", \"r\"); c = $fscanf(f, \"%h %h %h{' %h' * len(i)}\", rst, valid, last, {', '.join(i)});\n    while (c == {len(i) + 3}) begin #4 clk = 1; #1 $display(\"{' '.join(['%0h'] * len(w))}\", {', '.join(w)}); #4 clk = 0; c = $fscanf(f, \"%h %h %h{' %h' * len(i)}\", rst, valid, last, {', '.join(i)}); end\n    $finish; end\nendmodule")
else:
    st, le, si = [[q.split() for q in open(x) if "$finish" not in q] for x in a[:3]]; R, C, S, limit = map(int, a[3:7]); name, want = a[7:9]; OUT = {"bad", "n_matrix", "n_result", "T", "r", "ans"}; le[0], si[0] = [[v for v, w in zip(q[0], NAMES) if w not in OUT] for q in (le, si)]          # after the very first clock the output register holds what stood in the registers at power-on: its 6 values are not compared there
    exp = len(st) * len(NAMES) - len(OUT); cmp_ = sum(min(len(p), len(q)) for p, q in zip(le, si))
    d = collections.Counter(NAMES[k] for p, q in zip(le, si) for k, (x, y) in enumerate(zip(p, q)) if x != y); undefined = sum("x" in y.lower() or "z" in y.lower() for p, q in zip(le[1:], si[1:]) for y in q)
    first = next((f"clock {t}, {NAMES[k]}" for t, (p, q) in enumerate(zip(le, si)) for k, (x, y) in enumerate(zip(p, q)) if x != y), "-")
    # from the wires alone: per column the products since the mark before
    val = lambda z: (-1 if z >> 15 else 1) * Q((z & 127) + (128 if z >> 7 & 255 else 0)) * Q(2) ** (max(z >> 7 & 255, 1) - 134)
    def rounded(q):
        if q == 0: return None
        s, q = int(q < 0), abs(q); e = q.numerator.bit_length() - q.denominator.bit_length(); e -= Q(2) ** e > q; e = max(e - 7, -133); f = round(q / Q(2) ** e)
        if f == 256: f, e = 128, e + 1
        return s << 15 | (0x7f80 if e > 120 else (e + 134) << 7 | f & 127 if f >= 128 else f)
    def fault(marks, end):      # first clock whose mark is not as it should be, from the wires alone
        s, k = None, set(marks)
        for u in range(end):
            if s is None or u >= s + 2 * S + R * C * S:
                if u in k:
                    if u % S: return u
                    s = u
            elif (u in k) != (u < s + S): return u
        return end
    c = collections.Counter(); t0 = 0; flush = 0; marks = []; seen = []; pieces = [[0, 0, 0]]          # per piece: sure with products, with the warning, sure after a warning
    for t, (x, y) in enumerate(zip(st, si)):
        if x[0] == "1": flush = R + C + S; marks = []; seen = []; pieces.append([0, 0, 0]); continue
        if flush: flush -= 1; t0 = t + 1; continue
        if y[2] == "1":
            try: bad, q_, k, T, z = int(y[3], 16), int(y[4], 16), int(y[5], 16), int(y[6], 16), int(y[8], 16)
            except ValueError: c["wrong: undefined"] += 1; continue
            c["results"] += 1; seen.append((q_, k))
            if bad: c["with the warning"] += 1; pieces[-1][1] += 1
            now = t - t0; c["wrong: warning"] += bad != (fault(marks, now) < now)
            if not z & 1: pieces[-1][2] += pieces[-1][1] > 0
            i, j, s = k // (C * S), k // S % C, k % S; now = t - t0; ms = [u for u in marks if u % S == s and u < now]
            if not bad:
                if len(ms) == 0: c["wrong: no matrix"] += 1; continue
                lo, hi = (ms[-2] if len(ms) > 1 else -1), ms[-1]; use = [u for u in range(s, hi + 1, S) if u > lo and st[t0 + u][1] == "1"]
                c["wrong: number of steps"] += T != min(len(use), limit + 1); c["wrong: number of the matrix"] += q_ != len([u for u in marks if u % S == 0 and u <= now - 2 * S - k]) % 256; c["wrong: place in time"] += now - 2 * S - k not in marks
                if z & 1: c["not sure"] += 1; c["no products, not sure"] += not use
                else:
                    ww = [[int(st[t0 + u][3 + g], 16) for g in (i, R + j)] for u in use]; pr = [(p >> 16 * h & 65535, q >> 16 * h & 65535) for p, q in ww for h in range(8)]; g = z >> 1
                    if any(v >> 7 & 255 == 255 for p in pr for v in p): c["wrong: infinity or NaN"] += 1
                    else: e = rounded(sum((val(p) * val(q) for p, q in pr), Q(0))); c["sure and right" if (g & 32767 == 0 if e is None else g == e) else "wrong: answer"] += 1; c["of these no products, exactly 0"] += not use; pieces[-1][0] += bool(use) and e is not False; c["sure with products"] += bool(use)
            elif not z & 1: c["wrong: bad but sure"] += 1
        if x[2] == "1": marks.append(t - t0)
    # how often the next mark came in the clock of the last answer, or in the first clock allowed
    last = None; A = collections.Counter()
    for t, x in enumerate(st):
        if x[0] == "1": last = None; continue
        if x[2] == "1" and si[t - 1][0] == "1":
            if last is not None and t - last == 2 * S + R * C * S - 1: A["a mark in the clock of the last answer"] += 1
            if last is None or t - last >= 2 * S + R * C * S: A["the next matrix in the first clock allowed"] += last is not None and t - last == 2 * S + R * C * S; last = t
    bad = sum(d.values()); w = sum(v for k, v in c.items() if k.startswith("wrong")); full = cmp_ == exp > 0 and len(le) == len(si) == len(st); kind = name.split()[1]; done = pieces[1:-1]          # the last piece may be cut off
    enough = {"polite": c["sure with products"] >= 40 and c["with the warning"] == 0, "rude": c["sure with products"] >= 1 and c["with the warning"] >= 1, "wild": True, "mixed": len(done) >= 2 and all(x[0] > 0 and x[1] > 0 and x[2] == 0 for x in done)}[kind]
    if want == "same": word = "PASS" if full and bad == 0 and undefined == 0 and w == 0 and enough else "FAIL"
    else: word = ("CAUGHT" if full and bad + w > 0 else "NOT CAUGHT") + (" (has to be)" if want == "must" else "")
    print(f"UNIT {name}: compared {cmp_} / expected {exp} / different {bad} / undefined {undefined} | first {first} {dict(d) if bad else ''} | answers: {dict((k, v) for k, v in sorted(c.items()) if v)} | {dict(A)} | pieces {len(done)} | wrong {w} | {word}"); sys.exit(word == "FAIL" or word.startswith("NOT") and want == "must" or not full)
