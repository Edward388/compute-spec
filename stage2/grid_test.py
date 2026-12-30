"""The printed tile against the tile computed by Lean: the same wires clock by clock, every register of every cell and the counters compared in every clock; and the sums of whole matrices against exact arithmetic.
usage: grid_test.py stim KIND SEED T R C S n p x limit        > words, one line per clock: reset valid last wa0 .. wb0 ..    (KIND mat also writes plan.json)
         Every piece starts with ONE clock of reset followed by R+C+S clocks with anything on the wires.
         KIND any: anything, marks and valid bits anywhere     mat: matrices as the control would feed them: with pauses, one right after another, unused columns, and resets in the middle
         twin: matrices, then other matrices broken off by one clock of reset, then the first matrices again (writes twin.json)
         In clocks that are not valid the wires carry random words.
       grid_test.py bench R C S n p x w ew limit              > tb.v
       grid_test.py compare LEAN SIM R C T NAME same|broken
       grid_test.py exact SIM R C S n p x w ew limit NAME same|broken       reads plan.json: every held result against the exact sum of its products, every held number of steps
       grid_test.py twin SIM NAME same|broken                 the second time equals the first, every register in every clock
       grid_test.py steps S limit > tb of the counter alone: limit - 1, limit, limit + 1 and limit + 5 valid steps with pauses"""
import json, random, re, sys
from fractions import Fraction as Fr
m, a = sys.argv[1], sys.argv[2:]
def numbers(r, p, x):
    top = 2 ** x - 1; mid = top // 2
    def num(k):
        e = (lambda: r.randint(0, top - 1), lambda: min(top - 1, max(0, mid + r.randint(-3, 3))), lambda: r.choice([0, 0, 1, mid, top - 1]))[k](); return r.getrandbits(1) << (p + x - 1) | e << (p - 1) | r.getrandbits(p - 1)
    return num, top
if m == "stim" and a[0] == "twin":
    import subprocess
    run = lambda seed: subprocess.run([sys.executable, sys.argv[0], "stim", "mat", str(seed), str(int(a[2]) // 3)] + a[3:], capture_output=True, text=True, check=True).stdout.splitlines()
    Y = run(int(a[1]) + 1000); X = run(a[1]); cut = len(Y) // 2; P = json.load(open("plan.json")); d = len(X) + cut
    while Y[cut].split()[1] == "0" or any(l.split()[0] == "1" for l in Y[cut - 12:cut]): cut += 1; d += 1          # in the middle of a calculation
    P["plan"] += [[q[0], q[1] + d] + q[2:] for q in P["plan"]]; json.dump(P, open("plan.json", "w")); json.dump({"n": len(X), "second": d}, open("twin.json", "w")); print("\n".join(X + Y[:cut] + X))
elif m == "stim":
    kind = a[0]; seed, T, R, C, S, n, p, x, limit = map(int, a[1:]); r = random.Random(seed); num, top = numbers(r, p, x); sg = 1 << (p + x - 1); word = lambda v: sum(z << (i * (p + x)) for i, z in enumerate(v)); W = n * (p + x)
    hard = lambda v: [top << (p - 1) | r.getrandbits(p - 1) if i == 0 else z for i, z in enumerate(v)]; flush = R + C + S
    say = lambda rst, v, l, ws: print(rst, v, l, " ".join(f"{z:x}" for z in ws)); junk = lambda: [r.getrandbits(W) for _ in range(R + C)]
    if kind == "any":
        hist = []; rst = 0
        for t in range(T):
            if t % 211 == 0 or t in (430, 2 * 211 + 3): rst = flush + 1; say(1, r.getrandbits(1), r.getrandbits(1), junk()); hist = []
            if rst:
                rst -= 1
                if rst < flush: say(0, r.getrandbits(1), r.getrandbits(1), junk())
                continue
            k = (0, 1, 2, 1)[t // 50 % 4]; w = [[num(k) for _ in range(n)] for _ in range(R + C)]
            if t % 97 == 40: j = r.randrange(R + C); w[j] = hard(w[j])
            if t % 5 == 1 and len(hist) >= S: w = [[z ^ sg for z in v] if g < R else v for g, v in enumerate(hist[-S])]          # the same products with the other sign: sums that cancel
            hist.append(w); say(0, int(r.random() < .85), int(r.random() < .12), [word(v) for v in w])
    else:
        plan = []; now = 0
        while now < T:
            for z in range(flush + 1): say(int(z == 0), r.getrandbits(1), r.getrandbits(1), junk()); now += 1
            A = []; full = []                                          # A: one entry per step: per place None or (matrix, step), and the mark
            for q in range(r.randint(2, 5)):                           # matrices one after another, most of them without a pause between
                K = r.choice([1, 2, 3, 5, 9, 17]); k = r.randrange(3); aa = [[[num(k) for _ in range(n)] for _ in range(K)] for _ in range(R)]; bb = [[[num(k) for _ in range(n)] for _ in range(K)] for _ in range(C * S)]
                if r.random() < .3 and K > 1:                          # the last step takes back the first
                    for i in range(R): aa[i][K - 1] = [z ^ sg for z in aa[i][0]]
                    for j in range(C * S): bb[j][K - 1] = bb[j][0]
                if r.random() < .15: aa[r.randrange(R)][r.randrange(K)] = hard([0] * n)
                off = S - 1 if S > 1 and r.random() < .3 else None      # an odd number of columns: the last place is not used
                st = []
                for s in range(K):
                    while r.random() < .25: st.append(None)            # a pause for all
                    st.append(s)
                gap = r.choice([0, 0, 0, 1, 3]); A += [(None, False)] * gap; s0 = len(A)
                # a place may also pause alone
                use = [[s is not None and h != off and r.random() < .93 for h in range(S)] for s in st]; A += [([(aa, bb, s) if use[i][h] else None for h in range(S)], i == len(st) - 1) for i, s in enumerate(st)]
                seen = [s for i, s in enumerate(st) if any(use[i])]
                if q % 2 == 0 and seen: i, s = r.randrange(R), r.choice(seen); aa[i][s] = hard(aa[i][s])          # every second matrix has an infinity or a NaN in a step that counts: the check below asks for at least one
                full.append((s0, len(A), aa, bb, st, use))
            cut = r.randint(1, len(A) * S + R + C) if r.random() < .5 else None; L = len(A) * S + R + C + S + 2 if cut is None else cut
            for t in range(L):
                e, mark = A[t // S] if t < len(A) * S else (None, False); v = e[t % S] if e else None
                say(0, int(v is not None), int(mark), junk() if v is None else [word(v[0][g][v[2]]) if g < R else word(v[1][(g - R) * S + t % S][v[2]]) for g in range(R + C)])
            for q, (s0, s1, aa, bb, st, use) in enumerate(full):       # the held result of cell (i, j) stands from clock i+j+1+s1*S+S-1 on, up to clock i+j+until, where until-S .. until-1 are the marks of the next matrix (that is `d` of tile_right at its largest); the count i+j+1 clocks earlier
                until = full[q + 1][1] * S if q + 1 < len(full) else None
                for i in range(R):
                    for j in range(C):
                        t = i + j + 1 + s1 * S + S - 1                 # state after t clocks = line t-1
                        for at in {t - 1, min(L - 1, i + j + until - 1) if until else L - 1}:
                            if t - 1 <= at < L: plan += [["sum", now + at, i, j, h, [aa[i][s] for k, s in enumerate(st) if use[k][h]], [bb[j * S + h][s] for k, s in enumerate(st) if use[k][h]]] for h in range(S)]
                t = s1 * S + S - 1
                for at in {t - 1, min(L - 1, until - 2) if until else L - 1}:
                    if t - 1 <= at < L: plan += [["count", now + at, 0, 0, h, sum(u[h] for u in use), 0] for h in range(S)]
            now += L
        json.dump({"T": now, "plan": plan}, open("plan.json", "w"))
elif m == "bench":
    R, C, S, n, p, x, w, ew, limit = map(int, a); b = n * (p + x); cells = [(i, j) for i in range(R) for j in range(C)]; sb = 3 + w + ew; cb = (limit + 1).bit_length()
    print(f"`timescale 1ns/1ns\nmodule tb;\n  reg clk = 0, rst = 0, valid = 0, last = 0; reg [{b - 1}:0] op [0:{R + C - 1}]; integer fi, t, k, c; wire [{cb - 1}:0] now; wire [{S * cb - 1}:0] count; wire [{R * C - 1}:0] done; wire ready;")
    for i, j in cells: print(f"  wire [{sb - 1}:0] r{i}_{j}; wire [{S * sb - 1}:0] h{i}_{j};")
    print("  tile g(.clk(clk), .rst(rst), .valid(valid), .last(last), .now(now), .count(count), .done(done), .ready(ready), " + ", ".join([f".wa{i}(op[{i}])" for i in range(R)] + [f".wb{j}(op[{R + j}])" for j in range(C)] + [f".r{i}_{j}(r{i}_{j}), .h{i}_{j}(h{i}_{j})" for i, j in cells]) + ");")
    print(f"""  initial begin
    fi = $fopen("stim.txt", "r"); for (k = 0; k < {R + C}; k = k + 1) op[k] = 0;
    // no reset yet: the registers keep what they had when the power came on
    for (t = 0; t < 3; t = t + 1) begin #5 clk = 1; #5 clk = 0; end
    c = $fscanf(fi, "%h", rst);
    while (c == 1) begin
      c = $fscanf(fi, "%h %h", valid, last); for (k = 0; k < {R + C}; k = k + 1) c = $fscanf(fi, "%h", op[k]);
      #5 clk = 1; #1 $display("{' '.join(['%0h %0h'] * (len(cells) + 2))}", {', '.join(f'r{i}_{j}, h{i}_{j}' for i, j in cells)}, now, count, done, ready); #4 clk = 0; c = $fscanf(fi, "%h", rst); end
    $finish; end
endmodule""")
elif m == "twin":
    J = json.load(open("twin.json")); n, d = J["n"], J["second"]; s = [q.split() for q in open(a[0]) if "$finish" not in q]; A, B = s[:n], s[d:d + n]; w = len(s[0]) if s else 0
    c = sum(min(len(x), len(y)) for x, y in zip(A, B)); bad = sum(x != y for p, q in zip(A, B) for x, y in zip(p, q)); xs = sum("x" in v for q in A + B for v in q); ok = c == n * w > 0 and len(s) == d + n and ((bad == 0 and xs == 0) if a[2] == "same" else bad > 0)
    print(f"TWIN {a[1]}: after power-on and after a reset in the middle: registers compared {c} / expected {n * w} / different {bad} / undefined {xs} | {'as it should be (' + a[2] + ')' if ok else 'FAIL'}")
elif m == "power":            # power FILE SEED: the same Verilog, every register starts with a random value
    r = random.Random(int(a[1])); n = 0
    for l in open(a[0]):
        print(l, end="")
        for q in re.finditer(r"\breg\b\s*(?:\[(\d+):0\])?\s*([A-Za-z_][\w, ]*);", l):
            for z in q[2].split(","): w = int(q[1] or 0) + 1; n += 1; print(f"  initial {z.strip()} = {w}'h{r.getrandbits(w):x};")
    print(f"// {n} registers"); print(n, file=sys.stderr)
elif m == "steps":
    S, limit = map(int, a); cb = (limit + 1).bit_length(); runs = [limit - 1, limit, limit + 1, limit + 5, 3]
    print(f"`timescale 1ns/1ns\nmodule tb;\n  reg clk = 0, rst = 1, valid = 0, last = 0; integer t, k, s, bad = 0, n = 0; wire [{cb - 1}:0] now; wire [{S * cb - 1}:0] held; steps g(.clk(clk), .rst(rst), .valid(valid), .last(last), .now(now), .held(held));\n  task tick; begin #5 clk = 1; #5 clk = 0; end endtask\n  initial begin for (t = 0; t < 4; t = t + 1) tick; rst = 0;")
    # place s gets s valid steps less; a pause for all after every 1,000 steps and as the last step
    for q in runs:
        print(f"    for (t = 0; t < {q}; t = t + 1) begin for (s = 0; s < {S}; s = s + 1) begin valid = t < {q} - s; tick; end if (t % 1000 == 999) for (s = 0; s < {S}; s = s + 1) begin valid = 0; tick; end end")
        print(f"    valid = 0; last = 1; for (s = 0; s < {S}; s = s + 1) tick; last = 0; for (s = 0; s < {S - 1}; s = s + 1) tick;" + "".join(f" n = n + 1; if (held[{(k + 1) * cb - 1}:{k * cb}] !== {cb}'d{min(q - k, limit + 1)}) bad = bad + 1; $display(\"COUNT place {k}, valid steps {q - k}: %0d\", held[{(k + 1) * cb - 1}:{k * cb}]);" for k in range(S)) + (f" for (s = 0; s < 1; s = s + 1) tick;" if S > 1 else ""))
    print(f'    $display("COUNT {S} in turn, limit {limit}: numbers compared %0d / expected {len(runs) * S} / different %0d %s", n, bad, n == {len(runs) * S} && bad == 0 ? "PASS" : "FAIL"); $finish; end\nendmodule')
elif m == "compare":
    L, S, R, C, T, name, want = a; R, C, T = int(R), int(C), int(T); l = [q.split() for q in open(L)]; s = [q.split() for q in open(S) if "$finish" not in q]; exp = (2 * R * C + 4) * T
    n = sum(min(len(x), len(y)) for x, y in zip(l, s)); d = sum(x != y for p, q in zip(l, s) for x, y in zip(p, q)); xs = sum("x" in v.lower() or "z" in v.lower() for q in s for v in q); first = next(((t, i // 2, "loop" if i % 2 == 0 else "held") for t, (p, q) in enumerate(zip(l, s)) for i, (x, y) in enumerate(zip(p, q)) if x != y), None)
    full = n == exp and len(l) == len(s) == T; ok = full and ((d == 0 and xs == 0) if want == "same" else d > 0)
    print(f"GRID {name}: registers compared {n} / expected {exp} / different {d} / undefined {xs} | different values seen {len({v for q in l for v in q})} | {'first at clock, cell (' + str(R * C) + ' = counter), register ' + str(first) if first else 'none differs'} | {'as it should be (' + want + ')' if ok else 'FAIL'}")
else:
    name, want = a[10], a[11]; R, C, S, n, p, x, w, ew, limit = map(int, a[1:10]); P = json.load(open("plan.json"))["plan"]; s = [q.split() for q in open(a[0]) if "$finish" not in q]; sb = 3 + w + ew; cb = (limit + 1).bit_length(); big = 2 ** x - 1; wrong = exact = lossy = inf = cnt = over = 0
    def val(z): e = z >> (p - 1) & big; f = z & (2 ** (p - 1) - 1); return (-1 if z >> (p + x - 1) else 1) * (f if e == 0 else f + 2 ** (p - 1)) * Fr(2) ** max(e, 1)
    for kind, t, i, j, k, u, v in P:
        try: h = int(s[t][2 * (i * C + j) + 1] if kind == "sum" else s[t][2 * R * C + 1], 16)
        except (ValueError, IndexError): wrong += 1; continue
        if kind == "count": g = h >> (k * cb) & (2 ** cb - 1); cnt += 1; over += u > limit; wrong += g != min(u, limit + 1); continue
        h = h >> (k * sb) & (2 ** sb - 1); nan = any(z >> (p - 1) & big == big for q in u + v for z in q); rp, fl, e, mg, sg = h & 1, h >> 1 & 1, h >> 2 & (2 ** ew - 1), h >> (2 + ew) & (2 ** w - 1), h >> (sb - 1)
        if rp != nan: wrong += 1; continue
        if nan: inf += 1; continue
        q = sum((val(y) * val(z) for g, d in zip(u, v) for y, z in zip(g, d)), Fr(0)); g = (-1 if sg else 1) * mg * Fr(2) ** (e - (w - 2 * p)); T = len(u)
        if fl: lossy += 1; wrong += abs(g - q) > T * (n + 2) * Fr(2) ** (e - (w - 2 * p))
        else: exact += 1; wrong += g != q
    ok = (wrong == 0 and exact > 0 and lossy > 0 and inf > 0 and cnt > 0) if want == "same" else wrong > 0
    print(f"EXACT {name}: held results looked at {len(P)} | flag off and equal to the exact sum {exact} | flag on and inside the bound {lossy} | infinity or NaN marked {inf} | numbers of steps {cnt}, over the limit {over} | wrong {wrong} | {'as it should be (' + want + ')' if ok else 'FAIL'}")
