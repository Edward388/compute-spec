# After routing: how the units are compared, and what "passed the gate comparison" refers to

Written December 30, 2026 (asked for by Yoonsu), before any of these routed figures was seen. All areas and times published so far, the 1.27 of version 1.0 included, are **after placement and timing repair, before clock tree and routing**.

1. **Which points.** Ordinary accumulator (plain24), version 1.0 (flag36) and the candidates without H (up30, up32; peak32 as the loser), 2 and 3 stages. For each: the cut position of the best point after placement (smallest area x time in all
   published and control grids), both recipes, at the clock target of that point and the next target of the grid on each side (if it is the end of the grid: two on the other side).
2. **Same settings for all**: 40 % utilization, placement density 0.6, clock tree with CLKBUF_X3, clock treated as propagated, one more timing repair after the clock tree, metal2 to metal10. If one of them cannot be routed because it is
   too dense, the utilization is lowered for all of them and all are run again.
3. **Only runs with 0 rule violations (DRC) count.** Each unit is represented by its smallest area x time among them. Runs left out are listed with the reason. No power grid; wires between registers and pins of the block are not in the time
   (register to register only). Wire delay: estimated from the global routes, not extracted from the finished wires, since the library at hand has no extraction rules. Area: cells including clock buffers, without fillers.
4. The choice of the design was made by `synth/RULE.md` and stays with the figures after placement. If the order or the 5 % verdict comes out differently after routing, that is said in the same table.

## "Passed the gate comparison": the same meaning for every circuit

- **Circuit of the table** = synthesized without borders; its area and time are in the table. **Circuit with borders** = the same Verilog synthesized with multipliers, adders and the rest kept as separate modules; larger and slower, its area x time is given next to the result.
- "Passed" is always written with the circuit it belongs to. A pass of the circuit with borders is not a pass of the circuit of the table.
- **A unit becomes, or stays, a default without a remark only if its circuit of the table passed for 2 and 3 stages, Verilog to the gates after placement.** This holds for version 1.0 (window 36) as well: until then it is named "default of version 1.0,
  circuit of the table not yet compared". If only the circuit with borders passes, then that circuit, with its own area and time, is what may be recommended.
- The circuit of the table is compared step by step: Verilog, flattened, optimized, gates, after placement, after routing; each saved result against the next one. If every step is equal, the ends are equal. If a step stays open, it is named.
