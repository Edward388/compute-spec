Scripts behind `check/GATES.md` and the routed figures, as we ran them, without our cluster's settings. They expect our folder layout (tools in `eda/`, the cell library in `pdk/`, earlier synthesis runs in `tmp/syn3_*`), so they are here to be read and adapted.
They have not been tested outside our machine.

`hier.sh`, `hier.py`: circuits with borders. `chain.sh`: circuit of the table, step by step. `regs.py`: accounts for every register bit. `alias.py`, `widen.py`: give registers in a netlist their source name back. `route.sh`: clock tree and routing.

`../rows/`: from the reference text printed from Lean to the Verilog file that was synthesized, for circuits with fixed adder rows (`rows.sh`) and for the output circuit with its selector (`output.sh`). `../no_x.py`: no undefined value in any printed file.
