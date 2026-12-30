import re,sys
# same ports, same order in both files
t=open(sys.argv[1]).read(); h=t[t.index("(\n")+2:t.index(");\n")].split(",\n"); h.sort(key=lambda l:(" output" in l,l)); print(t[:t.index("(\n")+2]+",\n".join(h)+t[t.index(");\n"):],end="")
