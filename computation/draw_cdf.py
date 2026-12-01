"""Draw both 100-leaf CDFs directly from their certified integer masses."""
import json
from itertools import accumulate
from math import log2
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parents[1]
data = json.loads((root/"certificates/pmf-100.json").read_text())
fig, ax = plt.subplots(figsize=(5.1, 2.55))
fig.subplots_adjust(left=.12, right=.97, top=.95, bottom=.20)
rows = list(reversed(data["rows"]))
points = [data["n"]*log2(data["n"])/r[0] for r in rows]
for col, (model, color, line) in enumerate(
        [("pda", "#14697b", "-"), ("yule", "#9e4a26", "--")], start=1):
    masses = [int(r[col]) for r in rows]
    y = [v/int(data[model+"_total"]) for v in accumulate(masses)]
    ax.step([0]+points+[1], [0]+y+[1], where="post", label=model.upper() if col==1 else "Yule",
            color=color, linestyle=line, lw=1.5)
ax.legend(frameon=False, loc="upper left")
ax.set(xlim=(0,1), ylim=(0,1.02), xlabel="Balance index", ylabel="Cumulative probability")
ax.spines[["top","right"]].set_visible(False)
plt.rcParams["pdf.fonttype"]=42
fig.savefig(root/"manuscript/figures/exact-cdf.pdf",metadata={"CreationDate":None,"ModDate":None})
