"""Recompute both laws and verify the archived 100-leaf probability table."""
import json
from pathlib import Path

from finite_law import distribution

if __name__ == "__main__":
    source = Path(__file__).resolve().parents[1] / "certificates" / "pmf-100.json"
    data = json.loads(source.read_text())
    for col, model in enumerate(("pda", "yule"), start=1):
        law = distribution(data["n"], model)
        expected = [(law.first+i, count) for i, count in enumerate(law.counts)]
        actual = [(row[0], int(row[col])) for row in data["rows"]]
        if actual != expected or int(data[model+"_total"]) != law.total:
            raise ValueError(f"Probability certificate differs for {model}")
        print(f"{model}: {len(expected)} exact counts, median S = {law.quantile_s('1/2')}")
