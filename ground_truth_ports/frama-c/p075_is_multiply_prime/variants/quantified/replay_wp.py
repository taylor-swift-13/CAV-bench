"""Replay the quantified variant with WP, using an empty proof session."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
library = Path(os.environ["WHY3_COQ_LIB"]).resolve()
coqc = Path(shutil.which(os.environ.get("COQC", "coqc"))).resolve()
coqtop = coqc.with_name("coqtop")
version = subprocess.check_output([coqtop, "-print-version"], text=True).split()[0]
with tempfile.TemporaryDirectory(prefix="p075-quantified-wp-") as tmp:
    directory = Path(tmp)
    shutil.copyfile(here/"FactorBridge.v", directory/"FactorBridge.v")
    shutil.copyfile(here/"wp.c", directory/"wp.c")
    subprocess.run([coqc, "-Q", ".", "P075", "FactorBridge.v"], cwd=tmp, check=True)
    command = f'"{coqtop}" -batch -R "{library}" Why3 -Q "{directory}" P075 -l %f'
    config = directory/"coq.conf"
    config.write_text("[prover]\nname = \"Coq\"\nversion = "+json.dumps(version)+
        "\nshortcut = \"coq\"\ndriver = \"coq\"\ncommand = "+json.dumps(command)+
        "\neditor = \"coqide\"\nin_place = false\ninteractive = true\n")
    wp = ["frama-c", "-wp", "-wp-rte", "-wp-par", "3", "-wp-timeout", "5",
          "-wp-cache", "none", "-wp-session", "session", "-wp-why3-extra-config", str(config)]
    subprocess.run(wp+["-wp-prop", "@lemma", "-wp-prover", "coq", "-wp-interactive", "update", "wp.c"],
                   cwd=tmp, check=True)
    goal = directory/"session/interactive/lemma_factor_bridge.v"
    saved = (here/"lemma_factor_bridge.v").read_bytes()
    header = goal.read_bytes().split(b"Theorem wp_goal :",1)
    prefix = header[0]+b"Theorem wp_goal :"+header[1].split(b"\nProof.",1)[0]+b"\nProof."
    if not saved.startswith(prefix):
        raise ValueError("Saved proof does not match the newly generated theorem")
    goal.write_bytes(saved)
    subprocess.run(wp+["-wp-interactive", "batch", "-wp-interactive-timeout", "40", "-wp-prover",
                       "alt-ergo,z3,coq", "-wp-report-json", "report.json", "wp.c"], cwd=tmp, check=True)
    results = json.loads((directory/"report.json").read_text())
    if not results or not all(g["passed"] for g in results):
        raise ValueError("Some quantified WP obligations remain open")
    bridge = next(g for g in results if g["goal"]=="typed_lemma_factor_bridge")
    if not any(p["prover"].startswith("Coq") and p["success"] for p in bridge["provers"]):
        raise ValueError("Missing Coq evidence for the bridge")
    if not any(g["goal"]=="typed_is_multiply_prime_ensures" for g in results):
        raise ValueError("Missing function postcondition")
    print(f"{len(results)} report entries passed, including the Coq bridge and C postcondition.")
