# Native C verification references

These ports use the same task identifiers as the [QCP/Rocq corpus](../ground_truth/). Each task directory contains the annotated C implementation, its native replay log and any additional proof files needed by that tool. The manifests identify each accepted task and give SHA-256 hashes for its files.

| Tool | Verified tasks | Inventory |
| --- | ---: | --- |
| Frama-C/WP | 73 | [Frama-C manifest](frama-c/manifest.json) |
| CN | 107 | [CN manifest](cn/manifest.json) |

The two inventories cover 119 distinct tasks. Of these, 61 have verified references for both tools. The additional quantified versions of p075 are included with that task and counted once per tool.

## Replay one reference

With Frama-C 31.0, Alt-Ergo and Z3 on the verifier path, run the following command from the repository root. For tasks with interactive goals, set `WHY3_COQ_LIB` to the compiled Why3 Coq library and `COQC` to its matching compiler. The replay starts a fresh WP session with runtime-error checks and compiles the saved proof against each freshly exported theorem.

```sh
python3 ground_truth_ports/frama-c/verify.py p005_intersperse
```

With CN on the verifier path, run:

```sh
cn verify --always-interp ground_truth_ports/cn/p005_intersperse/p005_intersperse.c
```

The corrected p005 references cover empty inputs and constrain every output element. The corrected p036 reference covers the full signed 32-bit input range in QCP and Frama-C. CN requires an initialized local variable at loop entry for this program, so its canonical C implementation has no verified CN entry in the inventory.
