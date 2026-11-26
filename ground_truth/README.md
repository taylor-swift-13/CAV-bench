# Ground truth

All **140** active references in this directory passed complete fresh replay
with QCP-v2.1.0 and Coq 8.20.1. Their executable C programs and function contracts
are unchanged from the original cohorts (102 main + 30 version 2.0.3 + 8 version 2.0.4).

```sh
python3 scripts/check_gt_manifest.py
python3 scripts/verify_ground_truth.py --keep-workspace --timeout 300
```

See [verification evidence](../doc/verification/qcp210/README.md) for the pinned
version, per-task source hashes, complete logs and preserved historical material.
Only these 140 directories are active accepted references; archived cases have
separate provenance and acceptance status.
