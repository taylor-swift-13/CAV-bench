# Unified QCP 2.1.0 reference corpus

This branch combines the committed histories of main, 2.0.3 and 2.0.4, their
local runner/data improvements, and the 140 references replayed with QCP 2.1.0.
The programs and function contracts of those 140 tasks are unchanged.

- 102 references originated in main, 30 in 2.0.3, and 8 in 2.0.4.
- Every active reference passed fresh symbolic execution, support/strategy
  compilation, generated goal/auto compilation, manual proof and goal_check.
- QCP is pinned to commit 8ed089eb91746e14ab04ad99eb97e29effa4ecc6 (QCP-v2.1.0).
- Automatic solver results retain QCP's original trust model; this migration
  does not add independent certificates for generated automatic placeholders.
- The frozen paper results are historical experiment results, not new model
  evaluations under the migrated toolchain. Paper sources and PDFs are unchanged.

## Replaying references

Build the pinned QCP Rocq libraries using Coq 8.20.1 and ensure the bundled linux-binary verifier executables have execute permission. Then run from the repository:

```sh
python3 scripts/check_gt_manifest.py
python3 scripts/verify_ground_truth.py --keep-workspace --timeout 300
```

QCP_ROOT, COQC and SYMEXEC can select an existing compatible installation.
Use --problem with the complete task name to replay an individual case.
The verifier supports GT-local auxiliary headers/strategies and never replaces
the manual proof with a generated template.

The manifest lists SHA-256 values for every accepted reference source and its
original program/contract inputs. The logs directory contains all 140 complete
replay records. Paths in historical logs identify the isolated verification copy.

## Preserved material

Experiments from all three local directories are retained under results/,
proof_results/, pipeline_results/, archive/ and archieve/ (historical spelling).
Conflicting local versions remain under archive/local-variants/ with provenance
in local-content-provenance.json. Previous merged reference artifacts are in
archive/gt-before-qcp210/. Non-selected tasks and old runner versions are kept
in archives; their presence does not mean they passed QCP 2.1.0 replay.

Credentials are removed from publication copies only. Config templates ending
in .example.json/.example.toml retain profile structure and require local keys.
Compiler products and disposable authentication/runtime stores are not published.

Committed source variants that differ from the unified tree are preserved in `archive/branch-snapshots/`; see `committed-source-variants.json`. The `repair-report.md` and `final-summary.json` files describe the earlier isolated verification stage: their no-merge/no-push fields apply to that stage, before this branch consolidation.

Runner adaptation and no-model integration checks are documented in [adaptation.md](adaptation.md).
