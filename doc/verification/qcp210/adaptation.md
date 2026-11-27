# QCP 2.1.0 runner adaptation

The GT migration and the runner adaptation are separate checks. All 140 GTs
already passed full replay. The adaptation additionally checks the actual
primary/proof-only staging, final audit scripts, harness CLI preparation,
completion queue and cleanup paths. No paid model evaluation was run.

## Changes

- Active runners use `Rocq/` and the selected `QCP_ROOT`. The inner
  `Rocq/SeparationLogic` library remains correctly mapped to `SimpleC.SL`.
- Global examples use `-Q` to avoid accidental bare imports from other tasks.
  Read-only task specifications are mapped separately after the base libraries.
- Generated commands honor `COQC`; commands shown as a block do not repeatedly
  nest `cd Rocq`. Case-local strategies/helpers compile in dependency order,
  with no unrelated task strategies added to a proof.
- Nested C/header imports bring their mathematical definitions along. Original
  spec modules remain read-only; helper import rebinding cannot shadow them.
- p088's supplied proof-only annotation now includes the same call binding as
  its replayed GT. Its executable C and function contracts are unchanged.
- p114's public support now uses the same kernel-checked Int64Array alias and
  local strategy proofs as its replayed GT. No GT witness solution is exposed
  as a public task definition.
- Batch cleanup respects `QCP_ROOT`, validates resolved boundaries and rejects
  symlink escapes. It preserves neighboring cases and archived results.
- The GLM/DeepSeek continuation queue no longer imports a local Overleaf script.
  Its completion test preserves the prior completed-attempt criterion: failures
  and timeouts are attempted tasks too. It does not recompute paper statistics.
- Pipeline raw inputs infer their dataset, omit absent CLI values, label dry
  runs separately and preserve existing mid outputs during a dry run.
- The old multidimensional import source is an explicit `--source`/environment
  option. Historical import bundles are not part of the pinned upstream tree.
- Active skills and execution/audit documentation point at the pinned layout.
  Archived source versions and `scripts/legacy/` retain historical provenance;
  they are not the supported runner entry points.

## Validation

See `adaptation-validation.json`. These are integration/fixture checks, not
additional benchmark runs or new model success counts. Default-submodule and
external-checkout layouts were both checked. The public smoke command below
uses verified references only as explicit test oracles:

```bash
python3 scripts/check_environment.py
python3 scripts/check_gt_manifest.py
python3 -m unittest discover -s tests -v
python3 scripts/smoke_qcp210.py --all-vcg --report /tmp/cav-qcp210-smoke.json
```

The public-input integrity section additionally protects the supplied
proof-only C/spec files and common headers/strategies. The original GT and
primary C/spec hashes remain unchanged. Paper sources/PDFs, the rebuttal, and
all historical experiment results are unchanged.

## Kimi Code entry discovery

Kimi Code may be installed through uv with a `kimi-cli` entry instead of `kimi`.
For those default aliases the runner checks PATH, then the standard user-local
and uv tool directories. Explicit custom binary names/paths still take priority.
The installed CLI 1.50.0 was rechecked with the runner's arguments in help mode;
no model request was made. Seven boundary/entry regression tests pass.
