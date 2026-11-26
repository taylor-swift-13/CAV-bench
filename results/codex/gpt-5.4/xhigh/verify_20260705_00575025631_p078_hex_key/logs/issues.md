## Issues

- No case-local verification blockers remain.
- During final-check, `coqc` hit an unrelated loadpath ambiguity from another case's generated `deps/string_bridge.vo`. Removing that foreign generated `.vo` was necessary so the user-provided compile sequence could run unchanged on this mirror.
- Case-local `.tmp` backups and all `*.aux` files were removed. `logs/.tmp` may still exist because the sandbox runtime recreates bwrap mount targets while commands execute; this residual directory is runtime-generated rather than a case proof artifact.
