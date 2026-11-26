# Issues

- Initial formal symexec failed at the `for` loop with `Lack of assertions in some paths for the loop`.
  - Resolution: added a predicate-first loop invariant preserving the output struct fields, original input array, written prefix `sublist(0, i, map_incr(input_l))`, and unwritten `IntArray::undef_seg`.
  - Reference examples read: `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`.
- The first successful symexec did not update `p042_incr_list_proof_manual.v` because an empty file already existed.
  - Resolution: preserved generated files under the active Coq `.tmp`, removed the empty manual file, and reran symexec to generate the manual skeleton.
- Manual VCs required four real witness proofs.
  - Resolution: proved `p042_incr_list_safety_wit_3`, `p042_incr_list_entail_wit_1`, `p042_incr_list_entail_wit_2`, and `p042_incr_list_return_wit_1`.
  - No helper lemmas or common lib updates were needed.
- `vc-proving` scripted worker pipeline could not be used in this environment.
  - Evidence from subagent: `prepare_agent_concurrent.py` reported `rocq-mcp not found in PATH`; `run_agent_concurrent.py --skip-prepare --no-rocq-mcp` failed with `NameError: name 'use_rocq_mcp' is not defined`.
  - Resolution: `vc-proving-subagent` used the allowed serial fallback on proving scratch and produced a compiling helper-free manual proof.
- Cleanup note: ordinary Coq `.tmp` scratch and `.aux` files were removed. The remaining `logs/.tmp/.agents` and `logs/.tmp/.codex` entries are read-only tmpfs sandbox mounts; `umount` failed with `must be superuser to unmount`. These are environment-created mount remnants, not proof or case artifacts.

Final Result: Success
