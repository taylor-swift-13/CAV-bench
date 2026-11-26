# Issues

- qcp-mcp was not exposed in this Codex session, so the annotation-subagent could not mark the official MCP gate as passed. This was not a contract/program mismatch. I continued with the runner-provided QCP `linux-binary/symexec` command and completed the formal symexec/coqc acceptance sequence in the active QCP mirror.
- The staged C used a relative include and an incomplete loop invariant form. I changed only verification-facing content: `#include "verification_stdlib.h"` and `Inv Assert` with the modular-power loop property and integer bounds. The function body and function-level contract were preserved.
- Symexec generated three manual obligations. They were proved in `p049_modp_proof_manual.v`; generated aborted split stubs were removed from the final manual file.

Final Result: Success
