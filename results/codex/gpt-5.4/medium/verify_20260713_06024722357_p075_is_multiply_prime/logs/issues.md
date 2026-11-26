# Issues

- Source-integrity vs QCP parser blocker:
  The case-local audit script `SeparationLogic/examples/CAV/verify_20260713_06024722357_p075_is_multiply_prime/run_audit.sh` requires the executable C, after stripping comments/QCP annotations, to remain exactly the original program, including:
  `#include <stdbool.h>`, `#include <stddef.h>`, `#include <stdlib.h>`, `#include <math.h>`, `#include <string.h>`, `#include <stdio.h>`, and the `bool` return type.
  However, running the required symexec command on that exact executable form fails immediately with:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT ...:1:9`
  at the first angle-bracket include.

- Attempted parser-compatible adaptation:
  Replacing the standard includes with QCP verification headers and changing the return form to QCP-parseable `int`/`0`/`1` allowed symexec to proceed and generate VC files, but that form fails the source-integrity gate in `run_audit.sh` because the stripped executable C no longer matches the original token stream.

- Confirmed incompatible acceptance gates:
  1. Original executable preserved exactly:
     Symexec fails at the parser stage on angle-bracket includes / `bool`.
  2. Parser-compatible C:
     Symexec succeeds, but `run_audit.sh` source-integrity check rejects the modified executable.

- Impact:
  Under the current runner rules, no single active QCP C file can simultaneously satisfy both:
  1. the exact-executable preservation check in `run_audit.sh`; and
  2. the required QCP symexec parseability check.

- Current workspace state:
  The active C file has been restored to the original executable program text to avoid leaving the case in a mutated intermediate state.
  Experimental case-local Coq file retained:
  `SeparationLogic/examples/CAV/verify_20260713_06024722357_p075_is_multiply_prime/p075_is_multiply_prime_lib.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06024722357_p075_is_multiply_prime/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06024722357_p075_is_multiply_prime/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06024722357_p075_is_multiply_prime/logs/agent_last_message_20260713_060247.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
