# Issue Report

Case: `p075_is_multiply_prime`

Status: `contract_program_mismatch_blocker`

Failure gate:
- `symexec`
- Command exit code: `1`
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_07493816043_p075_is_multiply_prime/p075_is_multiply_prime_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_07493816043_p075_is_multiply_prime/p075_is_multiply_prime_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_07493816043_p075_is_multiply_prime/p075_is_multiply_prime_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_07493816043_p075_is_multiply_prime -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_07493816043_p075_is_multiply_prime/verify_20260713_07493816043_p075_is_multiply_prime.c --no-exec-info`

Key error:
```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_07493816043_p075_is_multiply_prime/verify_20260713_07493816043_p075_is_multiply_prime.c:1:9
```

Relevant paths:
- `QCP_examples/CAV/verify_20260713_07493816043_p075_is_multiply_prime/verify_20260713_07493816043_p075_is_multiply_prime.c`
- `SeparationLogic/examples/CAV/verify_20260713_07493816043_p075_is_multiply_prime/deps/p075_is_multiply_prime.v`
- `tutorial/T1-1 描述C函数安全性的规约标注.md`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/test_prime.c`

Observed facts:
- The staged C file starts with system-header includes using angle brackets, for example `#include <stdbool.h>`.
- QCP official examples and tutorials for this workflow use quoted verification headers, for example `#include "verification_stdlib.h"`.
- The staged bare spec file `deps/p075_is_multiply_prime.v` contains no function-level contract content beyond basic imports.
- The runner integrity check requires the executable token stream of the staged C file to remain unchanged, so replacing angle-bracket includes with quoted includes would violate the required source-preservation audit.

Why this is a contract/program mismatch:
- With no `Require`, the active contract is effectively total with respect to input safety obligations.
- The program is not safe for all `int` inputs. In
  `for (int i = 2; i * i <= a; i++)`
  the guard can overflow signed `int`.
- A concrete counterexample is `a = 2147483647`. If no divisor is found before `i = 46341`, evaluating `i * i` overflows signed `int`, which is C undefined behavior.
- QCP tutorial guidance explicitly states that signed overflow requires contract bounds.
- The official prime example `test_prime_sqrt` adds a safety bound `0 <= x && x <= 1000000000` and uses an explicit invariant for the `d * d <= x` loop.

Why annotation/proof cannot repair it:
- I am not allowed to change the original executable C program.
- I am not allowed to change the original function contract.
- Adding loop invariants or proof lemmas cannot make `i * i` defined for all `int` inputs when the source code and empty contract remain fixed.
- Rewriting the loop to a safe form such as `i <= a / i`, or adding a precondition/range bound like the official `test_prime_sqrt` case, would resolve the issue semantically, but both require a Contract/program change outside verify-stage permissions.

Required upstream fix:
- Either change the contract to include a safe input bound sufficient for `i * i` to stay within signed-`int` range, or
- change the executable program to a multiplication-free guard such as `i <= a / i`, or
- move to an `unsigned`/bounded design matching the official prime demo.

Example references consulted:
- `tutorial/T1-1 描述C函数安全性的规约标注.md`
- `tutorial/T3-1 简单符号执行.md`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
- `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/test_prime.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_goal.v`

Final Result: Fail
