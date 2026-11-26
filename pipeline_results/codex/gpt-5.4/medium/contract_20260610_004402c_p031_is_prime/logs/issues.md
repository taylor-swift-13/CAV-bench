# Contract Issues

- RTE/UB audit: the reference loop condition `i * i <= n` can overflow signed `long long` for sufficiently large positive `n`. The contract therefore requires `n <= 3037000499`, which is `floor(sqrt(2^63 - 1))`, so every evaluated product `i * i` stays within range.
- Verification-friendly rewrite: added local `typedef int bool;` and used `0`/`1` return literals so the QCP parser accepts the original boolean surface syntax without changing the function's 0/1 behavior.
- Gate repair history: the first wellformed attempt failed because raw `bool` syntax was parsed as an identifier; the next attempt failed because local `#define` macros were rejected. Replacing the macros with integer literals fixed the parser issue, after which `check_spec_wellformed` reached symbolic execution and `coqc` passed.
- No additional issues encountered.
