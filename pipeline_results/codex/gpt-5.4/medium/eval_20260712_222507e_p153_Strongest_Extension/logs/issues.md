Issue 1: Over-strong ASCII-only input restriction

Location: `../mid/humaneval/p153_Strongest_Extension.c:48-62`

The function contract requires `all_ascii(class_str)` and `all_ascii(Znth(k, ext_strs, nil))` for every extension. Under the repo-level eval rules, `Precondition strength` fails when the contract excludes otherwise legal inputs without an explicit problem-domain, memory-safety, or integer-safety need.

Why this is a semantic issue:

- The companion spec defines the behavior mathematically through `extension_strength` and `StrongestExtensionResult` in `../mid/humaneval/p153_Strongest_Extension.v:11-59`.
- Those definitions only count characters in the ASCII uppercase/lowercase ranges and otherwise leave other bytes unconstrained; they do not require the whole strings to be ASCII.
- The C implementation also only tests whether each byte lies in `[65,90]` or `[97,122]` and copies the chosen extension into the result; it does not need a global ASCII-only restriction to define its behavior on valid C strings.

Consequence:

- The contract rejects inputs containing non-ASCII bytes even though the visible semantic specification still assigns them a meaning.
- This makes the function precondition stricter than justified by the available problem/domain description and stronger than needed for safety.
