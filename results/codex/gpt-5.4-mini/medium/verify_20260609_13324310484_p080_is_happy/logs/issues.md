# Issues

- Status: none
- The QCP audit script completed successfully after:
  - adding the missing `strlen(s) /*@ where l = l, n = len */` instantiation,
  - strengthening the loop invariant with `3 <= n`,
  - proving the missing manual witnesses in `p080_is_happy_proof_manual.v`.

