# p075 with quantified CN factors

The experiment retains the original C implementation and the input range from 2 to 99. The postcondition uses three nested finite CN quantifiers. Negating a universal over a negated conjunction expresses existence. The factors are in nondecreasing order. On this input domain their upper bounds are 4, 7 and 24. BoundedFactors.v independently proves that the bounds and the bounded divisor test preserve the unbounded three-prime criterion.

The recursive functions serve as proof helpers. The entry proof unfolds them on symbolic values, asserts equivalence to the quantified predicate and carries that fact through both loops. The additional let bindings name expressions and impose no input restrictions. The file has 75 unfold commands, including the six already present in the native reference. No lemma is assumed to establish the equivalence.

```sh
opam exec --switch=tespec-cn-5.2 -- cn verify --always-interp cn-symbolic.c
opam exec --switch=qcp-8.20 -- coqc BoundedFactors.v
```

The CN check reports 1/1 pass. Replacing the positive return with zero causes the quantified postcondition to fail. BoundedFactors.v is a separate arithmetic proof of the factor bounds; it is not a dependency or an assumption of CN's C verification.
