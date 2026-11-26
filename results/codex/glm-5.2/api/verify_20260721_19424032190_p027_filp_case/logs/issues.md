# Issues Log: p027_filp_case

## Case Description
Verify C program `p027_filp_case.c` (flips character case: lowercase to uppercase and vice versa) using QCP separation logic framework.

## Annotation
- Added loop invariant with `Inv Assert` using predicate-first style:
  `exists prefix_l, ... prefix_l == map(flip_char, sublist(0, i, l)) ...`
- Added `Extern Coq (map: (Z -> Z) -> list Z -> list Z)` declaration
- Annotation follows `QCP_demos_LLM` reference patterns

## Symexec
- Symexec ran successfully, generating 7 manual VCs:
  1. `entail_wit_1` - loop init (i=0)
  2. `entail_wit_2_1` - loop step, 91<=w<=96 (no flip)
  3. `entail_wit_2_2` - loop step, w>122 (no flip, signed_last_nbits)
  4. `entail_wit_2_3` - loop step, w<65 (no flip, signed_last_nbits)
  5. `entail_wit_2_4` - loop step, 65<=w<=90 (flip: w+32)
  6. `entail_wit_2_5` - loop step, 97<=w<=122 (flip: w-32)
  7. `return_wit_1` - return specification

## Key Issues Encountered and Resolved

### 1. `lia` failure in `problem_27_spec_flip` (char_range application)
- **Problem**: After `apply Hcr` (char_range), goal was `0 <= Z.of_nat i < Zlength l`. `lia` could not relate `Z.to_nat(Zlength l)` with `Zlength l`.
- **Fix**: Added `string_of_list_length_nat` lemma, used `Zlength_correct` + `Nat2Z.is_nonneg` + `Nat2Z.inj_lt` to convert nat bounds to Z.

### 2. `Z.to_nat`/`Z.of_nat` conversion in spec proof
- **Problem**: `nat_of_ascii "a"` and `Z.to_nat` mixing caused `lia` failures throughout `problem_27_spec_flip`.
- **Fix**: Added `pose proof (Z2Nat.id ... (proj1 Hz)) as Hid` and manual `Nat2Z.inj_le`/`rewrite Hid` conversions. Used `replace (nat_of_ascii "a")%nat with 97%nat by reflexivity` for ascii constants.

### 3. `%nat` scope annotation causing `0` to be parsed as `nat`
- **Problem**: `(97 <=? Z.to_nat (Znth (Z.of_nat i) l 0))%nat` parsed the `0` default in `Znth` as `0%nat` instead of `0%Z`.
- **Fix**: Used `0%Z` explicitly inside `%nat` scope annotations.

### 4. `Nat2Z.inj_sub` direction mismatch
- **Problem**: `rewrite Nat2Z.inj_sub` expected `Z.of_nat(n - m)` pattern but goal had `Z.of_nat(S n) - 32`.
- **Fix**: Used `assert (H32 : 32 = Z.of_nat 32%nat) by reflexivity`, then `rewrite H32, <- Nat2Z.inj_sub`, then `rewrite !Nat2Z.id`.

### 5. `reflexivity` failure on partially-reduced `if` expressions
- **Problem**: After `destruct (Z.leb 97 x) eqn:E1` with `E1=true` and `destruct (Z.leb x 122) eqn:E2` with `E2=false`, the goal had `if (true && false)%bool then ... else if ...` which didn't fully reduce.
- **Fix**: Added `simpl` after each `destruct` to reduce `andb` and `if-then-else`.

### 6. `sep_apply CharArray.undef_seg_empty` failure
- **Problem**: `sep_apply` failed with "No matching clauses for match" when `undef_seg` was nested in `**`.
- **Fix**: Cancelled matching spatial parts first with `cancel`, then used `apply CharArray.undef_seg_empty` on the remaining `undef_seg out (len+1) (len+1) |-- emp`.

### 7. `Znth_map` implicit argument `d'`
- **Problem**: `rewrite Znth_map` couldn't infer the default value `d'` for the source list.
- **Fix**: Provided explicit arguments: `rewrite (Znth_map flip_char k l 0 0)`.

## Final State
- All 7 manual VCs proven with real proof work
- `proof_manual.v` contains only witness theorem proofs (no helper lemmas)
- `p027_filp_case_lib.v` contains helper lemmas (no Admitted/Axiom)
- Full compilation sequence passes: deps -> goal -> proof_auto -> lib -> proof_manual -> goal_check
