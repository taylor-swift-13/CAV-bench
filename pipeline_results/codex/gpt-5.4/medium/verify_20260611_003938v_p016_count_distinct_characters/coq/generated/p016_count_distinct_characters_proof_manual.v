Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260611_003938v_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p016_count_distinct_characters.
Local Open Scope sac.

Lemma proof_of_p016_count_distinct_characters_safety_wit_41 :
  p016_count_distinct_characters_safety_wit_41.
Proof.
  pre_process.
  prop_apply (store_int_range (&("n")) n).
  Intros.
  subst seen c count.
  assert (Hbound :
    forall xs, 0 <= count_distinct_case_insensitive xs <= Zlength xs).
  {
    intro xs.
    unfold count_distinct_case_insensitive.
    induction xs as [|x xs IH]; simpl.
    - rewrite Zlength_nil. split; lia.
    - destruct IH as [IHlo IHhi].
      rewrite Zlength_cons.
      destruct (mem_Z (lowercase_char x) (map lowercase_char xs)) eqn:?.
      + split; lia.
      + split.
        * change (0 <= 1 + count_distinct_normalized xs). lia.
        * change (1 + count_distinct_normalized xs <= Zlength xs + 1). lia.
  }
  assert (Hcount :
    0 <= count_distinct_case_insensitive (sublist 0 i l) /\
    count_distinct_case_insensitive (sublist 0 i l) <= Zlength (sublist 0 i l)).
  {
    pose proof (Hbound (sublist 0 i l)) as H.
    lia.
  }
  assert (Hlen : Zlength (sublist 0 i l) = i).
  {
    rewrite Zlength_sublist by lia.
    lia.
  }
  assert (Hfinal :
    count_distinct_case_insensitive (sublist 0 i l) + 1 <= INT_MAX /\
    INT_MIN <= count_distinct_case_insensitive (sublist 0 i l) + 1).
  {
    destruct Hcount as [Hge Hle].
    rewrite Hlen in Hle.
    change Int.max_signed with 2147483647 in *.
    change Int.min_signed with (-2147483648) in *.
    lia.
  }
  destruct Hfinal as [Hup Hlow].
  entailer!.
Qed.
