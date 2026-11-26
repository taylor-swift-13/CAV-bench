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
From SimpleC.EE.CAV.verify_20260609_18025812210_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p107_even_odd_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  intros x0 t r.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  clear Hheap.
  destruct Hpure as [Htpos Hpal].
  unfold pal_reverse_loop_state in Hpal.
  destruct Hpal as [Hx [fuel [Ht [Hcases [Htbound Hrev]]]]].
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  destruct Hcases as [[Hfuel0 Hr0] | Hcases].
  - clear Hx Ht Htbound Hrev Hfuel0.
    subst r.
    assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hmod as [Hmod_l Hmod_u].
    split; lia.
  - destruct Hcases as [[Hfuel1 Hr1] | Hcases].
    + clear Hx Ht Htbound Hrev Hfuel1.
      assert (Hrbound : 0 <= r <= 9999) by lia.
      assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
      destruct Hmod as [Hmod_l Hmod_u].
      split; lia.
    + destruct Hcases as [[Hfuel2 Hr2] | Hcases].
      * clear Hx Ht Htbound Hrev Hfuel2.
        assert (Hrbound : 0 <= r <= 9999) by lia.
        assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
        destruct Hmod as [Hmod_l Hmod_u].
        split; lia.
      * destruct Hcases as [[Hfuel3 Hr3] | [Hfuel4 Hr4]].
        -- clear Hx Ht Htbound Hrev Hfuel3.
           assert (Hrbound : 0 <= r <= 9999) by lia.
           assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
           destruct Hmod as [Hmod_l Hmod_u].
           split; lia.
        -- clear Hx Ht Htbound Hrev Hfuel4.
           assert (Hrbound : 0 <= r <= 9999) by lia.
           assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
           destruct Hmod as [Hmod_l Hmod_u].
           split; lia.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  intros x0 t r.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  clear Hheap.
  destruct Hpure as [Htpos Hpal].
  unfold pal_reverse_loop_state in Hpal.
  destruct Hpal as [Hx [fuel [Ht [Hcases [Htbound Hrev]]]]].
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  destruct Hcases as [[Hfuel0 Hr0] | Hcases].
  - clear Hx Ht Htbound Hrev Hfuel0.
    subst r.
    split; lia.
  - destruct Hcases as [[Hfuel1 Hr1] | Hcases].
    + clear Hx Ht Htbound Hrev Hfuel1.
      assert (Hrbound : 0 <= r <= 9999) by lia.
      split; lia.
    + destruct Hcases as [[Hfuel2 Hr2] | Hcases].
      * clear Hx Ht Htbound Hrev Hfuel2.
        assert (Hrbound : 0 <= r <= 9999) by lia.
        split; lia.
      * destruct Hcases as [[Hfuel3 Hr3] | [Hfuel4 Hr4]].
        -- clear Hx Ht Htbound Hrev Hfuel3.
           assert (Hrbound : 0 <= r <= 9999) by lia.
           split; lia.
        -- clear Hx Ht Htbound Hrev Hfuel4.
           assert (Hrbound : 0 <= r <= 9999) by lia.
           split; lia.
Qed.
