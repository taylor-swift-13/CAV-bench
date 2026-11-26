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
From SimpleC.EE.CAV.verify_20260615_17053112183_p082_prime_length Require Import p082_prime_length_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p082_prime_length.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Local Open Scope sac.

Lemma proof_of_p082_prime_length_safety_wit_4 : p082_prime_length_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hp : prime_prefix 2 len).
      { unfold prime_prefix. intros d Hd. lia. }
      exact Hp.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prime_prefix in *.
      intros d Hd.
      assert (d < i \/ d = i) by lia.
      destruct H7 as [Hlt | Heq].
      * apply H5. lia.
      * subst d. exact H.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HZlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len, prime_prefix.
      simpl.
      rewrite HZlen.
      split.
      * intros _.
        split; [lia|].
        intros d [Hd2 HdSq].
        apply H4.
        nia.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HZlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      simpl.
      rewrite HZlen.
      split.
      * discriminate.
      * intros [_ Hprime].
        exfalso.
        apply (Hprime i).
        split; lia.
        rewrite H.
        reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HZlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      simpl.
      rewrite HZlen.
      split.
      * discriminate.
      * intros [Hprime _].
        lia.
Qed.
