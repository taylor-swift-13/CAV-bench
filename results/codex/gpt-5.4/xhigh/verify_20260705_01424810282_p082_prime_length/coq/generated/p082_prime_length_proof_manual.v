Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260705_01424810282_p082_prime_length Require Import p082_prime_length_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p082_prime_length.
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
  - cancel (((&( "n" ))) # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold prime_prefix.
      intros k Hk.
      lia.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold prime_prefix in *.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * assumption.
      * match goal with
        | Hprefix : forall d : Z, 2 <= d < i -> Z.rem len d <> 0 |- _ =>
            apply Hprefix; lia
        end.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      rewrite H4.
      enough (prime_len len) by tauto.
      split; [lia |].
      intros d Hd.
      destruct Hd as [Hd_lo Hd_sq].
      unfold prime_prefix in H6.
      apply H6.
      nia.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      rewrite H5.
      split.
      * intro Hfalse.
        discriminate Hfalse.
      * intro Hprime.
        exfalso.
        destruct Hprime as [_ Hprime].
        assert (Z.rem len i <> 0) as Hrem by (apply Hprime; split; lia).
        rewrite Z.rem_mod_nonneg in Hrem by lia.
        rewrite Z.rem_mod_nonneg in H by lia.
        rewrite H in Hrem.
        contradiction.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      rewrite H4.
      split.
      * intro Hfalse.
        discriminate Hfalse.
      * intro Hprime.
        exfalso.
        destruct Hprime as [Hlen_ge_2 _].
        rewrite <- H0 in Hlen_ge_2.
        lia.
Qed.
