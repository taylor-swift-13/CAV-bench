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
From SimpleC.EE.CAV.verify_20260702_16573825731_p082_prime_length Require Import p082_prime_length_goal.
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
  split_pures.
  - dump_pre_spatial.
    assert (Hi : 0 <= i) by lia.
    assert (Hb : i * i <= 46340 * 46340) by nia.
    lia.
  - dump_pre_spatial.
    assert (Hi : 0 <= i) by lia.
    assert (Hb : 0 <= i * i) by nia.
    lia.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  pre_process.
  Intros_p H1.
  Intros_p H2.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&("n")) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prime_prefix. intros d [Ha Hb]. exfalso. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hi : 0 <= i) by lia.
      assert (Hb : i * i <= 46339 * 46339) by nia.
      lia.
    + dump_pre_spatial.
      intros d [Hd2 Hdlt].
      destruct (Z.eq_dec d i) as [Hdi | Hne].
      * subst d. match goal with H : Z.rem len i <> 0 |- _ => exact H end.
      * assert (Hlt : d < i) by lia.
        match goal with H : prime_prefix i len |- _ => apply H; split; [exact Hd2 | exact Hlt] end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of.
      match goal with H : Zlength l = len |- _ => rewrite H end.
      split.
      * intros _.
        unfold prime_len. split.
        -- match goal with H : 2 <= len |- _ => exact H end.
        -- intros d [Hd2 Hdd].
           assert (Hdi : d < i) by nia.
           match goal with H : prime_prefix i len |- _ => apply H; split; [exact Hd2 | exact Hdi] end.
      * intros _. apply Z.eqb_refl.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of.
      match goal with H : Zlength l = len |- _ => rewrite H end.
      split.
      * intros H. discriminate H.
      * intros Hp. exfalso.
        unfold prime_len in Hp. destruct Hp as [Hlen2 Hall].
        assert (Hr : Z.rem len i <> 0).
        { apply Hall. split.
          - match goal with H : 2 <= i |- _ => exact H end.
          - match goal with H : i * i <= len |- _ => exact H end. }
        match goal with H : Z.rem len i = 0 |- _ => apply Hr; exact H end.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of.
      match goal with H : Zlength l = len |- _ => rewrite H end.
      split.
      * intros H. discriminate H.
      * intros Hp. exfalso.
        unfold prime_len in Hp. destruct Hp as [Hlen2 _].
        lia.
Qed.
