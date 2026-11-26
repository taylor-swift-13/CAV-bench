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
From SimpleC.EE.CAV.verify_20260613_12345032073_p082_prime_length Require Import p082_prime_length_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p082_prime_length.
Local Open Scope sac.

Lemma proof_of_p082_prime_length_safety_wit_4 : p082_prime_length_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_p082_prime_length_safety_wit_8 : p082_prime_length_safety_wit_8.
Proof. pre_process. Qed.

Lemma proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold prime_prefix. intros d Hd. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial.
      unfold prime_prefix in *.
      intros d Hd.
      assert (d = i \/ d < i) as Hdi by lia.
      destruct Hdi as [Heq | Hlt]; [subst d; auto | ].
      match goal with Hp : forall d, 2 <= d < i -> _ |- _ => apply Hp; lia end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  simple apply coq_prop_andp_left. intro Hlen.
  assert (HZlen : Zlength l = len)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen; zify; lia).
  match goal with Hp : prime_prefix _ _ |- _ => rewrite <- HZlen in Hp end.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      split.
      * intros _. split; [lia |].
        intros d [Hd1 Hd2].
        unfold prime_prefix in *.
        destruct (Z.eq_dec d i);
          [subst d; nia | ].
        match goal with Hp : forall d, 2 <= d < i -> _ |- _ => apply Hp; nia end.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  simple apply coq_prop_andp_left. intro Hlen.
  assert (HZlen : Zlength l = len)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen; zify; lia).
  match goal with Hp : prime_prefix _ _ |- _ => rewrite <- HZlen in Hp end.
  match goal with Hr : Z.rem len i = 0 |- _ => rewrite <- HZlen in Hr end.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      split.
      * intros ?; discriminate.
      * intros Hp.
        destruct Hp as [_ Hdiv].
        assert (Hi : 2 <= i /\ i * i <= Zlength l).
        { rewrite <- HZlen in H0. split; [lia | nia]. }
        specialize (Hdiv i Hi).
        auto.
Qed.

Lemma proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_82_spec, bool_of, prime_len.
      rewrite H4.
      split.
      * intros ?; discriminate.
      * intros Hp.
        destruct Hp as [Hn _].
        lia.
Qed.
