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
From SimpleC.EE.CAV.verify_20260721_23571530936_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hrange := H2 i (conj H3 H)).
    destruct Hrange as [_ Hsum].
    rewrite <- H5, <- H6, <- H7 in Hsum.
    lia.
  - dump_pre_spatial.
    assert (Hrange := H2 i (conj H3 H)).
    destruct Hrange as [_ Hsum].
    rewrite <- H5, <- H6, <- H7 in Hsum.
    lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_13 : p063_fibfib_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hrange := H2 i (conj H3 H)).
    destruct Hrange as [Hab _].
    rewrite <- H5, <- H6 in Hab.
    lia.
  - dump_pre_spatial.
    assert (Hrange := H2 i (conj H3 H)).
    destruct Hrange as [Hab _].
    rewrite <- H5, <- H6 in Hab.
    lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H6. f_equal. lia.
    + dump_pre_spatial. rewrite H7. f_equal. lia.
    + dump_pre_spatial.
      rewrite H5, H6, H7.
      replace (i + 1 - 1) with i by lia.
      assert (Hrec : fibfib i = fibfib (i - 1) + fibfib (i - 2) + fibfib (i - 3)).
      { unfold fibfib.
        assert (Hk : 0 <= i - 3) by lia.
        assert (Hi3 : Z.to_nat i = S (S (S (Z.to_nat (i - 3))))).
        { assert (Heq3 : Z.to_nat i = Z.to_nat ((i - 3) + 3)) by (f_equal; lia).
          rewrite Heq3. rewrite Z2Nat.inj_add by lia.
          replace (Z.to_nat 3)%nat with 3%nat by reflexivity.
          lia. }
        assert (Hi2 : Z.to_nat (i - 1) = S (S (Z.to_nat (i - 3)))).
        { assert (Heq2 : Z.to_nat (i - 1) = Z.to_nat ((i - 3) + 2)) by (f_equal; lia).
          rewrite Heq2. rewrite Z2Nat.inj_add by lia.
          replace (Z.to_nat 2)%nat with 2%nat by reflexivity.
          lia. }
        assert (Hi1 : Z.to_nat (i - 2) = S (Z.to_nat (i - 3))).
        { assert (Heq1 : Z.to_nat (i - 2) = Z.to_nat ((i - 3) + 1)) by (f_equal; lia).
          rewrite Heq1. rewrite Z2Nat.inj_add by lia.
          replace (Z.to_nat 1)%nat with 1%nat by reflexivity.
          lia. }
        rewrite Hi3, Hi2, Hi1.
        assert (Hnat : forall n, fibfib_nat (S (S (S n))) = (fibfib_nat (S (S n)) + fibfib_nat (S n) + fibfib_nat n)%nat).
        { intros n. reflexivity. }
        rewrite Hnat.
        rewrite !Nat2Z.inj_add.
        reflexivity. }
      lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + assumption.
    + assert (Hi : i - 1 = n_pre) by lia.
      rewrite Hi in H7.
      exact H7.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + assumption.
    + subst n_pre. simpl. reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + assumption.
    + subst n_pre. simpl. reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + assumption.
    + subst n_pre. simpl. reflexivity.
Qed.
