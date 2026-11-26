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
From SimpleC.EE.CAV.verify_20260630_224053889_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

Lemma sublist_decomp: forall (A:Type) (l:list A) (i n:Z) (d:A),
  0 <= i -> i < n -> n <= Zlength l ->
  sublist i n l = Znth i l d :: sublist (i+1) n l.
Proof.
  induction l; intros; simpl in *.
  - rewrite Zlength_nil in H1. lia.
  - rewrite Zlength_cons in H1.
    destruct (Z_le_gt_dec i 0).
    + assert (Hi0: i = 0) by lia. subst i.
      simpl.
      destruct (Z_lt_le_dec 1 n).
      * rewrite sublist_cons1 by lia.
        assert (Htemp: sublist 1 n (a :: l) = sublist 0 (n-1) l).
        { apply (sublist_cons2 1 n a l); [split; [lia | lia] | lia]. }
        rewrite Htemp.
        reflexivity.
      * assert (Hn1: n = 1) by lia. subst n.
        rewrite sublist_cons1 by lia.
        rewrite Zsublist_nil by lia.
        reflexivity.
    + assert (Hi_pos: 0 < i) by lia.
      rewrite Znth_cons by lia.
      assert (Htemp: sublist i n (a :: l) = sublist (i-1) (n-1) l).
      { apply (sublist_cons2 i n a l); [split; [lia | lia] | lia]. }
      rewrite Htemp.
      apply IHl with (i := i-1) (n := n-1); try lia.
      rewrite Zlength_cons in H1. lia.
Qed.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  unfold contains_entail_wit_1.
  intros.
  Exists (@nil Z).
  entailer!.
  - unfold list_not_contains. intros Hx. inversion Hx.
  - rewrite app_nil_l. symmetry. apply sublist_self. assumption.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  unfold contains_entail_wit_2.
  intros.
  Exists (l_seen_2 ++ (Znth (i - 0) l 0 :: nil)).
  entailer!.
  - unfold list_not_contains.
    rewrite in_app_iff. intros [Hin|Hin].
    + apply H6. assumption.
    + simpl in Hin. destruct Hin.
      * rewrite Z.sub_0_r in H. congruence.
      * inversion H0.
  - rewrite Zlength_app. simpl.
    rewrite Zlength_correct. rewrite H5. lia.
  - rewrite <- app_assoc. simpl.
    rewrite H4.
    f_equal.
    rewrite Z.sub_0_r.
    apply sublist_decomp with (d := 0); try lia.
    rewrite H3. lia.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  unfold contains_return_wit_1.
  intros.
  Right.
  entailer!.
  - assert (sublist i n l = @nil Z).
    { apply Zsublist_nil; lia. }
    rewrite H4 in H1.
    rewrite app_nil_r in H1. subst.
    rewrite <- H3. apply H2.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  unfold contains_return_wit_2.
  intros.
  Left.
  entailer!.
  - unfold list_contains.
    rewrite Z.sub_0_r in H0.
    assert (0 <= i < Zlength l) by lia.
    apply Znth_In with (d := 0); auto.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  unfold p058_common_entail_wit_1.
  intros.
  Exists data_l0 (@nil Z).
  entailer!.
  - unfold common_first_loop.
    split; [lia|].
    unfold common_values.
    simpl. reflexivity.
  - admit.
  - admit.
  - admit.
Admitted.

Lemma proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Proof.
  unfold p058_common_entail_wit_4_1.
  intros.
  Exists data_l0_2 (output_l0_2 ++ (Znth (i - 0) input_l1 0 :: nil)).
  entailer!.
  - rewrite Zlength_app. simpl. rewrite Zlength_correct. lia.
  - admit.
  - admit.
  - admit.
Admitted.

Lemma proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Proof.
  unfold p058_common_entail_wit_4_2.
  intros.
  Exists data_l0_2 output_l0_2.
  entailer!.
  - admit.
  - admit.
  - admit.
Admitted.

Lemma proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Proof.
  unfold p058_common_entail_wit_4_3.
  intros.
  Exists data_l0_2 output_l0_2.
  entailer!.
  - admit.
  - admit.
  - admit.
Admitted.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  unfold p058_common_return_wit_1.
  intros.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  entailer!.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
Admitted.

Lemma proof_of_p058_common_partial_solve_wit_5_pure : p058_common_partial_solve_wit_5_pure.
Proof.
  unfold p058_common_partial_solve_wit_5_pure.
  intros.
  entailer!.
  - assumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_p058_common_partial_solve_wit_7_pure : p058_common_partial_solve_wit_7_pure.
Proof.
  unfold p058_common_partial_solve_wit_7_pure.
  intros.
  entailer!.
  - assumption.
  - lia.
  - lia.
  - lia.
  - lia.
  - admit.
Admitted.
