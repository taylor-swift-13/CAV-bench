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
From SimpleC.EE.CAV.verify_20260712_13174325679_p117_select_words Require Import p117_select_words_goal.
From SimpleC.EE.CAV.verify_20260712_13174325679_p117_select_words Require Import p117_select_words_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p117_select_words.
Local Open Scope sac.

Ltac crush_zbool :=
  unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117 in *;
  repeat match goal with
  | |- context [ Z.leb ?a ?b ] =>
      destruct (Z.leb_spec a b); simpl in *; try lia
  | |- context [ Z.eqb ?a ?b ] =>
      destruct (Z.eqb_spec a b); subst; simpl in *; try lia
  end;
  try reflexivity;
  try lia.

Ltac solve_model_pure :=
  unfold andp, coq_prop, emp, is_unit, ConAssertion.state_empty in *;
  simpl in *;
  repeat split;
  try tauto;
  try lia;
  try crush_zbool.

Ltac solve_consonant_zero :=
  red; intros; left; solve_model_pure.

Ltac solve_consonant_one :=
  red; intros; right; solve_model_pure.

Lemma proof_of_is_consonant_char_return_wit_1 : is_consonant_char_return_wit_1.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_2 : is_consonant_char_return_wit_2.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_3 : is_consonant_char_return_wit_3.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_4 : is_consonant_char_return_wit_4.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_5 : is_consonant_char_return_wit_5.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_6 : is_consonant_char_return_wit_6.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_7 : is_consonant_char_return_wit_7.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_8 : is_consonant_char_return_wit_8.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_9 : is_consonant_char_return_wit_9.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_10 : is_consonant_char_return_wit_10.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_11 : is_consonant_char_return_wit_11.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_12 : is_consonant_char_return_wit_12.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_13 : is_consonant_char_return_wit_13.
Proof. solve_consonant_zero. Qed.

Lemma proof_of_is_consonant_char_return_wit_14 : is_consonant_char_return_wit_14.
Proof. solve_consonant_one. Qed.

Lemma proof_of_is_consonant_char_return_wit_15 : is_consonant_char_return_wit_15.
Proof. solve_consonant_one. Qed.

Lemma proof_of_select_words_safety_wit_66_split_goal_1 : select_words_safety_wit_66_split_goal_1.
Proof.
  red; intros.
  pose proof PreH32 as Hscan.
  destruct Hscan as [_ [_ [[_ [Hstart0 _]] | [Hstart [_ Hnumc]]]]].
  - lia.
  - subst numc.
    assert (Hcount_bound :
      forall xs, count_consonants_z_117 xs <= Zlength xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. rewrite Zlength_nil. lia.
      - simpl. rewrite Zlength_cons.
        destruct (is_consonant_z_117 a); lia.
    }
    assert (Hpayload_len :
      Zlength (word_payload_117 str_l start i) = i - start).
    {
      unfold word_payload_117, string_length in *.
      rewrite Zlength_sublist by lia.
      lia.
    }
    pose proof (Hcount_bound (word_payload_117 str_l start i)) as Hcount.
    rewrite Hpayload_len in Hcount.
    entailer!.
Qed.

Lemma proof_of_select_words_safety_wit_66_split_goal_2 : select_words_safety_wit_66_split_goal_2.
Proof.
  red; intros.
  pose proof PreH32 as Hscan.
  destruct Hscan as [_ [_ [[_ [Hstart0 _]] | [Hstart [_ Hnumc]]]]].
  - lia.
  - subst numc.
    assert (Hcount_nonneg :
      forall xs, 0 <= count_consonants_z_117 xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. lia.
      - simpl. destruct (is_consonant_z_117 a); lia.
    }
    pose proof (Hcount_nonneg (word_payload_117 str_l start i)) as Hcount.
    entailer!.
Qed.

Lemma proof_of_select_words_safety_wit_66 : select_words_safety_wit_66.
Proof.
  left.
  red; intros.
  pose proof PreH32 as Hscan.
  destruct Hscan as [_ [_ [[_ [Hstart0 _]] | [Hstart [_ Hnumc]]]]].
  - lia.
  - subst numc.
    assert (Hcount_bound :
      forall xs, count_consonants_z_117 xs <= Zlength xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. rewrite Zlength_nil. lia.
      - simpl. rewrite Zlength_cons.
        destruct (is_consonant_z_117 a); lia.
    }
    assert (Hcount_nonneg :
      forall xs, 0 <= count_consonants_z_117 xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. lia.
      - simpl. destruct (is_consonant_z_117 a); lia.
    }
    assert (Hpayload_len :
      Zlength (word_payload_117 str_l start i) = i - start).
    {
      unfold word_payload_117, string_length in *.
      rewrite Zlength_sublist by lia.
      lia.
    }
    pose proof (Hcount_bound (word_payload_117 str_l start i)) as Hcount_hi.
    pose proof (Hcount_nonneg (word_payload_117 str_l start i)) as Hcount_lo.
    rewrite Hpayload_len in Hcount_hi.
    entailer!.
    unfold andp, coq_prop; simpl.
    split; lia.
Qed.

Lemma proof_of_select_words_safety_wit_67_split_goal_1 : select_words_safety_wit_67_split_goal_1.
Proof.
  red; intros.
  pose proof PreH32 as Hscan.
  destruct Hscan as [_ [_ [[_ [Hstart0 _]] | [Hstart [_ Hnumc]]]]].
  - lia.
  - subst numc.
    assert (Hcount_bound :
      forall xs, count_consonants_z_117 xs <= Zlength xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. rewrite Zlength_nil. lia.
      - simpl. rewrite Zlength_cons.
        destruct (is_consonant_z_117 a); lia.
    }
    assert (Hpayload_len :
      Zlength (word_payload_117 str_l start i) = i - start).
    {
      unfold word_payload_117, string_length in *.
      rewrite Zlength_sublist by lia.
      lia.
    }
    pose proof (Hcount_bound (word_payload_117 str_l start i)) as Hcount.
    rewrite Hpayload_len in Hcount.
    entailer!.
Qed.

Lemma proof_of_select_words_safety_wit_67_split_goal_2 : select_words_safety_wit_67_split_goal_2.
Proof.
  red; intros.
  pose proof PreH32 as Hscan.
  destruct Hscan as [_ [_ [[_ [Hstart0 _]] | [Hstart [_ Hnumc]]]]].
  - lia.
  - subst numc.
    assert (Hcount_nonneg :
      forall xs, 0 <= count_consonants_z_117 xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. lia.
      - simpl. destruct (is_consonant_z_117 a); lia.
    }
    pose proof (Hcount_nonneg (word_payload_117 str_l start i)) as Hcount.
    entailer!.
Qed.

Lemma proof_of_select_words_safety_wit_67 : select_words_safety_wit_67.
Proof.
  left.
  red; intros.
  pose proof PreH32 as Hscan.
  destruct Hscan as [_ [_ [[_ [Hstart0 _]] | [Hstart [_ Hnumc]]]]].
  - lia.
  - subst numc.
    assert (Hcount_bound :
      forall xs, count_consonants_z_117 xs <= Zlength xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. rewrite Zlength_nil. lia.
      - simpl. rewrite Zlength_cons.
        destruct (is_consonant_z_117 a); lia.
    }
    assert (Hcount_nonneg :
      forall xs, 0 <= count_consonants_z_117 xs).
    {
      intro xs.
      induction xs as [| a xs IH].
      - simpl. lia.
      - simpl. destruct (is_consonant_z_117 a); lia.
    }
    assert (Hpayload_len :
      Zlength (word_payload_117 str_l start i) = i - start).
    {
      unfold word_payload_117, string_length in *.
      rewrite Zlength_sublist by lia.
      lia.
    }
    pose proof (Hcount_bound (word_payload_117 str_l start i)) as Hcount_hi.
    pose proof (Hcount_nonneg (word_payload_117 str_l start i)) as Hcount_lo.
    rewrite Hpayload_len in Hcount_hi.
    entailer!.
    unfold andp, coq_prop; simpl.
    split; lia.
Qed.

Lemma proof_of_select_words_entail_wit_1 : select_words_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_2_1 : select_words_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_2_2 : select_words_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_3 : select_words_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_4 : select_words_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_1 : select_words_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_2 : select_words_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_3 : select_words_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_4 : select_words_entail_wit_5_4.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_5 : select_words_entail_wit_5_5.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_6 : select_words_entail_wit_5_6.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_7 : select_words_entail_wit_5_7.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_8 : select_words_entail_wit_5_8.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_9 : select_words_entail_wit_5_9.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_10 : select_words_entail_wit_5_10.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_11 : select_words_entail_wit_5_11.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_12 : select_words_entail_wit_5_12.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_13 : select_words_entail_wit_5_13.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_6_1 : select_words_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_6_2 : select_words_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_7 : select_words_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_8 : select_words_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_1 : select_words_entail_wit_9_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_2 : select_words_entail_wit_9_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_3 : select_words_entail_wit_9_3.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_4 : select_words_entail_wit_9_4.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_5 : select_words_entail_wit_9_5.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_4_pure_split_goal_1 : select_words_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_4_pure : select_words_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_5_pure_split_goal_1 : select_words_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_5_pure : select_words_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_9_pure_split_goal_1 : select_words_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_9_pure_split_goal_2 : select_words_partial_solve_wit_9_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_9_pure : select_words_partial_solve_wit_9_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_10_pure_split_goal_1 : select_words_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_10_pure_split_goal_2 : select_words_partial_solve_wit_10_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_10_pure : select_words_partial_solve_wit_10_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_11_pure_split_goal_1 : select_words_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_11_pure_split_goal_2 : select_words_partial_solve_wit_11_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_11_pure : select_words_partial_solve_wit_11_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_12_pure_split_goal_1 : select_words_partial_solve_wit_12_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_12_pure_split_goal_2 : select_words_partial_solve_wit_12_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_12_pure : select_words_partial_solve_wit_12_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_13_pure_split_goal_1 : select_words_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_13_pure : select_words_partial_solve_wit_13_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_14_pure_split_goal_1 : select_words_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_14_pure : select_words_partial_solve_wit_14_pure.
Proof. Admitted. 
