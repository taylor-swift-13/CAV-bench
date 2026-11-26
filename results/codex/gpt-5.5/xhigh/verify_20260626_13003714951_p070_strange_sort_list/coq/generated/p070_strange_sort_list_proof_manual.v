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
From SimpleC.EE.CAV.verify_20260626_13003714951_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p070_strange_sort_list.
Local Open Scope sac.

Lemma proof_of_p070_strange_sort_list_entail_wit_1 : p070_strange_sort_list_entail_wit_1.
Proof.
  pre_process.
  unfold copy_prefix, copy_prefix_nat.
  simpl.
  entailer!.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 lst_size_pre).
  rewrite (IntArray.seg_empty retval_3 0 0).
  entailer!.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  assert (Hcopy: copy_prefix (i + 1) input_l =
                 copy_prefix i input_l ++ (Znth i input_l 0 :: nil)).
  {
    unfold copy_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  rewrite Hcopy.
  entailer!.
  rewrite Zlength_app.
  rewrite Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  assert (Hi: i = lst_size_pre) by lia.
  subst i.
  assert (Hcopy_nat_len: forall n l,
             Zlength (copy_prefix_nat n l) = Z.of_nat n).
  {
    induction n; intros; simpl.
    - rewrite Zlength_nil. lia.
    - rewrite Zlength_app, Zlength_cons, Zlength_nil, IHn. lia.
  }
  assert (Hcopy_Znth: forall n l j,
             0 <= j < Z.of_nat n ->
             Znth j (copy_prefix_nat n l) 0 = Znth j l 0).
  {
    induction n; intros l j Hj; simpl in *.
    - lia.
    - destruct (Z_lt_ge_dec j (Z.of_nat n)).
      + rewrite app_Znth1.
        * apply IHn. lia.
        * rewrite Hcopy_nat_len. lia.
      + assert (j = Z.of_nat n) by lia.
        subst j.
        rewrite app_Znth2.
        * rewrite Hcopy_nat_len.
          replace (Z.of_nat n - Z.of_nat n) with 0 by lia.
          rewrite Znth0_cons.
          reflexivity.
        * rewrite Hcopy_nat_len. lia.
  }
  assert (Hcopy_full: copy_prefix lst_size_pre input_l = input_l).
  {
    apply (proj2 (list_eq_ext _ _ 0)).
    split.
    - rewrite H5, H4. reflexivity.
    - intros j Hj.
      unfold copy_prefix.
      apply Hcopy_Znth.
      replace (Z.of_nat (Z.to_nat lst_size_pre)) with lst_size_pre by lia.
      rewrite H5 in Hj.
      lia.
  }
  rewrite Hcopy_full.
  rewrite IntArray.undef_seg_empty.
  entailer!.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hsorted_full: sorted_full_l = sorted_l_2).
  {
    rewrite <- H1.
    rewrite sublist_self by exact H0.
    reflexivity.
  }
  rewrite Hsorted_full.
  entailer!.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5 : p070_strange_sort_list_entail_wit_5.
Proof.
  pre_process.
  Exists sorted_l_2.
  unfold strange_output_prefix, strange_output_prefix_nat.
  simpl.
  entailer!.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data lst_size_pre).
  rewrite (IntArray.seg_empty data 0 0).
  entailer!.
  all: intros; replace (0 ÷ 2) with 0 by reflexivity; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_1 : p070_strange_sort_list_entail_wit_6_1.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hprefix:
    strange_output_prefix lst_size_pre (i + 1) sorted_l_2 =
    strange_output_prefix lst_size_pre i sorted_l_2 ++
      (Znth (i ÷ 2) sorted_l_2 0 :: nil)).
  {
    unfold strange_output_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold strange_index.
    rewrite H.
    reflexivity.
  }
  rewrite Hprefix.
  assert (Hnext_div: (i + 1) ÷ 2 = i ÷ 2).
  {
    rewrite !zdiv_equiv by lia.
    rewrite Z.rem_mod_nonneg in H by lia.
    pose proof (Z.div_mod i 2 ltac:(lia)) as Hdiv.
    rewrite H in Hdiv.
    replace (i + 1) with (1 + (i / 2) * 2) by lia.
    rewrite Z.div_add by lia.
    change (1 / 2) with 0.
    lia.
  }
  entailer!.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_2 : p070_strange_sort_list_entail_wit_6_2.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hprefix:
    strange_output_prefix lst_size_pre (i + 1) sorted_l_2 =
    strange_output_prefix lst_size_pre i sorted_l_2 ++
      (Znth (lst_size_pre - 1 - i ÷ 2) sorted_l_2 0 :: nil)).
  {
    unfold strange_output_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold strange_index.
    destruct (Z.eqb_spec (Z.rem i 2) 0).
    - contradiction.
    - reflexivity.
  }
  rewrite Hprefix.
  assert (Hrem1: Z.rem i 2 = 1).
  {
    pose proof (Z.rem_bound_pos_pos i 2 ltac:(lia) ltac:(lia)).
    lia.
  }
  assert (Hnext_div: (i + 1) ÷ 2 = i ÷ 2 + 1).
  {
    rewrite !zdiv_equiv by lia.
    rewrite Z.rem_mod_nonneg in Hrem1 by lia.
    pose proof (Z.div_mod i 2 ltac:(lia)) as Hdiv.
    rewrite Hrem1 in Hdiv.
    replace (i + 1) with ((i / 2 + 1) * 2 + 0) by lia.
    rewrite Z.div_add_l by lia.
    change (0 / 2) with 0.
    lia.
  }
  assert (Hidecomp: i = (i ÷ 2) * 2 + 1).
  {
    rewrite zdiv_equiv by lia.
    rewrite Z.rem_mod_nonneg in Hrem1 by lia.
    pose proof (Z.div_mod i 2 ltac:(lia)) as Hdiv.
    rewrite Hrem1 in Hdiv.
    lia.
  }
  entailer!.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_7 : p070_strange_sort_list_entail_wit_7.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hi: i = lst_size_pre) by lia.
  subst i.
  unfold strange_output.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic
    (IntArray.seg_to_full data 0 lst_size_pre
       (strange_output_prefix lst_size_pre lst_size_pre sorted_l_2)).
  replace (data + 0 * sizeof ( INT )) with data by lia.
  replace (lst_size_pre - 0) with lst_size_pre by lia.
  entailer!.
Qed.
