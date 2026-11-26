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
From SimpleC.EE.CAV.verify_20260716_150823v_p030_get_positive Require Import p030_get_positive_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import malloc.
Require Import p030_get_positive.
Local Open Scope sac.

Lemma proof_of_p030_get_positive_entail_wit_1 : p030_get_positive_entail_wit_1.
Proof.
  right.
  pre_process.
  Exists (@nil Z) src.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite app_nil_l. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. unfold get_positive_result. reflexivity.
Qed.

Lemma proof_of_p030_get_positive_entail_wit_2_1 : p030_get_positive_entail_wit_2_1.
Proof.
  left.
  pre_process.
  prop_apply (IntArray.full_Zlength l_pre l_size_pre src).
  Intros_p Hlen.
  destruct suffix_2 as [|a rest].
  { rewrite PreH3 in Hlen. rewrite Zlength_app, Zlength_nil in Hlen. rewrite <- PreH4 in Hlen. lia. }
  assert (Hza : Znth i src 0 = a).
  {
    rewrite PreH3, PreH4.
    rewrite app_Znth2 by lia.
    rewrite Z.sub_diag. simpl. reflexivity.
  }
  Exists (app out_2 (cons (Znth i src 0) nil)).
  Exists (app prefix_2 (cons (Znth i src 0) nil)).
  Exists rest.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre src).
    cancel ((out_data_pre) # Ptr |->_).
    cancel.
  - split_pures.
    + dump_pre_spatial. rewrite Hza. rewrite <- app_assoc. exact PreH3.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH10. lia.
    + dump_pre_spatial.
      unfold get_positive_result in *.
      rewrite Hza in PreH1.
      rewrite Hza.
      rewrite PreH11.
      destruct (Z_gt_dec a 0).
      * clear -g.
        induction prefix_2 as [|x xs IH]; simpl.
        { destruct (Z_gt_dec a 0); [reflexivity|lia]. }
        destruct (Z_gt_dec x 0); simpl; rewrite IH; reflexivity.
      * lia.
Qed.

Lemma proof_of_p030_get_positive_entail_wit_2_2 : p030_get_positive_entail_wit_2_2.
Proof.
  left.
  pre_process.
  prop_apply (IntArray.full_Zlength l_pre l_size_pre src).
  Intros_p Hlen.
  destruct suffix_2 as [|a rest].
  { rewrite PreH3 in Hlen. rewrite Zlength_app, Zlength_nil in Hlen. rewrite <- PreH4 in Hlen. lia. }
  assert (Hza : Znth i src 0 = a).
  {
    rewrite PreH3, PreH4.
    rewrite app_Znth2 by lia.
    rewrite Z.sub_diag. simpl. reflexivity.
  }
  Exists out_2.
  Exists (app prefix_2 (cons (Znth i src 0) nil)).
  Exists rest.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre src).
    cancel ((out_data_pre) # Ptr |->_).
    cancel.
  - split_pures.
    + dump_pre_spatial. rewrite Hza. rewrite <- app_assoc. exact PreH3.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial.
      unfold get_positive_result in *.
      rewrite Hza in PreH1.
      rewrite Hza.
      rewrite PreH11.
      destruct (Z_gt_dec a 0).
      * lia.
      * clear -n.
        induction prefix_2 as [|x xs IH]; simpl.
        { destruct (Z_gt_dec a 0); [lia|reflexivity]. }
        destruct (Z_gt_dec x 0); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p030_get_positive_return_wit_1 : p030_get_positive_return_wit_1.
Proof.
  pre_process.
  Left.
  Exists data out_2.
  split_pure_spatial.
  - sep_apply (IntArray.seg_to_full data 0 out_size out_2).
    cancel (IntArray.full l_pre l_size_pre src).
    cancel.
    apply store_ptr_undef_store_ptr.
  - prop_apply (IntArray.full_Zlength l_pre l_size_pre src).
    Intros_p Hlen.
    assert (Hi : i = l_size_pre) by lia.
    assert (Hsuf_nil : suffix = nil).
    {
      destruct suffix as [|x xs].
      - reflexivity.
      - rewrite PreH2 in Hlen.
        rewrite PreH3, Zlength_app, Zlength_cons, Zlength_nil in Hlen.
        lia.
    }
    subst suffix.
    rewrite app_nil_r in PreH2.
    subst prefix.
    split_pures.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH9.
Qed.

Lemma proof_of_p030_get_positive_return_wit_2 : p030_get_positive_return_wit_2.
Proof.
  intros.
  right.
  Exists 0.
  entailer!.
Qed.

Lemma proof_of_p030_get_positive_return_wit_3 : p030_get_positive_return_wit_3.
Proof.
  intros.
  right.
  Exists 0.
  entailer!.
Qed.
