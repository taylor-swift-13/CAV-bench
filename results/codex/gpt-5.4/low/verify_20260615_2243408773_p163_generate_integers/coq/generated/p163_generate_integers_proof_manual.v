Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Sorting.Sorted.
Require Import Coq.micromega.Psatz.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_2243408773_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.

Lemma proof_of_p163_generate_integers_entail_wit_2_1 : p163_generate_integers_entail_wit_2_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2_2 : p163_generate_integers_entail_wit_2_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3 : p163_generate_integers_entail_wit_3.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - sep_apply (IntArray.undef_full_split_to_undef_seg data 0 10).
    + rewrite IntArray.undef_seg_empty.
      cancel (IntArray.undef_seg data 0 10).
      rewrite IntArray.seg_empty.
      entailer!.
    + lia.
  - entailer!.
    unfold generate_prefix, generate_prefix_list.
    split; [lia|].
    apply filter_ext_in.
    intros x Hx.
    destruct (a <=? x) eqn:Hax; auto.
    apply Z.leb_le in Hax.
    apply Z.ltb_ge.
    lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_4_1 : p163_generate_integers_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_l_2 (cons i nil)).
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold generate_prefix, generate_prefix_list in *.
    destruct H20 as [Hii Hout].
    split; [lia|].
    subst output_l_2.
    assert (HiCases : i = 2 \/ i = 4 \/ i = 6 \/ i = 8).
    {
      assert (0 < i) by lia.
      assert (0 <= i < 10) by lia.
      assert (HiSmall : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
      destruct HiSmall as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[]]]]]]]]]]; try lia.
      all: exfalso; lia.
    }
    destruct HiCases as [->|[->|[->|[->|[]]]]]; simpl;
      repeat rewrite Z.leb_refl;
      repeat (rewrite Z.leb_gt by lia || rewrite Z.leb_le by lia);
      reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_4_2 : p163_generate_integers_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold generate_prefix, generate_prefix_list in *.
    destruct H19 as [Hii Hout].
    split; [lia|].
    subst output_l_2.
    simpl.
    assert (H2lt : 2 < i) by lia.
    assert (H4lt : 4 < i) by lia.
    assert (H6lt : 6 < i) by lia.
    assert (H8lt : 8 < i) by lia.
    repeat rewrite Z.ltb_lt by lia.
    repeat rewrite Z.ltb_lt by lia.
    reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_4_3 : p163_generate_integers_entail_wit_4_3.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold generate_prefix, generate_prefix_list in *.
    destruct H20 as [Hii Hout].
    split; [lia|].
    subst output_l_2.
    assert (HiCases : i = 1 \/ i = 3 \/ i = 5 \/ i = 7 \/ i = 9).
    {
      assert (0 <= i < 10) by lia.
      assert (HiSmall : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
      destruct HiSmall as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[]]]]]]]]]]; try lia.
      all: exfalso; lia.
    }
    destruct HiCases as [->|[->|[->|[->|[->|[]]]]]]; simpl;
      repeat (rewrite Z.leb_gt by lia || rewrite Z.leb_le by lia);
      reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_5 : p163_generate_integers_entail_wit_5.
Proof.
  pre_process.
  Exists output_l_2, out, m1.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2, capacity_2, output_size_2, data_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold generate_prefix, generate_prefix_list in H10.
    unfold problem_163_spec.
    destruct H10 as [Hbounds Hout].
    subst output_l_2.
    repeat split.
    + intros d.
      rewrite filter_In.
      split.
      * intros [Hin Hf].
        apply andb_true_iff in Hf as [Hlo Hhi].
        apply Z.leb_le in Hlo.
        apply Z.ltb_lt in Hhi.
        split; [lia|].
        split.
        -- assert (HdCases : d = 2 \/ d = 4 \/ d = 6 \/ d = 8).
           { simpl in Hin. tauto. }
           destruct HdCases as [->|[->|[->|[->|[]]]]]; lia.
        -- assert (HdCases : d = 2 \/ d = 4 \/ d = 6 \/ d = 8).
           { simpl in Hin. tauto. }
           destruct HdCases as [->|[->|[->|[->|[]]]]]; reflexivity.
      * intros [[Hlo Hhi] [Hdlt Hmod]].
        apply filter_In.
        assert (HdPos : 0 < d) by lia.
        assert (HdSmall : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
        destruct HdSmall as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[]]]]]]]]]]; try lia;
          simpl; repeat split; try reflexivity;
          apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
    + assert (Hs2 : Sorted Z.le [2; 4; 6; 8]).
      { repeat constructor; simpl; lia. }
      eapply Sorted_filter.
      exact Hs2.
    + apply NoDup_filter.
      repeat constructor; simpl; congruence.
Qed.
