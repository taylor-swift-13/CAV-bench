Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260628_00192527494_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.
Close Scope string_scope.

Ltac auto_sorted :=
  lazymatch goal with
  | |- Sorted _ nil => apply Sorted_nil
  | |- Sorted _ (_ :: _) => apply Sorted_cons; [lia | auto_sorted]
  end.

Ltac auto_nodup :=
  lazymatch goal with
  | |- NoDup nil => apply NoDup_nil
  | |- NoDup (_ :: _) => apply NoDup_cons; [simpl; intuition (try discriminate) | auto_nodup]
  end.

Ltac solve_filter a i :=
  try (destruct (Z.leb_spec a 2); try lia);
  try (destruct (Z.leb_spec a 4); try lia);
  try (destruct (Z.leb_spec a 6); try lia);
  try (destruct (Z.leb_spec a 8); try lia);
  try (destruct (Z.leb_spec i 2); try lia);
  try (destruct (Z.leb_spec i 4); try lia);
  try (destruct (Z.leb_spec i 6); try lia);
  try (destruct (Z.leb_spec i 8); try lia);
  unfold generate_prefix_list, digit_candidates;
  simpl;
  repeat match goal with
  | [ |- context [(a <=? 2)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 2) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 2) = false) by (apply Z.leb_gt; lia); rewrite H)
  | [ |- context [(a <=? 4)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 4) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 4) = false) by (apply Z.leb_gt; lia); rewrite H)
  | [ |- context [(a <=? 6)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 6) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 6) = false) by (apply Z.leb_gt; lia); rewrite H)
  | [ |- context [(a <=? 8)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 8) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 8) = false) by (apply Z.leb_gt; lia); rewrite H)
  | [ |- context [(2 <? i)] ] =>
      let H := fresh in
      try (assert (H: (2 <? i) = true) by (apply Z.ltb_lt; lia); rewrite H);
      try (assert (H: (2 <? i) = false) by (apply Z.ltb_nlt; lia); rewrite H)
  | [ |- context [(4 <? i)] ] =>
      let H := fresh in
      try (assert (H: (4 <? i) = true) by (apply Z.ltb_lt; lia); rewrite H);
      try (assert (H: (4 <? i) = false) by (apply Z.ltb_nlt; lia); rewrite H)
  | [ |- context [(6 <? i)] ] =>
      let H := fresh in
      try (assert (H: (6 <? i) = true) by (apply Z.ltb_lt; lia); rewrite H);
      try (assert (H: (6 <? i) = false) by (apply Z.ltb_nlt; lia); rewrite H)
  | [ |- context [(8 <? i)] ] =>
      let H := fresh in
      try (assert (H: (8 <? i) = true) by (apply Z.ltb_lt; lia); rewrite H);
      try (assert (H: (8 <? i) = false) by (apply Z.ltb_nlt; lia); rewrite H)
  end;
  simpl; try reflexivity;
  repeat (try rewrite Zlength_nil; try rewrite Zlength_cons);
  try lia; try auto_sorted; try auto_nodup.

Lemma proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply (IntArray.undef_full_split_to_undef_seg retval_2 0 10); try lia.
  rewrite IntArray.undef_seg_empty.
  rewrite IntArray.seg_empty.
  entailer!.
  - unfold generate_prefix. split; [lia |].
    solve_filter b_pre b_pre.
  - unfold z_min, z_max in *. lia.
  - unfold z_min, z_max in *. lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply (IntArray.undef_full_split_to_undef_seg retval_2 0 10); try lia.
  rewrite IntArray.undef_seg_empty.
  rewrite IntArray.seg_empty.
  entailer!.
  - unfold generate_prefix. split; [lia |].
    solve_filter a_pre a_pre.
  - unfold z_min, z_max in *. lia.
  - unfold z_min, z_max in *. lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2_1 : p163_generate_integers_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app output_l_2 (i :: nil)).
  entailer!.
  - unfold generate_prefix. split; [lia |].
    assert (Hi_val: i = 2 \/ i = 4 \/ i = 6 \/ i = 8).
    { assert (0 < i < 10) by lia.
      assert (Henum: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
      destruct Henum as [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | Hi]]]]]]]].
      all: subst i; compute in H; try discriminate; auto. }
    assert (Hstep: generate_prefix_list a (i + 1) = generate_prefix_list a i ++ (i :: nil)).
    { destruct Hi_val as [Hi1 | Hival2];
        [ subst i; solve_filter a 3
        | destruct Hival2 as [Hi2 | Hival3];
            [ subst i; solve_filter a 5
            | destruct Hival3 as [Hi3 | Hi4];
                [ subst i; solve_filter a 7
                | subst i; solve_filter a 9 ] ] ]. }
    rewrite Hstep. destruct H16 as [_ H16]. rewrite H16. reflexivity.
  - rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia.
  - assert (Hi_val: i = 2 \/ i = 4 \/ i = 6 \/ i = 8).
    { assert (0 < i < 10) by lia.
      assert (Henum: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
      destruct Henum as [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | Hi]]]]]]]].
      all: subst i; compute in H; try discriminate; auto. }
    assert (Hlen: Zlength (generate_prefix_list a i) <= 3).
    { destruct Hi_val as [Hi1 | Hival2];
        [ subst i; solve_filter a 2
        | destruct Hival2 as [Hi2 | Hival3];
            [ subst i; solve_filter a 4
            | destruct Hival3 as [Hi3 | Hi4];
                [ subst i; solve_filter a 6
                | subst i; solve_filter a 8 ] ] ]. }
    destruct H16 as [_ H16]. rewrite H16 in H15. rewrite H15. lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2_2 : p163_generate_integers_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  unfold generate_prefix. split; [lia |].
  solve_filter a (i + 1).
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2_3 : p163_generate_integers_entail_wit_2_3.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  unfold generate_prefix. split; [lia |].
  assert (Hi_odd: i = 1 \/ i = 3 \/ i = 5 \/ i = 7 \/ i = 9).
  { assert (0 < i < 10) by lia.
    assert (Henum: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
    destruct Henum as [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | Hi]]]]]]]].
    all: subst i; compute in H; try discriminate; auto. }
  destruct Hi_odd as [Hi1 | Hi3];
    [ subst i; solve_filter a 2
    | destruct Hi3 as [Hi3 | Hi5];
        [ subst i; solve_filter a 4
        | destruct Hi5 as [Hi5 | Hi7];
            [ subst i; solve_filter a 6
            | destruct Hi7 as [Hi7 | Hi9];
                [ subst i; solve_filter a 8
                | subst i; solve_filter a 10 ] ] ].
Qed.

Lemma proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2 capacity_2 output_size_2 data_2.
  entailer!.
  - unfold problem_163_spec. split; [| split].
    + intros d. split; intros.
      * unfold generate_list, generate_prefix_list in H.
        apply filter_In in H. destruct H as [Hin Hp].
        simpl in Hin. destruct Hin as [Hd | [Hd | [Hd | [Hd | []]]]]; subst d.
        all: unfold digit_candidates in Hp; simpl in Hp;
             try (compute in Hp; lia).
        all: split; [ | split]; try lia.
        all: unfold z_min, z_max in *; lia.
      * unfold generate_list, generate_prefix_list.
        apply filter_In. simpl. split.
        { assert (d < 10) by lia. assert (d mod 2 = 0) by lia.
          assert (1 <= d <= 9) by lia.
          assert (Hd: d = 2 \/ d = 4 \/ d = 6 \/ d = 8).
          { destruct (Z.eq_decidable d 2); auto.
            destruct (Z.eq_decidable d 4); auto.
            destruct (Z.eq_decidable d 6); auto.
            destruct (Z.eq_decidable d 8); auto.
            exfalso.
            assert (d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
            destruct H as [? | [? | [? | [? | [? | [? | [? | [? | ?]]]]]]]].
            all: subst d; compute in H0; try discriminate; auto. }
          destruct Hd as [? | [? | [? | ?]]]; subst d; auto. }
        { unfold digit_candidates. simpl.
          destruct H16 as [Hbounds Heq].
          rewrite Heq in H.
          apply filter_In in H. destruct H as [_ Hp].
          simpl in Hp. apply andb_true_iff in Hp. destruct Hp as [Hle Hlt].
          split; [apply Z.leb_le in Hle; lia | apply Z.ltb_lt in Hlt; lia]. }
    + unfold generate_list. solve_filter a (b + 1).
    + unfold generate_list. solve_filter a (b + 1).
Qed.
