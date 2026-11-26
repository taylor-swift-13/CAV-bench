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
From SimpleC.EE.CAV.verify_20260712_1846367189_p112_reverse_delete Require Import p112_reverse_delete_goal.
From SimpleC.EE.CAV.verify_20260712_1846367189_p112_reverse_delete Require Import p112_reverse_delete_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
From SimpleC.EE.CAV.verify_20260712_1846367189_p112_reverse_delete.deps Require Import p112_reverse_delete.
Local Open Scope sac.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_1 : reverse_delete_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_2 : reverse_delete_entail_wit_1_split_goal_2.
Proof.
  pre_process.
  unfold filter_prefix_state_112.
  entailer!.
  apply string_length_nonneg.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_3 : reverse_delete_entail_wit_1_split_goal_3.
Proof.
  pre_process.
  entailer!.
  rewrite PreH4.
  apply string_length_nonneg.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_spatial : reverse_delete_entail_wit_1_split_goal_spatial.
Proof.
  pre_process.
  rewrite PreH4.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Proof.
  aggressive_pre_process.
  split_pures.
  split_pure_spatial.
  - rewrite PreH4.
    cancel.
  - split_pures.
    + entailer!.
    + unfold filter_prefix_state_112.
      entailer!.
      apply string_length_nonneg.
    + entailer!.
      rewrite PreH4.
      apply string_length_nonneg.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_1 : reverse_delete_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  assert (Hi_str : 0 <= i < string_length s_l) by (rewrite <- PreH10; lia).
  assert (Hi_z : 0 <= i < Zlength s_l).
  { unfold string_length in Hi_str. exact Hi_str. }
  destruct PreH6 as [Hs _].
  specialize (Hs i).
  rewrite c_string_Znth_inside by exact Hi_str.
  specialize (Hs Hi_z).
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_2 : reverse_delete_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (Hi_str : 0 <= i < string_length s_l) by (rewrite <- PreH10; lia).
  assert (Hi_z : 0 <= i < Zlength s_l).
  { unfold string_length in Hi_str. exact Hi_str. }
  destruct PreH6 as [Hs _].
  specialize (Hs i).
  rewrite c_string_Znth_inside by exact Hi_str.
  specialize (Hs Hi_z).
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_3 : reverse_delete_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  entailer!.
  apply c_string_Znth_inside.
  rewrite <- PreH10.
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_spatial : reverse_delete_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2 : reverse_delete_entail_wit_2.
Proof.
  aggressive_pre_process.
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + entailer!.
      assert (Hi_str : 0 <= i < string_length s_l) by (rewrite <- PreH10; lia).
      assert (Hi_z : 0 <= i < Zlength s_l).
      { unfold string_length in Hi_str. exact Hi_str. }
      destruct PreH6 as [Hs _].
      specialize (Hs i).
      rewrite c_string_Znth_inside by exact Hi_str.
      specialize (Hs Hi_z).
      lia.
    + entailer!.
      assert (Hi_str : 0 <= i < string_length s_l) by (rewrite <- PreH10; lia).
      assert (Hi_z : 0 <= i < Zlength s_l).
      { unfold string_length in Hi_str. exact Hi_str. }
      destruct PreH6 as [Hs _].
      specialize (Hs i).
      rewrite c_string_Znth_inside by exact Hi_str.
      specialize (Hs Hi_z).
      lia.
    + entailer!.
      apply c_string_Znth_inside.
      rewrite <- PreH10.
      lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_1_split_goal_1 : reverse_delete_entail_wit_3_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  rewrite PreH18.
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_1_split_goal_2 : reverse_delete_entail_wit_3_1_split_goal_2.
Proof.
  pre_process.
  unfold filter_prefix_state_112 in *.
  entailer!.
  all: unfold string_length in PreH11.
  all: destruct PreH17 as [Hrange Hprefix].
  all: destruct Hrange as [Hi0 Hile].
  - lia.
  - rewrite Hprefix.
  assert (Hfilter_app : forall l1 l2,
    filter_not_in_z_112 (l1 ++ l2) c_l =
    filter_not_in_z_112 l1 c_l ++ filter_not_in_z_112 l2 c_l).
  {
    intros l1; induction l1 as [|a l1 IH]; intros l2; simpl.
    - reflexivity.
    - rewrite IH.
      destruct (char_in_zb_112 a c_l); reflexivity.
  }
  assert (Hnotin : char_in_zb_112 ch c_l = false).
  {
    assert (Hnotin_list :
      forall l,
        (forall k, 0 <= k < string_length l -> Znth k l 0 <> ch) ->
        char_in_zb_112 ch l = false).
    {
      intros l Hall'.
      induction l as [|x xs IH]; simpl.
      - reflexivity.
      - assert (Hhead : Z.eqb ch x = false).
        {
          apply Z.eqb_neq.
          intro Heq.
          subst x.
          specialize (Hall' 0).
          assert (0 <= 0 < string_length (ch :: xs)).
          {
            unfold string_length.
            rewrite Zlength_cons.
            pose proof Zlength_nonneg xs.
            lia.
          }
          specialize (Hall' H).
          rewrite Znth0_cons in Hall'.
          contradiction.
        }
        rewrite Hhead.
        apply IH.
        intros k0 Hk.
        specialize (Hall' (k0 + 1)).
        assert (0 <= k0 + 1 < string_length (x :: xs)).
        {
          unfold string_length in Hk |- *.
          rewrite Zlength_cons.
          pose proof Zlength_nonneg xs.
          lia.
        }
        specialize (Hall' H).
        rewrite Znth_cons in Hall' by lia.
        replace (k0 + 1 - 1) with k0 in Hall' by lia.
        exact Hall'.
    }
    unfold strchr_result in PreH2.
    destruct PreH2 as [[j [Hj_range [_ [_ [_ Hj_ret]]]]] | [Hall [[Hzero _] | [Hnz _]]]].
    - lia.
    - lia.
    - apply Hnotin_list.
      exact Hall.
  }
  rewrite (sublist_split 0 (i + 1) i s_l) by lia.
  rewrite Hfilter_app.
  rewrite (sublist_single 0 i s_l) by lia.
  simpl.
  rewrite <- PreH19.
  rewrite Hnotin.
  reflexivity.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_1_split_goal_spatial : reverse_delete_entail_wit_3_1_split_goal_spatial.
Proof.
  pre_process.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_1 : reverse_delete_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + entailer!.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite PreH18.
      lia.
    + pose proof proof_of_reverse_delete_entail_wit_3_1_split_goal_2 as Hsplit.
      specialize (Hsplit c_pre c_l s_l filtered_prefix_2 n i k pal ch out data retval
        PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
        PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23).
      exact Hsplit.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_2_split_goal_1 : reverse_delete_entail_wit_3_2_split_goal_1.
Proof.
  pre_process.
  unfold filter_prefix_state_112 in *.
  entailer!.
  all: unfold string_length in PreH11.
  all: destruct PreH17 as [Hrange Hprefix].
  all: destruct Hrange as [Hi0 Hile].
  - lia.
  - rewrite Hprefix.
  assert (Hfilter_app : forall l1 l2,
    filter_not_in_z_112 (l1 ++ l2) c_l =
    filter_not_in_z_112 l1 c_l ++ filter_not_in_z_112 l2 c_l).
  {
    intros l1; induction l1 as [|a l1 IH]; intros l2; simpl.
    - reflexivity.
    - rewrite IH.
      destruct (char_in_zb_112 a c_l); reflexivity.
  }
  assert (Hin : char_in_zb_112 ch c_l = true).
  {
    assert (Hin_list :
      forall l j,
        0 <= j < string_length l ->
        Znth j l 0 = ch ->
        char_in_zb_112 ch l = true).
    {
      intros l.
      induction l as [|x xs IH]; intros j Hj_range Hj_eq; simpl in *.
      - exfalso.
        unfold string_length in Hj_range.
        rewrite Zlength_nil in Hj_range.
        lia.
      - destruct (Z.eqb ch x) eqn:Heq.
        + reflexivity.
        + assert (Hjpos : 0 < j).
          {
            destruct (Z.eq_dec j 0) as [Hj0 | Hj0].
            - subst j.
              rewrite Znth0_cons in Hj_eq.
              apply Z.eqb_neq in Heq.
              congruence.
            - lia.
          }
          apply (IH (j - 1)).
          * unfold string_length in Hj_range |- *.
            rewrite Zlength_cons in Hj_range.
            lia.
          * rewrite Znth_cons in Hj_eq by lia.
            exact Hj_eq.
    }
    unfold strchr_result in PreH2.
    destruct PreH2 as [[j [Hj_range [Hj_eq _]]] | [Hall [[Hzero _] | [Hnz Hret]]]].
    - eapply Hin_list; eauto.
    - lia.
    - lia.
  }
  rewrite (sublist_split 0 (i + 1) i s_l) by lia.
  rewrite Hfilter_app.
  rewrite (sublist_single 0 i s_l) by lia.
  simpl.
  rewrite <- PreH19.
  rewrite Hin.
  rewrite app_nil_r.
  reflexivity.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_2_split_goal_spatial : reverse_delete_entail_wit_3_2_split_goal_spatial.
Proof.
  pre_process.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_2 : reverse_delete_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel.
  - pose proof proof_of_reverse_delete_entail_wit_3_2_split_goal_1 as Hsplit.
    specialize (Hsplit c_pre c_l s_l filtered_prefix_2 n i k pal ch out data retval
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
      PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23).
    exact Hsplit.
Qed.

Lemma proof_of_reverse_delete_entail_wit_4 : reverse_delete_entail_wit_4.
Proof.
  aggressive_pre_process.
  Exists filtered_prefix_2.
  entailer!.
  - unfold palindrome_scan_state_112, mirror_prefix_112, mirror_mismatch_prefix_112.
    split.
    + rewrite PreH17.
      lia.
    + split.
      * intro Hpal1.
        intros j Hj.
        lia.
      * split.
        { intro Hpal0.
          exfalso.
          lia.
        }
        { right.
          exact PreH15.
        }
  - unfold filter_prefix_state_112 in *.
    destruct PreH16 as [Hrange Hprefix].
    assert (i = n) by lia.
    subst i.
    split.
    + unfold string_length in PreH10.
      destruct Hrange as [Hi0 Hile].
      lia.
    + exact Hprefix.
  - rewrite Z.quot_div_nonneg by lia.
    apply Z.div_pos.
    + rewrite <- PreH17.
      apply Zlength_nonneg.
    + lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Proof.
  aggressive_pre_process.
  Exists filtered_prefix_2.
  entailer!.
  - assert (Hk_two : 2 <= k).
    { rewrite Z.quot_div_nonneg in PreH3 by lia.
      rewrite Z.quot_div_nonneg in PreH14 by lia.
      destruct (Z_lt_ge_dec k 2) as [Hk_lt | Hk_ge].
      { assert (Hdiv0 : k / 2 = 0).
        { apply Z.div_small; lia. }
        lia.
      }
      { lia.
      }
    }
    rewrite Z.quot_div_nonneg in PreH3 by lia.
    rewrite Z.quot_div_nonneg in PreH14 by lia.
    assert (Hdiv_bound : k / 2 <= k - 1) by (apply Z.div_le_upper_bound; lia).
    lia.
  - rewrite Z.quot_div_nonneg in PreH3 by lia.
    rewrite Z.quot_div_nonneg in PreH14 by lia.
    assert (Hhalf_le : k / 2 <= k) by (apply Z.div_le_upper_bound; lia).
    lia.
  - rewrite Z.quot_div_nonneg in PreH3 by lia.
    rewrite Z.quot_div_nonneg in PreH14 by lia.
    destruct (Z_lt_ge_dec k 2) as [Hk_lt | Hk_ge].
    { exfalso.
      assert (Hdiv0 : k / 2 = 0).
      { apply Z.div_small; lia. }
      lia.
    }
    { lia.
    }
Qed.

Lemma proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Proof.
  aggressive_pre_process.
  Exists filtered_prefix_2.
  entailer!.
  destruct PreH22 as [Hrange [Hpal_true [Hpal_false Hpal_cases]]].
  unfold palindrome_scan_state_112.
  split.
  - rewrite PreH21.
    lia.
  - split.
    + intro Hpal1.
      specialize (Hpal_true Hpal1).
      unfold mirror_prefix_112 in Hpal_true |- *.
      intros j Hj.
      destruct (Z_lt_ge_dec j i) as [Hlt | Hge].
      * apply Hpal_true.
        lia.
      * assert (j = i) by lia.
        subst j.
        assert (Hi_str : 0 <= i < string_length filtered_prefix_2).
        { unfold string_length.
          rewrite PreH21.
          lia.
        }
        assert (Hsym_str : 0 <= k - 1 - i < string_length filtered_prefix_2).
        { unfold string_length.
          rewrite PreH21.
          lia.
        }
        rewrite c_string_Znth_inside in PreH1 by exact Hi_str.
        rewrite c_string_Znth_inside in PreH1 by exact Hsym_str.
        rewrite PreH21.
        exact PreH1.
    + split.
      * intro Hpal0.
        specialize (Hpal_false Hpal0).
        destruct Hpal_false as [m [Hmrange Hmneq]].
        exists m.
        split.
        -- lia.
        -- exact Hmneq.
      * exact Hpal_cases.
Qed.

Lemma proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  Exists filtered_prefix_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold palindrome_scan_state_112, mirror_prefix_112, mirror_mismatch_prefix_112.
    split.
    + rewrite PreH21.
      lia.
    + split.
      * intro Hpal1.
        lia.
      * split.
        { intro _.
          exists i.
          split.
          - rewrite PreH21.
            lia.
          - assert (Hi_str : 0 <= i < string_length filtered_prefix_2).
            { rewrite PreH21.
              lia.
            }
            assert (Hsym_str : 0 <= k - 1 - i < string_length filtered_prefix_2).
            { rewrite PreH21.
              lia.
            }
            rewrite c_string_Znth_inside in PreH1 by exact Hi_str.
            rewrite c_string_Znth_inside in PreH1 by exact Hsym_str.
            rewrite PreH21 in PreH1.
            exact PreH1.
        }
        { left.
          reflexivity.
        }
Qed.

Lemma proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  Exists filtered_prefix_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (i = k ÷ 2) by lia.
    subst i.
    exact PreH17.
Qed.

Lemma proof_of_reverse_delete_entail_wit_8 : reverse_delete_entail_wit_8.
Proof.
  aggressive_pre_process.
  Exists filtered_prefix_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    destruct PreH16 as [_ [Hpal_true [_ Hpal_cases]]].
    assert (Hpal1 : pal = 1).
    { destruct Hpal_cases as [Hpal0 | Hpal1].
      - exfalso.
        apply PreH19.
        exact Hpal0.
      - exact Hpal1.
    }
    specialize (Hpal_true Hpal1).
    unfold pal_bool_112.
    assert (Heq_rev : filtered_prefix_2 = rev filtered_prefix_2).
    { apply list_eq_ext.
      split.
      - rewrite !Zlength_correct, rev_length.
        reflexivity.
      - intros j Hj.
        assert (Hrev_idx :
          Znth j (rev filtered_prefix_2) 0 =
          Znth (Zlength filtered_prefix_2 - 1 - j) filtered_prefix_2 0).
        { unfold Znth.
          assert (Hj_nat : (Z.to_nat j < length filtered_prefix_2)%nat).
          { rewrite <- Zlength_correct.
            lia.
          }
          rewrite rev_nth by exact Hj_nat.
          replace (length filtered_prefix_2 - S (Z.to_nat j))%nat
            with (Z.to_nat (Zlength filtered_prefix_2 - 1 - j)) by
            (rewrite Zlength_correct; lia).
          reflexivity.
        }
        rewrite Hrev_idx.
        destruct (Z_lt_ge_dec j (k ÷ 2)) as [Hlt | Hge].
        + apply Hpal_true.
          lia.
        + assert (Hmirror_range : 0 <= Zlength filtered_prefix_2 - 1 - j < k ÷ 2).
          { rewrite PreH15.
            lia.
          }
          specialize (Hpal_true (Zlength filtered_prefix_2 - 1 - j) Hmirror_range).
          replace (Zlength filtered_prefix_2 - 1 - (Zlength filtered_prefix_2 - 1 - j))
            with j in Hpal_true by lia.
          symmetry.
          exact Hpal_true.
    }
    rewrite Heq_rev.
    apply list_eqb_refl.
    intro x.
    apply Z.eqb_refl.
Qed.

Lemma proof_of_reverse_delete_entail_wit_9 : reverse_delete_entail_wit_9.
Proof.
  aggressive_pre_process.
  Exists filtered_prefix_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    destruct PreH16 as [_ [_ [Hpal_false _]]].
    specialize (Hpal_false PreH19).
    destruct Hpal_false as [m [Hmrange Hmneq]].
    unfold pal_bool_112.
    destruct (spec_list_eqb_112 Z.eqb filtered_prefix_2 (rev filtered_prefix_2)) eqn:Heq.
    + exfalso.
      apply list_eqb_true in Heq.
      2:{ intros a b Hab.
          apply Z.eqb_eq.
          exact Hab.
        }
      assert (Hrev_idx :
        Znth m (rev filtered_prefix_2) 0 =
        Znth (Zlength filtered_prefix_2 - 1 - m) filtered_prefix_2 0).
      { unfold Znth.
        assert (Hm_nat : (Z.to_nat m < length filtered_prefix_2)%nat).
        { rewrite <- Zlength_correct.
          lia.
        }
        rewrite rev_nth by exact Hm_nat.
        replace (length filtered_prefix_2 - S (Z.to_nat m))%nat
          with (Z.to_nat (Zlength filtered_prefix_2 - 1 - m)) by
          (rewrite Zlength_correct; lia).
        reflexivity.
      }
      assert (Hsymmetric :
        Znth m filtered_prefix_2 0 =
        Znth (Zlength filtered_prefix_2 - 1 - m) filtered_prefix_2 0).
      { rewrite Heq.
        exact Hrev_idx.
      }
      exact (Hmneq Hsymmetric).
    + reflexivity.
Qed.

Lemma proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Proof. Admitted. 

Lemma proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Proof. Admitted. 

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure_split_goal_1 : reverse_delete_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite PreH7.
  pose proof string_length_nonneg s_l.
  lia.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  entailer!.
  rewrite PreH7.
  pose proof string_length_nonneg s_l.
  lia.
Qed.
