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
From SimpleC.EE.CAV.verify_20260624_13411019242_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p093_encode.
Require Import string_bridge.
Local Open Scope sac.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process. Exists nil. subst retval_2.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&("n") # Int |-> len).
  - split_pures; dump_pre_spatial;
      try lia; try assumption;
      try (rewrite Zlength_nil; reflexivity);
      try (intros k_2 Hk; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ (c - 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ (c - 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E.
        -- destruct (Z.eqb (c - 32) 65) eqn:E1; [apply Z.eqb_eq in E1; lia |].
           destruct (Z.eqb (c - 32) 69) eqn:E2; [apply Z.eqb_eq in E2; lia |].
           destruct (Z.eqb (c - 32) 73) eqn:E3; [apply Z.eqb_eq in E3; lia |].
           destruct (Z.eqb (c - 32) 79) eqn:E4; [apply Z.eqb_eq in E4; lia |].
           destruct (Z.eqb (c - 32) 85) eqn:E5; [apply Z.eqb_eq in E5; lia |].
           destruct (Z.eqb (c - 32) 97) eqn:E6; [apply Z.eqb_eq in E6; lia |].
           destruct (Z.eqb (c - 32) 101) eqn:E7; [apply Z.eqb_eq in E7; lia |].
           destruct (Z.eqb (c - 32) 105) eqn:E8; [apply Z.eqb_eq in E8; lia |].
           destruct (Z.eqb (c - 32) 111) eqn:E9; [apply Z.eqb_eq in E9; lia |].
           destruct (Z.eqb (c - 32) 117) eqn:E10; [apply Z.eqb_eq in E10; lia |].
           reflexivity.
        -- exfalso. apply andb_false_iff in E as [E | E]; apply Z.leb_gt in E; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ (c + 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ (c + 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 c) (Z.leb c 90)) eqn:E2.
           ++ destruct (Z.eqb (c + 32) 65) eqn:E3; [apply Z.eqb_eq in E3; lia |].
              destruct (Z.eqb (c + 32) 69) eqn:E4; [apply Z.eqb_eq in E4; lia |].
              destruct (Z.eqb (c + 32) 73) eqn:E5; [apply Z.eqb_eq in E5; lia |].
              destruct (Z.eqb (c + 32) 79) eqn:E6; [apply Z.eqb_eq in E6; lia |].
              destruct (Z.eqb (c + 32) 85) eqn:E7; [apply Z.eqb_eq in E7; lia |].
              destruct (Z.eqb (c + 32) 97) eqn:E8; [apply Z.eqb_eq in E8; lia |].
              destruct (Z.eqb (c + 32) 101) eqn:E9; [apply Z.eqb_eq in E9; lia |].
              destruct (Z.eqb (c + 32) 105) eqn:E10; [apply Z.eqb_eq in E10; lia |].
              destruct (Z.eqb (c + 32) 111) eqn:E11; [apply Z.eqb_eq in E11; lia |].
              destruct (Z.eqb (c + 32) 117) eqn:E12; [apply Z.eqb_eq in E12; lia |].
              reflexivity.
           ++ exfalso. apply andb_false_iff in E2 as [E2 | E2]; apply Z.leb_gt in E2; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ signed_last_nbits c 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ signed_last_nbits c 8 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold problem_93_pre, is_upper, is_lower, is_space in *.
        assert (Hpre : is_upper c \/ is_lower c \/ is_space c).
        { apply (H18 i). lia. }
        destruct Hpre as [Hu | [Hl | Hs]].
        -- lia.
        -- lia.
        -- subst c. rewrite signed_last_nbits_eq by lia.
           unfold encode_char, swap_case, is_vowel. reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  unfold problem_93_pre, is_upper, is_lower, is_space in *.
  assert (Hpre : is_upper c \/ is_lower c \/ is_space c).
  { apply (H18 i). lia. }
  destruct Hpre as [Hu | [Hl | Hs]].
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  unfold problem_93_pre, is_upper, is_lower, is_space in *.
  assert (Hpre : is_upper c \/ is_lower c \/ is_space c).
  { apply (H18 i). lia. }
  destruct Hpre as [Hu | [Hl | Hs]].
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c + 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 c) (Z.leb c 90)) eqn:E2.
           ++ reflexivity.
           ++ exfalso. apply andb_false_iff in E2 as [E2 | E2]; apply Z.leb_gt in E2; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c + 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 c) (Z.leb c 90)) eqn:E2.
           ++ reflexivity.
           ++ exfalso. apply andb_false_iff in E2 as [E2 | E2]; apply Z.leb_gt in E2; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c - 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- reflexivity.
        -- exfalso. apply andb_false_iff in E1 as [E1 | E1]; apply Z.leb_gt in E1; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c - 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- reflexivity.
        -- exfalso. apply andb_false_iff in E1 as [E1 | E1]; apply Z.leb_gt in E1; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c - 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- reflexivity.
        -- exfalso. apply andb_false_iff in E1 as [E1 | E1]; apply Z.leb_gt in E1; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c - 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- reflexivity.
        -- exfalso. apply andb_false_iff in E1 as [E1 | E1]; apply Z.leb_gt in E1; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c - 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- reflexivity.
        -- exfalso. apply andb_false_iff in E1 as [E1 | E1]; apply Z.leb_gt in E1; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c + 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 c) (Z.leb c 90)) eqn:E2.
           ++ reflexivity.
           ++ exfalso. apply andb_false_iff in E2 as [E2 | E2]; apply Z.leb_gt in E2; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c + 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 c) (Z.leb c 90)) eqn:E2.
           ++ reflexivity.
           ++ exfalso. apply andb_false_iff in E2 as [E2 | E2]; apply Z.leb_gt in E2; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof.
  pre_process.
  remember (Znth i (l ++ 0 :: nil) 0) as c eqn:Hc.
  assert (Hcl : c = Znth i l 0).
  { rewrite <- Hc. rewrite app_Znth1 by lia. reflexivity. }
  Exists (out_l_2 ++ ((c + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (out_l_2 ++ ((c + 32) + 2) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. simpl. lia.
    + dump_pre_spatial. intros k_2 [Hk1 Hk2].
      destruct (Z_lt_le_dec k_2 i) as [Hki | Hki].
      * rewrite app_Znth1 by assumption.
        apply H22. lia.
      * assert (Hki : k_2 = i) by lia. subst k_2.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
        simpl. rewrite <- Hcl.
        unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 c) (Z.leb c 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 c) (Z.leb c 90)) eqn:E2.
           ++ reflexivity.
           ++ exfalso. apply andb_false_iff in E2 as [E2 | E2]; apply Z.leb_gt in E2; lia.
Qed.

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty out (len + 1)).
    rewrite sepcon_emp_equiv.
    cancel (CharArray.full out (len + 1) (out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k [Hk1 Hk2].
      rewrite H22.  (* from invariant: Znth k out_l_2 0 = encode_char (Znth k l 0) *)
      unfold problem_93_pre, is_upper, is_lower, is_space in *.
      assert (Hc : is_upper (Znth k l 0) \/ is_lower (Znth k l 0) \/ is_space (Znth k l 0)).
      { apply (H18 k). lia. }
      destruct Hc as [Hu | [Hl | Hs]].
      * unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 (Znth k l 0)) (Z.leb (Znth k l 0) 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 (Znth k l 0)) (Z.leb (Znth k l 0) 90)) eqn:E2.
           ++ destruct (is_vowel (Znth k l 0 + 32)) eqn:Ev; lia.
           ++ exfalso. apply andb_false_iff in E2 as [E2 | E2]; apply Z.leb_gt in E2; lia.
      * unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 (Znth k l 0)) (Z.leb (Znth k l 0) 122)) eqn:E1.
        -- destruct (is_vowel (Znth k l 0 - 32)) eqn:Ev; lia.
        -- exfalso. apply andb_false_iff in E1 as [E1 | E1]; apply Z.leb_gt in E1; lia.
      * unfold encode_char, swap_case, is_vowel.
        destruct (andb (Z.leb 97 (Znth k l 0)) (Z.leb (Znth k l 0) 122)) eqn:E1.
        -- exfalso. apply andb_true_iff in E1 as [E1 E2].
           apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
        -- destruct (andb (Z.leb 65 (Znth k l 0)) (Z.leb (Znth k l 0) 90)) eqn:E2.
           ++ exfalso. apply andb_true_iff in E2 as [E2 E3].
              apply Z.leb_le in E2. apply Z.leb_le in E3. lia.
           ++ destruct (Z.eqb 32 65) eqn:E3; [discriminate |].
              destruct (Z.eqb 32 69) eqn:E4; [discriminate |].
              destruct (Z.eqb 32 73) eqn:E5; [discriminate |].
              destruct (Z.eqb 32 79) eqn:E6; [discriminate |].
              destruct (Z.eqb 32 85) eqn:E7; [discriminate |].
              destruct (Z.eqb 32 97) eqn:E8; [discriminate |].
              destruct (Z.eqb 32 101) eqn:E9; [discriminate |].
              destruct (Z.eqb 32 105) eqn:E10; [discriminate |].
              destruct (Z.eqb 32 111) eqn:E11; [discriminate |].
              destruct (Z.eqb 32 117) eqn:E12; [discriminate |].
              lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_93_spec.
      split.
      * assumption.
      * intros j Hj.
        apply H22. lia.
Qed.
