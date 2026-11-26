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
From SimpleC.EE.CAV.verify_20260622_20564712754_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hna_le_nb : na <= nb) by lia.
  Right.
  Exists nil.
  split_pure_spatial.
  { rewrite H7, H4.
    sep_apply CharArray.undef_full_to_undef_seg.
    cancel (CharArray.undef_seg retval 0 (na + 1)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (&("n2") # Int |-> nb).
    cancel (&("n1") # Int |-> na).
    cancel (&("n") # Int |-> na).
    unfold CharArray.full, store_array; simpl; entailer!.
  }
  { split_pures.
    + dump_pre_spatial. exact Hna_le_nb.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. intros k Hk. exfalso. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H17.
  }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hnb_lt_na : nb < na \/ nb = na) by lia.
  destruct Hnb_lt_na as [Hlt | Heq].
  - (* nb < na *)
    rewrite H4, H7.
    Left.
    Exists nil.
    split_pure_spatial.
    { sep_apply CharArray.undef_full_to_undef_seg.
      cancel (CharArray.undef_seg retval 0 (nb + 1)).
      cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
      cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
      cancel (&("n2") # Int |-> nb).
      cancel (&("n1") # Int |-> na).
      cancel (&("n") # Int |-> nb).
      unfold CharArray.full, store_array; simpl; entailer!.
    }
    { split_pures.
      + dump_pre_spatial. exact Hlt.
      + dump_pre_spatial. lia.
      + dump_pre_spatial. exact H12.
      + dump_pre_spatial. reflexivity.
      + dump_pre_spatial. intros k Hk. exfalso. lia.
      + dump_pre_spatial. exact H8.
      + dump_pre_spatial. exact H17.
    }
  - (* nb = na *)
    rewrite Heq, H4, H7.
    Right.
    Exists nil.
    split_pure_spatial.
    { sep_apply CharArray.undef_full_to_undef_seg.
      cancel (CharArray.undef_seg retval 0 (na + 1)).
      cancel (CharArray.full b_pre (na + 1) (l2 ++ 0 :: nil)).
      cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
      cancel (&("n2") # Int |-> na).
      cancel (&("n1") # Int |-> na).
      cancel (&("n") # Int |-> na).
      unfold CharArray.full, store_array; simpl; entailer!.
    }
    { split_pures.
      + dump_pre_spatial. lia.
      + dump_pre_spatial. lia.
      + dump_pre_spatial. exact H10.
      + dump_pre_spatial. reflexivity.
      + dump_pre_spatial. intros k Hk. exfalso. lia.
      + dump_pre_spatial. exact H8.
      + dump_pre_spatial. exact H17.
    }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hnb_lt_na : nb < na) by lia.
  Left.
  Exists (out_prefix_2 ++ 48 :: nil).
  split_pure_spatial.
  { cancel (CharArray.full output (i + 1) (out_prefix_2 ++ 48 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (nb + 1)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (&("n") # Int |-> nb).
    entailer!.
  }
  { split_pures.
    + dump_pre_spatial. exact Hnb_lt_na.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite app_length; simpl; lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk_i : 0 <= k < i \/ k = i) by lia.
      destruct Hk_i as [Hk_lt | Hk_eq].
      * destruct (H7 k Hk_lt) as [[Heq Hchar] | [Hneq Hchar]].
        { left. split; [exact Heq |]. rewrite Znth_app1 by lia. exact Hchar. }
        { right. split; [exact Hneq |]. rewrite Znth_app1 by lia. exact Hchar. }
      * subst k.
        rewrite Znth_app2 by lia.
        replace (Zlength out_prefix_2) with i by lia.
        assert (i - i = 0) by lia.
        rewrite H; simpl.
        right. split; [| reflexivity].
        rewrite Znth_app1 in H by lia.
        rewrite Znth_app1 in H by lia.
        exact H.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
  }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hna_le_nb : na <= nb) by lia.
  Right.
  Exists (out_prefix_2 ++ 48 :: nil).
  split_pure_spatial.
  { cancel (CharArray.full output (i + 1) (out_prefix_2 ++ 48 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (na + 1)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (&("n") # Int |-> na).
    entailer!.
  }
  { split_pures.
    + dump_pre_spatial. exact Hna_le_nb.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite app_length; simpl; lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk_i : 0 <= k < i \/ k = i) by lia.
      destruct Hk_i as [Hk_lt | Hk_eq].
      * destruct (H7 k Hk_lt) as [[Heq Hchar] | [Hneq Hchar]].
        { left. split; [exact Heq |]. rewrite Znth_app1 by lia. exact Hchar. }
        { right. split; [exact Hneq |]. rewrite Znth_app1 by lia. exact Hchar. }
      * subst k.
        rewrite Znth_app2 by lia.
        replace (Zlength out_prefix_2) with i by lia.
        assert (i - i = 0) by lia.
        rewrite H; simpl.
        right. split; [| reflexivity].
        rewrite Znth_app1 in H by lia.
        rewrite Znth_app1 in H by lia.
        exact H.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
  }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof.
  pre_process.
  assert (Hnb_lt_na : nb < na) by lia.
  Left.
  Exists (out_prefix_2 ++ 49 :: nil).
  split_pure_spatial.
  { cancel (CharArray.full output (i + 1) (out_prefix_2 ++ 49 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (nb + 1)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (&("n") # Int |-> nb).
    entailer!.
  }
  { split_pures.
    + dump_pre_spatial. exact Hnb_lt_na.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite app_length; simpl; lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk_i : 0 <= k < i \/ k = i) by lia.
      destruct Hk_i as [Hk_lt | Hk_eq].
      * destruct (H7 k Hk_lt) as [[Heq Hchar] | [Hneq Hchar]].
        { left. split; [exact Heq |]. rewrite Znth_app1 by lia. exact Hchar. }
        { right. split; [exact Hneq |]. rewrite Znth_app1 by lia. exact Hchar. }
      * subst k.
        rewrite Znth_app2 by lia.
        replace (Zlength out_prefix_2) with i by lia.
        assert (i - i = 0) by lia.
        rewrite H; simpl.
        left. split; [reflexivity |].
        rewrite Znth_app1 in H by lia.
        rewrite Znth_app1 in H by lia.
        exact H.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
  }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof.
  pre_process.
  assert (Hna_le_nb : na <= nb) by lia.
  Right.
  Exists (out_prefix_2 ++ 49 :: nil).
  split_pure_spatial.
  { cancel (CharArray.full output (i + 1) (out_prefix_2 ++ 49 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (na + 1)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (&("n") # Int |-> na).
    entailer!.
  }
  { split_pures.
    + dump_pre_spatial. exact Hna_le_nb.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite app_length; simpl; lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hk_i : 0 <= k < i \/ k = i) by lia.
      destruct Hk_i as [Hk_lt | Hk_eq].
      * destruct (H7 k Hk_lt) as [[Heq Hchar] | [Hneq Hchar]].
        { left. split; [exact Heq |]. rewrite Znth_app1 by lia. exact Hchar. }
        { right. split; [exact Hneq |]. rewrite Znth_app1 by lia. exact Hchar. }
      * subst k.
        rewrite Znth_app2 by lia.
        replace (Zlength out_prefix_2) with i by lia.
        assert (i - i = 0) by lia.
        rewrite H; simpl.
        left. split; [reflexivity |].
        rewrite Znth_app1 in H by lia.
        rewrite Znth_app1 in H by lia.
        exact H.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
  }
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq_na : i = na) by lia.
  subst i.
  assert (Hna_le_nb : na <= nb) by lia.
  Right.
  Exists out_prefix.
  Exists na.
  split_pure_spatial.
  { cancel (CharArray.full output (na + 1) (out_prefix ++ 0 :: nil)).
    rewrite (CharArray.undef_seg_empty output (na + 1)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    entailer!.
  }
  { split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact Hna_le_nb.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H7.
  }
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  assert (Hi_eq_nb : i = nb) by lia.
  subst i.
  assert (Hnb_lt_na : nb < na) by lia.
  Left.
  Exists out_prefix.
  Exists nb.
  split_pure_spatial.
  { cancel (CharArray.full output (nb + 1) (out_prefix ++ 0 :: nil)).
    rewrite (CharArray.undef_seg_empty output (nb + 1)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    entailer!.
  }
  { split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact Hnb_lt_na.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H7.
  }
Qed.
