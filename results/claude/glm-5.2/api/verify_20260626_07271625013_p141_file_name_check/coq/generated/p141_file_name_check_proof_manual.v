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
From SimpleC.EE.CAV.verify_20260626_07271625013_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p141_file_name_check.
Local Open Scope sac.

Lemma proof_of_p141_file_name_check_safety_wit_141 : p141_file_name_check_safety_wit_141.
Proof.
  pre_process.
  assert (Hge : forall (f : Z -> bool) (l0 : list Z), 0 <= count_by_zb f l0).
  { intros f l0. induction l0 as [|x xs IH]. simpl. lia. simpl. destruct (f x); lia. }
  assert (Hle : forall (f : Z -> bool) (l0 : list Z), count_by_zb f l0 <= Z.of_nat (length l0)).
  { intros f l0. induction l0 as [|x xs IH].
    - cbn [count_by_zb length]. lia.
    - cbn [count_by_zb length]. rewrite Nat2Z.inj_succ. destruct (f x); cbn [count_by_zb]; lia. }
  assert (Hsublen : Z.of_nat (length (sublist 0 i l)) = i).
  { rewrite sublist_length by lia. rewrite Z.sub_0_r. rewrite Z2Nat.id by lia. lia. }
  split_pures.
  + dump_pre_spatial.
    rewrite H14. unfold digit_count_upto.
    pose proof (Hle is_digit_zb (sublist 0 i l)) as Hle'.
    rewrite Hsublen in Hle'. lia.
  + dump_pre_spatial.
    rewrite H14. unfold digit_count_upto.
    pose proof (Hge is_digit_zb (sublist 0 i l)). lia.
Qed.
Lemma proof_of_p141_file_name_check_safety_wit_148 : p141_file_name_check_safety_wit_148.
Proof.
  pre_process.
  assert (Hge : forall (f : Z -> bool) (l0 : list Z), 0 <= count_by_zb f l0).
  { intros f l0. induction l0 as [|x xs IH]. simpl. lia. simpl. destruct (f x); lia. }
  assert (Hle : forall (f : Z -> bool) (l0 : list Z), count_by_zb f l0 <= Z.of_nat (length l0)).
  { intros f l0. induction l0 as [|x xs IH].
    - cbn [count_by_zb length]. lia.
    - cbn [count_by_zb length]. rewrite Nat2Z.inj_succ. destruct (f x); cbn [count_by_zb]; lia. }
  assert (Hsublen : Z.of_nat (length (sublist 0 i l)) = i).
  { rewrite sublist_length by lia. rewrite Z.sub_0_r. rewrite Z2Nat.id by lia. lia. }
  split_pures.
  + dump_pre_spatial.
    rewrite H15. unfold dot_count_upto.
    pose proof (Hle is_dot_zb (sublist 0 i l)) as Hle'.
    rewrite Hsublen in Hle'. lia.
  + dump_pre_spatial.
    rewrite H15. unfold dot_count_upto.
    pose proof (Hge is_dot_zb (sublist 0 i l)). lia.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
    match goal with H : retval = len |- _ => rewrite H end.
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (unfold digit_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity);
     try (unfold dot_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity)).
    (* is_alpha *)
    assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0).
    { apply app_Znth1. lia. }
    unfold is_alpha. left. rewrite <- Happ0. lia.
    (* suffix_ok *)
    assert (Hret : retval = len) by assumption.
    assert (Hzlen : Zlength l = len) by assumption.
    assert (Hc0 : Znth (retval - 4) (app l (cons 0 nil)) 0 = 46) by assumption.
    assert (Hc1 : Znth (retval - 3) (app l (cons 0 nil)) 0 = 100) by assumption.
    assert (Hc2 : Znth (retval - 2) (app l (cons 0 nil)) 0 = 108) by assumption.
    assert (Hc3 : Znth (retval - 1) (app l (cons 0 nil)) 0 = 108) by assumption.
    rewrite Hret in *.
    assert (Happk : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0).
    { intros k Hk. apply app_Znth1. lia. }
    unfold suffix_ok. right. right. unfold suffix_dll. repeat split.
    * assert (Hk : 0 <= len - 4 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 4) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc0.
    * assert (Hk : 0 <= len - 3 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 3) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc1.
    * assert (Hk : 0 <= len - 2 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 2) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc2.
    * assert (Hk : 0 <= len - 1 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 1) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc3.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
    match goal with H : retval = len |- _ => rewrite H end.
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (unfold digit_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity);
     try (unfold dot_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity)).
    (* is_alpha *)
    assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0).
    { apply app_Znth1. lia. }
    unfold is_alpha. right. rewrite <- Happ0. lia.
    (* suffix_ok *)
    assert (Hret : retval = len) by assumption.
    assert (Hzlen : Zlength l = len) by assumption.
    assert (Hc0 : Znth (retval - 4) (app l (cons 0 nil)) 0 = 46) by assumption.
    assert (Hc1 : Znth (retval - 3) (app l (cons 0 nil)) 0 = 100) by assumption.
    assert (Hc2 : Znth (retval - 2) (app l (cons 0 nil)) 0 = 108) by assumption.
    assert (Hc3 : Znth (retval - 1) (app l (cons 0 nil)) 0 = 108) by assumption.
    rewrite Hret in *.
    assert (Happk : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0).
    { intros k Hk. apply app_Znth1. lia. }
    unfold suffix_ok. right. right. unfold suffix_dll. repeat split.
    * assert (Hk : 0 <= len - 4 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 4) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc0.
    * assert (Hk : 0 <= len - 3 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 3) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc1.
    * assert (Hk : 0 <= len - 2 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 2) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc2.
    * assert (Hk : 0 <= len - 1 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 1) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc3.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
    match goal with H : retval = len |- _ => rewrite H end.
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (unfold digit_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity);
     try (unfold dot_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity)).
    (* is_alpha *)
    assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0).
    { apply app_Znth1. lia. }
    unfold is_alpha. left. rewrite <- Happ0. lia.
    (* suffix_ok *)
    assert (Hret : retval = len) by assumption.
    assert (Hzlen : Zlength l = len) by assumption.
    assert (Hc0 : Znth (retval - 4) (app l (cons 0 nil)) 0 = 46) by assumption.
    assert (Hc1 : Znth (retval - 3) (app l (cons 0 nil)) 0 = 116) by assumption.
    assert (Hc2 : Znth (retval - 2) (app l (cons 0 nil)) 0 = 120) by assumption.
    assert (Hc3 : Znth (retval - 1) (app l (cons 0 nil)) 0 = 116) by assumption.
    rewrite Hret in *.
    assert (Happk : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0).
    { intros k Hk. apply app_Znth1. lia. }
    unfold suffix_ok. left. unfold suffix_txt. repeat split.
    * assert (Hk : 0 <= len - 4 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 4) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc0.
    * assert (Hk : 0 <= len - 3 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 3) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc1.
    * assert (Hk : 0 <= len - 2 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 2) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc2.
    * assert (Hk : 0 <= len - 1 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 1) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc3.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
    match goal with H : retval = len |- _ => rewrite H end.
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (unfold digit_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity);
     try (unfold dot_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity)).
    (* is_alpha *)
    assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0).
    { apply app_Znth1. lia. }
    unfold is_alpha. right. rewrite <- Happ0. lia.
    (* suffix_ok *)
    assert (Hret : retval = len) by assumption.
    assert (Hzlen : Zlength l = len) by assumption.
    assert (Hc0 : Znth (retval - 4) (app l (cons 0 nil)) 0 = 46) by assumption.
    assert (Hc1 : Znth (retval - 3) (app l (cons 0 nil)) 0 = 116) by assumption.
    assert (Hc2 : Znth (retval - 2) (app l (cons 0 nil)) 0 = 120) by assumption.
    assert (Hc3 : Znth (retval - 1) (app l (cons 0 nil)) 0 = 116) by assumption.
    rewrite Hret in *.
    assert (Happk : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0).
    { intros k Hk. apply app_Znth1. lia. }
    unfold suffix_ok. left. unfold suffix_txt. repeat split.
    * assert (Hk : 0 <= len - 4 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 4) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc0.
    * assert (Hk : 0 <= len - 3 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 3) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc1.
    * assert (Hk : 0 <= len - 2 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 2) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc2.
    * assert (Hk : 0 <= len - 1 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 1) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc3.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
    match goal with H : retval = len |- _ => rewrite H end.
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (unfold digit_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity);
     try (unfold dot_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity)).
    (* is_alpha *)
    assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0).
    { apply app_Znth1. lia. }
    unfold is_alpha. left. rewrite <- Happ0. lia.
    (* suffix_ok *)
    assert (Hret : retval = len) by assumption.
    assert (Hzlen : Zlength l = len) by assumption.
    assert (Hc0 : Znth (retval - 4) (app l (cons 0 nil)) 0 = 46) by assumption.
    assert (Hc1 : Znth (retval - 3) (app l (cons 0 nil)) 0 = 101) by assumption.
    assert (Hc2 : Znth (retval - 2) (app l (cons 0 nil)) 0 = 120) by assumption.
    assert (Hc3 : Znth (retval - 1) (app l (cons 0 nil)) 0 = 101) by assumption.
    rewrite Hret in *.
    assert (Happk : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0).
    { intros k Hk. apply app_Znth1. lia. }
    unfold suffix_ok. right. left. unfold suffix_exe. repeat split.
    * assert (Hk : 0 <= len - 4 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 4) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc0.
    * assert (Hk : 0 <= len - 3 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 3) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc1.
    * assert (Hk : 0 <= len - 2 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 2) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc2.
    * assert (Hk : 0 <= len - 1 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 1) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc3.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
    match goal with H : retval = len |- _ => rewrite H end.
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (unfold digit_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity);
     try (unfold dot_count_upto; rewrite Zsublist_nil by lia; simpl; reflexivity)).
    (* is_alpha *)
    assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0).
    { apply app_Znth1. lia. }
    unfold is_alpha. right. rewrite <- Happ0. lia.
    (* suffix_ok *)
    assert (Hret : retval = len) by assumption.
    assert (Hzlen : Zlength l = len) by assumption.
    assert (Hc0 : Znth (retval - 4) (app l (cons 0 nil)) 0 = 46) by assumption.
    assert (Hc1 : Znth (retval - 3) (app l (cons 0 nil)) 0 = 101) by assumption.
    assert (Hc2 : Znth (retval - 2) (app l (cons 0 nil)) 0 = 120) by assumption.
    assert (Hc3 : Znth (retval - 1) (app l (cons 0 nil)) 0 = 101) by assumption.
    rewrite Hret in *.
    assert (Happk : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0).
    { intros k Hk. apply app_Znth1. lia. }
    unfold suffix_ok. right. left. unfold suffix_exe. repeat split.
    * assert (Hk : 0 <= len - 4 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 4) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc0.
    * assert (Hk : 0 <= len - 3 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 3) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc1.
    * assert (Hk : 0 <= len - 2 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 2) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc2.
    * assert (Hk : 0 <= len - 1 < Zlength l) by (rewrite Hzlen; lia).
      pose proof (Happk (len - 1) Hk) as Heq. rewrite Hzlen. rewrite <- Heq. exact Hc3.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hge : forall (f : Z -> bool) (l0 : list Z), 0 <= count_by_zb f l0).
  { intros f l0. induction l0 as [|x xs IH]. simpl. lia. simpl. destruct (f x); lia. }
  assert (Hle : forall (f : Z -> bool) (l0 : list Z), count_by_zb f l0 <= Z.of_nat (length l0)).
  { intros f l0. induction l0 as [|x xs IH].
    - cbn [count_by_zb length]. lia.
    - cbn [count_by_zb length]. rewrite Nat2Z.inj_succ. destruct (f x); cbn [count_by_zb]; lia. }
  assert (Hsublen : Z.of_nat (length (sublist 0 i l)) = i).
  { rewrite sublist_length by lia. rewrite Z.sub_0_r. rewrite Z2Nat.id by lia. lia. }
  assert (Hcb_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
  { intros f l1. induction l1 as [|x xs IH]; intros l2. simpl. reflexivity. simpl. rewrite IH. lia. }
  assert (Hsub_split : sublist 0 (i + 1) l = sublist 0 i l ++ sublist i (i + 1) l).
  { apply sublist_split; lia. }
  assert (Hsub_single : sublist i (i + 1) l = (Znth i l 0 :: nil)).
  { apply sublist_single; lia. }
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. lia. }
  assert (Hdigit_zb : is_digit_zb (Znth i l 0) = false).
  { assert (Hx : Znth i l 0 < 48) by (rewrite <- Happ; lia).
    unfold is_digit_zb. assert (Hd1 : (48 <=? Znth i l 0)%Z = false) by (apply Z.leb_gt; exact Hx).
    rewrite Hd1. reflexivity. }
  assert (Hdot_zb : is_dot_zb (Znth i l 0) = true).
  { assert (Hx : Znth i l 0 = 46) by (rewrite <- Happ; lia).
    unfold is_dot_zb. rewrite Hx. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (match goal with H : is_alpha (Znth 0 l 0) |- _ => exact H end);
     try (match goal with H : suffix_ok l |- _ => exact H end)).
    (* digit_count_upto *)
    match goal with H : numdigit = digit_count_upto i l |- _ => rewrite H end.
    unfold digit_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdigit_zb. lia.
    (* dot_count_upto *)
    match goal with H : numdot = dot_count_upto i l |- _ => rewrite H end.
    unfold dot_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdot_zb. lia.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hge : forall (f : Z -> bool) (l0 : list Z), 0 <= count_by_zb f l0).
  { intros f l0. induction l0 as [|x xs IH]. simpl. lia. simpl. destruct (f x); lia. }
  assert (Hle : forall (f : Z -> bool) (l0 : list Z), count_by_zb f l0 <= Z.of_nat (length l0)).
  { intros f l0. induction l0 as [|x xs IH].
    - cbn [count_by_zb length]. lia.
    - cbn [count_by_zb length]. rewrite Nat2Z.inj_succ. destruct (f x); cbn [count_by_zb]; lia. }
  assert (Hsublen : Z.of_nat (length (sublist 0 i l)) = i).
  { rewrite sublist_length by lia. rewrite Z.sub_0_r. rewrite Z2Nat.id by lia. lia. }
  assert (Hcb_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
  { intros f l1. induction l1 as [|x xs IH]; intros l2. simpl. reflexivity. simpl. rewrite IH. lia. }
  assert (Hsub_split : sublist 0 (i + 1) l = sublist 0 i l ++ sublist i (i + 1) l).
  { apply sublist_split; lia. }
  assert (Hsub_single : sublist i (i + 1) l = (Znth i l 0 :: nil)).
  { apply sublist_single; lia. }
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. lia. }
  assert (Hdigit_zb : is_digit_zb (Znth i l 0) = false).
  { assert (Hx57 : 57 < Znth i l 0) by (rewrite <- Happ; lia).
    unfold is_digit_zb.
    assert (Hd1 : (48 <=? Znth i l 0)%Z = true) by (apply Z.leb_le; rewrite <- Happ; lia).
    assert (Hd2 : (Znth i l 0 <=? 57)%Z = false) by (apply Z.leb_gt; exact Hx57).
    rewrite Hd1, Hd2. reflexivity. }
  assert (Hdot_zb : is_dot_zb (Znth i l 0) = false).
  { assert (Hx : Znth i l 0 <> 46) by (rewrite <- Happ; intro Hc; match goal with H : Znth i (l ++ 0 :: nil) 0 <> 46 |- _ => apply H; exact Hc end).
    unfold is_dot_zb. destruct (Z.eqb (Znth i l 0) 46) eqn:E.
    + apply Z.eqb_eq in E. exfalso. apply Hx. exact E.
    + reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (match goal with H : is_alpha (Znth 0 l 0) |- _ => exact H end);
     try (match goal with H : suffix_ok l |- _ => exact H end)).
    (* digit_count_upto *)
    match goal with H : numdigit = digit_count_upto i l |- _ => rewrite H end.
    unfold digit_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdigit_zb. lia.
    (* dot_count_upto *)
    match goal with H : numdot = dot_count_upto i l |- _ => rewrite H end.
    unfold dot_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdot_zb. lia.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hge : forall (f : Z -> bool) (l0 : list Z), 0 <= count_by_zb f l0).
  { intros f l0. induction l0 as [|x xs IH]. simpl. lia. simpl. destruct (f x); lia. }
  assert (Hle : forall (f : Z -> bool) (l0 : list Z), count_by_zb f l0 <= Z.of_nat (length l0)).
  { intros f l0. induction l0 as [|x xs IH].
    - cbn [count_by_zb length]. lia.
    - cbn [count_by_zb length]. rewrite Nat2Z.inj_succ. destruct (f x); cbn [count_by_zb]; lia. }
  assert (Hsublen : Z.of_nat (length (sublist 0 i l)) = i).
  { rewrite sublist_length by lia. rewrite Z.sub_0_r. rewrite Z2Nat.id by lia. lia. }
  assert (Hcb_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
  { intros f l1. induction l1 as [|x xs IH]; intros l2. simpl. reflexivity. simpl. rewrite IH. lia. }
  assert (Hsub_split : sublist 0 (i + 1) l = sublist 0 i l ++ sublist i (i + 1) l).
  { apply sublist_split; lia. }
  assert (Hsub_single : sublist i (i + 1) l = (Znth i l 0 :: nil)).
  { apply sublist_single; lia. }
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. lia. }
  assert (Hdigit_zb : is_digit_zb (Znth i l 0) = false).
  { assert (Hx : Znth i l 0 < 48) by (rewrite <- Happ; lia).
    unfold is_digit_zb. assert (Hd1 : (48 <=? Znth i l 0)%Z = false) by (apply Z.leb_gt; exact Hx).
    rewrite Hd1. reflexivity. }
  assert (Hdot_zb : is_dot_zb (Znth i l 0) = false).
  { assert (Hx : Znth i l 0 <> 46) by (rewrite <- Happ; intro Hc; match goal with H : Znth i (l ++ 0 :: nil) 0 <> 46 |- _ => apply H; exact Hc end).
    unfold is_dot_zb. destruct (Z.eqb (Znth i l 0) 46) eqn:E.
    + apply Z.eqb_eq in E. exfalso. apply Hx. exact E.
    + reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (match goal with H : is_alpha (Znth 0 l 0) |- _ => exact H end);
     try (match goal with H : suffix_ok l |- _ => exact H end)).
    (* digit_count_upto *)
    match goal with H : numdigit = digit_count_upto i l |- _ => rewrite H end.
    unfold digit_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdigit_zb. lia.
    (* dot_count_upto *)
    match goal with H : numdot = dot_count_upto i l |- _ => rewrite H end.
    unfold dot_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdot_zb. lia.
Qed.
Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hge : forall (f : Z -> bool) (l0 : list Z), 0 <= count_by_zb f l0).
  { intros f l0. induction l0 as [|x xs IH]. simpl. lia. simpl. destruct (f x); lia. }
  assert (Hle : forall (f : Z -> bool) (l0 : list Z), count_by_zb f l0 <= Z.of_nat (length l0)).
  { intros f l0. induction l0 as [|x xs IH].
    - cbn [count_by_zb length]. lia.
    - cbn [count_by_zb length]. rewrite Nat2Z.inj_succ. destruct (f x); cbn [count_by_zb]; lia. }
  assert (Hsublen : Z.of_nat (length (sublist 0 i l)) = i).
  { rewrite sublist_length by lia. rewrite Z.sub_0_r. rewrite Z2Nat.id by lia. lia. }
  assert (Hcb_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
  { intros f l1. induction l1 as [|x xs IH]; intros l2. simpl. reflexivity. simpl. rewrite IH. lia. }
  assert (Hsub_split : sublist 0 (i + 1) l = sublist 0 i l ++ sublist i (i + 1) l).
  { apply sublist_split; lia. }
  assert (Hsub_single : sublist i (i + 1) l = (Znth i l 0 :: nil)).
  { apply sublist_single; lia. }
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. lia. }
  assert (Hdigit_zb : is_digit_zb (Znth i l 0) = true).
  { assert (Hd48 : 48 <= Znth i l 0) by (rewrite <- Happ; lia).
    assert (Hd57 : Znth i l 0 <= 57) by (rewrite <- Happ; lia).
    unfold is_digit_zb. 
    assert (Hd1 : (48 <=? Znth i l 0)%Z = true) by (apply Z.leb_le; exact Hd48).
    assert (Hd2 : (Znth i l 0 <=? 57)%Z = true) by (apply Z.leb_le; exact Hd57).
    rewrite Hd1, Hd2. reflexivity. }
  assert (Hdot_zb : is_dot_zb (Znth i l 0) = false).
  { assert (Hx : Znth i l 0 <> 46) by (rewrite <- Happ; intro Hc; match goal with H : Znth i (l ++ 0 :: nil) 0 <> 46 |- _ => apply H; exact Hc end).
    unfold is_dot_zb. destruct (Z.eqb (Znth i l 0) 46) eqn:E.
    + apply Z.eqb_eq in E. exfalso. apply Hx. exact E.
    + reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try lia; try reflexivity; try assumption;
     try (match goal with H : ascii_range l |- _ => exact H end);
     try (match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact H end);
     try (match goal with H : is_alpha (Znth 0 l 0) |- _ => exact H end);
     try (match goal with H : suffix_ok l |- _ => exact H end)).
    (* digit_count_upto *)
    match goal with H : numdigit = digit_count_upto i l |- _ => rewrite H end.
    unfold digit_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdigit_zb. lia.
    (* dot_count_upto *)
    match goal with H : numdot = dot_count_upto i l |- _ => rewrite H end.
    unfold dot_count_upto. rewrite Hsub_split, Hsub_single, Hcb_app. simpl.
    rewrite Hdot_zb. lia.
Qed.
Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (Hsub_self : sublist 0 (Zlength l) l = l) by (apply sublist_self; reflexivity).
  assert (Hdig : digit_count_upto (Zlength l) l <= 3).
  { assert (Hnd : numdigit = digit_count_upto i l) by assumption.
    assert (Hle3 : numdigit <= 3) by lia.
    assert (Hzl : Zlength l = len) by assumption.
    unfold digit_count_upto. rewrite Hsub_self.
    unfold digit_count_upto in Hnd.
    assert (Hsi : sublist 0 i l = l) by (apply sublist_self; lia).
    rewrite Hsi in Hnd. rewrite <- Hnd. exact Hle3. }
  assert (Hdt : dot_count_upto (Zlength l) l = 1).
  { assert (Hnd : numdot = dot_count_upto i l) by assumption.
    assert (Heq1 : numdot = 1) by lia.
    assert (Hzl : Zlength l = len) by assumption.
    unfold dot_count_upto. rewrite Hsub_self.
    unfold dot_count_upto in Hnd.
    assert (Hsi : sublist 0 i l = l) by (apply sublist_self; lia).
    rewrite Hsi in Hnd. rewrite <- Hnd. exact Heq1. }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. left. split.
    + unfold file_name_checks.
      assert (Hzl : Zlength l = len) by assumption.
      assert (Hlen5 : 5 <= len) by assumption.
      assert (Ha : is_alpha (Znth 0 l 0)) by assumption.
      assert (Hs : suffix_ok l) by assumption.
      repeat split.
      * rewrite Hzl. exact Hlen5.
      * exact Ha.
      * exact Hs.
      * exact Hdig.
      * exact Hdt.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (Hsub_self : sublist 0 (Zlength l) l = l) by (apply sublist_self; reflexivity).
  assert (Hdt : dot_count_upto (Zlength l) l <> 1).
  { assert (Hnd : numdot = dot_count_upto i l) by assumption.
    assert (Hne1 : numdot <> 1) by lia.
    assert (Hzl : Zlength l = len) by assumption.
    unfold dot_count_upto. rewrite Hsub_self.
    unfold dot_count_upto in Hnd.
    assert (Hsi : sublist 0 i l = l) by (apply sublist_self; lia).
    rewrite Hsi in Hnd. rewrite <- Hnd. exact Hne1. }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [_ [_ Hdt5]]]].
      exact (Hdt Hdt5).
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (Hsub_self : sublist 0 (Zlength l) l = l) by (apply sublist_self; reflexivity).
  assert (Hdig : 3 < digit_count_upto (Zlength l) l).
  { assert (Hnd : numdigit = digit_count_upto i l) by assumption.
    assert (Hgt3 : 3 < numdigit) by lia.
    assert (Hzl : Zlength l = len) by assumption.
    unfold digit_count_upto. rewrite Hsub_self.
    unfold digit_count_upto in Hnd.
    assert (Hsi : sublist 0 i l = l) by (apply sublist_self; lia).
    rewrite Hsi in Hnd. rewrite <- Hnd. exact Hgt3. }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [_ [Hdig5 _]]]].
      lia.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by assumption.
  assert (Happ4 : Znth (Zlength l - 4) (app l (cons 0 nil)) 0 = Znth (Zlength l - 4) l 0) by (apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [[Hc0 _] | [[Hc0 _] | [Hc0 _]]] ;
      exfalso ; assert (Hne : Znth (retval - 4) (app l (cons 0 nil)) 0 <> 46) by assumption ;
      assert (Hret : retval = len) by lia ;
      rewrite <- Happ4 in Hc0 ; rewrite Hzlen in Hc0 ; rewrite <- Hret in Hc0 ;
      apply Hne ; exact Hc0.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by assumption.
  assert (Happ4 : Znth (Zlength l - 4) (app l (cons 0 nil)) 0 = Znth (Zlength l - 4) l 0) by (apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [[Hc0 _] | [[Hc0 _] | [Hc0 _]]] ;
      exfalso ; assert (Hne : Znth (retval - 4) (app l (cons 0 nil)) 0 <> 46) by assumption ;
      assert (Hret : retval = len) by lia ;
      rewrite <- Happ4 in Hc0 ; rewrite Hzlen in Hc0 ; rewrite <- Hret in Hc0 ;
      apply Hne ; exact Hc0.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Proof.
  pre_process.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Happ : forall k, 0 <= k < Zlength l -> Znth k (app l (cons 0 nil)) 0 = Znth k l 0) by (intros k Hk; apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [_ [Hsok [_ _]]]].
      destruct Hsok as [Htxt | [Hexe | Hdll]].
      -- unfold suffix_txt in Htxt. destruct Htxt as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_exe in Hexe. destruct Hexe as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
      -- unfold suffix_dll in Hdll. destruct Hdll as [Ha [Hb [Hc Hd]]].
         assert (Hret : retval = len) by lia. rewrite Hret in *. rewrite Hzl in Ha, Hb, Hc, Hd.
         assert (Hk4 : 0 <= len - 4 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk3 : 0 <= len - 3 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk2 : 0 <= len - 2 < Zlength l) by (rewrite Hzl; lia).
         assert (Hk1 : 0 <= len - 1 < Zlength l) by (rewrite Hzl; lia).
         pose proof (Happ (len - 4) Hk4) as Heq4. rewrite <- Heq4 in Ha.
         pose proof (Happ (len - 3) Hk3) as Heq3. rewrite <- Heq3 in Hb.
         pose proof (Happ (len - 2) Hk2) as Heq2. rewrite <- Heq2 in Hc.
         pose proof (Happ (len - 1) Hk1) as Heq1. rewrite <- Heq1 in Hd.
         exfalso. lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Proof.
  pre_process.
  assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [Halpha _]].
      unfold is_alpha in Halpha. destruct Halpha as [[Ha1 Ha2] | [Ha1 Ha2]].
      all: rewrite <- Happ0 in Ha1, Ha2; exfalso; lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Proof.
  pre_process.
  assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [Halpha _]].
      unfold is_alpha in Halpha. destruct Halpha as [[Ha1 Ha2] | [Ha1 Ha2]].
      all: rewrite <- Happ0 in Ha1, Ha2; exfalso; lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Proof.
  pre_process.
  assert (Happ0 : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [_ [Halpha _]].
      unfold is_alpha in Halpha. destruct Halpha as [[Ha1 Ha2] | [Ha1 Ha2]].
      all: rewrite <- Happ0 in Ha1, Ha2; exfalso; lia.
    + reflexivity.
Qed.


Lemma proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
    (try assumption; try lia; try reflexivity).
    unfold problem_141_spec. right. split.
    + unfold file_name_checks. intro Hfc. destruct Hfc as [Hfc5 _ _ _ _].
      assert (Hzl : Zlength l = len) by assumption.
      assert (Hlt5 : len < 5) by lia.
      rewrite Hzl in Hfc5. lia.
    + reflexivity.
Qed.

