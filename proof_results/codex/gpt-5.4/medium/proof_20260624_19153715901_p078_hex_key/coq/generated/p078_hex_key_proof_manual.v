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
From SimpleC.EE.CAV.proof_20260624_19153715901_p078_hex_key Require Import p078_hex_key_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p078_hex_key.
Local Open Scope sac.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval. cancel.
  - entailer!.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (Hcount_app : forall xs ys,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. destruct (is_prime_hex x); lia.
    }
    replace (count_prime_hex_upto (i + 1) l) with (count_prime_hex_upto i l + 1).
    2: {
      change (count_prime_hex_list (sublist 0 i l) + 1 =
              count_prime_hex_list (sublist 0 (i + 1) l)).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite Hcount_app.
      assert (HZnth_app : Znth i (l ++ 0 :: nil) 0 = 68).
      {
        match goal with
        | Happ : Znth i (l ++ 0 :: nil) 0 = 68 |- _ => exact Happ
        end.
      }
      assert (HZnth : Znth i l 0 = 68).
      {
        rewrite <- HZnth_app.
        symmetry.
        apply app_Znth1.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
        end.
      }
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite HZnth.
      cbn [is_prime_hex]. reflexivity.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (Hcount_app : forall xs ys,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. destruct (is_prime_hex x); lia.
    }
    replace (count_prime_hex_upto (i + 1) l) with (count_prime_hex_upto i l + 1).
    2: {
      change (count_prime_hex_list (sublist 0 i l) + 1 =
              count_prime_hex_list (sublist 0 (i + 1) l)).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite Hcount_app.
      assert (HZnth_app : Znth i (l ++ 0 :: nil) 0 = 55).
      {
        match goal with
        | Happ : Znth i (l ++ 0 :: nil) 0 = 55 |- _ => exact Happ
        end.
      }
      assert (HZnth : Znth i l 0 = 55).
      {
        rewrite <- HZnth_app.
        symmetry.
        apply app_Znth1.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
        end.
      }
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite HZnth.
      cbn [is_prime_hex]. reflexivity.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (Hcount_app : forall xs ys,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. destruct (is_prime_hex x); lia.
    }
    replace (count_prime_hex_upto (i + 1) l) with (count_prime_hex_upto i l + 1).
    2: {
      change (count_prime_hex_list (sublist 0 i l) + 1 =
              count_prime_hex_list (sublist 0 (i + 1) l)).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite Hcount_app.
      assert (HZnth_app : Znth i (l ++ 0 :: nil) 0 = 51).
      {
        match goal with
        | Happ : Znth i (l ++ 0 :: nil) 0 = 51 |- _ => exact Happ
        end.
      }
      assert (HZnth : Znth i l 0 = 51).
      {
        rewrite <- HZnth_app.
        symmetry.
        apply app_Znth1.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
        end.
      }
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite HZnth.
      cbn [is_prime_hex]. reflexivity.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (Hcount_app : forall xs ys,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. destruct (is_prime_hex x); lia.
    }
    replace (count_prime_hex_upto (i + 1) l) with (count_prime_hex_upto i l + 1).
    2: {
      change (count_prime_hex_list (sublist 0 i l) + 1 =
              count_prime_hex_list (sublist 0 (i + 1) l)).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite Hcount_app.
      assert (HZnth_app : Znth i (l ++ 0 :: nil) 0 = 50).
      {
        match goal with
        | Happ : Znth i (l ++ 0 :: nil) 0 = 50 |- _ => exact Happ
        end.
      }
      assert (HZnth : Znth i l 0 = 50).
      {
        rewrite <- HZnth_app.
        symmetry.
        apply app_Znth1.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
        end.
      }
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite HZnth.
      cbn [is_prime_hex]. reflexivity.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (Hcount_app : forall xs ys,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. destruct (is_prime_hex x); lia.
    }
    replace (count_prime_hex_upto (i + 1) l) with (count_prime_hex_upto i l + 1).
    2: {
      change (count_prime_hex_list (sublist 0 i l) + 1 =
              count_prime_hex_list (sublist 0 (i + 1) l)).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite Hcount_app.
      assert (HZnth_app : Znth i (l ++ 0 :: nil) 0 = 53).
      {
        match goal with
        | Happ : Znth i (l ++ 0 :: nil) 0 = 53 |- _ => exact Happ
        end.
      }
      assert (HZnth : Znth i l 0 = 53).
      {
        rewrite <- HZnth_app.
        symmetry.
        apply app_Znth1.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
        end.
      }
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite HZnth.
      cbn [is_prime_hex]. reflexivity.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (Hcount_app : forall xs ys,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. destruct (is_prime_hex x); lia.
    }
    replace (count_prime_hex_upto (i + 1) l) with (count_prime_hex_upto i l + 1).
    2: {
      change (count_prime_hex_list (sublist 0 i l) + 1 =
              count_prime_hex_list (sublist 0 (i + 1) l)).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite Hcount_app.
      assert (HZnth_app : Znth i (l ++ 0 :: nil) 0 = 66).
      {
        match goal with
        | Happ : Znth i (l ++ 0 :: nil) 0 = 66 |- _ => exact Happ
        end.
      }
      assert (HZnth : Znth i l 0 = 66).
      {
        rewrite <- HZnth_app.
        symmetry.
        apply app_Znth1.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
        end.
      }
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite HZnth.
      cbn [is_prime_hex]. reflexivity.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    assert (Hcount_app : forall xs ys,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
    {
      induction xs as [|x xs IH]; intros ys; simpl.
      - lia.
      - rewrite IH. destruct (is_prime_hex x); lia.
    }
    replace (count_prime_hex_upto (i + 1) l) with (count_prime_hex_upto i l).
    2: {
      change (count_prime_hex_list (sublist 0 i l) =
              count_prime_hex_list (sublist 0 (i + 1) l)).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite Hcount_app.
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      assert (Hi50 : Znth i l 0 <> 50).
      {
        intro Hz.
        match goal with
        | Hneq : Znth i (l ++ 0 :: nil) 0 <> 50 |- _ =>
            apply Hneq
        end.
        rewrite app_Znth1.
        - exact Hz.
        - match goal with
          | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
          end.
      }
      assert (Hi51 : Znth i l 0 <> 51).
      {
        intro Hz.
        match goal with
        | Hneq : Znth i (l ++ 0 :: nil) 0 <> 51 |- _ =>
            apply Hneq
        end.
        rewrite app_Znth1.
        - exact Hz.
        - match goal with
          | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
          end.
      }
      assert (Hi53 : Znth i l 0 <> 53).
      {
        intro Hz.
        match goal with
        | Hneq : Znth i (l ++ 0 :: nil) 0 <> 53 |- _ =>
            apply Hneq
        end.
        rewrite app_Znth1.
        - exact Hz.
        - match goal with
          | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
          end.
      }
      assert (Hi55 : Znth i l 0 <> 55).
      {
        intro Hz.
        match goal with
        | Hneq : Znth i (l ++ 0 :: nil) 0 <> 55 |- _ =>
            apply Hneq
        end.
        rewrite app_Znth1.
        - exact Hz.
        - match goal with
          | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
          end.
      }
      assert (Hi66 : Znth i l 0 <> 66).
      {
        intro Hz.
        match goal with
        | Hneq : Znth i (l ++ 0 :: nil) 0 <> 66 |- _ =>
            apply Hneq
        end.
        rewrite app_Znth1.
        - exact Hz.
        - match goal with
          | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
          end.
      }
      assert (Hi68 : Znth i l 0 <> 68).
      {
        intro Hz.
        match goal with
        | Hneq : Znth i (l ++ 0 :: nil) 0 <> 68 |- _ =>
            apply Hneq
        end.
        rewrite app_Znth1.
        - exact Hz.
        - match goal with
          | Hlen : Zlength l = len |- _ => rewrite Hlen; lia
          end.
      }
      assert (Hprime_false : is_prime_hex (Znth i l 0) = false).
      {
        unfold is_prime_hex.
        destruct (Z.eqb_spec (Znth i l 0) 50); [contradiction Hi50|].
        destruct (Z.eqb_spec (Znth i l 0) 51); [contradiction Hi51|].
        destruct (Z.eqb_spec (Znth i l 0) 53); [contradiction Hi53|].
        destruct (Z.eqb_spec (Znth i l 0) 55); [contradiction Hi55|].
        destruct (Z.eqb_spec (Znth i l 0) 66); [contradiction Hi66|].
        destruct (Z.eqb_spec (Znth i l 0) 68); [contradiction Hi68|].
        reflexivity.
      }
      rewrite Hprime_false.
      lia.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold problem_78_spec.
    match goal with
    | Hout : out = count_prime_hex_upto i l |- _ => rewrite Hout
    end.
    assert (Hi : i = len) by lia.
    subst i.
    unfold count_prime_hex_upto.
    rewrite firstn_all2.
    2: {
      match goal with
      | Hlen : Zlength l = len |- _ => rewrite <- Hlen
      end.
      rewrite Zlength_correct.
      lia.
    }
    reflexivity.
Qed.
