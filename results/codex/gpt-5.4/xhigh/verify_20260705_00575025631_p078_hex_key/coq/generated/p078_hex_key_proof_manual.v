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
From SimpleC.EE.CAV.verify_20260705_00575025631_p078_hex_key Require Import p078_hex_key_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p078_hex_key.
Local Open Scope sac.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&( "n")) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold count_prime_hex_upto, count_prime_hex_list.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  assert (Hcount_app : forall xs ys : list Z,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
  {
    induction xs as [|x xs IH]; intros ys.
    - cbn [count_prime_hex_list]. reflexivity.
    - cbn [app count_prime_hex_list].
      destruct (is_prime_hex x); cbn [count_prime_hex_list]; rewrite IH; lia.
  }
  assert (Hlt_nat : (Z.to_nat i < length l)%nat).
  {
    rewrite Zlength_correct in HlenZ.
    assert (HiZ : i < Z.of_nat (length l)) by lia.
    apply Z2Nat.inj_lt in HiZ; lia.
  }
  repeat match goal with
  | Htmp : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Htmp by (rewrite HlenZ; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : out = count_prime_hex_upto i l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hprefix_len : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { rewrite length_firstn. lia. }
      assert (Hfirstn_succ :
        firstn (S (Z.to_nat i)) l =
        firstn (Z.to_nat i) l ++ cons (nth (Z.to_nat i) l 0) nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l Hlt_nat) at 1.
        replace (S (Z.to_nat i))
          with (length (firstn (Z.to_nat i) l) + 1)%nat
          by (rewrite Hprefix_len; lia).
        rewrite firstn_app_2.
        simpl.
        reflexivity.
      }
      rewrite Hfirstn_succ.
      rewrite Hcount_app.
      cbn [count_prime_hex_list].
      change (nth (Z.to_nat i) l 0) with (Znth i l 0).
      first
        [ match goal with
          | Heq : Znth i l 0 = 68 |- _ => rewrite Heq
          end
        | match goal with
          | Heq : 68 = Znth i l 0 |- _ => rewrite <- Heq
          end ].
      change (if is_prime_hex 68 then 1 else 0) with 1.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  assert (Hcount_app : forall xs ys : list Z,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
  {
    induction xs as [|x xs IH]; intros ys.
    - cbn [count_prime_hex_list]. reflexivity.
    - cbn [app count_prime_hex_list].
      destruct (is_prime_hex x); cbn [count_prime_hex_list]; rewrite IH; lia.
  }
  assert (Hlt_nat : (Z.to_nat i < length l)%nat).
  {
    rewrite Zlength_correct in HlenZ.
    assert (HiZ : i < Z.of_nat (length l)) by lia.
    apply Z2Nat.inj_lt in HiZ; lia.
  }
  repeat match goal with
  | Htmp : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Htmp by (rewrite HlenZ; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : out = count_prime_hex_upto i l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hprefix_len : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { rewrite length_firstn. lia. }
      assert (Hfirstn_succ :
        firstn (S (Z.to_nat i)) l =
        firstn (Z.to_nat i) l ++ cons (nth (Z.to_nat i) l 0) nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l Hlt_nat) at 1.
        replace (S (Z.to_nat i))
          with (length (firstn (Z.to_nat i) l) + 1)%nat
          by (rewrite Hprefix_len; lia).
        rewrite firstn_app_2.
        simpl.
        reflexivity.
      }
      rewrite Hfirstn_succ.
      rewrite Hcount_app.
      cbn [count_prime_hex_list].
      change (nth (Z.to_nat i) l 0) with (Znth i l 0).
      first
        [ match goal with
          | Heq : Znth i l 0 = 55 |- _ => rewrite Heq
          end
        | match goal with
          | Heq : 55 = Znth i l 0 |- _ => rewrite <- Heq
          end ].
      change (if is_prime_hex 55 then 1 else 0) with 1.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  assert (Hcount_app : forall xs ys : list Z,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
  {
    induction xs as [|x xs IH]; intros ys.
    - cbn [count_prime_hex_list]. reflexivity.
    - cbn [app count_prime_hex_list].
      destruct (is_prime_hex x); cbn [count_prime_hex_list]; rewrite IH; lia.
  }
  assert (Hlt_nat : (Z.to_nat i < length l)%nat).
  {
    rewrite Zlength_correct in HlenZ.
    assert (HiZ : i < Z.of_nat (length l)) by lia.
    apply Z2Nat.inj_lt in HiZ; lia.
  }
  repeat match goal with
  | Htmp : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Htmp by (rewrite HlenZ; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : out = count_prime_hex_upto i l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hprefix_len : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { rewrite length_firstn. lia. }
      assert (Hfirstn_succ :
        firstn (S (Z.to_nat i)) l =
        firstn (Z.to_nat i) l ++ cons (nth (Z.to_nat i) l 0) nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l Hlt_nat) at 1.
        replace (S (Z.to_nat i))
          with (length (firstn (Z.to_nat i) l) + 1)%nat
          by (rewrite Hprefix_len; lia).
        rewrite firstn_app_2.
        simpl.
        reflexivity.
      }
      rewrite Hfirstn_succ.
      rewrite Hcount_app.
      cbn [count_prime_hex_list].
      change (nth (Z.to_nat i) l 0) with (Znth i l 0).
      first
        [ match goal with
          | Heq : Znth i l 0 = 51 |- _ => rewrite Heq
          end
        | match goal with
          | Heq : 51 = Znth i l 0 |- _ => rewrite <- Heq
          end ].
      change (if is_prime_hex 51 then 1 else 0) with 1.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  assert (Hcount_app : forall xs ys : list Z,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
  {
    induction xs as [|x xs IH]; intros ys.
    - cbn [count_prime_hex_list]. reflexivity.
    - cbn [app count_prime_hex_list].
      destruct (is_prime_hex x); cbn [count_prime_hex_list]; rewrite IH; lia.
  }
  assert (Hlt_nat : (Z.to_nat i < length l)%nat).
  {
    rewrite Zlength_correct in HlenZ.
    assert (HiZ : i < Z.of_nat (length l)) by lia.
    apply Z2Nat.inj_lt in HiZ; lia.
  }
  repeat match goal with
  | Htmp : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Htmp by (rewrite HlenZ; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : out = count_prime_hex_upto i l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hprefix_len : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { rewrite length_firstn. lia. }
      assert (Hfirstn_succ :
        firstn (S (Z.to_nat i)) l =
        firstn (Z.to_nat i) l ++ cons (nth (Z.to_nat i) l 0) nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l Hlt_nat) at 1.
        replace (S (Z.to_nat i))
          with (length (firstn (Z.to_nat i) l) + 1)%nat
          by (rewrite Hprefix_len; lia).
        rewrite firstn_app_2.
        simpl.
        reflexivity.
      }
      rewrite Hfirstn_succ.
      rewrite Hcount_app.
      cbn [count_prime_hex_list].
      change (nth (Z.to_nat i) l 0) with (Znth i l 0).
      first
        [ match goal with
          | Heq : Znth i l 0 = 50 |- _ => rewrite Heq
          end
        | match goal with
          | Heq : 50 = Znth i l 0 |- _ => rewrite <- Heq
          end ].
      change (if is_prime_hex 50 then 1 else 0) with 1.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  assert (Hcount_app : forall xs ys : list Z,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
  {
    induction xs as [|x xs IH]; intros ys.
    - cbn [count_prime_hex_list]. reflexivity.
    - cbn [app count_prime_hex_list].
      destruct (is_prime_hex x); cbn [count_prime_hex_list]; rewrite IH; lia.
  }
  assert (Hlt_nat : (Z.to_nat i < length l)%nat).
  {
    rewrite Zlength_correct in HlenZ.
    assert (HiZ : i < Z.of_nat (length l)) by lia.
    apply Z2Nat.inj_lt in HiZ; lia.
  }
  repeat match goal with
  | Htmp : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Htmp by (rewrite HlenZ; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : out = count_prime_hex_upto i l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hprefix_len : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { rewrite length_firstn. lia. }
      assert (Hfirstn_succ :
        firstn (S (Z.to_nat i)) l =
        firstn (Z.to_nat i) l ++ cons (nth (Z.to_nat i) l 0) nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l Hlt_nat) at 1.
        replace (S (Z.to_nat i))
          with (length (firstn (Z.to_nat i) l) + 1)%nat
          by (rewrite Hprefix_len; lia).
        rewrite firstn_app_2.
        simpl.
        reflexivity.
      }
      rewrite Hfirstn_succ.
      rewrite Hcount_app.
      cbn [count_prime_hex_list].
      change (nth (Z.to_nat i) l 0) with (Znth i l 0).
      first
        [ match goal with
          | Heq : Znth i l 0 = 53 |- _ => rewrite Heq
          end
        | match goal with
          | Heq : 53 = Znth i l 0 |- _ => rewrite <- Heq
          end ].
      change (if is_prime_hex 53 then 1 else 0) with 1.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  assert (Hcount_app : forall xs ys : list Z,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
  {
    induction xs as [|x xs IH]; intros ys.
    - cbn [count_prime_hex_list]. reflexivity.
    - cbn [app count_prime_hex_list].
      destruct (is_prime_hex x); cbn [count_prime_hex_list]; rewrite IH; lia.
  }
  assert (Hlt_nat : (Z.to_nat i < length l)%nat).
  {
    rewrite Zlength_correct in HlenZ.
    assert (HiZ : i < Z.of_nat (length l)) by lia.
    apply Z2Nat.inj_lt in HiZ; lia.
  }
  repeat match goal with
  | Htmp : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Htmp by (rewrite HlenZ; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : out = count_prime_hex_upto i l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hprefix_len : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { rewrite length_firstn. lia. }
      assert (Hfirstn_succ :
        firstn (S (Z.to_nat i)) l =
        firstn (Z.to_nat i) l ++ cons (nth (Z.to_nat i) l 0) nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l Hlt_nat) at 1.
        replace (S (Z.to_nat i))
          with (length (firstn (Z.to_nat i) l) + 1)%nat
          by (rewrite Hprefix_len; lia).
        rewrite firstn_app_2.
        simpl.
        reflexivity.
      }
      rewrite Hfirstn_succ.
      rewrite Hcount_app.
      cbn [count_prime_hex_list].
      change (nth (Z.to_nat i) l 0) with (Znth i l 0).
      first
        [ match goal with
          | Heq : Znth i l 0 = 66 |- _ => rewrite Heq
          end
        | match goal with
          | Heq : 66 = Znth i l 0 |- _ => rewrite <- Heq
          end ].
      change (if is_prime_hex 66 then 1 else 0) with 1.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  assert (Hcount_app : forall xs ys : list Z,
      count_prime_hex_list (xs ++ ys) =
      count_prime_hex_list xs + count_prime_hex_list ys).
  {
    induction xs as [|x xs IH]; intros ys.
    - cbn [count_prime_hex_list]. reflexivity.
    - cbn [app count_prime_hex_list].
      destruct (is_prime_hex x); cbn [count_prime_hex_list]; rewrite IH; lia.
  }
  assert (Hlt_nat : (Z.to_nat i < length l)%nat).
  {
    rewrite Zlength_correct in HlenZ.
    assert (HiZ : i < Z.of_nat (length l)) by lia.
    apply Z2Nat.inj_lt in HiZ; lia.
  }
  repeat match goal with
  | Htmp : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Htmp by (rewrite HlenZ; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hcount : out = count_prime_hex_upto i l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hprefix_len : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { rewrite length_firstn. lia. }
      assert (Hfirstn_succ :
        firstn (S (Z.to_nat i)) l =
        firstn (Z.to_nat i) l ++ cons (nth (Z.to_nat i) l 0) nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l Hlt_nat) at 1.
        replace (S (Z.to_nat i))
          with (length (firstn (Z.to_nat i) l) + 1)%nat
          by (rewrite Hprefix_len; lia).
        rewrite firstn_app_2.
        simpl.
        reflexivity.
      }
      rewrite Hfirstn_succ.
      rewrite Hcount_app.
      cbn [count_prime_hex_list].
      change (nth (Z.to_nat i) l 0) with (Znth i l 0).
      unfold is_prime_hex.
      assert (Hb68 : Z.eqb (Znth i l 0) 68 = false) by (apply Z.eqb_neq; exact H).
      assert (Hb66 : Z.eqb (Znth i l 0) 66 = false) by (apply Z.eqb_neq; exact H0).
      assert (Hb55 : Z.eqb (Znth i l 0) 55 = false) by (apply Z.eqb_neq; exact H1).
      assert (Hb53 : Z.eqb (Znth i l 0) 53 = false) by (apply Z.eqb_neq; exact H2).
      assert (Hb51 : Z.eqb (Znth i l 0) 51 = false) by (apply Z.eqb_neq; exact H3).
      assert (Hb50 : Z.eqb (Znth i l 0) 50 = false) by (apply Z.eqb_neq; exact H4).
      rewrite Hb50, Hb51, Hb53, Hb55, Hb66, Hb68.
      cbn.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed. 

Lemma proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_78_spec.
      assert (Hi : i = len) by lia.
      subst i.
      match goal with
      | Hcount : out = count_prime_hex_upto len l |- _ => rewrite Hcount
      end.
      unfold count_prime_hex_upto.
      rewrite firstn_all2 by (rewrite Zlength_correct in HlenZ; lia).
      reflexivity.
Qed. 
