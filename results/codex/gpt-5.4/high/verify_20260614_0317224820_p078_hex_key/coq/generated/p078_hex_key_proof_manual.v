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
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import string_bridge.
Require Import p078_hex_key.
From SimpleC.EE.CAV.verify_20260614_0317224820_p078_hex_key Require Import p078_hex_key_goal.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) )) # Int |-> len).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      unfold sublist.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hcount_app : forall l1 l2,
      count_prime_hex_list (l1 ++ l2) =
      count_prime_hex_list l1 + count_prime_hex_list l2).
  {
    induction l1 as [| a l1 IH]; intros l2; simpl.
    - lia.
    - rewrite IH. destruct (is_prime_hex a); lia.
  }
  assert (Hcount_bound : forall l0, 0 <= count_prime_hex_list l0 <= Z.of_nat (length l0)).
  {
    induction l0 as [| a l0 IH].
    - cbn [count_prime_hex_list length]. lia.
    - cbn [count_prime_hex_list]. destruct IH as [IHlo IHhi].
      cbn [length]. rewrite Nat2Z.inj_succ.
      destruct (is_prime_hex a); lia.
  }
  match goal with
  | Hlen : Zlength l = len |- _ =>
      assert (Hlt : i < Zlength l) by (rewrite Hlen; lia);
      repeat match goal with
      | Hcur : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      end
  end.
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    destruct (Hcount_bound (sublist 0 i l)) as [Hlo Hhi].
    assert (Hsublen : length (sublist 0 i l) = Z.to_nat i)
      by (rewrite sublist_length; lia).
    rewrite Hsublen in Hhi.
    rewrite Z2Nat.id in Hhi by lia.
    lia.
  }
  destruct Hout_bound as [Hout_lo Hout_hi].
  assert (Hi1_nonneg : 0 <= i + 1) by lia.
  assert (Hi1_le_len : i + 1 <= len) by lia.
  assert (Hout1_nonneg : 0 <= out + 1) by lia.
  assert (Hout1_le_i1 : out + 1 <= i + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      subst out.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (Hcount_app (sublist 0 i l) (sublist i (i + 1) l)).
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      unfold is_prime_hex.
      simpl.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hcount_app : forall l1 l2,
      count_prime_hex_list (l1 ++ l2) =
      count_prime_hex_list l1 + count_prime_hex_list l2).
  {
    induction l1 as [| a l1 IH]; intros l2; simpl.
    - lia.
    - rewrite IH. destruct (is_prime_hex a); lia.
  }
  assert (Hcount_bound : forall l0, 0 <= count_prime_hex_list l0 <= Z.of_nat (length l0)).
  {
    induction l0 as [| a l0 IH].
    - cbn [count_prime_hex_list length]. lia.
    - cbn [count_prime_hex_list]. destruct IH as [IHlo IHhi].
      cbn [length]. rewrite Nat2Z.inj_succ.
      destruct (is_prime_hex a); lia.
  }
  match goal with
  | Hlen : Zlength l = len |- _ =>
      assert (Hlt : i < Zlength l) by (rewrite Hlen; lia);
      repeat match goal with
      | Hcur : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      end
  end.
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    destruct (Hcount_bound (sublist 0 i l)) as [Hlo Hhi].
    assert (Hsublen : length (sublist 0 i l) = Z.to_nat i)
      by (rewrite sublist_length; lia).
    rewrite Hsublen in Hhi.
    rewrite Z2Nat.id in Hhi by lia.
    lia.
  }
  destruct Hout_bound as [Hout_lo Hout_hi].
  assert (Hi1_nonneg : 0 <= i + 1) by lia.
  assert (Hi1_le_len : i + 1 <= len) by lia.
  assert (Hout1_nonneg : 0 <= out + 1) by lia.
  assert (Hout1_le_i1 : out + 1 <= i + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      subst out.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (Hcount_app (sublist 0 i l) (sublist i (i + 1) l)).
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      unfold is_prime_hex.
      simpl.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hcount_app : forall l1 l2,
      count_prime_hex_list (l1 ++ l2) =
      count_prime_hex_list l1 + count_prime_hex_list l2).
  {
    induction l1 as [| a l1 IH]; intros l2; simpl.
    - lia.
    - rewrite IH. destruct (is_prime_hex a); lia.
  }
  assert (Hcount_bound : forall l0, 0 <= count_prime_hex_list l0 <= Z.of_nat (length l0)).
  {
    induction l0 as [| a l0 IH].
    - cbn [count_prime_hex_list length]. lia.
    - cbn [count_prime_hex_list]. destruct IH as [IHlo IHhi].
      cbn [length]. rewrite Nat2Z.inj_succ.
      destruct (is_prime_hex a); lia.
  }
  match goal with
  | Hlen : Zlength l = len |- _ =>
      assert (Hlt : i < Zlength l) by (rewrite Hlen; lia);
      repeat match goal with
      | Hcur : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      end
  end.
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    destruct (Hcount_bound (sublist 0 i l)) as [Hlo Hhi].
    assert (Hsublen : length (sublist 0 i l) = Z.to_nat i)
      by (rewrite sublist_length; lia).
    rewrite Hsublen in Hhi.
    rewrite Z2Nat.id in Hhi by lia.
    lia.
  }
  destruct Hout_bound as [Hout_lo Hout_hi].
  assert (Hi1_nonneg : 0 <= i + 1) by lia.
  assert (Hi1_le_len : i + 1 <= len) by lia.
  assert (Hout1_nonneg : 0 <= out + 1) by lia.
  assert (Hout1_le_i1 : out + 1 <= i + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      subst out.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (Hcount_app (sublist 0 i l) (sublist i (i + 1) l)).
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      unfold is_prime_hex.
      simpl.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hcount_app : forall l1 l2,
      count_prime_hex_list (l1 ++ l2) =
      count_prime_hex_list l1 + count_prime_hex_list l2).
  {
    induction l1 as [| a l1 IH]; intros l2; simpl.
    - lia.
    - rewrite IH. destruct (is_prime_hex a); lia.
  }
  assert (Hcount_bound : forall l0, 0 <= count_prime_hex_list l0 <= Z.of_nat (length l0)).
  {
    induction l0 as [| a l0 IH].
    - cbn [count_prime_hex_list length]. lia.
    - cbn [count_prime_hex_list]. destruct IH as [IHlo IHhi].
      cbn [length]. rewrite Nat2Z.inj_succ.
      destruct (is_prime_hex a); lia.
  }
  match goal with
  | Hlen : Zlength l = len |- _ =>
      assert (Hlt : i < Zlength l) by (rewrite Hlen; lia);
      repeat match goal with
      | Hcur : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      end
  end.
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    destruct (Hcount_bound (sublist 0 i l)) as [Hlo Hhi].
    assert (Hsublen : length (sublist 0 i l) = Z.to_nat i)
      by (rewrite sublist_length; lia).
    rewrite Hsublen in Hhi.
    rewrite Z2Nat.id in Hhi by lia.
    lia.
  }
  destruct Hout_bound as [Hout_lo Hout_hi].
  assert (Hi1_nonneg : 0 <= i + 1) by lia.
  assert (Hi1_le_len : i + 1 <= len) by lia.
  assert (Hout1_nonneg : 0 <= out + 1) by lia.
  assert (Hout1_le_i1 : out + 1 <= i + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      subst out.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (Hcount_app (sublist 0 i l) (sublist i (i + 1) l)).
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      unfold is_prime_hex.
      simpl.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hcount_app : forall l1 l2,
      count_prime_hex_list (l1 ++ l2) =
      count_prime_hex_list l1 + count_prime_hex_list l2).
  {
    induction l1 as [| a l1 IH]; intros l2; simpl.
    - lia.
    - rewrite IH. destruct (is_prime_hex a); lia.
  }
  assert (Hcount_bound : forall l0, 0 <= count_prime_hex_list l0 <= Z.of_nat (length l0)).
  {
    induction l0 as [| a l0 IH].
    - cbn [count_prime_hex_list length]. lia.
    - cbn [count_prime_hex_list]. destruct IH as [IHlo IHhi].
      cbn [length]. rewrite Nat2Z.inj_succ.
      destruct (is_prime_hex a); lia.
  }
  match goal with
  | Hlen : Zlength l = len |- _ =>
      assert (Hlt : i < Zlength l) by (rewrite Hlen; lia);
      repeat match goal with
      | Hcur : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      end
  end.
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    destruct (Hcount_bound (sublist 0 i l)) as [Hlo Hhi].
    assert (Hsublen : length (sublist 0 i l) = Z.to_nat i)
      by (rewrite sublist_length; lia).
    rewrite Hsublen in Hhi.
    rewrite Z2Nat.id in Hhi by lia.
    lia.
  }
  destruct Hout_bound as [Hout_lo Hout_hi].
  assert (Hi1_nonneg : 0 <= i + 1) by lia.
  assert (Hi1_le_len : i + 1 <= len) by lia.
  assert (Hout1_nonneg : 0 <= out + 1) by lia.
  assert (Hout1_le_i1 : out + 1 <= i + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      subst out.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (Hcount_app (sublist 0 i l) (sublist i (i + 1) l)).
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      unfold is_prime_hex.
      simpl.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hcount_app : forall l1 l2,
      count_prime_hex_list (l1 ++ l2) =
      count_prime_hex_list l1 + count_prime_hex_list l2).
  {
    induction l1 as [| a l1 IH]; intros l2; simpl.
    - lia.
    - rewrite IH. destruct (is_prime_hex a); lia.
  }
  assert (Hcount_bound : forall l0, 0 <= count_prime_hex_list l0 <= Z.of_nat (length l0)).
  {
    induction l0 as [| a l0 IH].
    - cbn [count_prime_hex_list length]. lia.
    - cbn [count_prime_hex_list]. destruct IH as [IHlo IHhi].
      cbn [length]. rewrite Nat2Z.inj_succ.
      destruct (is_prime_hex a); lia.
  }
  match goal with
  | Hlen : Zlength l = len |- _ =>
      assert (Hlt : i < Zlength l) by (rewrite Hlen; lia);
      repeat match goal with
      | Hcur : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      end
  end.
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    destruct (Hcount_bound (sublist 0 i l)) as [Hlo Hhi].
    assert (Hsublen : length (sublist 0 i l) = Z.to_nat i)
      by (rewrite sublist_length; lia).
    rewrite Hsublen in Hhi.
    rewrite Z2Nat.id in Hhi by lia.
    lia.
  }
  destruct Hout_bound as [Hout_lo Hout_hi].
  assert (Hi1_nonneg : 0 <= i + 1) by lia.
  assert (Hi1_le_len : i + 1 <= len) by lia.
  assert (Hout1_nonneg : 0 <= out + 1) by lia.
  assert (Hout1_le_i1 : out + 1 <= i + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      subst out.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (Hcount_app (sublist 0 i l) (sublist i (i + 1) l)).
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      unfold is_prime_hex.
      simpl.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hcount_app : forall l1 l2,
      count_prime_hex_list (l1 ++ l2) =
      count_prime_hex_list l1 + count_prime_hex_list l2).
  {
    induction l1 as [| a l1 IH]; intros l2; simpl.
    - lia.
    - rewrite IH. destruct (is_prime_hex a); lia.
  }
  assert (Hcount_bound : forall l0, 0 <= count_prime_hex_list l0 <= Z.of_nat (length l0)).
  {
    induction l0 as [| a l0 IH].
    - cbn [count_prime_hex_list length]. lia.
    - cbn [count_prime_hex_list]. destruct IH as [IHlo IHhi].
      cbn [length]. rewrite Nat2Z.inj_succ.
      destruct (is_prime_hex a); lia.
  }
  match goal with
  | Hlen : Zlength l = len |- _ =>
      assert (Hlt : i < Zlength l) by (rewrite Hlen; lia);
      repeat match goal with
      | Hcur : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
          rewrite app_Znth1 in Hcur by exact Hlt
      end
  end.
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    destruct (Hcount_bound (sublist 0 i l)) as [Hlo Hhi].
    assert (Hsublen : length (sublist 0 i l) = Z.to_nat i)
      by (rewrite sublist_length; lia).
    rewrite Hsublen in Hhi.
    rewrite Z2Nat.id in Hhi by lia.
    lia.
  }
  destruct Hout_bound as [Hout_lo Hout_hi].
  assert (Hi1_nonneg : 0 <= i + 1) by lia.
  assert (Hi1_le_len : i + 1 <= len) by lia.
  assert (Hout1_nonneg : 0 <= out + 1) by lia.
  assert (Hout1_le_i1 : out + 1 <= i + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      subst out.
      assert (Hnotprime : is_prime_hex (Znth i l 0) = false).
      {
        repeat match goal with
        | Hcur : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
            rewrite app_Znth1 in Hcur by lia
        end.
        unfold is_prime_hex.
        repeat rewrite Bool.orb_false_iff.
        repeat split; apply Z.eqb_neq; assumption.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (Hcount_app (sublist 0 i l) (sublist i (i + 1) l)).
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      rewrite Hnotprime.
      lia.
Qed.

Lemma proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Proof.
  pre_process.
  assert (Hlen_eq : Zlength l = len) by assumption.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst out.
      assert (Hi : i = len) by lia.
      subst i.
      unfold problem_78_spec.
      unfold sublist.
      simpl.
      rewrite firstn_all2 by (rewrite <- Hlen_eq; rewrite Zlength_correct; lia).
      reflexivity.
Qed.
