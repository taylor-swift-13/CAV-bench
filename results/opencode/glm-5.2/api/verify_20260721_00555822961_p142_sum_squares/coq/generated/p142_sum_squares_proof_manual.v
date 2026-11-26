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
From SimpleC.EE.CAV.verify_20260721_00555822961_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

(* Helper lemma: transformed_sum_from distributes over list append *)

Lemma transformed_sum_from_app_n :
  forall (n : nat) (l1 l2 : list Z) (start : Z),
    length l1 = n ->
    transformed_sum_from (l1 ++ l2) start =
    transformed_sum_from l1 start + transformed_sum_from l2 (start + Z.of_nat n).
Proof.
  induction n as [| n IHn]; intros l1 l2 start Hlen.
  - destruct l1 as [| x l1'].
    + simpl. rewrite Z.add_0_r. reflexivity.
    + simpl in Hlen. discriminate.
  - destruct l1 as [| x l1'].
    + simpl in Hlen. discriminate.
    + simpl in Hlen. injection Hlen as Hlen. subst n.
      simpl. rewrite IHn by reflexivity.
      assert (Hsucc : Z.pos (Pos.of_succ_nat (length l1')) = Z.of_nat (length l1') + 1).
      { change (Z.pos (Pos.of_succ_nat (length l1'))) with (Z.of_nat (S (length l1'))).
        rewrite Nat2Z.inj_succ. lia. }
      rewrite Hsucc.
      assert (Harg : (start + 1) + Z.of_nat (length l1') = start + (Z.of_nat (length l1') + 1)) by lia.
      rewrite Harg.
      rewrite Z.add_assoc.
      reflexivity.
Qed.

Lemma transformed_sum_from_app : forall (l1 l2 : list Z) (start : Z),
  transformed_sum_from (l1 ++ l2) start =
  transformed_sum_from l1 start + transformed_sum_from l2 (start + Z.of_nat (length l1)).
Proof.
  intros l1 l2 start. apply transformed_sum_from_app_n. reflexivity.
Qed.

(* Helper lemmas: simplifying transformed_value under branch conditions *)

Lemma transformed_value_mult3 : forall i x, Z.rem i 3 = 0 -> transformed_value i x = x * x.
Proof.
  intros i x H. unfold transformed_value. rewrite H. reflexivity.
Qed.

Lemma transformed_value_mult4 : forall i x,
  Z.rem i 3 <> 0 -> Z.rem i 4 = 0 -> transformed_value i x = x * x * x.
Proof.
  intros i x H3 H4. unfold transformed_value. rewrite H4.
  destruct (Z.eqb (Z.rem i 3) 0) eqn:E3.
  - exfalso. apply Z.eqb_eq in E3. exact (H3 E3).
  - reflexivity.
Qed.

Lemma transformed_value_id : forall i x,
  Z.rem i 3 <> 0 -> Z.rem i 4 <> 0 -> transformed_value i x = x.
Proof.
  intros i x H3 H4. unfold transformed_value.
  destruct (Z.eqb (Z.rem i 3) 0) eqn:E3.
  - exfalso. apply Z.eqb_eq in E3. exact (H3 E3).
  - destruct (Z.eqb (Z.rem i 4) 0) eqn:E4.
    + exfalso. apply Z.eqb_eq in E4. exact (H4 E4).
    + reflexivity.
Qed.

(* Helper: get the i-th element's safety bounds and sum bound from sum_squares_int_range *)

(* ===== Safety witnesses ===== *)

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process.
  match goal with H : sum_squares_int_range _ |- _ => destruct H as [Hf Hbounds] end.
  match goal with
  | Hlt : i < lst_size_pre |- _ =>
    match goal with
    | Hge : 0 <= i |- _ =>
      match goal with
      | Hlen : lst_size_pre = Zlength input_l |- _ =>
        specialize (Hf i);
        assert (Hirange : 0 <= i /\ i < Zlength input_l) by (split; [exact Hge | rewrite <- Hlen; exact Hlt]);
        specialize (Hf Hirange)
      end
    end
  end.
  simpl in Hf. destruct Hf as [Hxx [Hxxx Hsum]].
  destruct Hsum as [Hsum1 Hsum2].
  match goal with
  | Hs : sum = transformed_prefix_sum i input_l |- _ => rewrite <- Hs in Hsum1, Hsum2 end.
  match goal with
  | Hm : Z.rem i 3 = 0 |- _ =>
    assert (Htv : transformed_value i (Znth i input_l 0) = (Znth i input_l 0) * (Znth i input_l 0))
      by (apply transformed_value_mult3; exact Hm);
    rewrite Htv in Hsum1, Hsum2
  end.
  split_pures.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  match goal with H : sum_squares_int_range _ |- _ => destruct H as [Hf Hbounds] end.
  match goal with
  | Hlt : i < lst_size_pre |- _ =>
    match goal with
    | Hge : 0 <= i |- _ =>
      match goal with
      | Hlen : lst_size_pre = Zlength input_l |- _ =>
        specialize (Hf i);
        assert (Hirange : 0 <= i /\ i < Zlength input_l) by (split; [exact Hge | rewrite <- Hlen; exact Hlt]);
        specialize (Hf Hirange)
      end
    end
  end.
  simpl in Hf. destruct Hf as [Hxx [Hxxx Hsum]].
  destruct Hxx as [Hxx1 Hxx2].
  split_pures.
  + dump_pre_spatial. exact Hxx2.
  + dump_pre_spatial. exact Hxx1.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  match goal with H : sum_squares_int_range _ |- _ => destruct H as [Hf Hbounds] end.
  match goal with
  | Hlt : i < lst_size_pre |- _ =>
    match goal with
    | Hge : 0 <= i |- _ =>
      match goal with
      | Hlen : lst_size_pre = Zlength input_l |- _ =>
        specialize (Hf i);
        assert (Hirange : 0 <= i /\ i < Zlength input_l) by (split; [exact Hge | rewrite <- Hlen; exact Hlt]);
        specialize (Hf Hirange)
      end
    end
  end.
  simpl in Hf. destruct Hf as [Hxx [Hxxx Hsum]].
  destruct Hsum as [Hsum1 Hsum2].
  match goal with
  | Hs : sum = transformed_prefix_sum i input_l |- _ => rewrite <- Hs in Hsum1, Hsum2 end.
  match goal with
  | Hm3 : Z.rem i 3 <> 0 |- _ =>
    match goal with
    | Hm4 : Z.rem i 4 = 0 |- _ =>
      assert (Htv : transformed_value i (Znth i input_l 0) = (Znth i input_l 0) * (Znth i input_l 0) * (Znth i input_l 0))
        by (apply transformed_value_mult4; [exact Hm3 | exact Hm4]);
      rewrite Htv in Hsum1, Hsum2
    end
  end.
  split_pures.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  match goal with H : sum_squares_int_range _ |- _ => destruct H as [Hf Hbounds] end.
  match goal with
  | Hlt : i < lst_size_pre |- _ =>
    match goal with
    | Hge : 0 <= i |- _ =>
      match goal with
      | Hlen : lst_size_pre = Zlength input_l |- _ =>
        specialize (Hf i);
        assert (Hirange : 0 <= i /\ i < Zlength input_l) by (split; [exact Hge | rewrite <- Hlen; exact Hlt]);
        specialize (Hf Hirange)
      end
    end
  end.
  simpl in Hf. destruct Hf as [Hxx [Hxxx Hsum]].
  destruct Hxxx as [Hxxx1 Hxxx2].
  split_pures.
  + dump_pre_spatial. exact Hxxx2.
  + dump_pre_spatial. exact Hxxx1.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  match goal with H : sum_squares_int_range _ |- _ => destruct H as [Hf Hbounds] end.
  match goal with
  | Hlt : i < lst_size_pre |- _ =>
    match goal with
    | Hge : 0 <= i |- _ =>
      match goal with
      | Hlen : lst_size_pre = Zlength input_l |- _ =>
        specialize (Hf i);
        assert (Hirange : 0 <= i /\ i < Zlength input_l) by (split; [exact Hge | rewrite <- Hlen; exact Hlt]);
        specialize (Hf Hirange)
      end
    end
  end.
  simpl in Hf. destruct Hf as [Hxx [Hxxx Hsum]].
  destruct Hxx as [Hxx1 Hxx2].
  split_pures.
  + dump_pre_spatial. exact Hxx2.
  + dump_pre_spatial. exact Hxx1.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process.
  match goal with H : sum_squares_int_range _ |- _ => destruct H as [Hf Hbounds] end.
  match goal with
  | Hlt : i < lst_size_pre |- _ =>
    match goal with
    | Hge : 0 <= i |- _ =>
      match goal with
      | Hlen : lst_size_pre = Zlength input_l |- _ =>
        specialize (Hf i);
        assert (Hirange : 0 <= i /\ i < Zlength input_l) by (split; [exact Hge | rewrite <- Hlen; exact Hlt]);
        specialize (Hf Hirange)
      end
    end
  end.
  simpl in Hf. destruct Hf as [Hxx [Hxxx Hsum]].
  destruct Hsum as [Hsum1 Hsum2].
  match goal with
  | Hs : sum = transformed_prefix_sum i input_l |- _ => rewrite <- Hs in Hsum1, Hsum2 end.
  match goal with
  | Hm3 : Z.rem i 3 <> 0 |- _ =>
    match goal with
    | Hm4 : Z.rem i 4 <> 0 |- _ =>
      assert (Htv : transformed_value i (Znth i input_l 0) = Znth i input_l 0)
        by (apply transformed_value_id; [exact Hm3 | exact Hm4]);
      rewrite Htv in Hsum1, Hsum2
    end
  end.
  split_pures.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. lia.
Qed.

(* ===== Entailment witnesses ===== *)

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hs : sum = transformed_prefix_sum i input_l |- _ => rewrite Hs
      end.
      match goal with
      | Hm : Z.rem i 3 = 0 |- _ =>
        assert (Htv : transformed_value i (Znth i input_l 0) = (Znth i input_l 0) * (Znth i input_l 0))
          by (apply transformed_value_mult3; exact Hm)
      end.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite transformed_sum_from_app.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      assert (Hsublen : Z.of_nat (length (sublist 0 i input_l)) = i)
        by (rewrite sublist_length; lia).
      rewrite Hsublen.
      rewrite Htv.
      rewrite Z.add_0_r.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hs : sum = transformed_prefix_sum i input_l |- _ => rewrite Hs
      end.
      match goal with
      | Hm3 : Z.rem i 3 <> 0 |- _ =>
        match goal with
        | Hm4 : Z.rem i 4 = 0 |- _ =>
          assert (Htv : transformed_value i (Znth i input_l 0) = (Znth i input_l 0) * (Znth i input_l 0) * (Znth i input_l 0))
            by (apply transformed_value_mult4; [exact Hm3 | exact Hm4])
        end
      end.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite transformed_sum_from_app.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      assert (Hsublen : Z.of_nat (length (sublist 0 i input_l)) = i)
        by (rewrite sublist_length; lia).
      rewrite Hsublen.
      rewrite Htv.
      rewrite Z.add_0_r.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hs : sum = transformed_prefix_sum i input_l |- _ => rewrite Hs
      end.
      match goal with
      | Hm3 : Z.rem i 3 <> 0 |- _ =>
        match goal with
        | Hm4 : Z.rem i 4 <> 0 |- _ =>
          assert (Htv : transformed_value i (Znth i input_l 0) = Znth i input_l 0)
            by (apply transformed_value_id; [exact Hm3 | exact Hm4])
        end
      end.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite transformed_sum_from_app.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      assert (Hsublen : Z.of_nat (length (sublist 0 i input_l)) = i)
        by (rewrite sublist_length; lia).
      rewrite Hsublen.
      rewrite Htv.
      rewrite Z.add_0_r.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

(* ===== Return witness ===== *)

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_142_spec.
    match goal with
    | Hs : sum = transformed_prefix_sum i input_l |- _ => rewrite Hs
    end.
    match goal with
    | Hge : i >= lst_size_pre |- _ =>
      match goal with
      | Hle : i <= lst_size_pre |- _ =>
        assert (Hi : i = lst_size_pre) by lia; subst i
      end
    end.
    rewrite <- Hlen.
    unfold transformed_prefix_sum.
    unfold sublist.
    simpl.
    rewrite firstn_all2 by lia.
    reflexivity.
Qed.
