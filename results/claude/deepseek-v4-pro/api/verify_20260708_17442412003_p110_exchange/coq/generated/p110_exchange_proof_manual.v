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
From SimpleC.EE.CAV.verify_20260708_17442412003_p110_exchange Require Import p110_exchange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p110_exchange.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From ListLib.Base Require Import Positional.

(* Helper lemma: decompose firstn (S n) l *)
Lemma firstn_S_nth: forall {A: Type} (d: A) (l: list A) (n: nat),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  induction l; intros n H.
  - simpl in H. lia.
  - destruct n.
    + simpl. reflexivity.
    + simpl in *. rewrite IHl; [|lia]. reflexivity.
Qed.

(* Helper lemmas about sublist *)

Lemma sublist_0_0: forall {A: Type} (l: list A),
  sublist 0 0 l = (@nil A).
Proof.
  intros. apply Zsublist_nil; lia.
Qed.

Lemma sublist_0_S: forall {A: Type} (d: A) (l: list A) (i: Z),
  0 <= i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l d :: nil).
Proof.
  intros A d l i H.
  rewrite Zlength_correct in H.
  destruct H as [Hle Hlt].
  unfold sublist.
  assert (Hlen_nonneg: 0 <= Z.of_nat (length l)) by lia.
  assert (Hi_nat: (Z.to_nat i < length l)%nat).
  { pose proof (Z2Nat.inj_lt i (Z.of_nat (length l)) Hle Hlen_nonneg) as [Hforward _].
    apply Hforward in Hlt.
    rewrite Nat2Z.id in Hlt.
    exact Hlt. }
  assert (Hi1_nat: Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add; lia. }
  rewrite Hi1_nat.
  rewrite firstn_S_nth with (d := d) by auto.
  simpl.
  unfold Znth.
  reflexivity.
Qed.

Lemma sublist_Zlength: forall {A: Type} (l: list A),
  0 <= Zlength l ->
  sublist 0 (Zlength l) l = l.
Proof.
  intros A l Hlen.
  unfold sublist.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  rewrite firstn_all.
  rewrite skipn_O.
  reflexivity.
Qed.

(* Lemma: when i >= Zlength l, sublist 0 i l = l *)
Lemma sublist_0_ge: forall {A: Type} (l: list A) (i: Z),
  i >= Zlength l ->
  sublist 0 i l = l.
Proof.
  intros A l i H.
  rewrite Zlength_correct in H.
  unfold sublist.
  assert (Z.to_nat i >= length l)%nat.
  { assert (0 <= i) by lia.
    apply Nat2Z.inj_le.
    rewrite Z2Nat.id by lia.
    lia. }
  rewrite (@firstn_all2 A (Z.to_nat i) l) by (apply H0).
  rewrite skipn_O.
  reflexivity.
Qed.

(* Helper lemmas about count_even_list and count_even_upto *)

Lemma count_even_list_nil: count_even_list (@nil Z) = 0.
Proof. reflexivity. Qed.

Lemma count_even_list_cons: forall x l,
  count_even_list (x :: l) = (if even_zb x then 1 else 0) + count_even_list l.
Proof. reflexivity. Qed.

Lemma count_even_list_app: forall l1 l2,
  count_even_list (l1 ++ l2) = count_even_list l1 + count_even_list l2.
Proof.
  induction l1; intros.
  - simpl. lia.
  - simpl. rewrite IHl1. lia.
Qed.

Lemma count_even_upto_0: forall l,
  count_even_upto 0 l = 0.
Proof.
  intros. unfold count_even_upto. rewrite sublist_0_0. reflexivity.
Qed.

Lemma count_even_upto_S: forall l i,
  0 <= i < Zlength l ->
  count_even_upto (i + 1) l = count_even_upto i l + (if even_zb (Znth i l 0) then 1 else 0).
Proof.
  intros l i H.
  unfold count_even_upto.
  rewrite sublist_0_S with (d := 0); auto.
  rewrite count_even_list_app.
  simpl. lia.
Qed.

Lemma count_even_upto_Zlength: forall l,
  0 <= Zlength l ->
  count_even_upto (Zlength l) l = count_even_list l.
Proof.
  intros l H.
  unfold count_even_upto.
  rewrite sublist_Zlength; auto.
Qed.

Lemma count_even_upto_ge: forall l i,
  i >= Zlength l ->
  count_even_upto i l = count_even_list l.
Proof.
  intros l i H.
  unfold count_even_upto.
  rewrite sublist_0_ge; auto.
Qed.

(* Lemma: evens(l1) + evens(l2) >= Zlength(l1) is equivalent to spec returning YES *)
Lemma spec_yes_equiv: forall l1 l2,
  count_even_list l1 + count_even_list l2 >= Zlength l1 ->
  problem_110_spec l1 l2 1.
Proof.
  intros l1 l2 H.
  unfold problem_110_spec, yesno_of_110.
  assert (Hineq: Zlength l1 - count_even_list l1 <= count_even_list l2) by lia.
  destruct (Z.leb_spec (Zlength l1 - count_even_list l1) (count_even_list l2)).
  - reflexivity.
  - lia.
Qed.

Lemma spec_no_equiv: forall l1 l2,
  count_even_list l1 + count_even_list l2 < Zlength l1 ->
  problem_110_spec l1 l2 0.
Proof.
  intros l1 l2 H.
  unfold problem_110_spec, yesno_of_110.
  assert (Hineq: Zlength l1 - count_even_list l1 > count_even_list l2) by lia.
  destruct (Z.leb_spec (Zlength l1 - count_even_list l1) (count_even_list l2)).
  - lia.
  - reflexivity.
Qed.

(* ----- Manual Witness Proofs ----- *)

Lemma proof_of_p110_exchange_entail_wit_1 : p110_exchange_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p110_exchange_entail_wit_2_1 : p110_exchange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H3.
      assert (even_zb (Znth i l1 0) = true).
      { unfold even_zb. rewrite H. apply Z.eqb_eq. auto. }
      assert (Hrange: 0 <= i < Zlength l1) by (rewrite H4; lia).
      rewrite count_even_upto_S by auto.
      rewrite H6. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p110_exchange_entail_wit_2_2 : p110_exchange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H3.
      assert (even_zb (Znth i l1 0) = false).
      { unfold even_zb. rewrite Z.eqb_neq. intro Heq. apply H. rewrite Heq. reflexivity. }
      assert (Hrange: 0 <= i < Zlength l1) by (rewrite H4; lia).
      rewrite count_even_upto_S by auto.
      rewrite H6. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p110_exchange_entail_wit_3 : p110_exchange_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite <- H4. rewrite Zlength_correct. lia.
    + dump_pre_spatial.
      assert (i = lst1_size_pre) by lia.
      subst i. rewrite H2. rewrite <- H3.
      assert (0 <= Zlength l1) by (rewrite H3; lia).
      rewrite count_even_upto_Zlength by auto.
      rewrite count_even_upto_0. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_1 : p110_exchange_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H3.
      assert (even_zb (Znth i l2 0) = true).
      { unfold even_zb. rewrite H. apply Z.eqb_eq. auto. }
      assert (Hrange: 0 <= i < Zlength l2) by (rewrite H5; lia).
      rewrite count_even_upto_S with (l := l2) by auto.
      rewrite H6. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p110_exchange_entail_wit_4_2 : p110_exchange_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H3.
      assert (even_zb (Znth i l2 0) = false).
      { unfold even_zb. rewrite Z.eqb_neq. intro Heq. apply H. rewrite Heq. reflexivity. }
      assert (Hrange: 0 <= i < Zlength l2) by (rewrite H5; lia).
      rewrite count_even_upto_S with (l := l2) by auto.
      rewrite H6. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p110_exchange_return_wit_1 : p110_exchange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    dump_pre_spatial.
    assert (i = lst2_size_pre) by lia. subst i.
    apply spec_no_equiv.
    rewrite H4.
    assert (count_even_upto lst2_size_pre l2 = count_even_list l2).
    { rewrite <- H5. apply count_even_upto_Zlength. rewrite H5. lia. }
    rewrite <- H6. rewrite <- H3. exact H.
Qed.

Lemma proof_of_p110_exchange_return_wit_2 : p110_exchange_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    dump_pre_spatial.
    assert (i = lst2_size_pre) by lia. subst i.
    apply spec_yes_equiv.
    rewrite H4.
    assert (count_even_upto lst2_size_pre l2 = count_even_list l2).
    { rewrite <- H5. apply count_even_upto_Zlength. rewrite H5. lia. }
    rewrite <- H6. rewrite <- H3. exact H.
Qed.
