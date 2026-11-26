Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From SimpleC.EE.CAV.verify_20260717_0045151998_p022_filter_integers Require Import p022_filter_integers_goal.
Require Import p022_filter_integers.
Local Open Scope Z_scope.
Import ListNotations.

Lemma firstn_S_nth : forall (A : Type) (l : list A) (n : nat) (d : A),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  induction l as [|x xs IH]; intros n d Hlen; simpl in *.
  - lia.
  - destruct n as [|n'].
    + simpl. reflexivity.
    + simpl.
      assert (Hlen' : (n' < length xs)%nat) by lia.
      rewrite IH with (n := n') (d := d); auto.
Qed.

Lemma prefix_nil : forall tags values,
  problem_22_prefix_c tags values 0 nil.
Proof.
  unfold problem_22_prefix_c.
  intros.
  rewrite Z2Nat.inj_0.
  simpl.
  reflexivity.
Qed.

Lemma prefix_step_int : forall tags values i output_list,
  0 <= i ->
  i < Zlength tags ->
  Zlength tags = Zlength values ->
  problem_22_prefix_c tags values i output_list ->
  Znth i tags 0 = 0 ->
  problem_22_prefix_c tags values (i + 1) (app output_list [Znth i values 0]).
Proof.
  unfold problem_22_prefix_c, Znth.
  intros.
  rewrite H2.
  rewrite Z2Nat.inj_add; try lia.
  assert (Hlen_t : (Z.to_nat i < length tags)%nat). { lia. }
  rewrite firstn_S_nth with (d := 0) (l := tags); auto.
  rewrite firstn_S_nth with (d := 0) (l := values).
  { assert (Hlen_v : (Z.to_nat i < length values)%nat). { lia. } auto. }
  simpl.
  rewrite H3. rewrite Z.eqb_refl. simpl. reflexivity.
Qed.

Lemma prefix_step_notint : forall tags values i output_list,
  0 <= i ->
  i < Zlength tags ->
  Zlength tags = Zlength values ->
  problem_22_prefix_c tags values i output_list ->
  Znth i tags 0 <> 0 ->
  problem_22_prefix_c tags values (i + 1) output_list.
Proof.
  unfold problem_22_prefix_c, Znth.
  intros.
  rewrite H2.
  rewrite Z2Nat.inj_add; try lia.
  assert (Hlen_t : (Z.to_nat i < length tags)%nat). { lia. }
  rewrite firstn_S_nth with (d := 0) (l := tags); auto.
  rewrite firstn_S_nth with (d := 0) (l := values).
  { assert (Hlen_v : (Z.to_nat i < length values)%nat). { lia. } auto. }
  simpl.
  rewrite H3. reflexivity.
Qed.

Lemma prefix_full : forall tags values output_list n,
  Zlength tags = n ->
  Zlength values = n ->
  problem_22_prefix_c tags values n output_list ->
  output_list = filter_integer_payloads tags values.
Proof.
  unfold problem_22_prefix_c.
  intros tags values output_list n Hlen_t Hlen_v Hprefix.
  rewrite Hprefix.
  f_equal.
  rewrite firstn_all by (rewrite Hlen_t; reflexivity).
  rewrite firstn_all by (rewrite Hlen_v; reflexivity).
  reflexivity.
Qed.

Lemma problem_22_spec_from_prefix : forall tags values output_list n,
  Zlength tags = n ->
  Zlength values = n ->
  problem_22_prefix_c tags values n output_list ->
  problem_22_spec_c tags values output_list.
Proof.
  unfold problem_22_spec_c.
  intros.
  eapply prefix_full; eauto.
Qed.

Lemma proof_of_filter_integers_entail_wit_1 : filter_integers_entail_wit_1.
Proof.
  unfold filter_integers_entail_wit_1.
  left.
  intros.
  exists nil.
  assert (Hlen0 : Zlength nil = 0) by (simpl; reflexivity).
  assert (Hprefix0 : problem_22_prefix_c tags values 0 nil) by (apply prefix_nil).
  sE; simpl; auto.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1 : filter_integers_entail_wit_2_1.
Proof.
  unfold filter_integers_entail_wit_2_1.
  left.
  intros.
  exists (app output_list_2 [Znth i values 0]).
  assert (Hlen : Zlength (app output_list_2 [Znth i values 0]) = output_size + 1).
  { rewrite Zlength_app. simpl. rewrite PreH10. lia. }
  assert (Hlen_eq : Zlength tags = Zlength values).
  { unfold problem_22_pre_c in PreH4. destruct PreH4. auto. }
  assert (Hlen_t : Zlength tags = values_size_pre).
  { unfold problem_22_pre_c in PreH4. destruct PreH4. rewrite <- Hlen_eq. auto. }
  assert (Hprefix : problem_22_prefix_c tags values (i + 1) (app output_list_2 [Znth i values 0])).
  { apply prefix_step_int with (output_list := output_list_2); auto.
    rewrite Hlen_t. auto. }
  sE; simpl; auto.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_2 : filter_integers_entail_wit_2_2.
Proof.
  unfold filter_integers_entail_wit_2_2.
  left.
  intros.
  exists output_list_2.
  assert (Hlen_eq : Zlength tags = Zlength values).
  { unfold problem_22_pre_c in PreH4. destruct PreH4. auto. }
  assert (Hlen_t : Zlength tags = values_size_pre).
  { unfold problem_22_pre_c in PreH4. destruct PreH4. rewrite <- Hlen_eq. auto. }
  assert (Hprefix : problem_22_prefix_c tags values (i + 1) output_list_2).
  { apply prefix_step_notint with (output_list := output_list_2); auto.
    rewrite Hlen_t. auto. }
  sE; simpl; auto.
Qed.

Lemma proof_of_filter_integers_return_wit_1 : filter_integers_return_wit_1.
Proof.
  unfold filter_integers_return_wit_1.
  intros.
  assert (Heq : i = values_size_pre) by lia.
  rewrite Heq in *.
  assert (Hlen_t : Zlength tags = values_size_pre).
  { unfold problem_22_pre_c in PreH3. destruct PreH3. auto. }
  assert (Hlen_v : Zlength values = values_size_pre).
  { unfold problem_22_pre_c in PreH3. destruct PreH3. auto. }
  assert (Hspec : problem_22_spec_c tags values output_list).
  { eapply problem_22_spec_from_prefix; eauto. }
  sE.
  - right.
    exists output_list.
    sE; simpl; auto.
  - left.
    sE; simpl; auto.
Qed.