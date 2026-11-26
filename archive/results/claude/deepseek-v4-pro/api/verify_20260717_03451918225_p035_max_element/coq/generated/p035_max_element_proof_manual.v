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
From SimpleC.EE.CAV.verify_20260717_03451918225_p035_max_element Require Import p035_max_element_goal.
From SimpleC.EE.CAV.verify_20260717_03451918225_p035_max_element Require Import p035_max_element_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p035_max_element.
Local Open Scope sac.

Lemma proof_of_max_element_entail_wit_1_split_goal_1 : max_element_entail_wit_1_split_goal_1.
Proof.
  intros l_size_pre xs PreH1 PreH2 PreH3 PreH4.
  unfold problem_35_prefix.
  unfold Znth.
  simpl.
  split.
  - (* In (nth 0 xs 0) (firstn 1 xs) *)
    pose proof (Zlength_correct xs) as HlenZ.
    rewrite PreH3 in HlenZ.
    assert (Hlen_nat : (0 < length xs)%nat).
    { pose proof (Nat2Z.inj_lt 0 (length xs)) as [Hfwd Hbwd].
      apply Hbwd. simpl. rewrite <- HlenZ. lia. }
    destruct xs as [|x xs']; [simpl in Hlen_nat; lia|].
    simpl. left. reflexivity.
  - (* forall x, In x (firstn 1 xs) -> x <= nth 0 xs 0 *)
    intros x Hin.
    destruct xs as [|x0 xs']; [simpl in Hin; contradiction|].
    simpl in Hin.
    destruct Hin as [Hx | []].
    subst x. simpl. lia.
Qed.

Lemma proof_of_max_element_entail_wit_1 : max_element_entail_wit_1.
Proof.
  aggressive_pre_process.
  split_pures.
  - exact (proof_of_max_element_entail_wit_1_split_goal_1
      l_size_pre xs PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_max_element_entail_wit_2_1_split_goal_1 : max_element_entail_wit_2_1_split_goal_1.
Proof.
  intros l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_35_prefix.
  unfold problem_35_prefix in PreH6.
  destruct PreH6 as [Hin_cur Hall_cur].
  pose proof (Zlength_correct xs) as HlenZ.
  rewrite PreH3 in HlenZ.
  split.
  - (* In (Znth i xs 0) (firstn (Z.to_nat (i+1)) xs) *)
    unfold Znth.
    rewrite (nth_firstn xs (Z.to_nat (i+1)) (Z.to_nat i) 0).
    rewrite (proj2 (Nat.ltb_lt (Z.to_nat i) (Z.to_nat (i+1))) ltac:(lia)).
    apply nth_In.
    rewrite length_firstn.
    rewrite Nat.min_l; [|lia].
    lia.
  - (* forall x, In x (firstn (Z.to_nat (i+1)) xs) -> x <= Znth i xs 0 *)
    intros x Hin.
    unfold Znth.
    assert (Hi_nat : (Z.to_nat i < length xs)%nat) by lia.
    pose proof (firstn_skipSn (d := 0) (n := Z.to_nat i) (l := xs) Hi_nat) as Hsplit.
    assert (Hfirstn : firstn (S (Z.to_nat i)) xs = firstn (Z.to_nat i) xs ++ (nth (Z.to_nat i) xs 0 :: nil)).
    { rewrite Hsplit at 1.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite length_firstn.
      rewrite Nat.min_l; [|lia].
      rewrite Nat.sub_diag.
      simpl.
      rewrite firstn_O.
      rewrite app_nil_r.
      rewrite firstn_cons.
      rewrite firstn_nil.
      rewrite app_nil_r.
      reflexivity. }
    rewrite Hfirstn in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_firstn | Hin_last].
    + (* x in firstn (Z.to_nat i) xs *)
      apply Hall_cur in Hin_firstn.
      lia.
    + (* x in nth (Z.to_nat i) xs 0 :: nil *)
      simpl in Hin_last.
      destruct Hin_last as [Hx | []].
      subst x. lia.
Qed.

Lemma proof_of_max_element_entail_wit_2_1 : max_element_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  split_pures.
  - exact (proof_of_max_element_entail_wit_2_1_split_goal_1
      l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_max_element_entail_wit_2_2_split_goal_1 : max_element_entail_wit_2_2_split_goal_1.
Proof.
  intros l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_35_prefix.
  unfold problem_35_prefix in PreH6.
  destruct PreH6 as [Hin_cur Hall_cur].
  pose proof (Zlength_correct xs) as HlenZ.
  rewrite PreH3 in HlenZ.
  assert (Hi_nat : (Z.to_nat i < length xs)%nat) by lia.
  split.
  - (* In current (firstn (Z.to_nat (i+1)) xs) *)
    pose proof (firstn_skipSn (d := 0) (n := Z.to_nat i) (l := xs) Hi_nat) as Hsplit.
    assert (Hfirstn : firstn (S (Z.to_nat i)) xs = firstn (Z.to_nat i) xs ++ (nth (Z.to_nat i) xs 0 :: nil)).
    { rewrite Hsplit at 1.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite length_firstn.
      rewrite Nat.min_l; [|lia].
      rewrite Nat.sub_diag.
      simpl.
      rewrite firstn_O.
      rewrite app_nil_r.
      rewrite firstn_cons.
      rewrite firstn_nil.
      rewrite app_nil_r.
      reflexivity. }
    rewrite Hfirstn.
    apply in_app_iff. left. exact Hin_cur.
  - (* forall x, In x (firstn (Z.to_nat (i+1)) xs) -> x <= current *)
    intros x Hin.
    pose proof (firstn_skipSn (d := 0) (n := Z.to_nat i) (l := xs) Hi_nat) as Hsplit.
    assert (Hfirstn : firstn (S (Z.to_nat i)) xs = firstn (Z.to_nat i) xs ++ (nth (Z.to_nat i) xs 0 :: nil)).
    { rewrite Hsplit at 1.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite length_firstn.
      rewrite Nat.min_l; [|lia].
      rewrite Nat.sub_diag.
      simpl.
      rewrite firstn_O.
      rewrite app_nil_r.
      rewrite firstn_cons.
      rewrite firstn_nil.
      rewrite app_nil_r.
      reflexivity. }
    rewrite Hfirstn in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_firstn | Hin_last].
    + (* x in firstn (Z.to_nat i) xs *)
      apply Hall_cur in Hin_firstn.
      lia.
    + (* x in nth (Z.to_nat i) xs 0 :: nil *)
      simpl in Hin_last.
      destruct Hin_last as [Hx | []].
      subst x. lia.
Qed.

Lemma proof_of_max_element_entail_wit_2_2 : max_element_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  split_pures.
  - exact (proof_of_max_element_entail_wit_2_2_split_goal_1
      l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_max_element_return_wit_1_split_goal_1 : max_element_return_wit_1_split_goal_1.
Proof.
  intros l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5.
  unfold problem_35_spec.
  unfold problem_35_prefix in PreH5.
  destruct PreH5 as [Hin_cur Hall_cur].
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  rewrite PreH2 in *.
  split.
  - (* In current xs *)
    rewrite firstn_all2 in Hin_cur; [exact Hin_cur|].
    rewrite Zlength_correct. lia.
  - (* forall x, In x xs -> x <= current *)
    rewrite firstn_all2 in Hall_cur; [exact Hall_cur|].
    rewrite Zlength_correct. lia.
Qed.

Lemma proof_of_max_element_return_wit_1 : max_element_return_wit_1.
Proof.
  aggressive_pre_process.
  split_pures.
  - exact (proof_of_max_element_return_wit_1_split_goal_1
      l_size_pre xs current i PreH1 PreH2 PreH3 PreH4 PreH5).
Qed.