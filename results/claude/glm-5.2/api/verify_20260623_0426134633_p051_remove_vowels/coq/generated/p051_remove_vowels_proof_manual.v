Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260623_0426134633_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p051_remove_vowels.
From SimpleC.SL Require Import IntLib.
Local Open Scope sac.

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process. subst retval_2.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&("n")) # Int |-> len)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H11. split; [exact H9 | exact H8]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H9.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H11. rewrite H11.
      rewrite Z2Nat.id by exact H9. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H9. split; [exact H7 | exact H6]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H7.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H9. rewrite H9.
      rewrite Z2Nat.id by exact H7. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H7. split; [exact H5 | exact H4]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H5.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H7. rewrite H7.
      rewrite Z2Nat.id by exact H5. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H5. split; [exact H3 | exact H2]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H3.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H5. rewrite H5.
      rewrite Z2Nat.id by exact H3. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H3. split; [exact H1 | exact H0]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H1.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H3. rewrite H3.
      rewrite Z2Nat.id by exact H1. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H4. split; [exact H2 | exact H1]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H2.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H4. rewrite H4.
      rewrite Z2Nat.id by exact H2. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H6. split; [exact H4 | exact H3]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H4.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H6. rewrite H6.
      rewrite Z2Nat.id by exact H4. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H8. split; [exact H6 | exact H5]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H6.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H8. rewrite H8.
      rewrite Z2Nat.id by exact H6. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H10. split; [exact H8 | exact H7]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H8.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H10. rewrite H10.
      rewrite Z2Nat.id by exact H8. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H12. split; [exact H10 | exact H9]. }
  assert (Hvowel: is_vowel (Znth i l 0) = true).
  { rewrite <- Hznth. unfold is_vowel. rewrite H. reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H10.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil)).
    { intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0.
      - destruct l0; simpl; [inversion Hlen0 | reflexivity].
      - destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]. }
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil)).
    { induction l1 as [|a l1' IHl1']; intros c0; simpl;
      [destruct (is_vowel c0); simpl; reflexivity |
       rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]. }
    assert (Hlen_nat: (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite Zlength_correct in H12. rewrite H12.
      rewrite Z2Nat.id by exact H10. lia. }
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hvowel.
    rewrite Hvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (remove_vowels_prefix i l) by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j (remove_vowels_prefix i l)).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. exact H17.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Proof.
  pre_process.
  assert (Hznth: Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply app_Znth1. rewrite H13. split; [exact H11 | exact H10]. }
  assert (Hchar: 0 <= Znth i l 0 <= 127).
  { specialize (H18 i).
    assert (Hprem: 0 <= i < Zlength l) by (rewrite H13; split; [exact H11 | exact H10]).
    specialize (H18 Hprem). exact H18. }
  assert (Hsln: signed_last_nbits (Znth i l 0) 8 = Znth i l 0).
  { apply signed_last_nbits_eq; lia. }
  assert (Hnotvowel: is_vowel (Znth i l 0) = false).
  { rewrite <- Hznth. unfold is_vowel.
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 65) eqn:E1; try (apply Z.eqb_eq in E1; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 69) eqn:E2; try (apply Z.eqb_eq in E2; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 73) eqn:E3; try (apply Z.eqb_eq in E3; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 79) eqn:E4; try (apply Z.eqb_eq in E4; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 85) eqn:E5; try (apply Z.eqb_eq in E5; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 97) eqn:E6; try (apply Z.eqb_eq in E6; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 101) eqn:E7; try (apply Z.eqb_eq in E7; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 105) eqn:E8; try (apply Z.eqb_eq in E8; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 111) eqn:E9; try (apply Z.eqb_eq in E9; contradiction).
    destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 117) eqn:E10; try (apply Z.eqb_eq in E10; contradiction).
    reflexivity. }
  assert (Hrvp: remove_vowels_prefix (i + 1) l = app (remove_vowels_prefix i l) (cons (Znth i l 0) nil)).
  { unfold remove_vowels_prefix. rewrite Z.add_1_r. rewrite Z2Nat.inj_succ by exact H11.
    assert (Hfsc: forall (n : nat) (l0 : list Z), (n < length l0)%nat ->
      firstn (S n) l0 = app (firstn n l0) (cons (nth n l0 0) nil))
    by (intros n0; induction n0 as [|n0' IHn0']; intros l0 Hlen0;
        [destruct l0; simpl; [inversion Hlen0 | reflexivity] |
         destruct l0 as [|a l']; simpl in *; [inversion Hlen0 | f_equal; apply IHn0'; lia]]).
    assert (Hrvls: forall (l1 : list Z) (c : Z),
      remove_vowels_list (app l1 (cons c nil)) =
        if is_vowel c then remove_vowels_list l1 else app (remove_vowels_list l1) (cons c nil))
    by (induction l1 as [|a l1' IHl1']; intros c0; simpl;
        [destruct (is_vowel c0); simpl; reflexivity |
         rewrite IHl1'; destruct (is_vowel a); destruct (is_vowel c0); simpl; reflexivity]).
    assert (Hlen_nat: (Z.to_nat i < length l)%nat)
    by (apply Nat2Z.inj_lt; rewrite Zlength_correct in H13; rewrite H13;
        rewrite Z2Nat.id by exact H11; lia).
    pose proof (Hfsc (Z.to_nat i) l Hlen_nat) as Hfn.
    pose proof (Hrvls (firstn (Z.to_nat i) l) (nth (Z.to_nat i) l 0)) as Hrvls_inst.
    unfold Znth in Hnotvowel.
    rewrite Hnotvowel in Hrvls_inst. simpl in Hrvls_inst.
    transitivity (remove_vowels_list (app (firstn (Z.to_nat i) l) (cons (nth (Z.to_nat i) l 0) nil))).
    - f_equal. exact Hfn.
    - exact Hrvls_inst. }
  replace (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) with (Znth i l 0).
  2: { pose proof Hsln as Hsln'. rewrite <- Hznth in Hsln'. rewrite <- Hznth. symmetry. exact Hsln'. }
  split_pure_spatial.
  - replace (remove_vowels_prefix (i + 1) l) with (app (remove_vowels_prefix i l) (cons (Znth i l 0) nil))
      by (symmetry; exact Hrvp).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app (remove_vowels_prefix i l) (cons (Znth i l 0) nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hrvp, Zlength_app_cons, H16. lia.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial. exact H18.
Qed.

Lemma proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq: i = len) by lia. subst i.
  assert (Hrvp: remove_vowels_prefix len l = remove_vowels_list l).
  { unfold remove_vowels_prefix.
    pose proof H3 as H3'. rewrite Zlength_correct in H3'.
    rewrite <- H3'. rewrite Nat2Z.id.
    f_equal. apply firstn_all. }
  Exists (remove_vowels_list l). Exists j.
  replace (remove_vowels_prefix len l) with (remove_vowels_list l)
    by (symmetry; exact Hrvp).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app (remove_vowels_list l) (cons 0 nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. intros k0 Hk0. apply H7. exact Hk0.
    + dump_pre_spatial.
      assert (Hnozero: forall k, 0 <= k < Zlength l -> Znth k l 0 <> 0).
      { intros k0 Hk0. apply H7. rewrite <- H3. exact Hk0. }
      clear H7.
      assert (Hfilter: forall k, 0 <= k < Zlength (remove_vowels_list l) -> Znth k (remove_vowels_list l) 0 <> 0).
      { induction l as [|a l' IHl']; intros k0 Hk0.
        - unfold Zlength in Hk0. cbn in Hk0. destruct Hk0 as [Hk1 Hk2]. exfalso. lia.
        - simpl. destruct (is_vowel a) eqn:Ea.
        - destruct (is_vowel a) eqn:Ea; cbn.
          + destruct (Z.eqb k0 0) eqn:E0.
            * apply Z.eqb_eq in E0. subst. unfold Znth in *. simpl.
              specialize (Hnozero 0). simpl in Hnozero. destruct Hnozero as [Hnz _]. exact Hnz.
            * apply IHl'. intros k1 Hk1. apply Hnozero. lia. }
      exact Hfilter.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_51_spec.
      assert (Hbridge: forall c, 0 <= c <= 127 -> is_vowel c = is_vowel_nat (ascii_of c)).
      { intros c0 Hc0. unfold is_vowel, is_vowel_nat, ascii_of.
        destruct (Z.eqb c0 65) eqn:E1; [reflexivity | ].
        destruct (Z.eqb c0 69) eqn:E2; [reflexivity | ].
        destruct (Z.eqb c0 73) eqn:E3; [reflexivity | ].
        destruct (Z.eqb c0 79) eqn:E4; [reflexivity | ].
        destruct (Z.eqb c0 85) eqn:E5; [reflexivity | ].
        destruct (Z.eqb c0 97) eqn:E6; [reflexivity | ].
        destruct (Z.eqb c0 101) eqn:E7; [reflexivity | ].
        destruct (Z.eqb c0 105) eqn:E8; [reflexivity | ].
        destruct (Z.eqb c0 111) eqn:E9; [reflexivity | ].
        destruct (Z.eqb c0 117) eqn:E10; [reflexivity | ].
        apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; apply Z.eqb_eq in E3; apply Z.eqb_eq in E4.
        apply Z.eqb_eq in E5; apply Z.eqb_eq in E6; apply Z.eqb_eq in E7; apply Z.eqb_eq in E8.
        apply Z.eqb_eq in E9; apply Z.eqb_eq in E10.
        assert (Hto_nat: (Z.to_nat c0 < 256)%nat) by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia).
        pose proof (nat_ascii_embedding (Z.to_nat c0) Hto_nat) as Hnat.
        destruct (ascii_of_nat (Z.to_nat c0)) eqn:Eascii; simpl in *; try reflexivity.
        - assert (nat_of_ascii "A"%char = 65%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "E"%char = 69%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "I"%char = 73%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "O"%char = 79%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "U"%char = 85%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "a"%char = 97%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "e"%char = 101%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "i"%char = 105%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "o"%char = 111%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - assert (nat_of_ascii "u"%char = 117%nat) by reflexivity. rewrite H in Hnat. rewrite Eascii in Hnat. lia.
        - reflexivity. }
      assert (Hcr: char_range l) by exact H8. clear H8.
      induction l as [|a l' IHl'].
      - reflexivity.
      - simpl. destruct (is_vowel a) eqn:Ea.
        + apply Hbridge in Ea. rewrite Ea. simpl. reflexivity.
          destruct Hcr as [Hr1 Hr2]. split; lia.
        + apply Hbridge in Ea. rewrite Ea. simpl. f_equal. apply IHl'.
          destruct Hcr as [Hr1 Hr2]. split; intros i0 Hi0; apply Hr2; lia.
Qed.
