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
From SimpleC.EE.CAV.verify_20260626_00422531237_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process. subst.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold same_chars_prefix; intros; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    rewrite app_Znth1 by lia. reflexivity.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try solve [dump_pre_spatial; try lia; try eassumption].
    dump_pre_spatial.
    assert (Hmap : forall l : list Z,
              list_ascii_of_string (string_of_list l) = map ascii_of l).
    { induction l; simpl; [reflexivity | rewrite IHl; reflexivity]. }
    assert (Hin_range : forall (l : list Z) (z : Z),
              ascii_range l -> In z l -> 0 <= z < 256).
    { intros l z Hr Hin.
      destruct (@In_nth Z l z 0 Hin) as [m [Hm Hnth]].
      pose proof (Hr (Z.of_nat m)) as Hrange.
      unfold Znth in Hrange.
      rewrite Nat2Z.id in Hrange.
      rewrite Hnth in Hrange.
      apply Hrange.
      rewrite Zlength_correct. lia. }
    assert (Hascii_inj : forall x y,
              0 <= x < 256 -> 0 <= y < 256 -> ascii_of x = ascii_of y -> x = y).
    { intros x y Hx Hy Heq.
      unfold ascii_of in Heq.
      apply (f_equal nat_of_ascii) in Heq.
      rewrite !nat_ascii_embedding in Heq by lia.
      apply (f_equal Z.of_nat) in Heq.
      rewrite !Z2Nat.id in Heq by lia.
      exact Heq. }
    assert (Hin_chr_l0 : In chr l0).
    { rewrite H11. unfold Znth. apply nth_In.
      apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia. }
    assert (Hchr_range : 0 <= chr < 256) by (apply (Hin_range l0); assumption).
    unfold problem_54_spec, bool_of.
    rewrite !Hmap.
    simpl.
    split.
    + intros Hfalse. discriminate Hfalse.
    + intros Hall.
      exfalso.
      unfold char_in in H1.
      apply H1.
      specialize (Hall (ascii_of chr)) as [Hto _].
      assert (Hin_ascii0 : In (ascii_of chr) (map ascii_of l0)).
      { apply in_map. exact Hin_chr_l0. }
      specialize (Hto Hin_ascii0).
      apply in_map_iff in Hto.
      destruct Hto as [z [Hz Hzin]].
      assert (Hz_range : 0 <= z < 256) by (apply (Hin_range l1); assumption).
      assert (z = chr) by (apply Hascii_inj; try assumption; symmetry; assumption).
      subst z. exact Hzin.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try solve [dump_pre_spatial; try lia; try eassumption].
    dump_pre_spatial.
    unfold same_chars_prefix in *.
    intros k Hk.
    destruct (Z.eq_dec k i) as [Heq | Hneq].
    + subst k. rewrite <- H12. exact H2.
    + apply H19. lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_6 : p054_same_chars_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold same_chars_all, same_chars_prefix in *.
    intros k Hk. apply H14. lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_7 : p054_same_chars_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold same_chars_prefix; intros; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_8 : p054_same_chars_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    rewrite app_Znth1 by lia. reflexivity.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_9 : p054_same_chars_entail_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try solve [dump_pre_spatial; try lia; try eassumption].
    dump_pre_spatial.
    assert (Hmap : forall l : list Z,
              list_ascii_of_string (string_of_list l) = map ascii_of l).
    { induction l; simpl; [reflexivity | rewrite IHl; reflexivity]. }
    assert (Hin_range : forall (l : list Z) (z : Z),
              ascii_range l -> In z l -> 0 <= z < 256).
    { intros l z Hr Hin.
      destruct (@In_nth Z l z 0 Hin) as [m [Hm Hnth]].
      pose proof (Hr (Z.of_nat m)) as Hrange.
      unfold Znth in Hrange.
      rewrite Nat2Z.id in Hrange.
      rewrite Hnth in Hrange.
      apply Hrange.
      rewrite Zlength_correct. lia. }
    assert (Hascii_inj : forall x y,
              0 <= x < 256 -> 0 <= y < 256 -> ascii_of x = ascii_of y -> x = y).
    { intros x y Hx Hy Heq.
      unfold ascii_of in Heq.
      apply (f_equal nat_of_ascii) in Heq.
      rewrite !nat_ascii_embedding in Heq by lia.
      apply (f_equal Z.of_nat) in Heq.
      rewrite !Z2Nat.id in Heq by lia.
      exact Heq. }
    assert (Hin_chr_l1 : In chr l1).
    { rewrite H11. unfold Znth. apply nth_In.
      apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia. }
    assert (Hchr_range : 0 <= chr < 256) by (apply (Hin_range l1); assumption).
    unfold problem_54_spec, bool_of.
    rewrite !Hmap.
    simpl.
    split.
    + intros Hfalse. discriminate Hfalse.
    + intros Hall.
      exfalso.
      unfold char_in in H1.
      apply H1.
      specialize (Hall (ascii_of chr)) as [_ Hto].
      assert (Hin_ascii1 : In (ascii_of chr) (map ascii_of l1)).
      { apply in_map. exact Hin_chr_l1. }
      specialize (Hto Hin_ascii1).
      apply in_map_iff in Hto.
      destruct Hto as [z [Hz Hzin]].
      assert (Hz_range : 0 <= z < 256) by (apply (Hin_range l0); assumption).
      assert (z = chr) by (apply Hascii_inj; try assumption; symmetry; assumption).
      subst z. exact Hzin.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_10 : p054_same_chars_entail_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try solve [dump_pre_spatial; try lia; try eassumption].
    dump_pre_spatial.
    unfold same_chars_prefix in *.
    intros k Hk.
    destruct (Z.eq_dec k i) as [Heq | Hneq].
    + subst k. rewrite <- H12. exact H2.
    + apply H14. lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_12 : p054_same_chars_entail_wit_12.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try solve [dump_pre_spatial; try lia; try eassumption].
    + dump_pre_spatial.
      unfold same_chars_all, same_chars_prefix in *.
      intros k Hk. apply H15. lia.
    + dump_pre_spatial.
      assert (Hsame10 : same_chars_all l1 l0).
      { unfold same_chars_all, same_chars_prefix in *.
        intros k Hk. apply H15. lia. }
      assert (Hmap : forall l : list Z,
                list_ascii_of_string (string_of_list l) = map ascii_of l).
      { induction l; simpl; [reflexivity | rewrite IHl; reflexivity]. }
      assert (Hsame_In : forall (a b : list Z),
                same_chars_all a b -> forall z, In z a -> In z b).
      { intros a b Hsame z Hin.
        destruct (@In_nth Z a z 0 Hin) as [m [Hm Hnth]].
        unfold same_chars_all, same_chars_prefix, char_in in Hsame.
        specialize (Hsame (Z.of_nat m)).
        unfold Znth in Hsame.
        rewrite Nat2Z.id in Hsame.
        rewrite Hnth in Hsame.
        apply Hsame.
        rewrite Zlength_correct. lia. }
      unfold problem_54_spec, bool_of.
      rewrite !Hmap.
      simpl.
      split.
      * intros _ c. split; intros Hin.
        -- apply in_map_iff in Hin.
           destruct Hin as [z [Hz Hzin]].
           apply in_map_iff.
           exists z. split; [exact Hz | apply (Hsame_In l0 l1); assumption].
        -- apply in_map_iff in Hin.
           destruct Hin as [z [Hz Hzin]].
           apply in_map_iff.
           exists z. split; [exact Hz | apply (Hsame_In l1 l0); assumption].
      * intros _. reflexivity.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process.
  destruct H8 as [Hnz_len Hnz].
  split_pures; dump_pre_spatial; try lia; try assumption.
  - intros k Hk. apply Hnz. lia.
  - split; apply Hnz; lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process.
  destruct H12 as [Hnz_len Hnz].
  split_pures; dump_pre_spatial; try lia; try assumption.
  - intros k Hk. apply Hnz. lia.
  - split; apply Hnz; lia.
Qed.
