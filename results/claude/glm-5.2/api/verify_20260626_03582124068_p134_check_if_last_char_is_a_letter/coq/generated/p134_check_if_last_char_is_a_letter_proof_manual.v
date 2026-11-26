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
From SimpleC.EE.CAV.verify_20260626_03582124068_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p134_check_if_last_char_is_a_letter.
Local Open Scope sac.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 : p134_check_if_last_char_is_a_letter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. simpl in Hf. discriminate. }
      { intro Hesl. destruct Hesl as [Hlen [Halpha [Hlen1 | Hspace]]].
        - exfalso. lia.
        - exfalso.
          assert (Hidx2 : 0 <= Zlength l - 2 < Zlength l) by lia.
          assert (Heq2 : Znth (Zlength l - 2) (app l (cons 0 nil)) 0 = Znth (Zlength l - 2) l 0).
          { apply app_Znth1. lia. }
          rewrite <- Heq2 in Hspace.
          rewrite <- Hrl in Hspace.
          congruence. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. simpl in Hf. discriminate. }
      { intro Hesl. destruct Hesl as [Hlen [Halpha [Hlen1 | Hspace]]].
        - exfalso. lia.
        - exfalso.
          assert (Hidx2 : 0 <= Zlength l - 2 < Zlength l) by lia.
          assert (Heq2 : Znth (Zlength l - 2) (app l (cons 0 nil)) 0 = Znth (Zlength l - 2) l 0).
          { apply app_Znth1. lia. }
          rewrite <- Heq2 in Hspace.
          rewrite <- Hrl in Hspace.
          congruence. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf.
        split.
        { lia. }
        { split.
          { assert (Hidx1 : 0 <= Zlength l - 1 < Zlength l) by lia.
            assert (Heq1 : Znth (Zlength l - 1) (app l (cons 0 nil)) 0 = Znth (Zlength l - 1) l 0) by (apply app_Znth1; lia).
            rewrite <- Heq1. rewrite <- Hrl.
            left. split; lia. }
          { right.
            assert (Hidx2 : 0 <= Zlength l - 2 < Zlength l) by lia.
            assert (Heq2 : Znth (Zlength l - 2) (app l (cons 0 nil)) 0 = Znth (Zlength l - 2) l 0) by (apply app_Znth1; lia).
            rewrite <- Heq2. rewrite <- Hrl.
            assumption. } } }
      { intro Hjunk. reflexivity. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf.
        split.
        { lia. }
        { split.
          { assert (Hidx1 : 0 <= Zlength l - 1 < Zlength l) by lia.
            assert (Heq1 : Znth (Zlength l - 1) (app l (cons 0 nil)) 0 = Znth (Zlength l - 1) l 0) by (apply app_Znth1; lia).
            rewrite <- Heq1. rewrite <- Hrl.
            right. split; lia. }
          { right.
            assert (Hidx2 : 0 <= Zlength l - 2 < Zlength l) by lia.
            assert (Heq2 : Znth (Zlength l - 2) (app l (cons 0 nil)) 0 = Znth (Zlength l - 2) l 0) by (apply app_Znth1; lia).
            rewrite <- Heq2. rewrite <- Hrl.
            assumption. } } }
      { intro Hjunk. reflexivity. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf.
        split.
        { lia. }
        { split.
          { assert (Hidx1 : 0 <= Zlength l - 1 < Zlength l) by lia.
            assert (Heq1 : Znth (Zlength l - 1) (app l (cons 0 nil)) 0 = Znth (Zlength l - 1) l 0) by (apply app_Znth1; lia).
            rewrite <- Heq1. rewrite <- Hrl.
            left. split; lia. }
          { left. lia. } } }
      { intro Hjunk. reflexivity. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf.
        split.
        { lia. }
        { split.
          { assert (Hidx1 : 0 <= Zlength l - 1 < Zlength l) by lia.
            assert (Heq1 : Znth (Zlength l - 1) (app l (cons 0 nil)) 0 = Znth (Zlength l - 1) l 0) by (apply app_Znth1; lia).
            rewrite <- Heq1. rewrite <- Hrl.
            right. split; lia. }
          { left. lia. } } }
      { intro Hjunk. reflexivity. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. simpl in Hf. discriminate. }
      { intro Hesl. destruct Hesl as [Hlen [Halpha [Hlen1 | Hspace]]]; exfalso;
        assert (Hidx1 : 0 <= Zlength l - 1 < Zlength l) by lia;
        assert (Heq1 : Znth (Zlength l - 1) (app l (cons 0 nil)) 0 = Znth (Zlength l - 1) l 0) by (apply app_Znth1; lia);
        destruct Halpha as [[Hlo Thi] | [Hlo Thi]];
        rewrite <- Heq1 in Thi; rewrite <- Hrl in Thi; lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. simpl in Hf. discriminate. }
      { intro Hesl. destruct Hesl as [Hlen [Halpha [Hlen1 | Hspace]]]; exfalso;
        assert (Hidx1 : 0 <= Zlength l - 1 < Zlength l) by lia;
        assert (Heq1 : Znth (Zlength l - 1) (app l (cons 0 nil)) 0 = Znth (Zlength l - 1) l 0) by (apply app_Znth1; lia);
        destruct Halpha as [[Hlo Thi] | [Hlo Thi]];
        rewrite <- Heq1 in Hlo; rewrite <- Heq1 in Thi;
        rewrite <- Hrl in Hlo; rewrite <- Hrl in Thi; lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 : p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrl : retval = Zlength l) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. simpl in Hf. discriminate. }
      { intro Hesl. destruct Hesl as [Hlen [Halpha [Hlen1 | Hspace]]]; exfalso;
        assert (Hidx1 : 0 <= Zlength l - 1 < Zlength l) by lia;
        assert (Heq1 : Znth (Zlength l - 1) (app l (cons 0 nil)) 0 = Znth (Zlength l - 1) l 0) by (apply app_Znth1; lia);
        destruct Halpha as [[Hlo Thi] | [Hlo Thi]];
        rewrite <- Heq1 in Hlo; rewrite <- Heq1 in Thi;
        rewrite <- Hrl in Hlo; rewrite <- Hrl in Thi; lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 : p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. simpl in Hf. discriminate. }
      { intro Hesl. destruct Hesl as [Hlen [Halpha [Hlen1 | Hspace]]]; exfalso; lia. }
Qed.
