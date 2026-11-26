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
From SimpleC.EE.CAV.verify_20260710_10013532401_p143_words_in_sentence Require Import p143_words_in_sentence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p143_words_in_sentence.
Local Open Scope sac.

Lemma proof_of_is_prime_len_entail_wit_1 : is_prime_len_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold prime_loop_state.
    split.
    + intros Hc. lia.
    + intros [d [[Hd1 Hd2] _]]. lia.
Qed.

Lemma proof_of_is_prime_len_entail_wit_2_1 : is_prime_len_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold prime_loop_state.
    split.
    + intros _.
      exists j.
      split; [lia | exact H].
    + intros _. reflexivity.
Qed.

Lemma proof_of_is_prime_len_entail_wit_2_2 : is_prime_len_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold prime_loop_state in *.
    destruct H7 as [Hforward Hbackward].
    split.
    + intros Hcomp.
      apply Hforward in Hcomp.
      destruct Hcomp as [d [[Hd1 Hd2] Hdrem]].
      exists d.
      split; [lia | exact Hdrem].
    + intros [d [[Hd1 Hd2] Hdrem]].
      apply Hbackward.
      destruct (Z_lt_ge_dec d j) as [Hdlt | Hdge].
      * exists d.
        split; [lia | exact Hdrem].
      * assert (d = j) by lia.
        subst d.
        exfalso.
        apply H.
        exact Hdrem.
Qed.

Lemma proof_of_is_prime_len_return_wit_1 : is_prime_len_return_wit_1.
Proof. Admitted.

Lemma proof_of_is_prime_len_return_wit_2 : is_prime_len_return_wit_2.
Proof. Admitted.

Lemma proof_of_is_prime_len_return_wit_3 : is_prime_len_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold prime_len_flag, is_prime_bool.
    assert (len_pre = 0 \/ len_pre = 1) by lia.
    destruct H2 as [-> | ->]; reflexivity.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_1 : p143_words_in_sentence_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p143_words_in_sentence_entail_wit_3 : p143_words_in_sentence_entail_wit_3.
Proof. Admitted.

Lemma proof_of_p143_words_in_sentence_entail_wit_4 : p143_words_in_sentence_entail_wit_4.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full sentence_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out out_len out_l_2).
    cancel (CharArray.undef_seg out out_len (len + 2)).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      match goal with
      | Hout : _ = words_in_sentence_prefix _ _ |- _ =>
          first [exact Hout | symmetry; exact Hout]
      end.
    + dump_pre_spatial.
      unfold word_start.
      match goal with
      | Hscan : scan_ready _ _ _ |- _ =>
          unfold scan_ready in Hscan;
          destruct Hscan as [-> | [Hi | [Hspace | Hprev]]]
      end.
      * left; reflexivity.
      * exfalso; lia.
      * exfalso.
        match goal with
        | Hnz : Znth _ _ _ <> 32 |- _ => apply Hnz
        end.
        exact Hspace.
      * right; exact Hprev.
    + dump_pre_spatial.
      unfold word_chars.
      intros p Hp.
      lia.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_5 : p143_words_in_sentence_entail_wit_5.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full sentence_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out out_len out_l_2).
    cancel (CharArray.undef_seg out out_len (len + 2)).
  - repeat split_pures.
    all: try (dump_pre_spatial; auto; lia).
    + dump_pre_spatial.
      unfold word_chars in *.
      intros p Hp.
      destruct (Z.eq_dec p i) as [-> | Hneq].
      * exact H.
      * match goal with
        | Hwc : forall q : Z, _ -> _ |- _ => apply Hwc
        end.
        lia.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_6_1 : p143_words_in_sentence_entail_wit_6_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full sentence_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out out_len out_l_2).
    cancel (CharArray.undef_seg out out_len (len + 2)).
  - repeat split_pures.
    all: try (dump_pre_spatial; auto; lia).
    + dump_pre_spatial.
      destruct (Z_lt_ge_dec start i) as [Hlt | Hge].
      * exact Hlt.
      * assert (start = i) by lia.
        subst i.
        exfalso.
        match goal with
        | Hspace : Znth _ _ _ = 32, Hnz : Znth _ _ _ <> 32 |- _ =>
            apply Hnz; exact Hspace
        end.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_8_1 : p143_words_in_sentence_entail_wit_8_1.
Proof.
  pre_process.
  assert (Hout_len0 : out_len = 0) by lia.
  assert (Hlen0 : Zlength out_l = 0) by lia.
  assert (Hcopy0 : word_copy_prefix start 0 l = out_l).
  { unfold word_copy_prefix.
    rewrite <- H13.
    rewrite Hlen0.
    simpl.
    rewrite Zsublist_nil by lia.
    simpl.
    rewrite app_nil_r.
    reflexivity.
  }
  subst out_len.
  split_pure_spatial.
  - rewrite Hcopy0.
    cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite Hcopy0.
    reflexivity.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_8_2 : p143_words_in_sentence_entail_wit_8_2.
Proof.
  pre_process.
  assert (Hcopy0 : word_copy_prefix start 0 l = app out_l (cons 32 nil)).
  { unfold word_copy_prefix.
    match goal with
    | Hout : out_l = words_in_sentence_prefix _ _ |- _ => rewrite <- Hout
    end.
    assert (Hzero : Z.eqb (Zlength out_l) 0 = false).
    { apply Z.eqb_neq. lia. }
    rewrite Hzero.
    rewrite Zsublist_nil by lia.
    simpl.
    reflexivity.
  }
  split_pure_spatial.
  - rewrite Hcopy0.
    cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite Hcopy0.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_9 : p143_words_in_sentence_entail_wit_9.
Proof.
  pre_process.
  subst copy_start.
  assert (Hselected_split_aux_bound :
            forall cur rest,
              Zlength
                (join_words
                   (filter
                      (fun w => Z.eqb (prime_len_flag (Zlength w)) 1)
                      (split_words_z_aux cur rest))) <=
              Zlength cur + Zlength rest).
  { intros cur rest.
    revert cur.
    induction rest as [|a rest IH]; intros cur; simpl.
    - destruct cur as [|c cur']; simpl.
      + lia.
      + destruct (Z.eqb (prime_len_flag (Zlength (rev cur' ++ c :: nil))) 1) eqn:Hkeep;
          simpl.
        * 
          rewrite Zlength_app, Zlength_cons, Zlength_nil.
          repeat rewrite Zlength_correct.
          rewrite length_rev.
          simpl.
          lia.
        *
          try rewrite Zlength_nil in *.
          try rewrite Zlength_cons in *.
          simpl in *.
          pose proof (Zlength_nonneg cur') as Hcur_nonneg.
          lia.
    - destruct (Z.eqb a 32) eqn:Ha.
      + destruct cur as [|c cur']; simpl.
        * specialize (IH nil).
          try rewrite Zlength_nil in IH.
          try rewrite Zlength_nil.
          try rewrite Zlength_cons.
          simpl.
          lia.
        * remember (split_words_z_aux nil rest) as ws eqn:Hws.
          remember
            (filter
               (fun w => Z.eqb (prime_len_flag (Zlength w)) 1)
               ws) as sel eqn:Hsel.
          destruct (Z.eqb (prime_len_flag (Zlength (rev cur' ++ c :: nil))) 1) eqn:Hkeep;
            simpl.
          -- destruct sel as [|u us]; simpl.
             ++
                rewrite Zlength_app, Zlength_cons.
                try rewrite Zlength_nil.
                repeat rewrite Zlength_correct.
                rewrite length_rev.
                simpl.
                lia.
             ++ subst ws.
                specialize (IH nil).
                rewrite <- Hsel in IH.
                change
                  (match us with
                   | nil => u
                   | _ :: _ => u ++ 32 :: join_words us
                   end) with (join_words (u :: us)).
                rewrite Zlength_app, Zlength_app, Zlength_cons, Zlength_cons, Zlength_nil.
                repeat rewrite Zlength_correct in *.
                rewrite length_rev in *.
                simpl in *.
                lia.
          -- subst sel ws.
             specialize (IH nil).
             try rewrite Zlength_nil in IH.
             try rewrite Zlength_nil.
             rewrite Zlength_cons in *.
             pose proof (Zlength_nonneg cur') as Hcur_nonneg.
             simpl in *.
             eapply Z.le_trans.
             * exact IH.
             * lia.
      + specialize (IH (a :: cur)).
        simpl in IH.
        lia.
  }
  assert (Houtput_bound :
            forall s, Zlength (words_in_sentence_output s) <= Zlength s).
  { intro s.
    unfold words_in_sentence_output, selected_words.
    unfold split_words.
    specialize (Hselected_split_aux_bound nil s).
    simpl in Hselected_split_aux_bound.
    exact Hselected_split_aux_bound.
  }
  split_pure_spatial.
  - replace (out_len - out_len) with 0 by lia.
    cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      assert (Hcopy_bound : Zlength (word_copy_prefix start 0 l) <= start + 1).
      { unfold word_copy_prefix.
        assert (Hprefix : Zlength (words_in_sentence_prefix start l) <= start).
        { unfold words_in_sentence_prefix.
          apply Houtput_bound.
        }
        rewrite Zsublist_nil by lia.
        destruct (Z.eqb (Zlength (words_in_sentence_prefix start l)) 0); simpl.
        - rewrite Zlength_app, Zlength_nil.
          lia.
        - rewrite Zlength_app, Zlength_cons, Zlength_nil.
          lia.
      }
      rewrite <- H10.
      eapply Z.le_trans.
      * apply Hcopy_bound.
      * lia.
    + dump_pre_spatial.
      replace (out_len - out_len) with 0 by lia.
      exact H10.
    + dump_pre_spatial.
      exact H11.
    + dump_pre_spatial.
      exact H12.
    + dump_pre_spatial.
      exact H13.
Qed.

Lemma proof_of_p143_words_in_sentence_entail_wit_10 : p143_words_in_sentence_entail_wit_10.
Proof. Admitted.

Lemma proof_of_p143_words_in_sentence_entail_wit_11_1 : p143_words_in_sentence_entail_wit_11_1.
Proof. Admitted.

Lemma proof_of_p143_words_in_sentence_entail_wit_11_2 : p143_words_in_sentence_entail_wit_11_2.
Proof. Admitted.

Lemma proof_of_p143_words_in_sentence_return_wit_1 : p143_words_in_sentence_return_wit_1.
Proof. Admitted.
