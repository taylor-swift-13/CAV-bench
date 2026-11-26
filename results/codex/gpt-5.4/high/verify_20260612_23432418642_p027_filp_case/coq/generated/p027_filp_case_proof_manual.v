Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260612_23432418642_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  rewrite (Zsublist_nil l 0 0) by lia.
  rewrite CharArray.full_empty.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&("n"))) # Int |-> len).
  - entailer!.
    unfold p027_filp_case.problem_27_spec.
    simpl.
    split.
    + reflexivity.
    + intros i c Hi _.
      lia.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
Admitted.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi_lt : i < Zlength l) by lia.
  assert (Hsub :
            sublist 0 (i + 1) l =
            sublist 0 i l ++ Znth i l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single i l) by lia.
    reflexivity.
  }
  assert (Hstring_app :
            forall xs ys : list Z,
              string_of_list (xs ++ ys) =
              (string_of_list xs ++ string_of_list ys)%string).
  {
    intros xs; induction xs as [|x xs IH]; intros ys; simpl; [reflexivity |].
    now rewrite IH.
  }
  Exists (out_prefix_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - rewrite app_Znth1 by lia.
    cancel (CharArray.full out (i + 1)
              (app out_prefix_2 (cons (Znth i l 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + lia.
    + split.
      * lia.
      * split.
        { assumption. }
        split.
        { assumption. }
        split.
        { assumption. }
        split.
        {
          intros k Hk.
          rewrite app_Znth1 by lia.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < i) -> Znth k out_prefix_2 0 <> 0) |- _ =>
              apply Hnz; lia
          end.
        }
        split.
        {
          rewrite Zlength_app, Zlength_cons, Zlength_nil.
          lia.
        }
        split.
        {
          rewrite Hsub.
          match goal with
          | Hspec : p027_filp_case.problem_27_spec (sublist 0 i l) out_prefix_2 |- _ =>
              unfold p027_filp_case.problem_27_spec in Hspec |- *;
              destruct Hspec as [Hspec_len Hspec]
          end.
          split.
          - rewrite !Hstring_app. simpl. rewrite Hspec_len. reflexivity.
          - intros j c Hj Hget.
            rewrite Hsub in Hget, Hj.
            rewrite !Hstring_app in Hget |- *.
            set (sin := string_of_list (sublist 0 i l)) in *.
            set (sout := string_of_list out_prefix_2) in *.
            simpl in Hj.
            destruct (lt_dec j (String.length sin)) as [Hlt | Hnlt].
            + rewrite <- (append_correct1 sin (String (ascii_of (Znth i l 0)) EmptyString) j Hlt) in Hget.
              specialize (Hspec j c Hlt Hget).
              destruct Hspec as [Hlow [Hup Hother]].
              split.
              * intros Hlowc.
                rewrite (append_correct1 sout (String (ascii_of (Znth i l 0)) EmptyString) j)
                  by (rewrite <- Hspec_len; exact Hlt).
                exact (Hlow Hlowc).
              * split.
                { intros Hupc.
                  rewrite (append_correct1 sout (String (ascii_of (Znth i l 0)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hup Hupc). }
                { intros Hotherc.
                  rewrite (append_correct1 sout (String (ascii_of (Znth i l 0)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hother Hotherc). }
            + assert (Hj_last : j = String.length sin)%nat.
              { rewrite app_length in Hj. simpl in Hj. lia. }
              rewrite Hj_last in Hget.
              rewrite <- (append_correct2 sin (String (ascii_of (Znth i l 0)) EmptyString) 0) in Hget.
              simpl in Hget.
              inversion Hget; subst c; clear Hget.
              split.
              * intros Hlowc.
                unfold p027_filp_case.IsLow in Hlowc.
                unfold ascii_of in *.
                assert (Hnat :
                          nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                          Z.to_nat (Znth i l 0)).
                {
                  apply nat_ascii_embedding.
                  apply Z2Nat.inj_lt; lia.
                }
                rewrite Hnat in Hlowc.
                lia.
              * split.
                { intros Hupc.
                  unfold p027_filp_case.IsUp in Hupc.
                  unfold ascii_of in *.
                  assert (Hnat :
                            nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                            Z.to_nat (Znth i l 0)).
                  {
                    apply nat_ascii_embedding.
                    apply Z2Nat.inj_lt; lia.
                  }
                  rewrite Hnat in Hupc.
                  lia. }
                { intros _.
                  rewrite <- Hspec_len in Hj_last.
                  rewrite Hj_last.
                  rewrite <- (append_correct2 sout (String (ascii_of (Znth i l 0)) EmptyString) 0).
                  simpl.
                  reflexivity. }
        }
        {
          intros k Hk.
          rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
          rewrite Z.sub_diag.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < len) -> Znth k l 0 <> 0) |- _ =>
              rewrite app_Znth1 by lia;
              apply Hnz; lia
          end.
        }
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hi_lt : i < Zlength l) by lia.
  assert (Hz :
            0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hrange : char_range l |- _ =>
        specialize (Hrange i);
        assert (0 <= i < Zlength l) by lia;
        specialize (Hrange H);
        exact Hrange
    end
  }
  assert (Hsub :
            sublist 0 (i + 1) l =
            sublist 0 i l ++ Znth i l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single i l) by lia.
    reflexivity.
  }
  assert (Hstring_app :
            forall xs ys : list Z,
              string_of_list (xs ++ ys) =
              (string_of_list xs ++ string_of_list ys)%string).
  {
    intros xs; induction xs as [|x xs IH]; intros ys; simpl; [reflexivity |].
    now rewrite IH.
  }
  Exists (out_prefix_2 ++ signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 :: nil).
  split_pure_spatial.
  - rewrite app_Znth1 by lia.
    cancel (CharArray.full out (i + 1)
              (app out_prefix_2
                 (cons (signed_last_nbits (Znth i l 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + lia.
    + split.
      * lia.
      * split.
        { assumption. }
        split.
        { assumption. }
        split.
        { assumption. }
        split.
        {
          intros k Hk.
          rewrite app_Znth1 by lia.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < i) -> Znth k out_prefix_2 0 <> 0) |- _ =>
              apply Hnz; lia
          end.
        }
        split.
        {
          rewrite Zlength_app, Zlength_cons, Zlength_nil.
          lia.
        }
        split.
        {
          rewrite Hsub.
          match goal with
          | Hspec : p027_filp_case.problem_27_spec (sublist 0 i l) out_prefix_2 |- _ =>
              unfold p027_filp_case.problem_27_spec in Hspec |- *;
              destruct Hspec as [Hspec_len Hspec]
          end.
          split.
          - rewrite !Hstring_app. simpl. rewrite Hspec_len. reflexivity.
          - intros j c Hj Hget.
            rewrite Hsub in Hget, Hj.
            rewrite !Hstring_app in Hget |- *.
            set (sin := string_of_list (sublist 0 i l)) in *.
            set (sout := string_of_list out_prefix_2) in *.
            simpl in Hj.
            destruct (lt_dec j (String.length sin)) as [Hlt | Hnlt].
            + rewrite <- (append_correct1 sin (String (ascii_of (Znth i l 0)) EmptyString) j Hlt) in Hget.
              specialize (Hspec j c Hlt Hget).
              destruct Hspec as [Hlow [Hup Hother]].
              split.
              * intros Hlowc.
                rewrite (append_correct1 sout
                           (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) j)
                  by (rewrite <- Hspec_len; exact Hlt).
                exact (Hlow Hlowc).
              * split.
                { intros Hupc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hup Hupc). }
                { intros Hotherc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hother Hotherc). }
            + assert (Hj_last : j = String.length sin)%nat.
              { rewrite app_length in Hj. simpl in Hj. lia. }
              rewrite Hj_last in Hget.
              rewrite <- (append_correct2 sin (String (ascii_of (Znth i l 0)) EmptyString) 0) in Hget.
              simpl in Hget.
              inversion Hget; subst c; clear Hget.
              split.
              * intros Hlowc.
                unfold p027_filp_case.IsLow in Hlowc.
                unfold ascii_of in *.
                assert (Hnat :
                          nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                          Z.to_nat (Znth i l 0)).
                {
                  apply nat_ascii_embedding.
                  apply Z2Nat.inj_lt; lia.
                }
                rewrite Hnat in Hlowc.
                lia.
              * split.
                { intros Hupc.
                  unfold p027_filp_case.IsUp in Hupc.
                  unfold ascii_of in *.
                  assert (Hnat :
                            nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                            Z.to_nat (Znth i l 0)).
                  {
                    apply nat_ascii_embedding.
                    apply Z2Nat.inj_lt; lia.
                  }
                  rewrite Hnat in Hupc.
                  lia. }
                { intros _.
                  rewrite <- Hspec_len in Hj_last.
                  rewrite Hj_last.
                  rewrite <- (append_correct2 sout
                                 (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) 0).
                  simpl.
                  rewrite signed_last_nbits_eq by lia.
                  reflexivity. }
        }
        {
          intros k Hk.
          rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
          rewrite Z.sub_diag.
          rewrite signed_last_nbits_eq by lia.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < len) -> Znth k l 0 <> 0) |- _ =>
              rewrite app_Znth1 by lia;
              apply Hnz; lia
          end.
        }
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hi_lt : i < Zlength l) by lia.
  assert (Hz :
            0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hrange : char_range l |- _ =>
        specialize (Hrange i);
        assert (0 <= i < Zlength l) by lia;
        specialize (Hrange H);
        exact Hrange
    end
  }
  assert (Hsub :
            sublist 0 (i + 1) l =
            sublist 0 i l ++ Znth i l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single i l) by lia.
    reflexivity.
  }
  assert (Hstring_app :
            forall xs ys : list Z,
              string_of_list (xs ++ ys) =
              (string_of_list xs ++ string_of_list ys)%string).
  {
    intros xs; induction xs as [|x xs IH]; intros ys; simpl; [reflexivity |].
    now rewrite IH.
  }
  Exists (out_prefix_2 ++ signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 :: nil).
  split_pure_spatial.
  - rewrite app_Znth1 by lia.
    cancel (CharArray.full out (i + 1)
              (app out_prefix_2
                 (cons (signed_last_nbits (Znth i l 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + lia.
    + split.
      * lia.
      * split.
        { assumption. }
        split.
        { assumption. }
        split.
        { assumption. }
        split.
        {
          intros k Hk.
          rewrite app_Znth1 by lia.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < i) -> Znth k out_prefix_2 0 <> 0) |- _ =>
              apply Hnz; lia
          end.
        }
        split.
        {
          rewrite Zlength_app, Zlength_cons, Zlength_nil.
          lia.
        }
        split.
        {
          rewrite Hsub.
          match goal with
          | Hspec : p027_filp_case.problem_27_spec (sublist 0 i l) out_prefix_2 |- _ =>
              unfold p027_filp_case.problem_27_spec in Hspec |- *;
              destruct Hspec as [Hspec_len Hspec]
          end.
          split.
          - rewrite !Hstring_app. simpl. rewrite Hspec_len. reflexivity.
          - intros j c Hj Hget.
            rewrite Hsub in Hget, Hj.
            rewrite !Hstring_app in Hget |- *.
            set (sin := string_of_list (sublist 0 i l)) in *.
            set (sout := string_of_list out_prefix_2) in *.
            simpl in Hj.
            destruct (lt_dec j (String.length sin)) as [Hlt | Hnlt].
            + rewrite <- (append_correct1 sin (String (ascii_of (Znth i l 0)) EmptyString) j Hlt) in Hget.
              specialize (Hspec j c Hlt Hget).
              destruct Hspec as [Hlow [Hup Hother]].
              split.
              * intros Hlowc.
                rewrite (append_correct1 sout
                           (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) j)
                  by (rewrite <- Hspec_len; exact Hlt).
                exact (Hlow Hlowc).
              * split.
                { intros Hupc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hup Hupc). }
                { intros Hotherc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hother Hotherc). }
            + assert (Hj_last : j = String.length sin)%nat.
              { rewrite app_length in Hj. simpl in Hj. lia. }
              rewrite Hj_last in Hget.
              rewrite <- (append_correct2 sin (String (ascii_of (Znth i l 0)) EmptyString) 0) in Hget.
              simpl in Hget.
              inversion Hget; subst c; clear Hget.
              split.
              * intros Hlowc.
                unfold p027_filp_case.IsLow in Hlowc.
                unfold ascii_of in *.
                assert (Hnat :
                          nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                          Z.to_nat (Znth i l 0)).
                {
                  apply nat_ascii_embedding.
                  apply Z2Nat.inj_lt; lia.
                }
                rewrite Hnat in Hlowc.
                lia.
              * split.
                { intros Hupc.
                  unfold p027_filp_case.IsUp in Hupc.
                  unfold ascii_of in *.
                  assert (Hnat :
                            nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                            Z.to_nat (Znth i l 0)).
                  {
                    apply nat_ascii_embedding.
                    apply Z2Nat.inj_lt; lia.
                  }
                  rewrite Hnat in Hupc.
                  lia. }
                { intros _.
                  rewrite <- Hspec_len in Hj_last.
                  rewrite Hj_last.
                  rewrite <- (append_correct2 sout
                                 (String (ascii_of (signed_last_nbits (Znth i l 0) 8)) EmptyString) 0).
                  simpl.
                  rewrite signed_last_nbits_eq by lia.
                  reflexivity. }
        }
        {
          intros k Hk.
          rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
          rewrite Z.sub_diag.
          rewrite signed_last_nbits_eq by lia.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < len) -> Znth k l 0 <> 0) |- _ =>
              rewrite app_Znth1 by lia;
              apply Hnz; lia
          end.
        }
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hi_lt : i < Zlength l) by lia.
  assert (Hz :
            0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hrange : char_range l |- _ =>
        specialize (Hrange i);
        assert (0 <= i < Zlength l) by lia;
        specialize (Hrange H);
        exact Hrange
    end
  }
  assert (Hsub :
            sublist 0 (i + 1) l =
            sublist 0 i l ++ Znth i l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single i l) by lia.
    reflexivity.
  }
  assert (Hstring_app :
            forall xs ys : list Z,
              string_of_list (xs ++ ys) =
              (string_of_list xs ++ string_of_list ys)%string).
  {
    intros xs; induction xs as [|x xs IH]; intros ys; simpl; [reflexivity |].
    now rewrite IH.
  }
  Exists (out_prefix_2 ++ (Znth i (app l (cons 0 nil)) 0 + 32) :: nil).
  split_pure_spatial.
  - rewrite app_Znth1 by lia.
    cancel (CharArray.full out (i + 1)
              (app out_prefix_2
                 (cons (Znth i l 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + lia.
    + split.
      * lia.
      * split.
        { assumption. }
        split.
        { assumption. }
        split.
        { assumption. }
        split.
        {
          intros k Hk.
          rewrite app_Znth1 by lia.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < i) -> Znth k out_prefix_2 0 <> 0) |- _ =>
              apply Hnz; lia
          end.
        }
        split.
        {
          rewrite Zlength_app, Zlength_cons, Zlength_nil.
          lia.
        }
        split.
        {
          rewrite Hsub.
          match goal with
          | Hspec : p027_filp_case.problem_27_spec (sublist 0 i l) out_prefix_2 |- _ =>
              unfold p027_filp_case.problem_27_spec in Hspec |- *;
              destruct Hspec as [Hspec_len Hspec]
          end.
          split.
          - rewrite !Hstring_app. simpl. rewrite Hspec_len. reflexivity.
          - intros j c Hj Hget.
            rewrite Hsub in Hget, Hj.
            rewrite !Hstring_app in Hget |- *.
            set (sin := string_of_list (sublist 0 i l)) in *.
            set (sout := string_of_list out_prefix_2) in *.
            simpl in Hj.
            destruct (lt_dec j (String.length sin)) as [Hlt | Hnlt].
            + rewrite <- (append_correct1 sin (String (ascii_of (Znth i l 0)) EmptyString) j Hlt) in Hget.
              specialize (Hspec j c Hlt Hget).
              destruct Hspec as [Hlow [Hup Hother]].
              split.
              * intros Hlowc.
                rewrite (append_correct1 sout
                           (String (ascii_of (Znth i l 0 + 32)) EmptyString) j)
                  by (rewrite <- Hspec_len; exact Hlt).
                exact (Hlow Hlowc).
              * split.
                { intros Hupc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (Znth i l 0 + 32)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hup Hupc). }
                { intros Hotherc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (Znth i l 0 + 32)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hother Hotherc). }
            + assert (Hj_last : j = String.length sin)%nat.
              { rewrite app_length in Hj. simpl in Hj. lia. }
              rewrite Hj_last in Hget.
              rewrite <- (append_correct2 sin (String (ascii_of (Znth i l 0)) EmptyString) 0) in Hget.
              simpl in Hget.
              inversion Hget; subst c; clear Hget.
              split.
              * intros Hlowc.
                unfold p027_filp_case.IsLow in Hlowc.
                unfold ascii_of in *.
                assert (Hnat :
                          nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                          Z.to_nat (Znth i l 0)).
                {
                  apply nat_ascii_embedding.
                  apply Z2Nat.inj_lt; lia.
                }
                rewrite Hnat in Hlowc.
                lia.
              * split.
                { intros _.
                  rewrite <- Hspec_len in Hj_last.
                  rewrite Hj_last.
                  rewrite <- (append_correct2 sout
                                 (String (ascii_of (Znth i l 0 + 32)) EmptyString) 0).
                  simpl.
                  unfold p027_filp_case.Lower, ascii_of.
                  assert (Hnat :
                            nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                            Z.to_nat (Znth i l 0)).
                  {
                    apply nat_ascii_embedding.
                    apply Z2Nat.inj_lt; lia.
                  }
                  rewrite Hnat.
                  assert ((65 <=? Z.to_nat (Znth i l 0))%nat = true).
                  { apply Nat.leb_le. apply Z2Nat.inj_le; lia. }
                  assert ((Z.to_nat (Znth i l 0) <=? 90)%nat = true).
                  { apply Nat.leb_le. apply Z2Nat.inj_le; lia. }
                  rewrite H, H0.
                  replace (Z.to_nat (Znth i l 0) + 32)%nat with
                    (Z.to_nat (Znth i l 0 + 32)) by lia.
                  reflexivity. }
                { intros [_ Hnotup].
                  exfalso.
                  apply Hnotup.
                  unfold p027_filp_case.IsUp, ascii_of.
                  assert (Hnat :
                            nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                            Z.to_nat (Znth i l 0)).
                  {
                    apply nat_ascii_embedding.
                    apply Z2Nat.inj_lt; lia.
                  }
                  rewrite Hnat.
                  split; apply Z2Nat.inj_le; lia. }
        }
        {
          intros k Hk.
          rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
          rewrite Z.sub_diag.
          lia.
        }
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hi_lt : i < Zlength l) by lia.
  assert (Hz :
            0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hrange : char_range l |- _ =>
        specialize (Hrange i);
        assert (0 <= i < Zlength l) by lia;
        specialize (Hrange H);
        exact Hrange
    end
  }
  assert (Hsub :
            sublist 0 (i + 1) l =
            sublist 0 i l ++ Znth i l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single i l) by lia.
    reflexivity.
  }
  assert (Hstring_app :
            forall xs ys : list Z,
              string_of_list (xs ++ ys) =
              (string_of_list xs ++ string_of_list ys)%string).
  {
    intros xs; induction xs as [|x xs IH]; intros ys; simpl; [reflexivity |].
    now rewrite IH.
  }
  Exists (out_prefix_2 ++ (Znth i (app l (cons 0 nil)) 0 - 32) :: nil).
  split_pure_spatial.
  - rewrite app_Znth1 by lia.
    cancel (CharArray.full out (i + 1)
              (app out_prefix_2
                 (cons (Znth i l 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + lia.
    + split.
      * lia.
      * split.
        { assumption. }
        split.
        { assumption. }
        split.
        { assumption. }
        split.
        {
          intros k Hk.
          rewrite app_Znth1 by lia.
          match goal with
          | Hnz : forall k : Z, ((0 <= k /\ k < i) -> Znth k out_prefix_2 0 <> 0) |- _ =>
              apply Hnz; lia
          end.
        }
        split.
        {
          rewrite Zlength_app, Zlength_cons, Zlength_nil.
          lia.
        }
        split.
        {
          rewrite Hsub.
          match goal with
          | Hspec : p027_filp_case.problem_27_spec (sublist 0 i l) out_prefix_2 |- _ =>
              unfold p027_filp_case.problem_27_spec in Hspec |- *;
              destruct Hspec as [Hspec_len Hspec]
          end.
          split.
          - rewrite !Hstring_app. simpl. rewrite Hspec_len. reflexivity.
          - intros j c Hj Hget.
            rewrite Hsub in Hget, Hj.
            rewrite !Hstring_app in Hget |- *.
            set (sin := string_of_list (sublist 0 i l)) in *.
            set (sout := string_of_list out_prefix_2) in *.
            simpl in Hj.
            destruct (lt_dec j (String.length sin)) as [Hlt | Hnlt].
            + rewrite <- (append_correct1 sin (String (ascii_of (Znth i l 0)) EmptyString) j Hlt) in Hget.
              specialize (Hspec j c Hlt Hget).
              destruct Hspec as [Hlow [Hup Hother]].
              split.
              * intros Hlowc.
                rewrite (append_correct1 sout
                           (String (ascii_of (Znth i l 0 - 32)) EmptyString) j)
                  by (rewrite <- Hspec_len; exact Hlt).
                exact (Hlow Hlowc).
              * split.
                { intros Hupc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (Znth i l 0 - 32)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hup Hupc). }
                { intros Hotherc.
                  rewrite (append_correct1 sout
                             (String (ascii_of (Znth i l 0 - 32)) EmptyString) j)
                    by (rewrite <- Hspec_len; exact Hlt).
                  exact (Hother Hotherc). }
            + assert (Hj_last : j = String.length sin)%nat.
              { rewrite app_length in Hj. simpl in Hj. lia. }
              rewrite Hj_last in Hget.
              rewrite <- (append_correct2 sin (String (ascii_of (Znth i l 0)) EmptyString) 0) in Hget.
              simpl in Hget.
              inversion Hget; subst c; clear Hget.
              split.
              * intros _.
                rewrite <- Hspec_len in Hj_last.
                rewrite Hj_last.
                rewrite <- (append_correct2 sout
                               (String (ascii_of (Znth i l 0 - 32)) EmptyString) 0).
                simpl.
                unfold p027_filp_case.Upper, ascii_of.
                assert (Hnat :
                          nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                          Z.to_nat (Znth i l 0)).
                {
                  apply nat_ascii_embedding.
                  apply Z2Nat.inj_lt; lia.
                }
                rewrite Hnat.
                assert ((97 <=? Z.to_nat (Znth i l 0))%nat = true).
                { apply Nat.leb_le. apply Z2Nat.inj_le; lia. }
                assert ((Z.to_nat (Znth i l 0) <=? 122)%nat = true).
                { apply Nat.leb_le. apply Z2Nat.inj_le; lia. }
                rewrite H, H0.
                replace (Z.to_nat (Znth i l 0) - 32)%nat with
                  (Z.to_nat (Znth i l 0 - 32)) by lia.
                reflexivity.
              * split.
                { intros Hupc.
                  unfold p027_filp_case.IsUp in Hupc.
                  unfold ascii_of in *.
                  assert (Hnat :
                            nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                            Z.to_nat (Znth i l 0)).
                  {
                    apply nat_ascii_embedding.
                    apply Z2Nat.inj_lt; lia.
                  }
                  rewrite Hnat in Hupc.
                  lia. }
                { intros [Hnotlow _].
                  exfalso.
                  apply Hnotlow.
                  unfold p027_filp_case.IsLow, ascii_of.
                  assert (Hnat :
                            nat_of_ascii (ascii_of_nat (Z.to_nat (Znth i l 0))) =
                            Z.to_nat (Znth i l 0)).
                  {
                    apply nat_ascii_embedding.
                    apply Z2Nat.inj_lt; lia.
                  }
                  rewrite Hnat.
                  split; apply Z2Nat.inj_le; lia. }
        }
        {
          intros k Hk.
          rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
          rewrite Z.sub_diag.
          lia.
        }
Qed.
