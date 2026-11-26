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
From SimpleC.EE.CAV.verify_20260617_2150265717_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p027_filp_case.
Local Open Scope sac.

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  rewrite (CharArray.seg_empty retval 0 0).
  sep_apply CharArray.undef_full_to_undef_seg.
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n"))) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2 : p027_filp_case_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&( "w"))) # Int |-> Znth i (app l (cons 0 nil)) 0).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "i"))) # Int |-> i).
    cancel (((&( "n"))) # Int |-> len).
    cancel (((&( "str"))) # Ptr |-> str_pre).
    cancel (((&( "out"))) # Ptr |-> out).
    cancel (CharArray.seg out 0 i out_l).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hrange: char_range l |- _ =>
          pose proof (Hrange i ltac:(lia)) as Hi_range
      end.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hrange: char_range l |- _ =>
          pose proof (Hrange i ltac:(lia)) as Hi_range
      end.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3_1 : p027_filp_case_entail_wit_3_1.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H18 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact (H17 i ltac:(lia)).
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H19 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold flip_char.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_gt by lia.
        rewrite signed_last_nbits_eq by lia.
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3_2 : p027_filp_case_entail_wit_3_2.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial. exact H18.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H19 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact (H18 i ltac:(lia)).
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H20 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold flip_char.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_gt by lia.
        rewrite signed_last_nbits_eq by lia.
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3_3 : p027_filp_case_entail_wit_3_3.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H17 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        exact (H16 i ltac:(lia)).
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H18 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold flip_char.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_gt by lia.
        rewrite signed_last_nbits_eq by lia.
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3_4 : p027_filp_case_entail_wit_3_4.
Proof.
  pre_process.
  Exists (out_l_2 ++ (Znth i (app l (cons 0 nil)) 0 + 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ (Znth i (app l (cons 0 nil)) 0 + 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H18 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H19 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold flip_char.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_le by lia.
        rewrite signed_last_nbits_eq by lia.
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3_5 : p027_filp_case_entail_wit_3_5.
Proof.
  pre_process.
  Exists (out_l_2 ++ (Znth i (app l (cons 0 nil)) 0 - 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_l_2 ++ (Znth i (app l (cons 0 nil)) 0 - 32) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H17 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite Znth_app1 by lia. exact (H18 k ltac:(lia)).
      * assert (k = i) by lia. subst k.
        rewrite Znth_app2 by lia.
        rewrite Zlength_cons, Zlength_nil in *.
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl.
        unfold flip_char.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_le by lia.
        rewrite signed_last_nbits_eq by lia.
        reflexivity.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  rewrite sepcon_emp_equiv.
  sep_apply (CharArray.seg_to_full out 0 (len + 1) (app out_l_2 (cons 0 nil))).
  2: {
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_27_spec.
      split.
      * assert (Hlen_in : String.length (string_of_list l) = length l).
        { induction l; simpl; auto. }
        assert (Hlen_out : String.length (string_of_list out_l_2) = length out_l_2).
        { induction out_l_2; simpl; auto. }
        rewrite Hlen_in, Hlen_out.
        do 2 rewrite <- Zlength_correct.
        lia.
      * intros j c Hjlen Hjget.
        assert (Hjz : 0 <= Z.of_nat j < len).
        {
          assert (Hlen_in : String.length (string_of_list l) = length l).
          { induction l; simpl; auto. }
          rewrite Hlen_in in Hjlen.
          rewrite <- Zlength_correct in H6.
          lia.
        }
        assert (Hcin : c = ascii_of_nat (Z.to_nat (Znth (Z.of_nat j) l 0))).
        {
          clear -Hjget.
          revert j Hjget.
          induction l as [|x xs IH]; intros j Hjget.
          - inversion Hjget.
          - destruct j; simpl in *.
            + inversion Hjget. reflexivity.
            + apply IH. exact Hjget.
        }
        subst c.
        split.
        { intros Hlow.
          assert (Hout :
            Znth (Z.of_nat j) out_l_2 0 =
            signed_last_nbits (flip_char (Znth (Z.of_nat j) l 0)) 8)
            by (apply H10; lia).
          rewrite <- Hout.
          unfold flip_char.
          rewrite Z.leb_le.
          2: {
            destruct Hlow as [Hlo _].
            change (Z.of_nat (nat_of_ascii "a")) with 97 in Hlo.
            lia.
          }
          rewrite Z.leb_le.
          2: {
            destruct Hlow as [_ Hhi].
            change (Z.of_nat (nat_of_ascii "z")) with 122 in Hhi.
            lia.
          }
          rewrite signed_last_nbits_eq by lia.
          clear -Hout.
          revert j Hout.
          induction out_l_2 as [|y ys IH]; intros j Hout; destruct j; simpl in *.
          - inversion Hout. reflexivity.
          - inversion Hout.
          - inversion Hout.
          - apply IH. exact Hout.
        }
        split.
        { intros Hup.
          assert (Hout :
            Znth (Z.of_nat j) out_l_2 0 =
            signed_last_nbits (flip_char (Znth (Z.of_nat j) l 0)) 8)
            by (apply H10; lia).
          rewrite <- Hout.
          unfold flip_char.
          rewrite Z.leb_gt.
          2: {
            destruct Hup as [Hlo _].
            change (Z.of_nat (nat_of_ascii "A")) with 65 in Hlo.
            lia.
          }
          rewrite Z.leb_le.
          2: {
            destruct Hup as [Hlo _].
            change (Z.of_nat (nat_of_ascii "A")) with 65 in Hlo.
            lia.
          }
          rewrite Z.leb_le.
          2: {
            destruct Hup as [_ Hhi].
            change (Z.of_nat (nat_of_ascii "Z")) with 90 in Hhi.
            lia.
          }
          rewrite signed_last_nbits_eq by lia.
          clear -Hout.
          revert j Hout.
          induction out_l_2 as [|y ys IH]; intros j Hout; destruct j; simpl in *.
          - inversion Hout. reflexivity.
          - inversion Hout.
          - inversion Hout.
          - apply IH. exact Hout.
        }
        { intros Hneither.
          assert (Hout :
            Znth (Z.of_nat j) out_l_2 0 =
            signed_last_nbits (flip_char (Znth (Z.of_nat j) l 0)) 8)
            by (apply H10; lia).
          rewrite <- Hout.
          unfold flip_char.
          destruct Hneither as [Hnlow Hnup].
          destruct (Z_le_gt_dec 97 (Znth (Z.of_nat j) l 0)).
          - exfalso.
            apply Hnlow.
            change (nat_of_ascii "a") with 97%nat.
            change (nat_of_ascii "z") with 122%nat.
            split; lia.
          - rewrite Z.leb_gt by lia.
            destruct (Z_le_gt_dec 65 (Znth (Z.of_nat j) l 0)).
            + assert (Znth (Z.of_nat j) l 0 > 90).
              {
                destruct (match goal with
                          | Hrange: char_range l |- _ => Hrange (Z.of_nat j) Hjz
                          end) as [_ Hhi].
                lia.
              }
              rewrite Z.leb_le by lia.
              rewrite Z.leb_gt by lia.
              rewrite signed_last_nbits_eq by lia.
              clear -Hout.
              revert j Hout.
              induction out_l_2 as [|y ys IH]; intros j Hout; destruct j; simpl in *.
              * inversion Hout. reflexivity.
              * inversion Hout.
              * inversion Hout.
              * apply IH. exact Hout.
            + rewrite Z.leb_gt by lia.
              rewrite signed_last_nbits_eq by lia.
              clear -Hout.
              revert j Hout.
              induction out_l_2 as [|y ys IH]; intros j Hout; destruct j; simpl in *.
              * inversion Hout. reflexivity.
              * inversion Hout.
              * inversion Hout.
              * apply IH. exact Hout.
        }
Qed.
