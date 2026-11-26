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
From SimpleC.EE.CAV.verify_20260615_11121126051_p027_filp_case Require Import p027_filp_case_goal.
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
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (&("n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + intros k Hk. lia.
    + intros k Hk. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag.
        simpl.
        reflexivity.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        reflexivity.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        dump_pre_spatial.
        pose proof (H11 i) as Hrange.
        assert (0 <= Znth i l 0 <= 127) by (apply Hrange; lia).
        rewrite signed_last_nbits_eq by lia.
        lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        reflexivity.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        dump_pre_spatial.
        pose proof (H9 i) as Hrange.
        assert (0 <= Znth i l 0 <= 127) by (apply Hrange; lia).
        rewrite signed_last_nbits_eq by lia.
        lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        reflexivity.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        reflexivity.
    + intros k Hk.
      assert (Hlt_or_eq : k < i \/ k = i) by lia.
      destruct Hlt_or_eq as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
        dump_pre_spatial; auto.
      * rewrite Znth_app2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Z.sub_diag. simpl.
        dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3 : p027_filp_case_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (&("i") # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out len out_l_2).
    cancel (CharArray.undef_seg out len (len + 1)).
  - split_pures; try assumption; try lia.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  rewrite sepcon_emp_equiv.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H1.
    + unfold problem_27_spec.
      split.
      * assert (Hstrlen : forall xs, String.length (string_of_list xs) = length xs).
        { induction xs; simpl; auto. }
        rewrite !Hstrlen.
        rewrite Zlength_correct in H1.
        lia.
      * intros idx c Hidx Hget.
        assert (Hin :
          c = ascii_of_nat (Z.to_nat (Znth (Z.of_nat idx) l 0))).
        {
          revert idx Hidx Hget.
          induction l as [|x xs IH]; intros idx Hidx Hget.
          - inversion Hidx.
          - destruct idx.
            + simpl in Hget. inversion Hget. reflexivity.
            + simpl in Hget.
              eapply IH; eauto.
        }
        subst c.
        split.
        { intros Hlow.
          split; [intros Hup|].
          - exfalso.
            destruct Hlow as [Hla Hlb], Hup as [Hua Hub].
            lia.
          - intros _.
            admit.
        }
Admitted.
