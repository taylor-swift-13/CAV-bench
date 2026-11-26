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
From SimpleC.EE.CAV.verify_20260721_02011726907_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
From SimpleC.EE.CAV.verify_20260721_02011726907_p132_is_nested Require Import p132_is_nested_lib.
Local Open Scope sac.

(* Solve the subseq_state_prefix preservation goal for entail_wit_2_* *)
Ltac solve_prefix_goal :=
  first [ (rewrite subseq_state_prefix_zero; reflexivity)
        | (
  try (match goal with
       | H : Znth ?i0 ?full 0 = ?v, Hlen : Zlength ?l0 = ?n, Hilt : ?i0 < ?n |- _ =>
         assert (i0 < Zlength l0) by lia; rewrite app_Znth1 in H by lia
       | H : Znth ?i0 ?full 0 <> ?v, Hlen : Zlength ?l0 = ?n, Hilt : ?i0 < ?n |- _ =>
         assert (i0 < Zlength l0) by lia; rewrite app_Znth1 in H by lia
       end);
  try (match goal with
       | Hst0 : ?st <> 0, Hst1 : ?st <> 1, Hst2 : ?st <> 2, Hst3 : ?st <> 3,
         Hle : 0 <= ?st, Hge : ?st <= 4 |- _ =>
         assert (Hst4 : st = 4) by lia; rewrite Hst4 in *
       end);
  match goal with
  | Hi : 0 <= ?i0, Hlen : Zlength ?l0 = ?n, Hilt : ?i0 < ?n |- _ =>
    assert (Hstep : subseq_state_prefix (i0 + 1) l0 = subseq_step (subseq_state_prefix i0 l0) (Znth i0 l0 0))
      by (apply subseq_state_prefix_step; lia);
    rewrite Hstep
  end;
  match goal with Hpre : ?st = subseq_state_prefix ?i0 ?l0 |- _ => rewrite <- Hpre end;
  try (match goal with Hst : ?st = ?k |- context [?st] => subst st end);
  first [ match goal with Hchr : Znth ?i0 ?l0 0 = 91 |- context [Znth ?i0 ?l0 0] =>
            rewrite Hchr; unfold subseq_step; cbn; reflexivity end
        | match goal with Hchr : Znth ?i0 ?l0 0 = 93 |- context [Znth ?i0 ?l0 0] =>
            rewrite Hchr; unfold subseq_step; cbn; reflexivity end
        | match goal with Hchr : Znth ?i0 ?l0 0 <> 91 |- _ =>
            unfold subseq_step; cbn;
            destruct (Z.eqb (Znth i0 l0 0) 91) eqn:E;
            [ apply Z.eqb_eq in E; exfalso; apply Hchr; exact E
            | reflexivity ] end
        | match goal with Hchr : Znth ?i0 ?l0 0 <> 93 |- _ =>
            unfold subseq_step; cbn;
            destruct (Z.eqb (Znth i0 l0 0) 93) eqn:E;
            [ apply Z.eqb_eq in E; exfalso; apply Hchr; exact E
            | reflexivity ] end
        | (unfold subseq_step; cbn; reflexivity)
        ]
        )].

(* entail_wit_1: loop invariant initialization *)
Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - match goal with H : retval = ?v |- _ => subst retval end.
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_1: state=0, chr=91 -> new state=1 *)
Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_2: state=0, chr<>91 -> state unchanged (0) *)
Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_3: state=1, chr=91 -> new state=2 *)
Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_4: state=1, chr<>91 -> state unchanged (1) *)
Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_5: state=2, chr=93 -> new state=3 *)
Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_6: state=2, chr<>93 -> state unchanged (2) *)
Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_7: state=3, chr=93 -> new state=4 *)
Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_8: state=3, chr<>93 -> state unchanged (3) *)
Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* entail_wit_2_9: state not 0,1,2,3 (so state=4) -> state unchanged (4) *)
Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try auto; try solve_prefix_goal.
Qed.

(* return_wit_1: state<>4, return 0 *)
Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try assumption; try auto; try solve_prefix_goal.
    unfold problem_132_spec, bool_of.
    replace (Z.eqb 0 1) with false by reflexivity.
    split.
    { discriminate. }
    intros Hfour.
    match goal with
    | Hpre : ?st = subseq_state_prefix ?i0 ?l0,
      Hne4 : ?st <> 4,
      Hlen : Zlength ?l0 = ?n |- _ =>
      assert (Hi : i0 = Zlength l0) by lia;
      rewrite Hi in Hpre;
      rewrite subseq_state_prefix_Zlength in Hpre;
      rewrite <- Hpre in Hfour;
      apply Hne4 in Hfour; contradiction
    end.
Qed.

(* return_wit_2: state=4, return 1 *)
Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - apply derivable1_refl.
  - split_pures; dump_pre_spatial; try lia; try assumption; try auto; try solve_prefix_goal.
    unfold problem_132_spec, bool_of.
    replace (Z.eqb 1 1) with true by reflexivity.
    split.
    { intros _.
      match goal with
      | Hpre : ?st = subseq_state_prefix ?i0 ?l0,
        Hst4 : ?st = 4,
        Hlen : Zlength ?l0 = ?n |- _ =>
        assert (Hi : i0 = Zlength l0) by lia;
        rewrite Hi in Hpre;
        rewrite subseq_state_prefix_Zlength in Hpre;
        rewrite Hpre in Hst4; exact Hst4
      end. }
    { intros Hcontra; reflexivity. }
Qed.
