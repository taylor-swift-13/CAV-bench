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
From SimpleC.EE.CAV.verify_20260721_01193731465_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre).
    symmetry. apply Z.abs_eq. lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre).
    symmetry. apply Z.abs_neq. lia.
Qed.

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | H : compare_int_range _ _ |- _ =>
      assert (Hb : INT_MIN < Znth i game_l 0 - Znth i guess_l 0 <= INT_MAX)
        by (apply (H i);
            match goal with
            | H1 : 0 <= i, H2 : i < ?n, H3 : ?n = Zlength game_l |- _ => lia
            end)
    end; lia.
Qed.

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  match goal with H : game_size_pre = guess_size_pre |- _ => rewrite <- H in * end.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 game_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 game_size_pre).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre game_size_pre guess_l).
    cancel.
  - split_pures; dump_pre_spatial;
    first [ lia | assumption | reflexivity | compute; reflexivity
          | intros k Hk; lia ].
Qed.

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  pre_process.
  Exists (output_l_2 ++ (retval :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (output_l_2 ++ (retval :: nil))).
    cancel (IntArray.undef_seg data (i + 1) game_size_pre).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel.
  - split_pures; dump_pre_spatial;
    first [ lia | assumption
          | rewrite Zlength_app, Zlength_cons, Zlength_nil; lia
          | intros k Hk;
            destruct (Z_lt_ge_dec k i);
            [ rewrite app_Znth1 by lia;
              match goal with
              | H : forall _, (0 <= _ /\ _ < i) -> Znth _ output_l_2 0 = Zabs(_) |- _ =>
                apply (H k)
              end; lia
            | assert (k = i) by lia; subst k;
              rewrite app_Znth2 by lia;
              match goal with H : Zlength output_l_2 = i |- _ => rewrite H end;
              rewrite Z.sub_diag; simpl;
              match goal with H : retval = Zabs(_) |- _ => exact H end ] ].
Qed.

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2.
  Exists game_size_pre.
  Exists data_2.
  assert (Hi : i = game_size_pre) by lia.
  rewrite Hi in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 game_size_pre output_l_2).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (game_size_pre - 0) with game_size_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full data_2 game_size_pre output_l_2).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel.
  - split_pures; dump_pre_spatial;
    first [ assumption | reflexivity | lia
          | unfold problem_152_spec; split;
            [ match goal with H : problem_152_pre _ _ |- _ =>
                unfold problem_152_pre in H; exact H end
            | split; [ lia
              | intros j Hj;
                match goal with
                | H : forall _, (0 <= _ /\ _ < game_size_pre) -> Znth _ output_l_2 0 = Zabs(_) |- _ =>
                  apply (H j)
                end; lia ] ] ].
Qed.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | H : compare_int_range _ _ |- _ =>
      assert (Hb : INT_MIN < Znth i game_l 0 - Znth i guess_l 0 <= INT_MAX)
        by (apply (H i);
            match goal with
            | H1 : 0 <= i, H2 : i < ?n, H3 : ?n = Zlength game_l |- _ => lia
            end)
    end; lia.
Qed.
