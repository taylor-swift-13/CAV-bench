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
From SimpleC.EE.CAV.verify_20260718_11482025342_p030_get_positive Require Import p030_get_positive_goal.
From SimpleC.EE.CAV.verify_20260718_11482025342_p030_get_positive Require Import p030_get_positive_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p030_get_positive.
Local Open Scope sac.

Lemma proof_of_get_positive_entail_wit_1_split_goal_1 : get_positive_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_get_positive_entail_wit_1_split_goal_2 : get_positive_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_get_positive_entail_wit_1 : get_positive_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input).
  - split_pures; dump_pre_spatial;
      match goal with
      | [ |- problem_30_prefix_z _ _ _ ] =>
          (unfold problem_30_prefix_z; reflexivity)
      | _ => first [ lia | assumption | reflexivity ]
      end.
Qed.

Lemma proof_of_get_positive_entail_wit_2_1_split_goal_1 : get_positive_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_get_positive_entail_wit_2_1_split_goal_2 : get_positive_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_get_positive_entail_wit_2_1 : get_positive_entail_wit_2_1.
Proof.
  pre_process.
  Exists (output_so_far_2 ++ (Znth i input 0 :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (output_so_far_2 ++ (Znth i input 0 :: nil))).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial;
      match goal with
      | [ |- problem_30_prefix_z _ _ _ ] =>
          (unfold problem_30_prefix_z in *;
           assert (Happ : forall (a b : list Z),
               filter_positive_30 (a ++ b) = filter_positive_30 a ++ filter_positive_30 b)
             by (induction a as [| z a' IHa]; intros b; simpl;
                 [ reflexivity | destruct (Z.ltb 0 z) eqn:E; simpl; rewrite IHa; reflexivity ]);
           assert (Hbr : firstn (Z.to_nat (i + 1)) input = sublist 0 (i + 1) input) by reflexivity;
           rewrite Hbr;
           rewrite (sublist_split 0 (i + 1) i input) by lia;
           rewrite (sublist_single 0 i input) by lia;
           assert (Hbr2 : sublist 0 i input = firstn (Z.to_nat i) input) by reflexivity;
           rewrite Hbr2;
           rewrite Happ;
           rewrite <- PreH13;
           assert (Hsingle : filter_positive_30 (Znth i input 0 :: nil) = Znth i input 0 :: nil)
             by (simpl; destruct (Z.ltb 0 (Znth i input 0)) eqn:E;
                 [ reflexivity | exfalso; apply Z.ltb_ge in E; lia ]);
           rewrite Hsingle; reflexivity)
      | [ |- Zlength (?a ++ ?b) = _ ] =>
          (rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH12; lia)
      | _ => first [ lia | assumption | reflexivity ]
      end.
Qed.

Lemma proof_of_get_positive_entail_wit_2_2_split_goal_1 : get_positive_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_get_positive_entail_wit_2_2 : get_positive_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_so_far_2.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_so_far_2).
    cancel (IntArray.undef_seg data output_size l_size_pre).
  - split_pures; dump_pre_spatial;
      match goal with
      | [ |- problem_30_prefix_z _ _ _ ] =>
          (unfold problem_30_prefix_z in *;
           assert (Happ : forall (a b : list Z),
               filter_positive_30 (a ++ b) = filter_positive_30 a ++ filter_positive_30 b)
             by (induction a as [| z a' IHa]; intros b; simpl;
                 [ reflexivity | destruct (Z.ltb 0 z) eqn:E; simpl; rewrite IHa; reflexivity ]);
           assert (Hbr : firstn (Z.to_nat (i + 1)) input = sublist 0 (i + 1) input) by reflexivity;
           rewrite Hbr;
           rewrite (sublist_split 0 (i + 1) i input) by lia;
           rewrite (sublist_single 0 i input) by lia;
           assert (Hbr2 : sublist 0 i input = firstn (Z.to_nat i) input) by reflexivity;
           rewrite Hbr2;
           rewrite Happ;
           rewrite <- PreH13;
           assert (Hsingle : filter_positive_30 (Znth i input 0 :: nil) = @nil Z)
             by (simpl; destruct (Z.ltb 0 (Znth i input 0)) eqn:E;
                 [ exfalso; apply Z.ltb_lt in E; lia | reflexivity ]);
           rewrite Hsingle; rewrite app_nil_r; reflexivity)
      | _ => first [ lia | assumption ]
      end.
Qed.

Lemma proof_of_get_positive_return_wit_1 : get_positive_return_wit_1.
Proof.
  pre_process.
  Right.
  Exists output_so_far output_size data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size).
    cancel (IntArray.seg data_2 0 output_size output_so_far).
    cancel (IntArray.undef_seg data_2 output_size l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input).
  - split_pures; dump_pre_spatial;
      match goal with
      | [ |- problem_30_spec_z _ _ ] =>
          (unfold problem_30_spec_z, problem_30_prefix_z in *;
           assert (Hi : i = l_size_pre) by lia;
           rewrite Hi in PreH12;
           assert (Hbr : firstn (Z.to_nat l_size_pre) input = sublist 0 l_size_pre input) by reflexivity;
           rewrite Hbr in PreH12;
           rewrite (sublist_self input l_size_pre) in PreH12 by lia;
           exact PreH12)
      | _ => first [ lia | assumption ]
      end.
Qed.
