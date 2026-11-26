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
From SimpleC.EE.CAV.verify_20260629_111334512_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260629_111334512_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof.
  intros str_pre str_l retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  dump_pre_spatial. rewrite PreH4. apply string_length_nonneg.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof.
  left.
  intros str_pre str_l retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  split_pures; [ dump_pre_spatial; rewrite PreH2; lia | dump_pre_spatial; rewrite PreH2; apply string_length_nonneg ].
Qed.

Lemma proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil (@list Z)) (@nil Z).
  split_pure_spatial; [ unfold prefix_rows_heap_14, store_string; simpl;
      sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 retval); entailer!;
      sep_apply_r_atomic (PtrArray.full_to_seg retval_3 0 (@nil Z)); rewrite PtrArray.full_empty; entailer!
    | split_pures; dump_pre_spatial;
      try assumption; try lia; try (simpl; reflexivity);
      try (rewrite PreH3; apply string_length_nonneg);
      try (unfold prefix_rows_state_14, prefix_rows_14, prefix_payloads_nat_14; simpl;
           repeat split; auto using string_length_nonneg with zarith; try reflexivity) ].
Qed.

Lemma proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Proof.
  pre_process.
  Exists (sublist (i + 1) (string_length str_l + 1) (c_string str_l)) output_rows_2 output_ptrs_2.
  split_pure_spatial; [
    sep_apply_l_atomic (CharArray.full_split_to_seg str_pre (i + 1) (string_length str_l + 1) (c_string str_l));
      [ dump_pre_spatial; lia |
        sep_apply_l_atomic (CharArray.seg_to_full str_pre 0 (i + 1) (sublist 0 (i + 1) (c_string str_l)));
        sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg retval (i + 1) (i + 2));
          [ dump_pre_spatial; lia |
            sep_apply_l_atomic (CharArray.undef_seg_to_undef_full retval 0 (i + 1));
            entailer!;
            replace (str_pre + 0 * sizeof (CHAR)) with str_pre by lia;
            replace (retval + 0 * sizeof (CHAR)) with retval by lia;
            replace (i + 1 - 0) with (i + 1) by lia;
            entailer!;
            assert (Hsub : sublist 0 (i + 1) (c_string str_l) = prefix_row_payload_14 str_l i)
              by (unfold c_string, prefix_row_payload_14; apply sublist_split_app_l; unfold string_length in *; lia);
            rewrite Hsub; entailer! ] ]
  | split_pures; dump_pre_spatial;
      try (solve [ assumption ]);
      try (solve [ lia ]);
      try (solve [ simpl; reflexivity ]);
      try (solve [ unfold prefix_row_payload_14; apply Zlength_sublist0; unfold string_length in *; split; lia ]);
      try (solve [ unfold all_ascii, prefix_row_payload_14; intros k Hk;
                   assert (Hlen : Zlength (sublist 0 (i + 1) str_l) = i + 1)
                     by (apply Zlength_sublist0; unfold string_length in *; split; lia);
                   rewrite Hlen in Hk; rewrite Znth_sublist0 by lia;
                   apply (proj1 PreH13 k); unfold string_length in *; lia ]);
      try (solve [ assert (Hself : sublist 0 (string_length str_l + 1) (c_string str_l) = c_string str_l)
                     by (apply sublist_self; unfold c_string, string_length in *; rewrite Zlength_app; simpl; lia);
                   assert (Hsub3 : sublist 0 (i + 1) (c_string str_l) = prefix_row_payload_14 str_l i)
                     by (unfold c_string, prefix_row_payload_14; apply sublist_split_app_l; unfold string_length in *; lia);
                   rewrite <- Hsub3;
                   rewrite <- (sublist_split 0 (string_length str_l + 1) (i + 1) (c_string str_l))
                     by (unfold c_string, string_length in *; rewrite Zlength_app; simpl; lia);
                   rewrite Hself; reflexivity ])].
Qed.

Lemma proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Proof. Admitted.

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof. Admitted.
