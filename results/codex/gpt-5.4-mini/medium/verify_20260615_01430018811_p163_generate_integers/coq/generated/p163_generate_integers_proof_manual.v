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
From SimpleC.EE.CAV.verify_20260615_01430018811_p163_generate_integers Require Import p163_generate_integers_goal p163_generate_integers_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.

Lemma proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Proof.
  pre_process.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 10).
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel.
  - subst a_pre b_pre.
    unfold generate_bounds, generate_prefix.
    simpl.
    split_pures.
    + rewrite Z.min_l by lia. reflexivity.
    + rewrite Z.max_r by lia. reflexivity.
    + repeat (first [lia | reflexivity]).
    + unfold generate_prefix_list.
      unfold digit_candidates.
      simpl.
      assert (H2 : andb (a0 <=? 2) (2 <? a0) = false).
      { destruct (Z.leb a0 2) eqn:Hcmp;
        [apply Z.leb_le in Hcmp|apply Z.leb_gt in Hcmp];
        simpl in *; try lia.
      }
      assert (H4 : andb (a0 <=? 4) (4 <? a0) = false).
      { destruct (Z.leb a0 4) eqn:Hcmp;
        [apply Z.leb_le in Hcmp|apply Z.leb_gt in Hcmp];
        simpl in *; try lia.
      }
      assert (H6 : andb (a0 <=? 6) (6 <? a0) = false).
      { destruct (Z.leb a0 6) eqn:Hcmp;
        [apply Z.leb_le in Hcmp|apply Z.leb_gt in Hcmp];
        simpl in *; try lia.
      }
      assert (H8 : andb (a0 <=? 8) (8 <? a0) = false).
      { destruct (Z.leb a0 8) eqn:Hcmp;
        [apply Z.leb_le in Hcmp|apply Z.leb_gt in Hcmp];
        simpl in *; try lia.
      }
      rewrite H2, H4, H6, H8.
      cbn.
      reflexivity.
Qed.
