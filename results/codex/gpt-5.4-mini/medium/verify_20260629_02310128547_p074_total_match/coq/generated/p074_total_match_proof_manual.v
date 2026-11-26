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
From SimpleC.EE.CAV.verify_20260629_02310128547_p074_total_match Require Import p074_total_match_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia.
    cbn [total_prefix_state_74 total_prefix_len_z_74 rows_total_len_z_74].
    split; [lia | reflexivity].
Qed.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  pre_process.
  entailer!.
  destruct PreH9 as [Hlen1 [Hrange1 [Htot1 Hwf1]]].
  destruct PreH12 as [Hprefix_bound Hprefix_eq].
  assert (Happend : forall l1 l2,
             rows_total_len_z_74 (l1 ++ l2) =
             rows_total_len_z_74 l1 + rows_total_len_z_74 l2).
  { induction l1 as [|a l1 IH]; simpl; intros; [reflexivity | rewrite IH; lia]. }
  assert (Hnonneg : forall l, 0 <= rows_total_len_z_74 l).
  { induction l as [|a l IH]; simpl.
    - lia.
    - apply Z.add_nonneg_nonneg.
      + apply string_length_nonneg.
      + exact IH.
  }
  assert (Hlen1_nat : length rows1 = Z.to_nat lst1_size_pre).
  { rewrite <- Hlen1.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    reflexivity.
  }
  assert (Hi_nat : (Z.to_nat i < length rows1)%nat).
  { rewrite Hlen1_nat.
    apply Z2Nat.inj_lt; lia.
  }
  assert (Hle : rows_total_len_z_74 (firstn (Z.to_nat i) rows1) +
                 string_length (row_payload_z_74 (Znth i rows1 nil)) <=
                 rows_total_len_z_74 rows1).
  { assert (Hsplit : rows1 =
               List.app (firstn (Z.to_nat i) rows1)
                 (nth (Z.to_nat i) rows1 (@nil Z) :: skipn (S (Z.to_nat i)) rows1)).
    { exact (firstn_skipSn (@nil Z) (Z.to_nat i) rows1 Hi_nat). }
    assert (Hdecomp : rows_total_len_z_74 rows1 =
             rows_total_len_z_74 (firstn (Z.to_nat i) rows1) +
             string_length (row_payload_z_74 (Znth i rows1 nil)) +
             rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows1)).
    { rewrite (f_equal rows_total_len_z_74 Hsplit).
      rewrite Happend.
      simpl.
      unfold row_len_z_74, Znth.
      lia.
    }
    rewrite Hdecomp.
    pose proof (Hnonneg (skipn (S (Z.to_nat i)) rows1)) as Hsuffix.
    lia.
  }
  rewrite Hprefix_eq, PreH1.
  unfold total_prefix_state_74, total_prefix_len_z_74 in *.
  lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  pre_process.
  entailer!.
  destruct PreH10 as [Hlen2 [Hrange2 [Htot2 Hwf2]]].
  destruct PreH15 as [Hprefix_bound Hprefix_eq].
  assert (Happend : forall l1 l2,
             rows_total_len_z_74 (l1 ++ l2) =
             rows_total_len_z_74 l1 + rows_total_len_z_74 l2).
  { induction l1 as [|a l1 IH]; simpl; intros; [reflexivity | rewrite IH; lia]. }
  assert (Hnonneg : forall l, 0 <= rows_total_len_z_74 l).
  { induction l as [|a l IH]; simpl.
    - lia.
    - apply Z.add_nonneg_nonneg.
      + apply string_length_nonneg.
      + exact IH.
  }
  assert (Hlen2_nat : length rows2 = Z.to_nat lst2_size_pre).
  { rewrite <- Hlen2.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    reflexivity.
  }
  assert (Hi_nat : (Z.to_nat i < length rows2)%nat).
  { rewrite Hlen2_nat.
    apply Z2Nat.inj_lt; lia.
  }
  assert (Hle : rows_total_len_z_74 (firstn (Z.to_nat i) rows2) +
                 string_length (row_payload_z_74 (Znth i rows2 nil)) <=
                 rows_total_len_z_74 rows2).
  { assert (Hsplit : rows2 =
               List.app (firstn (Z.to_nat i) rows2)
                 (nth (Z.to_nat i) rows2 (@nil Z) :: skipn (S (Z.to_nat i)) rows2)).
    { exact (firstn_skipSn (@nil Z) (Z.to_nat i) rows2 Hi_nat). }
    assert (Hdecomp : rows_total_len_z_74 rows2 =
             rows_total_len_z_74 (firstn (Z.to_nat i) rows2) +
             string_length (row_payload_z_74 (Znth i rows2 nil)) +
             rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows2)).
    { rewrite (f_equal rows_total_len_z_74 Hsplit).
      rewrite Happend.
      simpl.
      unfold row_len_z_74, Znth.
      lia.
    }
    rewrite Hdecomp.
    pose proof (Hnonneg (skipn (S (Z.to_nat i)) rows2)) as Hsuffix.
    lia.
  }
  rewrite Hprefix_eq, PreH1.
  unfold total_prefix_state_74, total_prefix_len_z_74 in *.
  lia.
Qed.
