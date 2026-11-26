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
From SimpleC.EE.CAV.verify_20260707_00240122678_p087_get_row Require Import p087_get_row_goal.
From SimpleC.EE.CAV.verify_20260707_00240122678_p087_get_row Require Import p087_get_row_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope sac.

(* Helper lemmas *)
Lemma firstn_succ_eq :
  forall {A: Type} (l : list A) (n : nat) (d : A),
    (n < length l)%nat ->
    firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  induction l as [| a l' IHl']; intros n d H; simpl in *.
  - inversion H.
  - destruct n as [| n']; simpl.
    + reflexivity.
    + simpl in H. rewrite (IHl' n' d). reflexivity. lia.
Qed.

Lemma total_cells_prefix_87_zero :
  forall (matrix : list (list Z)), total_cells_prefix_87 matrix 0 = 0.
Proof. intros. unfold total_cells_prefix_87. simpl. reflexivity. Qed.

Lemma total_cells_prefix_87_step :
  forall (matrix : list (list Z)) (i : Z),
    0 <= i -> i < Zlength matrix ->
    total_cells_prefix_87 matrix i + Zlength (Znth i matrix nil)
    = total_cells_prefix_87 matrix (Z.succ i).
Proof.
  intros matrix i Hi Hilt. unfold total_cells_prefix_87.
  rewrite Z2Nat.inj_succ by exact Hi.
  pose proof (Zlength_correct matrix) as Hlen.
  assert (Hnat : (Z.to_nat i < Datatypes.length matrix)%nat).
  { pose proof (Z2Nat.inj_lt i (Z.of_nat (Datatypes.length matrix)) Hi ltac:(lia)) as [Hlt _].
    specialize (Hlt ltac:(rewrite Hlen in Hilt; exact Hilt)).
    rewrite Nat2Z.id in Hlt. exact Hlt. }
  rewrite (firstn_succ_eq matrix (Z.to_nat i) nil) by exact Hnat.
  rewrite map_app, fold_left_app. simpl. unfold Znth. lia.
Qed.

Lemma total_cells_prefix_87_le :
  forall (matrix : list (list Z)) (i j : Z),
    0 <= i -> i <= j -> j <= Zlength matrix ->
    total_cells_prefix_87 matrix i <= total_cells_prefix_87 matrix j.
Proof.
  intros matrix.
  assert (Hstep_le : forall k, 0 <= k -> k < Zlength matrix ->
    total_cells_prefix_87 matrix k <= total_cells_prefix_87 matrix (Z.succ k)).
  { intros k Hk0 Hklt. pose proof (total_cells_prefix_87_step matrix k Hk0 Hklt) as Hs.
    pose proof (Zlength_nonneg (Znth k matrix nil)) as Hnn. rewrite <- Hs. lia. }
  intros i j Hi Hij Hj. assert (Hjge0 : 0 <= j) by lia.
  assert (Hjnat : Z.of_nat (Z.to_nat j) = j) by (apply Z2Nat.id; exact Hjge0).
  clear Hjge0. remember (Z.to_nat j) as nj. clear Heqnj.
  generalize dependent j. revert i Hi. induction nj as [|n' IH].
  - intros i Hi j Hij Hj Hjnat. assert (j = 0%Z) by (symmetry; exact Hjnat).
    subst j. assert (i = 0) by lia. subst i. unfold total_cells_prefix_87. simpl. lia.
  - intros i Hi j Hij Hj Hjnat.
    assert (Hjval : j = Z.of_nat (S n')) by (symmetry; exact Hjnat).
    destruct (Z.eq_dec i j). { subst i. lia. }
    assert (Hjm1ge0 : 0 <= j - 1) by lia.
    assert (Hjm1lt : j - 1 < Zlength matrix) by lia.
    assert (Hjm1le : j - 1 <= Zlength matrix) by lia.
    assert (Hjm1nat : Z.of_nat n' = j - 1).
    { rewrite Hjval. rewrite Nat2Z.inj_succ. lia. }
    assert (Hle_prev : total_cells_prefix_87 matrix i <= total_cells_prefix_87 matrix (j - 1)).
    { apply IH. exact Hi. lia. exact Hjm1le. exact Hjm1nat. }
    assert (Hsucc : Z.succ (j - 1) = j) by lia.
    pose proof (Hstep_le (j - 1) Hjm1ge0 Hjm1lt) as Hstep.
    rewrite Hsucc in Hstep. lia.
Qed.

(* ===== Safety Witness Proofs ===== *)
(* All safety witnesses use pre_process which handles framing automatically.
   For split goals with pure-only RHS, pre_process + dump_pre_spatial + lia works.
   For main goals with pure && pure, split_pures splits the conjunction. *)

Lemma proof_of_get_row_safety_wit_3_split_goal_1 : get_row_safety_wit_3_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  specialize (PreH12 i (conj PreH2 PreH1)). destruct PreH12 as [Hsi_pos Hsi_le].
  specialize (PreH13 i (conj PreH2 PreH1)).
  assert (Hi_lt : i < Zlength matrix) by (rewrite PreH6; exact PreH1).
  pose proof (total_cells_prefix_87_step matrix i PreH2 Hi_lt) as Hstep.
  assert (Hmono : total_cells_prefix_87 matrix (Z.succ i) <= total_cells_prefix_87 matrix rows_pre).
  { apply total_cells_prefix_87_le; [lia|lia|pose proof PreH6; lia]. }
  specialize (PreH15). rewrite PreH15. rewrite PreH13. rewrite Hstep. lia.
Qed.

Lemma proof_of_get_row_safety_wit_3_split_goal_2 : get_row_safety_wit_3_split_goal_2.
Proof.
  pre_process. dump_pre_spatial.
  specialize (PreH12 i (conj PreH2 PreH1)). destruct PreH12 as [Hsi_pos Hsi_le].
  specialize (PreH15). specialize (PreH16). lia.
Qed.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  apply (or_introl). pre_process. split_pures.
  - dump_pre_spatial. specialize (PreH12 i (conj PreH2 PreH1)). destruct PreH12 as [Hsi_pos Hsi_le].
    specialize (PreH13 i (conj PreH2 PreH1)).
    assert (Hi_lt : i < Zlength matrix) by (rewrite PreH6; exact PreH1).
    pose proof (total_cells_prefix_87_step matrix i PreH2 Hi_lt) as Hstep.
    assert (Hmono : total_cells_prefix_87 matrix (Z.succ i) <= total_cells_prefix_87 matrix rows_pre).
    { apply total_cells_prefix_87_le; [lia|lia|pose proof PreH6; lia]. }
    specialize (PreH15). rewrite PreH15. rewrite PreH13. rewrite Hstep. lia.
  - dump_pre_spatial. specialize (PreH12 i (conj PreH2 PreH1)). destruct PreH12 as [Hsi_pos Hsi_le].
    specialize (PreH15). specialize (PreH16). lia.
Qed.

Lemma proof_of_get_row_safety_wit_6_split_goal_1 : get_row_safety_wit_6_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  assert (Hi : i = rows_pre) by lia. rewrite Hi in PreH16.
  pose proof (PreH12) as Htcp_bound. lia.
Qed.

Lemma proof_of_get_row_safety_wit_6_split_goal_2 : get_row_safety_wit_6_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Proof.
  apply (or_introl). pre_process. split_pures.
  - dump_pre_spatial. assert (Hi : i = rows_pre) by lia.
    rewrite Hi in PreH16. pose proof (PreH11) as Htcp_bound. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_get_row_safety_wit_7_split_goal_1 : get_row_safety_wit_7_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  assert (Hi : i = rows_pre) by lia. rewrite Hi in PreH16.
  pose proof (PreH12) as Htcp_bound. lia.
Qed.

Lemma proof_of_get_row_safety_wit_7_split_goal_2 : get_row_safety_wit_7_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Proof.
  apply (or_introl). pre_process. split_pures.
  - dump_pre_spatial. assert (Hi : i = rows_pre) by lia.
    rewrite Hi in PreH16. pose proof (PreH11) as Htcp_bound. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_get_row_safety_wit_13_split_goal_1 : get_row_safety_wit_13_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  specialize (PreH11 i (conj PreH1 PreH2)). destruct PreH11 as [Hsi_pos Hsi_le]. lia.
Qed.

Lemma proof_of_get_row_safety_wit_13_split_goal_2 : get_row_safety_wit_13_split_goal_2.
Proof.
  pre_process. dump_pre_spatial.
  specialize (PreH11 i (conj PreH1 PreH2)). destruct PreH11 as [Hsi_pos Hsi_le]. lia.
Qed.

Lemma proof_of_get_row_safety_wit_13 : get_row_safety_wit_13.
Proof.
  apply (or_introl). pre_process. split_pures.
  - dump_pre_spatial. specialize (PreH11 i (conj PreH1 PreH2)).
    destruct PreH11 as [Hsi_pos Hsi_le]. lia.
  - dump_pre_spatial. specialize (PreH11 i (conj PreH1 PreH2)).
    destruct PreH11 as [Hsi_pos Hsi_le]. lia.
Qed.

(* ===== Entailment Witness Proofs ===== *)

Lemma proof_of_get_row_entail_wit_1_split_goal_1 : get_row_entail_wit_1_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_1_split_goal_2 : get_row_entail_wit_1_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_1_split_goal_3 : get_row_entail_wit_1_split_goal_3.
Proof.
  pre_process.
  unfold row_sizes_match_87 in PreH5. destruct PreH5 as [Hlen Hmatch].
  assert (Hm : Zlength matrix = rows_pre) by exact PreH3.
  rewrite Hm in Hmatch.
  destruct (Z_lt_ge_dec 0 rows_pre) as [Hpos | Hzero].
  - split; [apply (Hmatch 0); lia | apply (Hmatch (rows_pre - 1)); lia].
  - assert (Hrp : rows_pre = 0) by lia. subst.
    assert (Hmatnil : matrix = nil).
    { destruct matrix as [| a l]; [reflexivity |
      exfalso; rewrite Zlength_cons in Hrp; pose proof (Zlength_nonneg l); lia]. }
    subst.
    assert (Hsizesnil : sizes = nil).
    { destruct sizes as [| s st]; [reflexivity |
      exfalso; rewrite Zlength_cons in *; pose proof (Zlength_nonneg st); lia]. }
    subst. simpl. split; reflexivity.
Qed.

Lemma proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_2_split_goal_1 : get_row_entail_wit_2_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_2_split_goal_2 : get_row_entail_wit_2_split_goal_2.
Proof.
  pre_process. dump_pre_spatial.
  specialize (PreH13 i (conj PreH2 PreH1)). rewrite PreH13.
  specialize (PreH15). rewrite PreH15.
  assert (Hi_lt : i < Zlength matrix) by (rewrite PreH6; exact PreH1).
  pose proof (total_cells_prefix_87_step matrix i PreH2 Hi_lt) as Hstep.
  rewrite Hstep. lia.
Qed.

Lemma proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_1 : get_row_entail_wit_3_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_2 : get_row_entail_wit_3_split_goal_2.
Proof.
  pre_process. dump_pre_spatial.
  assert (Hi : i = rows_pre) by lia. rewrite Hi in PreH17. exact PreH17.
Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_spatial : get_row_entail_wit_3_split_goal_spatial.
Proof.
  pre_process. dump_pre_spatial.
  assert (Hi : i = rows_pre) by lia. rewrite Hi in PreH17. exact PreH17.
Qed.

Lemma proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_5_split_goal_1 : get_row_entail_wit_5_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_5_split_goal_2 : get_row_entail_wit_5_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_5_split_goal_spatial : get_row_entail_wit_5_split_goal_spatial.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_5 : get_row_entail_wit_5.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_6_split_goal_1 : get_row_entail_wit_6_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_6_split_goal_2 : get_row_entail_wit_6_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_6_split_goal_3 : get_row_entail_wit_6_split_goal_3.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_6 : get_row_entail_wit_6.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_7_1 : get_row_entail_wit_7_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_7_2_split_goal_1 : get_row_entail_wit_7_2_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_7_2 : get_row_entail_wit_7_2.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_8_split_goal_1 : get_row_entail_wit_8_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_8_split_goal_2 : get_row_entail_wit_8_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_8_split_goal_spatial : get_row_entail_wit_8_split_goal_spatial.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_8 : get_row_entail_wit_8.
Proof. apply (or_introl). pre_process. Qed.

Lemma proof_of_get_row_entail_wit_9_split_goal_1 : get_row_entail_wit_9_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_9 : get_row_entail_wit_9.
Proof. apply (or_introl). pre_process. Qed.

(* ===== Return Witness ===== *)
Lemma proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Proof. pre_process. Qed.

(* ===== Partial Solve Witness ===== *)
Lemma proof_of_get_row_partial_solve_wit_3_pure_split_goal_1 : get_row_partial_solve_wit_3_pure_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Proof. exact proof_of_get_row_partial_solve_wit_3_pure_split_goal_1.
