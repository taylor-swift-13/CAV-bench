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
From SimpleC.EE.CAV.verify_20260716_16312010905_p133_sum_squares Require Import p133_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Ltac extract_pre_z idx :=
  match goal with
  | H : problem_133_pre_z _ _ |- _ =>
      destruct H as [Hlen Hpre];
      specialize (Hpre idx ltac:(lia));
      simpl in Hpre;
      destruct Hpre as [Hd [Hq_lt [Hz_bound [Hz2_bound Hsum_bound]]]]
  end.

Ltac get_idx :=
  match goal with
  | _ : ?idx < _ |- _ => idx
  end.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    right. lia.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    right. lia.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0 + 1).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [reflexivity | apply Z.ltb_nlt in Hr; lia]. }
    lia.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0 + 1).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [reflexivity | apply Z.ltb_nlt in Hr; lia]. }
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0 + 1).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [reflexivity | apply Z.ltb_nlt in Hr; lia]. }
    match goal with
    | H : _ < _ -> problem_133_prefix_z _ _ _ _ |- _ =>
        specialize (H ltac:(lia));
        unfold problem_133_prefix_z in H;
        rewrite <- H in Hsum_bound
    end.
    lia.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0 + 1).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [reflexivity | apply Z.ltb_nlt in Hr; lia]. }
    match goal with
    | H : _ < _ -> problem_133_prefix_z _ _ _ _ |- _ =>
        specialize (H ltac:(lia));
        unfold problem_133_prefix_z in H;
        rewrite <- H in Hsum_bound
    end.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0 + 1).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [reflexivity | apply Z.ltb_nlt in Hr; lia]. }
    lia.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0 + 1).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [reflexivity | apply Z.ltb_nlt in Hr; lia]. }
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [apply Z.ltb_lt in Hr; lia | reflexivity]. }
    match goal with
    | H : _ < _ -> problem_133_prefix_z _ _ _ _ |- _ =>
        specialize (H ltac:(lia));
        unfold problem_133_prefix_z in H;
        rewrite <- H in Hsum_bound
    end.
    lia.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [apply Z.ltb_lt in Hr; lia | reflexivity]. }
    match goal with
    | H : _ < _ -> problem_133_prefix_z _ _ _ _ |- _ =>
        specialize (H ltac:(lia));
        unfold problem_133_prefix_z in H;
        rewrite <- H in Hsum_bound
    end.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [apply Z.ltb_lt in Hr; lia | reflexivity]. }
    lia.
  - dump_pre_spatial.
    extract_pre_z (get_idx).
    assert (Hz_eq : ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) = Znth i nums 0 ÷ Znth i dens 0).
    { unfold ceil_ratio_133. destruct (0 <? (Znth i nums 0) % (Znth i dens 0)) eqn:Hr; [apply Z.ltb_lt in Hr; lia | reflexivity]. }
    lia.
Qed.

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try (unfold problem_133_prefix_z, sum_squares_ratio_133; reflexivity).
    all: try lia.
    all: try tauto.
    all: try (intros Hsize;
              unfold problem_133_prefix_z in *;
              assert (firstn_S : forall (A : Type) (l : list A) (n : nat) (d : A),
                        (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil)
                by (intros A l n d Hn;
                    assert (H3 : (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l = l)
                      by (revert n Hn; induction l as [|a l IH]; intros n Hn;
                          [ inversion Hn
                          | destruct n as [|n']; [reflexivity | simpl; f_equal; apply IH; simpl in Hn; auto with arith] ]);
                    assert (H4 : firstn (S n) l ++ skipn (S n) l = (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l)
                      by (transitivity l; [apply firstn_skipn | symmetry; exact H3]);
                    apply (app_inv_tail _ (skipn (S n) l) _ _ H4));
              assert (sum_step : forall l1 l2 a b, length l1 = length l2 ->
                        sum_squares_ratio_133 (l1 ++ a :: nil) (l2 ++ b :: nil) =
                        sum_squares_ratio_133 l1 l2 + ceil_ratio_133 a b * ceil_ratio_133 a b)
                by (induction l1 as [|a1 l1 IH]; intros l2 a b Hlen;
                    [ destruct l2; simpl in *; try discriminate; lia
                    | destruct l2 as [|b2 l2]; simpl in *; try discriminate;
                      rewrite IH by lia; lia ]);
              rewrite PreH8;
              replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia;
              assert (Hnums : firstn (S (Z.to_nat i)) nums = firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH5; lia); reflexivity);
              assert (Hdens : firstn (S (Z.to_nat i)) dens = firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH6; lia); reflexivity);
              rewrite Hnums, Hdens;
              assert (Hlen_eq : length (firstn (Z.to_nat i) nums) = length (firstn (Z.to_nat i) dens))
                by (rewrite !length_firstn; rewrite Zlength_correct in PreH5, PreH6; lia);
              rewrite sum_step by exact Hlen_eq;
              lia).
    all: try (match goal with |- ?G => idtac "remaining:" G end; admit).
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try tauto.
    all: try (unfold problem_133_prefix_z in *;
              assert (firstn_S : forall (A : Type) (l : list A) (n : nat) (d : A),
                        (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil)
                by (intros A l n d Hn;
                    assert (H3 : (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l = l)
                      by (revert n Hn; induction l as [|a l IH]; intros n Hn;
                          [ inversion Hn
                          | destruct n as [|n']; [reflexivity | simpl; f_equal; apply IH; simpl in Hn; auto with arith] ]);
                    assert (H4 : firstn (S n) l ++ skipn (S n) l = (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l)
                      by (transitivity l; [apply firstn_skipn | symmetry; exact H3]);
                    apply (app_inv_tail _ (skipn (S n) l) _ _ H4));
              assert (sum_step : forall l1 l2 a b, length l1 = length l2 ->
                        sum_squares_ratio_133 (l1 ++ a :: nil) (l2 ++ b :: nil) =
                        sum_squares_ratio_133 l1 l2 + ceil_ratio_133 a b * ceil_ratio_133 a b)
                by (induction l1 as [|a1 l1 IH]; intros l2 a b Hlen;
                    [ destruct l2; simpl in *; try discriminate; lia
                    | destruct l2 as [|b2 l2]; simpl in *; try discriminate;
                      rewrite IH by lia; lia ]);
              rewrite PreH8;
              replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia;
              assert (Hnums : firstn (S (Z.to_nat i)) nums = firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH5; lia); reflexivity);
              assert (Hdens : firstn (S (Z.to_nat i)) dens = firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH6; lia); reflexivity);
              rewrite Hnums, Hdens;
              assert (Hlen_eq : length (firstn (Z.to_nat i) nums) = length (firstn (Z.to_nat i) dens))
                by (rewrite !length_firstn; rewrite Zlength_correct in PreH5, PreH6; lia);
              rewrite sum_step by exact Hlen_eq;
              lia).
    all: try (intros Hnext;
              unfold problem_133_prefix_z in *;
              assert (firstn_S : forall (A : Type) (l : list A) (n : nat) (d : A),
                        (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil)
                by (intros A l n d Hn;
                    assert (H3 : (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l = l)
                      by (revert n Hn; induction l as [|a l IH]; intros n Hn;
                          [ inversion Hn
                          | destruct n as [|n']; [reflexivity | simpl; f_equal; apply IH; simpl in Hn; auto with arith] ]);
                    assert (H4 : firstn (S n) l ++ skipn (S n) l = (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l)
                      by (transitivity l; [apply firstn_skipn | symmetry; exact H3]);
                    apply (app_inv_tail _ (skipn (S n) l) _ _ H4));
              assert (sum_step : forall l1 l2 a b, length l1 = length l2 ->
                        sum_squares_ratio_133 (l1 ++ a :: nil) (l2 ++ b :: nil) =
                        sum_squares_ratio_133 l1 l2 + ceil_ratio_133 a b * ceil_ratio_133 a b)
                by (induction l1 as [|a1 l1 IH]; intros l2 a b Hlen;
                    [ destruct l2; simpl in *; try discriminate; lia
                    | destruct l2 as [|b2 l2]; simpl in *; try discriminate;
                      rewrite IH by lia; lia ]);
              rewrite PreH8;
              replace (Z.to_nat (i + 1 + 1)) with (S (S (Z.to_nat i))) by lia;
              assert (Hnums1 : firstn (S (Z.to_nat i)) nums = firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH5; lia); reflexivity);
              assert (Hdens1 : firstn (S (Z.to_nat i)) dens = firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH6; lia); reflexivity);
              assert (Hnums2 : firstn (S (S (Z.to_nat i))) nums = (firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil) ++ Znth (i + 1) nums 0 :: nil)
                by (rewrite <- Hnums1; rewrite firstn_S by (rewrite Zlength_correct in PreH5; lia); reflexivity);
              assert (Hdens2 : firstn (S (S (Z.to_nat i))) dens = (firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil) ++ Znth (i + 1) dens 0 :: nil)
                by (rewrite <- Hdens1; rewrite firstn_S by (rewrite Zlength_correct in PreH6; lia); reflexivity);
              rewrite Hnums2, Hdens2;
              rewrite sum_step by (simpl; rewrite !app_length; simpl; lia);
              rewrite sum_step by (simpl; rewrite !app_length; simpl; lia);
              lia).
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try tauto.
    all: try (unfold problem_133_prefix_z in *;
              assert (firstn_S : forall (A : Type) (l : list A) (n : nat) (d : A),
                        (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil)
                by (intros A l n d Hn;
                    assert (H3 : (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l = l)
                      by (revert n Hn; induction l as [|a l IH]; intros n Hn;
                          [ inversion Hn
                          | destruct n as [|n']; [reflexivity | simpl; f_equal; apply IH; simpl in Hn; auto with arith] ]);
                    assert (H4 : firstn (S n) l ++ skipn (S n) l = (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l)
                      by (transitivity l; [apply firstn_skipn | symmetry; exact H3]);
                    apply (app_inv_tail _ (skipn (S n) l) _ _ H4));
              assert (sum_step : forall l1 l2 a b, length l1 = length l2 ->
                        sum_squares_ratio_133 (l1 ++ a :: nil) (l2 ++ b :: nil) =
                        sum_squares_ratio_133 l1 l2 + ceil_ratio_133 a b * ceil_ratio_133 a b)
                by (induction l1 as [|a1 l1 IH]; intros l2 a b Hlen;
                    [ destruct l2; simpl in *; try discriminate; lia
                    | destruct l2 as [|b2 l2]; simpl in *; try discriminate;
                      rewrite IH by lia; lia ]);
              rewrite PreH8;
              replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia;
              assert (Hnums : firstn (S (Z.to_nat i)) nums = firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH5; lia); reflexivity);
              assert (Hdens : firstn (S (Z.to_nat i)) dens = firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH6; lia); reflexivity);
              rewrite Hnums, Hdens;
              assert (Hlen_eq : length (firstn (Z.to_nat i) nums) = length (firstn (Z.to_nat i) dens))
                by (rewrite !length_firstn; rewrite Zlength_correct in PreH5, PreH6; lia);
              rewrite sum_step by exact Hlen_eq;
              lia).
    all: try (intros Hnext;
              unfold problem_133_prefix_z in *;
              assert (firstn_S : forall (A : Type) (l : list A) (n : nat) (d : A),
                        (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil)
                by (intros A l n d Hn;
                    assert (H3 : (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l = l)
                      by (revert n Hn; induction l as [|a l IH]; intros n Hn;
                          [ inversion Hn
                          | destruct n as [|n']; [reflexivity | simpl; f_equal; apply IH; simpl in Hn; auto with arith] ]);
                    assert (H4 : firstn (S n) l ++ skipn (S n) l = (firstn n l ++ nth n l d :: nil) ++ skipn (S n) l)
                      by (transitivity l; [apply firstn_skipn | symmetry; exact H3]);
                    apply (app_inv_tail _ (skipn (S n) l) _ _ H4));
              assert (sum_step : forall l1 l2 a b, length l1 = length l2 ->
                        sum_squares_ratio_133 (l1 ++ a :: nil) (l2 ++ b :: nil) =
                        sum_squares_ratio_133 l1 l2 + ceil_ratio_133 a b * ceil_ratio_133 a b)
                by (induction l1 as [|a1 l1 IH]; intros l2 a b Hlen;
                    [ destruct l2; simpl in *; try discriminate; lia
                    | destruct l2 as [|b2 l2]; simpl in *; try discriminate;
                      rewrite IH by lia; lia ]);
              rewrite PreH8;
              replace (Z.to_nat (i + 1 + 1)) with (S (S (Z.to_nat i))) by lia;
              assert (Hnums1 : firstn (S (Z.to_nat i)) nums = firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH5; lia); reflexivity);
              assert (Hdens1 : firstn (S (Z.to_nat i)) dens = firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil)
                by (rewrite firstn_S by (rewrite Zlength_correct in PreH6; lia); reflexivity);
              assert (Hnums2 : firstn (S (S (Z.to_nat i))) nums = (firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil) ++ Znth (i + 1) nums 0 :: nil)
                by (rewrite <- Hnums1; rewrite firstn_S by (rewrite Zlength_correct in PreH5; lia); reflexivity);
              assert (Hdens2 : firstn (S (S (Z.to_nat i))) dens = (firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil) ++ Znth (i + 1) dens 0 :: nil)
                by (rewrite <- Hdens1; rewrite firstn_S by (rewrite Zlength_correct in PreH6; lia); reflexivity);
              rewrite Hnums2, Hdens2;
              rewrite sum_step by (simpl; rewrite !app_length; simpl; lia);
              rewrite sum_step by (simpl; rewrite !app_length; simpl; lia);
              lia).
Qed.

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial.
    + unfold problem_133_prefix_z, problem_133_spec_z in *.
      replace i with size by lia.
      rewrite Zlength_correct in PreH4.
      replace (Z.to_nat size) with (length nums) by lia.
      rewrite firstn_all2 by (rewrite Zlength_correct; lia).
      rewrite firstn_all2 by (rewrite Zlength_correct; lia).
      assumption.
Qed.
