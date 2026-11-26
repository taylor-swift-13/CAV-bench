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
From SimpleC.EE.CAV.verify_20260718_05452326683_p133_sum_squares Require Import p133_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  unfold sum_squares_safety_wit_3; left; intros; Intros.
  pose proof PreH8 as Hpre.
  cbn [problem_133_pre_z] in Hpre.
  destruct Hpre as [_ Hbound].
  specialize (Hbound i ltac:(lia)).
  cbn zeta in Hbound.
  destruct Hbound as [Hpos [Hq [Hz [Hz2 Hnext]]]].
  entailer!.
Qed.

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  unfold sum_squares_safety_wit_4; left; intros; Intros.
  pose proof PreH8 as Hpre.
  cbn [problem_133_pre_z] in Hpre.
  destruct Hpre as [_ Hbound].
  specialize (Hbound i ltac:(lia)).
  cbn zeta in Hbound.
  destruct Hbound as [Hpos [Hq [Hz [Hz2 Hnext]]]].
  entailer!.
Qed.

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  unfold sum_squares_safety_wit_6; left; intros; Intros.
  pose proof PreH9 as Hpre.
  cbn [problem_133_pre_z] in Hpre.
  destruct Hpre as [_ Hbound].
  specialize (Hbound i ltac:(lia)).
  cbn zeta in Hbound.
  destruct Hbound as [Hpos [Hq [Hz [Hz2 Hnext]]]].
  entailer!.
  all: unfold ceil_ratio_133 in *; cbv zeta in *.
  all: destruct (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) eqn:E;
    try apply Z.ltb_lt in E;
    try apply Z.ltb_ge in E;
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  unfold sum_squares_safety_wit_8; left; intros; Intros.
  pose proof PreH9 as Hpre.
  pose proof PreH10 as Hprefix.
  cbn [problem_133_pre_z] in Hpre.
  destruct Hpre as [_ Hbound].
  specialize (Hbound i ltac:(lia)).
  cbn zeta in Hbound.
  destruct Hbound as [Hpos [Hq [Hz [Hz2 Hnext]]]].
      assert (Hfirstn_succ : forall (n : nat) (xs : list Z),
        (n < length xs)%nat ->
        firstn (S n) xs = List.app (firstn n xs) (cons (nth n xs 0) nil)).
      {
        induction n as [|n IH]; intros xs Hlt.
        - destruct xs; [simpl in Hlt; lia | reflexivity].
        - destruct xs as [|x xs]; [simpl in Hlt; lia |].
          simpl. f_equal. apply IH. simpl in Hlt. lia.
      }
      assert (Hfirstn_nums : firstn (Z.to_nat (i + 1)) nums =
                             firstn (Z.to_nat i) nums ++ cons (Znth i nums 0) nil).
      {
        assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
        { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
        rewrite Hnat, Hfirstn_succ.
        - unfold Znth. reflexivity.
        - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct. lia.
      }
      assert (Hfirstn_dens : firstn (Z.to_nat (i + 1)) dens =
                             firstn (Z.to_nat i) dens ++ cons (Znth i dens 0) nil).
      {
        assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
        { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
        rewrite Hnat, Hfirstn_succ.
        - unfold Znth. reflexivity.
        - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct. lia.
      }
      assert (Hsum_app : forall ns ds n d,
        length ns = length ds ->
        sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
        sum_squares_ratio_133 ns ds +
        ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        induction ns as [|x ns IH]; intros ds n d Hlen.
        - destruct ds; [cbn [List.app sum_squares_ratio_133]; ring |
                        simpl in Hlen; discriminate].
        - destruct ds as [|y ds]; [simpl in Hlen; discriminate |].
          simpl in Hlen.
          change
            (ceil_ratio_133 x y * ceil_ratio_133 x y +
               sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
             ceil_ratio_133 x y * ceil_ratio_133 x y +
               sum_squares_ratio_133 ns ds +
               ceil_ratio_133 n d * ceil_ratio_133 n d).
          rewrite IH by lia. ring.
      }
      assert (Hstep : problem_133_prefix_z nums dens (i + 1)
        (sum + ((Znth i nums 0 ÷ Znth i dens 0) + 1) *
               ((Znth i nums 0 ÷ Znth i dens 0) + 1))).
      {
        unfold problem_133_prefix_z.
        rewrite Hprefix.
        rewrite Hfirstn_nums, Hfirstn_dens.
        rewrite Hsum_app.
        2: {
          assert (Hnatlen : length nums = length dens).
          { apply Nat2Z.inj. rewrite <- !Zlength_correct. lia. }
          rewrite !firstn_length, Hnatlen. reflexivity.
        }
        unfold ceil_ratio_133 in *; cbv zeta in *.
        destruct (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) eqn:E;
          try apply Z.ltb_lt in E;
          try apply Z.ltb_ge in E;
          lia.
      }
      unfold problem_133_prefix_z in Hstep.
      entailer!.
      all: rewrite Hstep; lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  unfold sum_squares_safety_wit_9; left; intros; Intros; entailer!.
  pose proof PreH9 as Hpre.
  cbn [problem_133_pre_z] in Hpre.
  destruct Hpre as [_ Hbound].
  specialize (Hbound i ltac:(lia)).
  cbn zeta in Hbound.
  destruct Hbound as [Hpos [_ [_ [Hsquare _]]]].
  unfold ceil_ratio_133 in *; cbv zeta in *.
  destruct (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) eqn:E;
    try apply Z.ltb_lt in E;
    try apply Z.ltb_ge in E;
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  unfold sum_squares_safety_wit_10; left; intros; Intros.
  pose proof PreH9 as Hpre.
  pose proof PreH10 as Hprefix.
  cbn [problem_133_pre_z] in Hpre.
  destruct Hpre as [_ Hbound].
  specialize (Hbound i ltac:(lia)).
  cbn zeta in Hbound.
  destruct Hbound as [Hpos [Hq [Hz [Hz2 Hnext]]]].
      assert (Hfirstn_succ : forall (n : nat) (xs : list Z),
        (n < length xs)%nat ->
        firstn (S n) xs = List.app (firstn n xs) (cons (nth n xs 0) nil)).
      {
        induction n as [|n IH]; intros xs Hlt.
        - destruct xs; [simpl in Hlt; lia | reflexivity].
        - destruct xs as [|x xs]; [simpl in Hlt; lia |].
          simpl. f_equal. apply IH. simpl in Hlt. lia.
      }
      assert (Hfirstn_nums : firstn (Z.to_nat (i + 1)) nums =
                             firstn (Z.to_nat i) nums ++ cons (Znth i nums 0) nil).
      {
        assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
        { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
        rewrite Hnat, Hfirstn_succ.
        - unfold Znth. reflexivity.
        - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct. lia.
      }
      assert (Hfirstn_dens : firstn (Z.to_nat (i + 1)) dens =
                             firstn (Z.to_nat i) dens ++ cons (Znth i dens 0) nil).
      {
        assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
        { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
        rewrite Hnat, Hfirstn_succ.
        - unfold Znth. reflexivity.
        - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct. lia.
      }
      assert (Hsum_app : forall ns ds n d,
        length ns = length ds ->
        sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
        sum_squares_ratio_133 ns ds +
        ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        induction ns as [|x ns IH]; intros ds n d Hlen.
        - destruct ds; [cbn [List.app sum_squares_ratio_133]; ring |
                        simpl in Hlen; discriminate].
        - destruct ds as [|y ds]; [simpl in Hlen; discriminate |].
          simpl in Hlen.
          change
            (ceil_ratio_133 x y * ceil_ratio_133 x y +
               sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
             ceil_ratio_133 x y * ceil_ratio_133 x y +
               sum_squares_ratio_133 ns ds +
               ceil_ratio_133 n d * ceil_ratio_133 n d).
          rewrite IH by lia. ring.
      }
      assert (Hstep : problem_133_prefix_z nums dens (i + 1)
        (sum + (Znth i nums 0 ÷ Znth i dens 0) *
               (Znth i nums 0 ÷ Znth i dens 0))).
      {
        unfold problem_133_prefix_z.
        rewrite Hprefix.
        rewrite Hfirstn_nums, Hfirstn_dens.
        rewrite Hsum_app.
        2: {
          assert (Hnatlen : length nums = length dens).
          { apply Nat2Z.inj. rewrite <- !Zlength_correct. lia. }
          rewrite !firstn_length, Hnatlen. reflexivity.
        }
        unfold ceil_ratio_133 in *; cbv zeta in *.
        destruct (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) eqn:E;
          try apply Z.ltb_lt in E;
          try apply Z.ltb_ge in E;
          lia.
      }
      unfold problem_133_prefix_z in Hstep.
      entailer!.
      all: rewrite Hstep; lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  unfold sum_squares_safety_wit_11; left; intros; Intros; entailer!.
  pose proof PreH9 as Hpre.
  cbn [problem_133_pre_z] in Hpre.
  destruct Hpre as [_ Hbound].
  specialize (Hbound i ltac:(lia)).
  cbn zeta in Hbound.
  destruct Hbound as [Hpos [_ [_ [Hsquare _]]]].
  unfold ceil_ratio_133 in *; cbv zeta in *.
  destruct (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) eqn:E;
    try apply Z.ltb_lt in E;
    try apply Z.ltb_ge in E;
    lia.
Qed.

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  unfold sum_squares_entail_wit_1. right.
  intros. Intros. entailer!.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  unfold sum_squares_entail_wit_2_1. right.
  intros. Intros. entailer!.
  assert (Hfirstn_succ : forall (n : nat) (xs : list Z),
    (n < length xs)%nat ->
    firstn (S n) xs = List.app (firstn n xs) (cons (nth n xs 0) nil)).
  {
    induction n as [|n IH]; intros xs Hlt.
    - destruct xs; [simpl in Hlt; lia | reflexivity].
    - destruct xs as [|x xs]; [simpl in Hlt; lia |].
      simpl. f_equal. apply IH. simpl in Hlt. lia.
  }
  assert (Hfirstn_nums : firstn (Z.to_nat (i + 1)) nums =
                         firstn (Z.to_nat i) nums ++ cons (Znth i nums 0) nil).
  {
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
    { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
    rewrite Hnat, Hfirstn_succ.
    - unfold Znth. reflexivity.
    - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia.
  }
  assert (Hfirstn_dens : firstn (Z.to_nat (i + 1)) dens =
                         firstn (Z.to_nat i) dens ++ cons (Znth i dens 0) nil).
  {
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
    { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
    rewrite Hnat, Hfirstn_succ.
    - unfold Znth. reflexivity.
    - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia.
  }
  assert (Hsum_app : forall ns ds n d,
    length ns = length ds ->
    sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
    sum_squares_ratio_133 ns ds +
    ceil_ratio_133 n d * ceil_ratio_133 n d).
  {
    induction ns as [|x ns IH]; intros ds n d Hlen.
    - destruct ds; [cbn [List.app sum_squares_ratio_133]; ring |
                    simpl in Hlen; discriminate].
    - destruct ds as [|y ds]; [simpl in Hlen; discriminate |].
      simpl in Hlen.
      change
        (ceil_ratio_133 x y * ceil_ratio_133 x y +
           sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
         ceil_ratio_133 x y * ceil_ratio_133 x y +
           sum_squares_ratio_133 ns ds +
           ceil_ratio_133 n d * ceil_ratio_133 n d).
      rewrite IH by lia. ring.
  }
  assert (Hstep : problem_133_prefix_z nums dens (i + 1)
    (sum + ((Znth i nums 0 ÷ Znth i dens 0) + 1) *
           ((Znth i nums 0 ÷ Znth i dens 0) + 1))).
  {
    unfold problem_133_prefix_z.
    rewrite Hfirstn_nums, Hfirstn_dens.
    rewrite Hsum_app.
    - rewrite PreH10. reflexivity.
    - assert (Hnatlen : length nums = length dens).
      { apply Nat2Z.inj. rewrite <- !Zlength_correct. lia. }
      rewrite !firstn_length, Hnatlen. reflexivity.
  }
  exact Hstep.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  unfold sum_squares_entail_wit_2_2. right.
  intros. Intros. entailer!.
  assert (Hfirstn_succ : forall (n : nat) (xs : list Z),
    (n < length xs)%nat ->
    firstn (S n) xs = List.app (firstn n xs) (cons (nth n xs 0) nil)).
  {
    induction n as [|n IH]; intros xs Hlt.
    - destruct xs; [simpl in Hlt; lia | reflexivity].
    - destruct xs as [|x xs]; [simpl in Hlt; lia |].
      simpl. f_equal. apply IH. simpl in Hlt. lia.
  }
  assert (Hfirstn_nums : firstn (Z.to_nat (i + 1)) nums =
                         firstn (Z.to_nat i) nums ++ cons (Znth i nums 0) nil).
  {
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
    { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
    rewrite Hnat, Hfirstn_succ.
    - unfold Znth. reflexivity.
    - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia.
  }
  assert (Hfirstn_dens : firstn (Z.to_nat (i + 1)) dens =
                         firstn (Z.to_nat i) dens ++ cons (Znth i dens 0) nil).
  {
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
    { rewrite Z2Nat.inj_add by lia. change (Z.to_nat i + 1 = S (Z.to_nat i))%nat. lia. }
    rewrite Hnat, Hfirstn_succ.
    - unfold Znth. reflexivity.
    - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia.
  }
  assert (Hsum_app : forall ns ds n d,
    length ns = length ds ->
    sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
    sum_squares_ratio_133 ns ds +
    ceil_ratio_133 n d * ceil_ratio_133 n d).
  {
    induction ns as [|x ns IH]; intros ds n d Hlen.
    - destruct ds; [cbn [List.app sum_squares_ratio_133]; ring |
                    simpl in Hlen; discriminate].
    - destruct ds as [|y ds]; [simpl in Hlen; discriminate |].
      simpl in Hlen.
      change
        (ceil_ratio_133 x y * ceil_ratio_133 x y +
           sum_squares_ratio_133 (List.app ns (cons n nil)) (List.app ds (cons d nil)) =
         ceil_ratio_133 x y * ceil_ratio_133 x y +
           sum_squares_ratio_133 ns ds +
           ceil_ratio_133 n d * ceil_ratio_133 n d).
      rewrite IH by lia. ring.
  }
  assert (Hstep : problem_133_prefix_z nums dens (i + 1)
    (sum + ceil_ratio_133 (Znth i nums 0) (Znth i dens 0) *
           ceil_ratio_133 (Znth i nums 0) (Znth i dens 0))).
  {
    unfold problem_133_prefix_z.
    rewrite Hfirstn_nums, Hfirstn_dens.
    rewrite Hsum_app.
    - rewrite PreH10. reflexivity.
    - assert (Hnatlen : length nums = length dens).
      { apply Nat2Z.inj. rewrite <- !Zlength_correct. lia. }
      rewrite !firstn_length, Hnatlen. reflexivity.
  }
  exact Hstep.
Qed.

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  unfold sum_squares_return_wit_1. right.
  intros size_pre dens nums sum i Hiend Hi0 Hile Hmax
         Hnumslen Hdenslen Hpre Hprefix Hsize0 Hmax2
         Hnumslen2 Hdenslen2 Hpre2.
  unfold problem_133_spec_z.
  change
    (sum = sum_squares_ratio_133
       (firstn (Z.to_nat i) nums) (firstn (Z.to_nat i) dens)) in Hprefix.
  rewrite Hprefix.
  assert (Hnums : Z.to_nat i = length nums).
  {
    apply Nat2Z.inj.
    rewrite Z2Nat.id by (rewrite Hiend; apply Zlength_nonneg).
    rewrite <- Zlength_correct. exact Hiend.
  }
  assert (Hnatlen : length nums = length dens).
  { apply Nat2Z.inj. rewrite <- !Zlength_correct. exact Hnumslen. }
  rewrite Hnums, firstn_all, Hnatlen, firstn_all.
  reflexivity.
Qed.
