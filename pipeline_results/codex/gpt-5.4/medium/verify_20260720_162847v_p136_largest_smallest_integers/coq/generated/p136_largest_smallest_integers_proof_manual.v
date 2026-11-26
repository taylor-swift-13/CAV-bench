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
From SimpleC.EE.CAV.verify_20260720_162847v_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p136_largest_smallest_integers.
Local Open Scope sac.

Ltac grab H pat :=
  match goal with
  | H0 : pat |- _ => pose proof H0 as H
  end.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 :
  p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) lv.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold LargestNegativeOrZero, zlength, znth.
      left. split.
      * reflexivity.
      * intros k Hk. simpl in Hk. lia.
    + dump_pre_spatial.
      unfold SmallestPositiveOrZero, zlength, znth.
      left. split.
      * reflexivity.
      * intros k Hk. simpl in Hk. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 :
  p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1_2 l2_2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1_2).
  let Hxpos := fresh "Hxpos" in grab Hxpos (Znth i lv 0 > 0).
  let Hxnonneg := fresh "Hxnonneg" in grab Hxnonneg (Znth i lv 0 >= 0).
  let Hlt := fresh "Hlt" in grab Hlt (i < lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1_2 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1_2 minpos).
  assert (Hl2nz : 0 < Zlength l2_2).
  { rewrite Hdecomp in Hlen. rewrite Zlength_app in Hlen. lia. }
  destruct l2_2 as [| x t].
  { rewrite Zlength_nil in Hl2nz. lia. }
  assert (Hx : Znth i lv 0 = x).
  {
    rewrite Hdecomp.
    rewrite app_Znth2 by (rewrite Hi; lia).
    rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
  }
  Exists (l1_2 ++ x :: nil) t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial.
      subst lv. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Hx in Hxpos.
      unfold LargestNegativeOrZero, zlength, znth in *.
      destruct Hnegspec as [[Hz Hold] | [Hmax [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * left. split.
        -- exact Hz.
        -- intros k Hk.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ specialize (Hold k). apply Hold. lia.
           ++ subst k. rewrite Hx. lia.
      * right. split.
        -- exact Hmax.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkneg.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in Hkneg. lia.
    + dump_pre_spatial.
      subst minpos.
      rewrite Hx in Hxpos.
      unfold SmallestPositiveOrZero, zlength, znth in *.
      right. split.
      * lia.
      * exists i. repeat split.
        -- lia.
        -- rewrite Hdecomp. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
        -- rewrite Hdecomp. rewrite Hx. rewrite app_Znth2 by (rewrite Hi; lia).
           rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
           simpl. reflexivity.
        -- intros k Hk Hkpos.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ destruct Hposspec as [[_ Hold] | [Hmin [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
              ** specialize (Hold k). assert (Znth k l1_2 0 <= 0) by (apply Hold; lia).
                 rewrite app_Znth1 in Hkpos by (rewrite Hi; lia).
                 lia.
              ** specialize (Hj4 k).
                 rewrite app_Znth1 in Hkpos by (rewrite Hi; lia).
                 apply Hj4; lia.
           ++ subst k.
              rewrite Hx. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 :
  p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1_2 l2_2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1_2).
  let Hxlt := fresh "Hxlt" in grab Hxlt (Znth i lv 0 < minpos).
  let Hxpos := fresh "Hxpos" in grab Hxpos (Znth i lv 0 > 0).
  let Hxnonneg := fresh "Hxnonneg" in grab Hxnonneg (Znth i lv 0 >= 0).
  let Hlt := fresh "Hlt" in grab Hlt (i < lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1_2 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1_2 minpos).
  assert (Hl2nz : 0 < Zlength l2_2).
  { rewrite Hdecomp in Hlen. rewrite Zlength_app in Hlen. lia. }
  destruct l2_2 as [| x t].
  { rewrite Zlength_nil in Hl2nz. lia. }
  assert (Hx : Znth i lv 0 = x).
  {
    rewrite Hdecomp.
    rewrite app_Znth2 by (rewrite Hi; lia).
    rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
  }
  Exists (l1_2 ++ x :: nil) t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. subst lv. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Hx in Hxpos.
      unfold LargestNegativeOrZero, zlength, znth in *.
      destruct Hnegspec as [[Hz Hold] | [Hmax [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * left. split.
        -- exact Hz.
        -- intros k Hk.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ specialize (Hold k). apply Hold. lia.
           ++ subst k. rewrite Hx. lia.
      * right. split.
        -- exact Hmax.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkneg.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in Hkneg. lia.
    + dump_pre_spatial.
      rewrite Hx in Hxlt, Hxpos.
      unfold SmallestPositiveOrZero, zlength, znth in *.
      right. split.
      * lia.
      * exists i. repeat split.
        -- lia.
        -- rewrite Hdecomp. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
        -- rewrite Hdecomp. rewrite Hx. rewrite app_Znth2 by (rewrite Hi; lia).
           rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
           simpl. reflexivity.
        -- intros k Hk Hkpos.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ destruct Hposspec as [[Hmz Hold] | [Hmin [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
              ** lia.
              ** specialize (Hj4 k).
                 rewrite app_Znth1 in Hkpos by (rewrite Hi; lia).
                 lia.
           ++ subst k. rewrite Hx. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 :
  p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1_2 l2_2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1_2).
  let Hxle0 := fresh "Hxle0" in grab Hxle0 (Znth i lv 0 <= 0).
  let Hxneg := fresh "Hxneg" in grab Hxneg (Znth i lv 0 < 0).
  let Hlt := fresh "Hlt" in grab Hlt (i < lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1_2 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1_2 minpos).
  assert (Hl2nz : 0 < Zlength l2_2).
  { rewrite Hdecomp in Hlen. rewrite Zlength_app in Hlen. lia. }
  destruct l2_2 as [| x t].
  { rewrite Zlength_nil in Hl2nz. lia. }
  assert (Hx : Znth i lv 0 = x).
  {
    rewrite Hdecomp.
    rewrite app_Znth2 by (rewrite Hi; lia).
    rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
  }
  Exists (l1_2 ++ x :: nil) t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. subst lv. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Hx in Hxneg.
      unfold LargestNegativeOrZero, zlength, znth in *.
      right. split.
      * lia.
      * exists i. repeat split.
        -- lia.
        -- rewrite Hdecomp. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
        -- rewrite Hdecomp. rewrite Hx. rewrite app_Znth2 by (rewrite Hi; lia).
           rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
           simpl. reflexivity.
        -- intros k Hk Hkneg.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ destruct Hnegspec as [[Hz Hold] | [Hmax [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
              ** specialize (Hold k). rewrite app_Znth1 in Hkneg by (rewrite Hi; lia). lia.
              ** specialize (Hj4 k). rewrite app_Znth1 in Hkneg by (rewrite Hi; lia). lia.
           ++ subst k. rewrite Hx. lia.
    + dump_pre_spatial. exact Hposspec.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 :
  p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1_2 l2_2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1_2).
  let Hxle0 := fresh "Hxle0" in grab Hxle0 (Znth i lv 0 <= 0).
  let Hxgtmax := fresh "Hxgtmax" in grab Hxgtmax (Znth i lv 0 > maxneg).
  let Hxneg := fresh "Hxneg" in grab Hxneg (Znth i lv 0 < 0).
  let Hlt := fresh "Hlt" in grab Hlt (i < lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1_2 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1_2 minpos).
  assert (Hl2nz : 0 < Zlength l2_2).
  { rewrite Hdecomp in Hlen. rewrite Zlength_app in Hlen. lia. }
  destruct l2_2 as [| x t].
  { rewrite Zlength_nil in Hl2nz. lia. }
  assert (Hx : Znth i lv 0 = x).
  {
    rewrite Hdecomp.
    rewrite app_Znth2 by (rewrite Hi; lia).
    rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
  }
  Exists (l1_2 ++ x :: nil) t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. subst lv. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Hx in Hxgtmax, Hxneg.
      unfold LargestNegativeOrZero, zlength, znth in *.
      right. split.
      * lia.
      * exists i. repeat split.
        -- lia.
        -- rewrite Hdecomp. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
        -- rewrite Hdecomp. rewrite Hx. rewrite app_Znth2 by (rewrite Hi; lia).
           rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
           simpl. reflexivity.
        -- intros k Hk Hkneg.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ destruct Hnegspec as [[Hz Hold] | [Hmax [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
              ** specialize (Hold k). rewrite app_Znth1 in Hkneg by (rewrite Hi; lia). lia.
              ** specialize (Hj4 k). rewrite app_Znth1 in Hkneg by (rewrite Hi; lia). lia.
           ++ subst k. rewrite Hx. lia.
    + dump_pre_spatial. exact Hposspec.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 :
  p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1_2 l2_2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1_2).
  let Hxle0 := fresh "Hxle0" in grab Hxle0 (Znth i lv 0 <= 0).
  let Hxge0 := fresh "Hxge0" in grab Hxge0 (Znth i lv 0 >= 0).
  let Hlt := fresh "Hlt" in grab Hlt (i < lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1_2 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1_2 minpos).
  assert (Hl2nz : 0 < Zlength l2_2).
  { rewrite Hdecomp in Hlen. rewrite Zlength_app in Hlen. lia. }
  destruct l2_2 as [| x t].
  { rewrite Zlength_nil in Hl2nz. lia. }
  assert (Hx : Znth i lv 0 = x).
  {
    rewrite Hdecomp.
    rewrite app_Znth2 by (rewrite Hi; lia).
    rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
  }
  Exists (l1_2 ++ x :: nil) t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. subst lv. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Hx in Hxle0, Hxge0.
      unfold LargestNegativeOrZero, zlength, znth in *.
      destruct Hnegspec as [[Hz Hold] | [Hmax [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * left. split.
        -- exact Hz.
        -- intros k Hk.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ specialize (Hold k). apply Hold. lia.
           ++ subst k. rewrite Hx. lia.
      * right. split.
        -- exact Hmax.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkneg.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in Hkneg. lia.
    + dump_pre_spatial.
      rewrite Hx in Hxle0, Hxge0.
      unfold SmallestPositiveOrZero, zlength, znth in *.
      destruct Hposspec as [[Hz Hold] | [Hmin [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * left. split.
        -- exact Hz.
        -- intros k Hk.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ specialize (Hold k). apply Hold. lia.
           ++ subst k. rewrite Hx. lia.
      * right. split.
        -- exact Hmin.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkpos.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in Hkpos. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 :
  p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1_2 l2_2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1_2).
  let Hxle0 := fresh "Hxle0" in grab Hxle0 (Znth i lv 0 <= 0).
  let Hxlemax := fresh "Hxlemax" in grab Hxlemax (Znth i lv 0 <= maxneg).
  let Hxneg := fresh "Hxneg" in grab Hxneg (Znth i lv 0 < 0).
  let Hlt := fresh "Hlt" in grab Hlt (i < lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1_2 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1_2 minpos).
  assert (Hl2nz : 0 < Zlength l2_2).
  { rewrite Hdecomp in Hlen. rewrite Zlength_app in Hlen. lia. }
  destruct l2_2 as [| x t].
  { rewrite Zlength_nil in Hl2nz. lia. }
  assert (Hx : Znth i lv 0 = x).
  {
    rewrite Hdecomp.
    rewrite app_Znth2 by (rewrite Hi; lia).
    rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
  }
  Exists (l1_2 ++ x :: nil) t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. subst lv. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Hx in Hxle0, Hxlemax, Hxneg.
      unfold LargestNegativeOrZero, zlength, znth in *.
      destruct Hnegspec as [[Hz Hold] | [Hmax [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * lia.
      * right. split.
        -- exact Hmax.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkneg.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in *. lia.
    + dump_pre_spatial.
      rewrite Hx in Hxle0, Hxlemax, Hxneg.
      unfold SmallestPositiveOrZero, zlength, znth in *.
      destruct Hposspec as [[Hz Hold] | [Hmin [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * left. split.
        -- exact Hz.
        -- intros k Hk.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ specialize (Hold k). apply Hold. lia.
           ++ subst k. rewrite Hx. lia.
      * right. split.
        -- exact Hmin.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkpos.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in Hkpos. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 :
  p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1_2 l2_2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1_2).
  let Hxgemin := fresh "Hxgemin" in grab Hxgemin (Znth i lv 0 >= minpos).
  let Hxpos := fresh "Hxpos" in grab Hxpos (Znth i lv 0 > 0).
  let Hxnonneg := fresh "Hxnonneg" in grab Hxnonneg (Znth i lv 0 >= 0).
  let Hlt := fresh "Hlt" in grab Hlt (i < lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1_2 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1_2 minpos).
  assert (Hl2nz : 0 < Zlength l2_2).
  { rewrite Hdecomp in Hlen. rewrite Zlength_app in Hlen. lia. }
  destruct l2_2 as [| x t].
  { rewrite Zlength_nil in Hl2nz. lia. }
  assert (Hx : Znth i lv 0 = x).
  {
    rewrite Hdecomp.
    rewrite app_Znth2 by (rewrite Hi; lia).
    rewrite Hi. replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
  }
  Exists (l1_2 ++ x :: nil) t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. subst lv. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Hx in Hxpos.
      unfold LargestNegativeOrZero, zlength, znth in *.
      destruct Hnegspec as [[Hz Hold] | [Hmax [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * left. split.
        -- exact Hz.
        -- intros k Hk.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ specialize (Hold k). apply Hold. lia.
           ++ subst k. rewrite Hx. lia.
      * right. split.
        -- exact Hmax.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkneg.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Hdecomp in Hk; rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in Hkneg. lia.
    + dump_pre_spatial.
      rewrite Hx in Hxgemin, Hxpos, Hxnonneg.
      unfold SmallestPositiveOrZero, zlength, znth in *.
      destruct Hposspec as [[Hz Hold] | [Hmin [j [Hj1 [Hj2 [Hj3 Hj4]]]]]].
      * lia.
      * right. split.
        -- exact Hmin.
        -- exists j. repeat split; try exact Hj1; try exact Hj2; try exact Hj3.
           intros k Hk Hkpos.
           assert (Hcase : k < Zlength l1_2 \/ k = Zlength l1_2) by
             (rewrite Hdecomp in Hk; rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk; lia).
           destruct Hcase as [Hklt | Hkeq].
           ++ apply Hj4; lia.
           ++ subst k. rewrite Hx in *. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 :
  p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength. Intros_p Hlen.
  let Hdecomp := fresh "Hdecomp" in grab Hdecomp (lv = app l1 l2).
  let Hi := fresh "Hi" in grab Hi (i = Zlength l1).
  let Hige := fresh "Hige" in grab Hige (i >= lst_size_pre).
  let Hnegspec := fresh "Hnegspec" in grab Hnegspec (LargestNegativeOrZero l1 maxneg).
  let Hposspec := fresh "Hposspec" in grab Hposspec (SmallestPositiveOrZero l1 minpos).
  pose proof Zlength_app l1 l2 as HappLen.
  assert (Hi_eq : i = lst_size_pre) by lia.
  assert (Hl2len : Zlength l2 = 0) by (rewrite Hdecomp in Hlen; lia).
  apply Zlength_nil_inv in Hl2len.
  subst l2.
  rewrite app_nil_r in Hdecomp.
  subst lv.
  Exists retval_2 minpos maxneg.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single retval_2 0 maxneg).
    sep_apply (IntArray.seg_single retval_2 1 minpos).
    replace (maxneg :: minpos :: nil) with ((maxneg :: nil) ++ (minpos :: nil)) by reflexivity.
    sep_apply (IntArray.seg_merge_to_full retval_2 0 1 2 (maxneg :: nil) (minpos :: nil)).
    2: lia.
    cancel (IntArray.full retval_2 2 (maxneg :: minpos :: nil)).
    cancel (IntArray.full lst_pre lst_size_pre l1).
    cancel ((& ((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((& ((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
  - split_pures.
    + dump_pre_spatial. exact Hnegspec.
    + dump_pre_spatial. exact Hposspec.
Qed.
