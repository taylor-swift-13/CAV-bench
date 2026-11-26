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
From SimpleC.EE.CAV.verify_20260703_03541127255_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p027_filp_case.
Local Open Scope sac.

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n"))) # Int |-> len).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - prop_apply (CharArray.full_Zlength str_pre (len + 1) (l ++ 0 :: nil)).
    Intros.
    split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hlen_eq : Zlength l = len).
    {
      match goal with
      | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
      end.
    }
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      assert (Hi_l : 0 <= i < Zlength l) by (rewrite Hlen_eq; lia).
      rewrite app_Znth1 by exact Hi_l.
      reflexivity.
    }
    rewrite Happ in *.
    unfold flip_char.
    assert (Hb :
      ((97 <=? Znth i l 0)%Z &&
       (Znth i l 0 <=? 122)%Z)%bool = true).
    {
      apply andb_true_intro; split; apply Z.leb_le; lia.
    }
    rewrite Hb.
    simpl.
    lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - prop_apply (CharArray.full_Zlength str_pre (len + 1) (l ++ 0 :: nil)).
    Intros.
    split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hlen_eq : Zlength l = len).
    {
      match goal with
      | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
      end.
    }
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      assert (Hi_l : 0 <= i < Zlength l) by (rewrite Hlen_eq; lia).
      rewrite app_Znth1 by exact Hi_l.
      reflexivity.
    }
    rewrite Happ in *.
    unfold flip_char.
    assert (Hb_lower :
      ((97 <=? Znth i l 0)%Z &&
       (Znth i l 0 <=? 122)%Z)%bool = false).
    {
      apply andb_false_intro1.
      apply Z.leb_gt.
      lia.
    }
    rewrite Hb_lower.
    assert (Hb_upper :
      ((65 <=? Znth i l 0)%Z &&
       (Znth i l 0 <=? 90)%Z)%bool = true).
    {
      apply andb_true_intro; split; apply Z.leb_le; lia.
    }
    rewrite Hb_upper.
    simpl.
    lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - prop_apply (CharArray.full_Zlength str_pre (len + 1) (l ++ 0 :: nil)).
    Intros.
    split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hlen_eq : Zlength l = len).
    {
      match goal with
      | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
      end.
    }
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      assert (Hi_l : 0 <= i < Zlength l) by (rewrite Hlen_eq; lia).
      rewrite app_Znth1 by exact Hi_l.
      reflexivity.
    }
    rewrite Happ in *.
    unfold flip_char.
    assert (Hb_lower : (97 <=? Znth i l 0)%Z = false).
    {
      apply Z.leb_gt.
      lia.
    }
    rewrite Hb_lower.
    assert (Hb_upper : (65 <=? Znth i l 0)%Z = false).
    {
      apply Z.leb_gt.
      lia.
    }
    rewrite Hb_upper.
    simpl.
    lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - prop_apply (CharArray.full_Zlength str_pre (len + 1) (l ++ 0 :: nil)).
    Intros.
    split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hlen_eq : Zlength l = len).
    {
      match goal with
      | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
      end.
    }
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      assert (Hi_l : 0 <= i < Zlength l) by (rewrite Hlen_eq; lia).
      rewrite app_Znth1 by exact Hi_l.
      reflexivity.
    }
    rewrite Happ in *.
    unfold flip_char.
    assert (Hb_lower :
      ((97 <=? Znth i l 0)%Z &&
       (Znth i l 0 <=? 122)%Z)%bool = false).
    {
      apply andb_false_intro2.
      apply Z.leb_gt.
      lia.
    }
    rewrite Hb_lower.
    assert (Hb_upper :
      ((65 <=? Znth i l 0)%Z &&
       (Znth i l 0 <=? 90)%Z)%bool = false).
    {
      apply andb_false_intro2.
      apply Z.leb_gt.
      lia.
    }
    rewrite Hb_upper.
    simpl.
    lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - prop_apply (CharArray.full_Zlength str_pre (len + 1) (l ++ 0 :: nil)).
    Intros.
    split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hlen_eq : Zlength l = len).
    {
      match goal with
      | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
      end.
    }
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    {
      assert (Hi_l : 0 <= i < Zlength l) by (rewrite Hlen_eq; lia).
      rewrite app_Znth1 by exact Hi_l.
      reflexivity.
    }
    rewrite Happ in *.
    unfold flip_char.
    assert (Hb_lower : (97 <=? Znth i l 0)%Z = false).
    {
      apply Z.leb_gt.
      lia.
    }
    rewrite Hb_lower.
    assert (Hb_upper :
      ((65 <=? Znth i l 0)%Z &&
       (Znth i l 0 <=? 90)%Z)%bool = false).
    {
      apply andb_false_intro2.
      apply Z.leb_gt.
      lia.
    }
    rewrite Hb_upper.
    simpl.
    lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_3 : p027_filp_case_entail_wit_3.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ signed_last_nbits w 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (out_prefix_2 ++ signed_last_nbits w 8 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - prop_apply (CharArray.full_Zlength str_pre (len + 1) (l ++ 0 :: nil)).
    Intros.
    split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hlen_eq : Zlength l = len).
    {
      match goal with
      | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
      end.
    }
	    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
	      lia.
	    + intros k Hk.
	      assert (Hlen_eq : Zlength l = len).
	      {
	        match goal with
	        | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
	            rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
	        end.
	      }
	      destruct (Z.eq_dec k i) as [-> | Hneq].
      * rewrite app_Znth2 by lia.
        replace (i - Zlength out_prefix_2) with 0 by lia.
        rewrite Znth0_cons.
        subst w.
	        set (x := Znth i l 0).
	        assert (Hrange_x : 0 <= x <= 127).
	        {
	          subst x.
	          match goal with
	          | Hchar : char_range l |- _ =>
	              pose proof (Hchar i ltac:(rewrite Hlen_eq; lia))
	          end.
	          lia.
	        }
	        assert (Hrange_flip : -128 <= flip_char x < 128).
	        {
	          unfold flip_char.
	          destruct (andb (Z.leb 97 x) (Z.leb x 122)) eqn:Hlower.
	          - apply andb_true_iff in Hlower as [Hlow1 Hlow2].
	            apply Z.leb_le in Hlow1.
	            apply Z.leb_le in Hlow2.
	            lia.
	          - destruct (andb (Z.leb 65 x) (Z.leb x 90)) eqn:Hupper.
	            + apply andb_true_iff in Hupper as [Hup1 Hup2].
	              apply Z.leb_le in Hup1.
	              apply Z.leb_le in Hup2.
              lia.
            + lia.
        }
        change (signed_last_nbits (flip_char x) 8) with
          (signed_last_nbits (flip_char x) 8).
        rewrite signed_last_nbits_eq.
        2:{ lia. }
        2:{
          change (2 ^ (8 - 1)) with 128.
          exact Hrange_flip.
        }
        reflexivity.
	      * rewrite app_Znth1 by lia.
	        match goal with
	        | Hpref :
	            forall k_4 : Z,
	            0 <= k_4 < i -> Znth k_4 out_prefix_2 0 = flip_char (Znth k_4 l 0)
	          |- _ =>
	            apply Hpref; lia
	        end.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_4 : p027_filp_case_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_prefix.
  split_pure_spatial.
  - rewrite Hi.
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out len out_prefix).
    cancel (CharArray.undef_seg out len (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    intros k Hk.
    rewrite <- Hi in Hk.
    match goal with
    | Hpref :
        forall k_4 : Z,
        0 <= k_4 < Zlength out_prefix ->
        Znth k_4 out_prefix 0 = flip_char (Znth k_4 l 0)
      |- _ =>
        apply Hpref; lia
    end.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - rewrite CharArray.undef_seg_empty.
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (out_l_2 ++ 0 :: nil)).
    cancel.
  - prop_apply (CharArray.full_Zlength str_pre (len + 1) (l ++ 0 :: nil)).
    Intros.
    split_pures; dump_pre_spatial; try assumption.
    + intros k Hk.
      assert (Hlen_l : Zlength l = len).
      {
        match goal with
        | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
            rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
        end.
      }
      match goal with
      | Hrel :
          forall k_4 : Z,
          0 <= k_4 < len -> Znth k_4 out_l_2 0 = flip_char (Znth k_4 l 0)
        |- _ =>
          pose proof (Hrel k Hk) as Hflip_eq
      end.
      match goal with
      | Hchar : char_range l |- _ =>
          pose proof (Hchar k ltac:(rewrite Hlen_l; exact Hk)) as Hrange_in
      end.
      match goal with
      | Hnz :
          forall k_3 : Z, 0 <= k_3 < len -> Znth k_3 l 0 <> 0
        |- _ =>
          pose proof (Hnz k Hk) as Hnz_in
      end.
      unfold not; intro Hzero.
      rewrite Hflip_eq in Hzero.
      unfold flip_char in Hzero.
      destruct (andb (Z.leb 97 (Znth k l 0)) (Z.leb (Znth k l 0) 122)) eqn:Hlower.
      * apply andb_true_iff in Hlower as [Hlow1 Hlow2].
        apply Z.leb_le in Hlow1.
        apply Z.leb_le in Hlow2.
        lia.
      * destruct (andb (Z.leb 65 (Znth k l 0)) (Z.leb (Znth k l 0) 90)) eqn:Hupper.
        -- apply andb_true_iff in Hupper as [Hup1 Hup2].
           apply Z.leb_le in Hup1.
           apply Z.leb_le in Hup2.
           lia.
        -- contradiction.
    + assert (Hlen_l : Zlength l = len).
      {
        match goal with
        | Hlen_app : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
            rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app; lia
        end.
      }
      assert (Hlen_nat : length l = length out_l_2).
      {
        apply Nat2Z.inj.
        rewrite <- (Zlength_correct l).
        rewrite <- (Zlength_correct out_l_2).
        match goal with
        | Hlen_out : Zlength out_l_2 = len |- _ =>
            rewrite Hlen_l, Hlen_out; reflexivity
        end.
      }
      assert (Hstrlen_list : forall xs : list Z,
        String.length (string_of_list xs) = length xs).
      {
        intros xs.
        induction xs as [|x xs IH]; simpl; auto.
      }
      assert (Hget_list : forall (xs : list Z) (n : nat),
        (n < length xs)%nat ->
        String.get n (string_of_list xs) =
        Some (ascii_of (Znth (Z.of_nat n) xs 0))).
      {
        intros xs.
        induction xs as [|x xs IH]; intros n Hn; simpl in *.
        - lia.
        - destruct n as [|n].
          + rewrite Znth0_cons.
            reflexivity.
          + rewrite Znth_cons by lia.
            replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
            apply IH.
            lia.
      }
      unfold problem_27_spec.
      split.
      * rewrite !Hstrlen_list.
        exact Hlen_nat.
      * intros n c Hn Hget.
        pose proof Hn as Hn_in.
        rewrite Hstrlen_list in Hn_in.
        pose proof (Hget_list l n Hn_in) as Hin_get.
        rewrite Hget in Hin_get.
        inversion Hin_get; subst c; clear Hin_get.
        assert (Hn_out : (n < length out_l_2)%nat).
        {
          rewrite <- Hlen_nat.
          exact Hn_in.
        }
        pose proof (Hget_list out_l_2 n Hn_out) as Hout_get.
        assert (HnZ : 0 <= Z.of_nat n < len).
        {
          rewrite <- Hlen_l.
          rewrite Zlength_correct.
          lia.
        }
        match goal with
        | Hrel :
            forall k_4 : Z,
            0 <= k_4 < len -> Znth k_4 out_l_2 0 = flip_char (Znth k_4 l 0)
          |- _ =>
            pose proof (Hrel (Z.of_nat n) HnZ) as Hflip_eq
        end.
        set (x := Znth (Z.of_nat n) l 0) in *.
        assert (Hrange_x : 0 <= x <= 127).
        {
          subst x.
          rewrite <- Hlen_l in HnZ.
          match goal with
          | Hchar : char_range l |- _ =>
              exact (Hchar (Z.of_nat n) HnZ)
          end.
        }
        assert (Hnat : nat_of_ascii (ascii_of x) = Z.to_nat x).
        {
          unfold ascii_of.
          apply nat_ascii_embedding.
          lia.
        }
        split.
        -- intro Hlow.
           assert (Hlow_nat : (97 <= Z.to_nat x <= 122)%nat).
           {
             unfold IsLow in Hlow.
             rewrite Hnat in Hlow.
             change (nat_of_ascii "a") with 97%nat in Hlow.
             change (nat_of_ascii "z") with 122%nat in Hlow.
             exact Hlow.
           }
           assert (Hlow_z : 97 <= x <= 122).
           {
             destruct Hlow_nat as [Hlow1 Hlow2].
             apply Nat2Z.inj_le in Hlow1.
             apply Nat2Z.inj_le in Hlow2.
             rewrite Z2Nat.id in Hlow1 by lia.
             rewrite Z2Nat.id in Hlow2 by lia.
             lia.
           }
	           rewrite Hout_get.
	           rewrite Hflip_eq.
	           unfold Upper, flip_char.
	           assert (Hb_z : andb (Z.leb 97 x) (Z.leb x 122) = true).
	           {
	             apply andb_true_intro; split; apply Z.leb_le; lia.
	           }
           rewrite Hb_z.
           rewrite Hnat.
           change (nat_of_ascii "a") with 97%nat.
           change (nat_of_ascii "z") with 122%nat.
           assert (Hb_nat :
             ((97 <=? Z.to_nat x)%nat &&
              (Z.to_nat x <=? 122)%nat)%bool = true).
           {
	             destruct Hlow_nat as [Hlow1 Hlow2].
	             apply andb_true_intro; split; apply Nat.leb_le; lia.
	           }
	           rewrite Hb_nat.
	           unfold ascii_of.
	           f_equal.
	           rewrite Z2Nat.inj_sub by lia.
	           reflexivity.
        -- split.
           ++ intro Hup.
              assert (Hup_nat : (65 <= Z.to_nat x <= 90)%nat).
              {
                unfold IsUp in Hup.
                rewrite Hnat in Hup.
                change (nat_of_ascii "A") with 65%nat in Hup.
                change (nat_of_ascii "Z") with 90%nat in Hup.
                exact Hup.
              }
              assert (Hup_z : 65 <= x <= 90).
              {
                destruct Hup_nat as [Hup1 Hup2].
                apply Nat2Z.inj_le in Hup1.
                apply Nat2Z.inj_le in Hup2.
                rewrite Z2Nat.id in Hup1 by lia.
                rewrite Z2Nat.id in Hup2 by lia.
                lia.
              }
	              rewrite Hout_get.
	              rewrite Hflip_eq.
	              unfold Lower, flip_char.
	              assert (Hb_lower : andb (Z.leb 97 x) (Z.leb x 122) = false).
	              {
	                apply andb_false_intro1.
                apply Z.leb_gt.
                lia.
              }
              rewrite Hb_lower.
              assert (Hb_upper : andb (Z.leb 65 x) (Z.leb x 90) = true).
              {
                apply andb_true_intro; split; apply Z.leb_le; lia.
              }
              rewrite Hb_upper.
              rewrite Hnat.
              change (nat_of_ascii "A") with 65%nat.
              change (nat_of_ascii "Z") with 90%nat.
              assert (Hb_nat :
                ((65 <=? Z.to_nat x)%nat &&
                 (Z.to_nat x <=? 90)%nat)%bool = true).
              {
	                destruct Hup_nat as [Hup1 Hup2].
	                apply andb_true_intro; split; apply Nat.leb_le; lia.
	              }
	              rewrite Hb_nat.
	              unfold ascii_of.
	              f_equal.
	              rewrite Z2Nat.inj_add by lia.
	              reflexivity.
           ++ intros [Hnot_low Hnot_up].
              rewrite Hout_get.
              rewrite Hflip_eq.
              unfold flip_char.
              destruct (andb (Z.leb 97 x) (Z.leb x 122)) eqn:Hlower.
              ** exfalso.
                 apply Hnot_low.
                 unfold IsLow.
                 rewrite Hnat.
                 change (nat_of_ascii "a") with 97%nat.
                 change (nat_of_ascii "z") with 122%nat.
	                 apply andb_true_iff in Hlower as [Hlow1 Hlow2].
	                 split.
	                 --- change 97%nat with (Z.to_nat 97).
	                     apply (proj1 (Z2Nat.inj_le 97 x ltac:(lia) ltac:(lia))).
	                     lia.
	                 --- change 122%nat with (Z.to_nat 122).
	                     apply (proj1 (Z2Nat.inj_le x 122 ltac:(lia) ltac:(lia))).
	                     lia.
              ** destruct (andb (Z.leb 65 x) (Z.leb x 90)) eqn:Hupper.
                 --- exfalso.
                     apply Hnot_up.
                     unfold IsUp.
                     rewrite Hnat.
                     change (nat_of_ascii "A") with 65%nat.
                     change (nat_of_ascii "Z") with 90%nat.
	                     apply andb_true_iff in Hupper as [Hup1 Hup2].
	                     split.
	                     +++ change 65%nat with (Z.to_nat 65).
	                         apply (proj1 (Z2Nat.inj_le 65 x ltac:(lia) ltac:(lia))).
	                         lia.
	                     +++ change 90%nat with (Z.to_nat 90).
	                         apply (proj1 (Z2Nat.inj_le x 90 ltac:(lia) ltac:(lia))).
	                         lia.
                 --- reflexivity.
Qed.
