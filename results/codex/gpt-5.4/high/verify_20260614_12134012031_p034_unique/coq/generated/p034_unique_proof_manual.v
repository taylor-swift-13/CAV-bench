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
From SimpleC.EE.CAV.verify_20260614_12134012031_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
From SimpleC.EE.QCP_demos_LLM Require Import majorityElement_lib.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  Exists l.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - repeat split_pures; dump_pre_spatial; simpl;
      unfold list_not_contains, list_contains; auto; try lia.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  match goal with | H : Znth (i - 0) l 0 <> x_pre |- _ => rename H into Hneq end.
  match goal with | H : i < n_pre |- _ => rename H into Hlt0 end.
  match goal with | H : 0 <= n_pre |- _ => rename H into Hnlo end.
  match goal with | H : n_pre < INT_MAX |- _ => rename H into Hnhi end.
  match goal with | H : n_pre = Zlength l |- _ => rename H into Hlen end.
  match goal with | H : l = app l1_2 l2_2 |- _ => rename H into Happ end.
  match goal with | H : i = Zlength l1_2 |- _ => rename H into Hi end.
  match goal with | H : list_not_contains x_pre l1_2 |- _ => rename H into Hnot end.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)) by
    (rewrite <- Happ; rewrite <- Hlen; exact Hlt0).
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 Hi Hlt) as
    [a [rest [Hl2 Hz]]].
  rewrite Hl2 in Hz.
  replace (i - 0) with i in Hneq by lia.
  rewrite Happ in Hneq.
  rewrite Hl2 in Hneq.
  rewrite Hz in Hneq.
  Exists (l1_2 ++ (Znth i (l1_2 ++ l2_2) 0 :: nil)).
  Exists rest.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial; exact Hnlo.
    + dump_pre_spatial; exact Hnhi.
    + dump_pre_spatial; exact Hlen.
    + dump_pre_spatial; rewrite Happ, Hl2, <- app_assoc, Hz; reflexivity.
    + dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil, Hi; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold list_not_contains, list_contains in *.
      intro Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      * apply Hnot in Hin. contradiction.
      * simpl in Hin. destruct Hin as [Heq | Hin].
        {
          rewrite Hl2 in Heq.
          rewrite Hz in Heq.
          apply Hneq.
          exact Heq.
        }
        { contradiction. }
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold list_not_contains, list_contains in *.
      match goal with | H : i >= n_pre |- _ => rename H into Hge end.
      match goal with | H : n_pre = Zlength l |- _ => rename H into Hlen end.
      match goal with | H : l = app l1 l2 |- _ => rename H into Happ end.
      match goal with | H : i = Zlength l1 |- _ => rename H into Hi end.
      match goal with | H : i <= n_pre |- _ => rename H into Hle end.
      match goal with | H : ~ In x_pre l1 |- _ => rename H into Hnot end.
      assert (Hi_eq : i = n_pre) by lia.
      assert (Hl2len : Zlength l2 = 0).
      {
        rewrite Happ in Hlen.
        rewrite Zlength_app in Hlen.
        rewrite <- Hi_eq in Hlen.
        rewrite Hi in Hlen.
        lia.
      }
      apply Zlength_nil_inv in Hl2len.
      subst l2.
      rewrite app_nil_r in Happ.
      rewrite Happ.
      exact Hnot.
    + dump_pre_spatial. exact H2.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial.
      unfold list_contains in *.
      match goal with | H : Znth (i - 0) l 0 = x_pre |- _ => rename H into Hcur end.
      match goal with | H : i < n_pre |- _ => rename H into Hlt0 end.
      match goal with | H : n_pre = Zlength l |- _ => rename H into Hlen end.
      match goal with | H : l = app l1 l2 |- _ => rename H into Happ end.
      match goal with | H : i = Zlength l1 |- _ => rename H into Hi end.
      assert (Hlt : i < Zlength (l1 ++ l2)) by
        (rewrite <- Happ; rewrite <- Hlen; exact Hlt0).
      destruct (app_Znth_suffix_cons l1 l2 i 0 Hi Hlt) as
        [a [rest [Hl2 Hz]]].
      rewrite Hl2 in Hz.
      replace (i - 0) with i in Hcur by lia.
      rewrite Happ in Hcur.
      rewrite Hl2 in Hcur.
      rewrite Hz in Hcur.
      subst a.
      rewrite Happ, Hl2, in_app_iff.
      right. simpl. left. reflexivity.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  match goal with | H : retval_2 <> 0 |- _ => rename H into Hretval2 end.
  match goal with | H : retval <> 0 |- _ => rename H into Hretval end.
  match goal with | H : 0 <= l_size_pre |- _ => rename H into Hnlo end.
  match goal with | H : l_size_pre < INT_MAX |- _ => rename H into Hnhi end.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - repeat split_pures.
    all: dump_pre_spatial; simpl in *;
      first [ exact Hnlo
            | exact Hnhi
            | exact Hretval
            | exact Hretval2
            | lia
            | rewrite Zlength_nil; reflexivity
            | constructor
            | (intros z Hz; unfold list_contains in *;
               unfold sublist in Hz; simpl in Hz; contradiction)
            | (intros z Hz; unfold list_contains in *; contradiction)
            ].
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  match goal with
  | H : list_not_contains (Znth i input_l 0) output_l_2 |- _ =>
      rename H into Hnotcur
  end.
  match goal with | H : output_size = Zlength output_l_2 |- _ => rename H into Hsize end.
  match goal with | H : i < l_size_pre |- _ => rename H into Hlt0 end.
  match goal with | H : 0 <= l_size_pre |- _ => rename H into Hnlo end.
  match goal with | H : l_size_pre < INT_MAX |- _ => rename H into Hnhi end.
  match goal with | H : out <> 0 |- _ => rename H into Hout end.
  match goal with | H : data <> 0 |- _ => rename H into Hdata end.
  match goal with | H : 0 <= i |- _ => rename H into Hilo end.
  match goal with | H : i <= l_size_pre |- _ => rename H into Hile end.
  match goal with | H : 0 <= output_size |- _ => rename H into Houtszlo end.
  match goal with | H : output_size <= i |- _ => rename H into Houtle end.
  match goal with | H : NoDup output_l_2 |- _ => rename H into Hnodup end.
  match goal with
  | H : forall z : Z, list_contains z (sublist 0 i input_l) -> list_contains z output_l_2 |- _ =>
      rename H into Hfwd
  end.
  match goal with
  | H : forall z : Z, list_contains z output_l_2 -> list_contains z (sublist 0 i input_l) |- _ =>
      rename H into Hbwd
  end.
  prop_apply (IntArray.full_Zlength l_pre l_size_pre input_l).
  Intros_p Hinput_len.
  assert (Hnodup_app :
    NoDup (output_l_2 ++ (Znth i input_l 0 :: nil))).
  {
    unfold list_not_contains, list_contains in Hnotcur.
    assert (forall l0 : list Z, NoDup l0 -> ~ In (Znth i input_l 0) l0 ->
            NoDup (l0 ++ (Znth i input_l 0 :: nil))) as Haux.
    {
      intros l0 Hnd.
      induction Hnd; intro Hnin.
      - simpl. constructor.
        + intro Hin. inversion Hin.
        + constructor.
      - simpl. constructor.
        + intro Hin.
          apply in_app_or in Hin.
          destruct Hin as [Hin | Hin].
          * contradiction.
          * simpl in Hin. destruct Hin as [Heq | Hin].
            -- subst x. apply Hnin. left. reflexivity.
            -- contradiction.
        + apply IHHnd.
          intro Hin. apply Hnin. right. exact Hin.
    }
    apply Haux; assumption.
  }
  Exists (output_l_2 ++ (Znth i input_l 0 :: nil)).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ (Znth i input_l 0 :: nil))).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
  - split_pures.
    + dump_pre_spatial. exact Hnlo.
    + dump_pre_spatial. exact Hnhi.
    + dump_pre_spatial. exact Hout.
    + dump_pre_spatial. exact Hdata.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, Hsize. lia.
    + dump_pre_spatial. exact Hnodup_app.
    + dump_pre_spatial.
      intros z Hz.
      unfold list_contains in *.
      rewrite (sublist_split 0 (i + 1) i input_l) in Hz by (try rewrite Hinput_len; lia).
      rewrite (sublist_single 0 i input_l) in Hz by (try rewrite Hinput_len; lia).
      rewrite in_app_iff in Hz.
      rewrite in_app_iff.
      destruct Hz as [Hz | Hz].
      * left. apply Hfwd. exact Hz.
      * right. simpl in Hz. simpl.
        destruct Hz as [Heq | Hz].
        { left. exact Heq. }
        { contradiction. }
    + dump_pre_spatial.
      intros z Hz.
      unfold list_contains in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by (try rewrite Hinput_len; lia).
      rewrite (sublist_single 0 i input_l) by (try rewrite Hinput_len; lia).
      rewrite in_app_iff.
      rewrite in_app_iff in Hz.
      destruct Hz as [Hz | Hz].
      * left. apply Hbwd. exact Hz.
      * simpl in Hz. destruct Hz as [Heq | Hz].
        { right. simpl. left. exact Heq. }
        { contradiction. }
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  match goal with | H : output_size_2 = Zlength sorted_l |- _ => rename H into Hsorted_size end.
  match goal with | H : l_size_pre = Zlength sorted_full_l |- _ => rename H into Hfull_size end.
  match goal with | H : sublist 0 output_size_2 sorted_full_l = sorted_l |- _ => rename H into Hsorted_prefix end.
  match goal with | H : sorted_int_list_by 1 sorted_l |- _ => rename H into Hsorted end.
  match goal with | H : Permutation output_l_2 sorted_l |- _ => rename H into Hperm end.
  match goal with | H : i >= l_size_pre |- _ => rename H into Hige end.
  match goal with | H : 0 <= l_size_pre |- _ => rename H into Hnlo end.
  match goal with | H : l_size_pre < INT_MAX |- _ => rename H into Hnhi end.
  match goal with | H : out <> 0 |- _ => rename H into Hout end.
  match goal with | H : data_2 <> 0 |- _ => rename H into Hdata end.
  match goal with | H : 0 <= i |- _ => rename H into Hilo end.
  match goal with | H : i <= l_size_pre |- _ => rename H into Hile end.
  match goal with | H : 0 <= output_size_2 |- _ => rename H into Houtszlo end.
  match goal with | H : output_size_2 <= i |- _ => rename H into Houtszle end.
  match goal with | H : output_size_2 = Zlength output_l_2 |- _ => rename H into Houtput_size end.
  match goal with | H : NoDup output_l_2 |- _ => rename H into Hnodup end.
  match goal with
  | H : forall z : Z, list_contains z (sublist 0 i input_l) -> list_contains z output_l_2 |- _ =>
      rename H into Hfwd
  end.
  match goal with
  | H : forall z : Z, list_contains z output_l_2 -> list_contains z (sublist 0 i input_l) |- _ =>
      rename H into Hbwd
  end.
  prop_apply (IntArray.full_Zlength l_pre l_size_pre input_l).
  Intros_p Hinput_len.
  Exists sorted_full_l.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.full data_2 l_size_pre sorted_full_l).
  - split_pures.
    + dump_pre_spatial. exact Hout.
    + dump_pre_spatial. exact Hdata.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hsorted_size.
    + dump_pre_spatial. exact Hfull_size.
    + dump_pre_spatial. exact Hsorted_prefix.
    + dump_pre_spatial.
      unfold problem_34_spec.
      split.
      * unfold sorted_int_list_by in Hsorted.
        simpl in Hsorted.
        exact Hsorted.
      * split.
        -- eapply Permutation_NoDup; eauto.
        -- intro z.
           split.
           ++ intro Hin.
              unfold list_contains in *.
              assert (Hi_eq : i = l_size_pre) by lia.
              assert (Hsuball : sublist 0 i input_l = input_l).
              {
                rewrite Hi_eq.
                rewrite (sublist_self input_l l_size_pre) by exact (eq_sym Hinput_len).
                reflexivity.
              }
              rewrite <- Hsuball in Hin.
              eapply Permutation_in.
              { exact Hperm. }
              { apply Hfwd.
                exact Hin. }
           ++ intro Hin.
              unfold list_contains in *.
              assert (Hi_eq : i = l_size_pre) by lia.
              assert (Hsuball : sublist 0 i input_l = input_l).
              {
                rewrite Hi_eq.
                rewrite (sublist_self input_l l_size_pre) by exact (eq_sym Hinput_len).
                reflexivity.
              }
              rewrite <- Hsuball.
              apply Hbwd.
              eapply Permutation_in.
              { apply Permutation_sym. exact Hperm. }
              { exact Hin. }
Qed.
