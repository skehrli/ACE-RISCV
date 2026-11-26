From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import selection.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_SizeClassHeap_allocate.

Set Default Proof Using "Type".

Lemma heap_block_layout_aligned p layout :
  (layout_alignment_nat layout ≤ 16)%nat →
  p `aligned_to` 16 → p `aligned_to` layout_alignment_nat layout.
Proof.
  rewrite /layout_alignment_nat /alignment_to_align_nat /aligned_to.
  set (n := alignment_to_align_log2 (layout_alignment layout)).
  intros Hle Haligned.
  have Hn : (n ≤ 4)%nat.
  { apply (Nat.pow_le_mono_r_iff 2 n 4) in Hle; [exact Hle | lia]. }
  eapply Z.divide_trans; last exact Haligned.
  destruct n as [|[|[|[|[|n]]]]]; try lia.
  all: apply Z.mod_divide; [lia | reflexivity].
Qed.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_SizeClassHeap_allocate_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_SizeClassHeap_allocate_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_SizeClassHeap_allocate_prelude.

  destruct (size_class_for (Z.of_nat (layout_sz layout))) as [class|] eqn:Hclass.
  { opose proof* (size_class_for_lookup _ _ Hclass) as (block_size & Hsize & Hfits).
    have Hclass_bound := lookup_lt_Some _ _ _ Hsize.
    have Hpositive := heap_size_class_positive _ _ Hsize.
    have Haligned := heap_size_class_aligned _ _ Hsize.
    rep <-! liRStep.
    all: match goal with Hselection : context [Z.of_nat <$> size_class_for _] |- _ =>
      rewrite Hclass /= in Hselection end.
    all: simplify_eq.
    all: liShow.
    all: rewrite Hclass.
    all: rep <-! liRStep.
    rep liRStep.
    rename select (_ !! class = Some lt) into Hlt.
    change (replicate 13 (◁ int usize)%I !! class = Some lt) in Hlt.
    apply lookup_replicate in Hlt. destruct Hlt as [-> _].
    rename select (_ !! class = Some r) into Hvalue.
    change ((PlaceIn <$> heap_size_classes) !! class = Some r) in Hvalue.
    rewrite list_lookup_fmap Hsize /= in Hvalue. injection Hvalue as <-.
    liRStepUntil (@fold_list).
    fold (replicate 13 (◁ int usize)%I).
    rewrite list_insert_id; last
      (apply lookup_replicate; split; [done | rewrite Nat2Z.id; exact Hclass_bound]).
    rep <-! liRStep.
    liShow.
    iRename select (if_iSome _ _) into "Hbump".
    match type of Hfailure with if_None ?ret _ => destruct ret as [p|] end.
    { iEval (rewrite /if_iSome) in "Hbump".
      iDestruct "Hbump" as "(%Hp & %Hunused & %Hfits_bump & %Hpalign & %Hlower & %Hupper & Hstorage)".
      have Hrequested : p `aligned_to` layout_alignment_nat layout.
      { apply heap_block_layout_aligned; [lia | exact Hpalign]. }
      iEval (unfold own_range) in "Hstorage".
      iRevert "Hstorage".
      rep <-! liRStep.
      apply_update updateable_strip_guards.
      rep <-! liRStep.
    }
    iClear "Hbump".
    simpl in Hfailure. destruct Hfailure as [-> Hshort].
    have Hno_space := bump_has_available_insufficient _ _ _ Hsize Hshort.
    rep <-! liRStep.
  }
  have Htoo_large : 264368 < Z.of_nat (layout_sz layout).
  { by apply size_class_for_none. }
  rep <-! liRStep.
  all: match goal with Hselection : context [Z.of_nat <$> size_class_for _] |- _ =>
    rewrite Hclass /= in Hselection end.
  all: simplify_eq.
  all: liShow.
  all: rewrite Hclass.
  all: rep <-! liRStep.
  all: rep liRStep; liExplain.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  all: try solve [apply heap_block_layout_aligned; [lia | assumption]].
  all: try solve [rewrite MinInt_eq MaxInt_eq; done].
  all: try solve [left; apply Nat2Z.inj_lt; exact Htoo_large].
Qed.
End proof.
