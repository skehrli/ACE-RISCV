From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import selection.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip.

Set Default Proof Using "Type".
Local Opaque size_class_for round_up_size.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip_prelude.

  rep <-! liRStep.
  all: rep liRStep.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  all: try solve [unfold layout_wf, ly_align; simpl; apply Z.divide_1_l].
  Local Transparent round_up_size.
  all: lazymatch goal with
  | Hclass : size_class_for ?requested = Some ?class,
    Hlookup : heap_size_classes !! ?class = Some ?size |- _ =>
      have Hround : round_up_size (layout_sz layout) = size
        by rewrite /round_up_size Hclass /= (list_lookup_total_correct _ _ _ Hlookup)
  end.
  all: rewrite ?Hround.
  all: try lia.
  apply Z.le_ngt. intro Hlarge.
  have Hnone := proj2 (size_class_for_none _) Hlarge.
  congruence.
Qed.
End proof.
