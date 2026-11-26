From refinedrust Require Import typing.

(** Keep this table in sync with SIZE_CLASSES in heap_allocator/allocator.rs. *)
Definition heap_size_classes : list Z :=
  [48; 64; 192; 2048; 4096; 6144; 8192; 8208; 12288; 24576; 32784; 49152; 264368].

Definition heap_block_alignment : Z := 16.
Definition heap_no_block : loc := NULL_loc.

(** Index of the first fitting class, or [None] if no class fits. *)
Definition size_class_for (requested : Z) : option nat :=
  fst <$> list_find (λ size, requested ≤ size) heap_size_classes.

(** Round a request up to its size class. The fallback index is irrelevant for
    requests no larger than the largest class. *)
Definition round_up_size (requested : nat) : Z :=
  heap_size_classes !!! (default 0%nat (size_class_for (Z.of_nat requested))).

Record size_class_heap := mk_size_class_heap {
  heap_start : loc;
  heap_end : loc;
  heap_unused : Z;
  heap_heads : list loc;
}.
Canonical Structure size_class_heapRT := directRT size_class_heap.

Global Instance size_class_heap_inhabited : Inhabited size_class_heap :=
  populate (mk_size_class_heap NULL_loc NULL_loc 0 []).

Definition free_list_empty (h : size_class_heap) (class : nat) : Prop :=
  h.(heap_heads) !! class = Some heap_no_block.

(** The unused suffix can hold a block of the selected class, including an exact fit. *)
Definition bump_has_available (h : size_class_heap) (class : nat) : Prop :=
  ∃ size,
    heap_size_classes !! class = Some size ∧
    size ≤ h.(heap_end).(loc_a) - h.(heap_start).(loc_a) - h.(heap_unused).

Definition size_class_heap_wf (h : size_class_heap) : Prop :=
  (* non-negative region *)
  0 < h.(heap_start).(loc_a) < h.(heap_end).(loc_a) ∧
  h.(heap_end).(loc_a) ≤ MaxInt usize ∧

  (* start aligned to 16 bytes *)
  h.(heap_start) `aligned_to` (Z.to_nat heap_block_alignment) ∧

  (* bump offset within heap *)
  0 ≤ h.(heap_unused) ≤ h.(heap_end).(loc_a) - h.(heap_start).(loc_a) ∧

  (* bump offset aligned to 16 bytes *)
  (heap_block_alignment | h.(heap_unused)) ∧

  (* heap heads has correct length *)
  length h.(heap_heads) = length heap_size_classes.

Definition heap_list_head (nodes : list loc) : loc :=
  default heap_no_block (head nodes).

Lemma heap_size_class_positive class size :
  heap_size_classes !! class = Some size → 0 < size.
Proof.
  intros Hsize. apply list_elem_of_lookup_2 in Hsize.
  rewrite /heap_size_classes !elem_of_cons elem_of_nil in Hsize.
  repeat (destruct Hsize as [-> | Hsize]; first lia).
  done.
Qed.

Lemma heap_size_class_storage_bounds class size :
  heap_size_classes !! class = Some size →
  Z.of_nat (ly_size void*) ≤ size ∧ size ≤ MaxInt isize.
Proof.
  intros Hsize. apply list_elem_of_lookup_2 in Hsize.
  rewrite /heap_size_classes !elem_of_cons elem_of_nil in Hsize.
  rewrite MaxInt_eq.
  change (8 ≤ size ∧ size ≤ 9223372036854775807).
  repeat (destruct Hsize as [-> | Hsize]; first lia).
  done.
Qed.

Section ownership.
  Context `{!typeGS Σ}.

  Definition own_range (π : thread_id) (l : loc) (n : nat) : iProp Σ :=
    guarded true (l ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout n 0)))%I.

  (** Each node owns storage at its actual pointer; [base] supplies only numeric
      bounds. The finite list and separating ownership exclude cycles and overlap. *)
  Fixpoint own_free_list (π : thread_id) (base : loc) (unused size : Z)
      (nodes : list loc) : iProp Σ :=
    match nodes with
    | [] => emp
    | p :: rest =>
        ⌜base.(loc_a) ≤ p.(loc_a) ∧
          p.(loc_a) + size ≤ base.(loc_a) + unused ∧
          (heap_block_alignment | p.(loc_a))⌝ ∗
        guarded true (p ◁ₗ[π, Owned]
          #(heap_list_head rest) @ ◁ alias_ptr_t) ∗
        own_range π (p +ₗ Z.of_nat (ly_size void*))
          (Z.to_nat (size - Z.of_nat (ly_size void*))) ∗
        own_free_list π base unused size rest
    end%I.

  Lemma own_free_list_head_bounds π base unused size nodes :
    own_free_list π base unused size nodes -∗
    ⌜heap_list_head nodes ≠ heap_no_block →
      base.(loc_a) ≤ (heap_list_head nodes).(loc_a) ∧
      (heap_list_head nodes).(loc_a) + size ≤ base.(loc_a) + unused ∧
      (heap_block_alignment | (heap_list_head nodes).(loc_a))⌝.
  Proof.
    destruct nodes as [|p rest]; simpl.
    - iIntros "_". iPureIntro. unfold heap_list_head. simpl. naive_solver.
    - iIntros "(%Hbounds & _)". iPureIntro.
      unfold heap_list_head. simpl. naive_solver.
  Qed.

  Lemma own_free_list_head_null π base unused size nodes :
    0 < base.(loc_a) →
    own_free_list π base unused size nodes -∗
    ⌜(heap_list_head nodes).(loc_a) = 0 ↔ nodes = []⌝.
  Proof.
    intros Hbase. destruct nodes as [|p rest]; simpl.
    - iIntros "_". iPureIntro. done.
    - iIntros "(%Hbounds & _)". iPureIntro.
      rewrite /heap_list_head /=. split; [lia | discriminate].
  Qed.

  Lemma own_free_list_unused_mono π base unused unused' size nodes :
    unused ≤ unused' →
    own_free_list π base unused size nodes -∗
    own_free_list π base unused' size nodes.
  Proof.
    intros Hle. induction nodes as [|p rest IH]; simpl.
    - iIntros "$".
    - iIntros "(%Hbounds & Hword & Hpayload & Hrest)".
      iSplitR; first (iPureIntro; naive_solver lia).
      iFrame "Hword Hpayload". by iApply IH.
  Qed.

  Global Instance own_range_ghost_droppable π l n :
    GhostDroppable (own_range π l n).
  Proof. unfold own_range. apply _. Defined.

  Global Instance own_free_list_ghost_droppable π base unused size nodes :
    GhostDroppable (own_free_list π base unused size nodes).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Defined.

  Global Instance own_free_lists_ghost_droppable π base unused sizes lists :
    GhostDroppable
      ([∗ list] size; nodes ∈ sizes; lists,
        own_free_list π base unused size nodes)%I.
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Defined.

  Section sharing.
  Context {rt : RT} (outer : rt) (assumptions : Prop).

  Global Instance own_range_shareable π κ κs l n :
    Shareable π κ κs outer assumptions (own_range π l n).
  Proof. unfold own_range. apply _. Defined.

  Global Instance own_free_list_shareable
      π κ κs base unused size nodes :
    Shareable π κ κs outer assumptions
      (own_free_list π base unused size nodes).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Defined.

  Global Instance own_free_lists_shareable
      π κ κs base unused sizes lists :
    Shareable π κ κs outer assumptions
      ([∗ list] size; nodes ∈ sizes; lists,
        own_free_list π base unused size nodes)%I.
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Defined.

  Global Instance own_range_shared_persistent π κ κs l n :
    Persistent
      (own_range_shareable π κ κs l n).(shareable_prop).
  Proof.
    unfold own_range_shareable, own_range.
    destruct (decide (n = 0%nat)); simpl; apply _.
  Qed.

  Global Instance own_free_list_shared_persistent
      π κ κs base unused size nodes :
    Persistent
      (own_free_list_shareable
        π κ κs base unused size nodes).(shareable_prop).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Qed.

  Global Instance own_free_lists_shared_persistent
      π κ κs base unused sizes lists :
    Persistent
      (own_free_lists_shareable
        π κ κs base unused sizes lists).(shareable_prop).
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Qed.

  Global Instance own_range_shared_mono π κs l n :
    ShareMono (fun κ =>
      (own_range_shareable π κ κs l n).(shareable_prop)).
  Proof.
    unfold own_range_shareable, own_range.
    destruct (decide (n = 0%nat)); simpl; apply _.
  Qed.

  Global Instance own_free_list_shared_mono
      π κs base unused size nodes :
    ShareMono (fun κ =>
      (own_free_list_shareable
        π κ κs base unused size nodes).(shareable_prop)).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Qed.

  Global Instance own_free_lists_shared_mono
      π κs base unused sizes lists :
    ShareMono (fun κ =>
      (own_free_lists_shareable
        π κ κs base unused sizes lists).(shareable_prop)).
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Qed.

  Global Instance own_free_lists_shared_as_shared
      π κ κs base unused sizes lists :
    AsShared κ
      (own_free_lists_shareable
        π κ κs base unused sizes lists).(shareable_prop).
  Proof.
    refine {| as_shared_pred := fun κ' =>
      (own_free_lists_shareable
        π κ' κs base unused sizes lists).(shareable_prop) |}.
    done.
  Defined.

  End sharing.
End ownership.
