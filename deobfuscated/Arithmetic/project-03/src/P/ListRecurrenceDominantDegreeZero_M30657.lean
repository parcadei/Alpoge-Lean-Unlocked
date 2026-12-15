import P.PositivityCases_M40932
import P.IntegralRelationOfRelativelyClosed_M15990
import P.SkolemPositivityPropertyHolds_M97048
import P.PrimrecIntNatAbs_M34347
import P.FinitePlaceLeOneOfIsIntegral_M50788

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem nat_degree_const_coordinate_eq_zero {s : ℕ} (β c : Fin s → ℂ) (b : ℂ) :
    (homogeneous_coordinate_coeff β (fun j => C (c j)) b).natDegree = 0 := by
  classical
  have h : homogeneous_coordinate_coeff β (fun j => C (c j)) b = C (∑ j, if β j = b then c j else 0) := by
    unfold homogeneous_coordinate_coeff
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : β j = b <;> simp [hj]
  rw [h, Polynomial.natDegree_C]

theorem class_form_comparison {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : IsClassForm_1 u L r β Q) (h' : ∀ m, (u (L * m + r) : ℂ) = expPolySum_1 β' Q' m)
    (h_loc_23187 : ∀ j, β' j ≠ 0) (i : Fin s) : homogeneous_coordinate_coeff β' Q' (β i) = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have h_loc_11548 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h_loc_23187⟩
  have hz := integral_relation_of_relatively_closed skolem_positivity_property_holds S h0
    (fun b => homogeneous_coordinate_coeff β Q b - homogeneous_coordinate_coeff β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_grouped_exp_poly β Q S hmem,
        sum_grouped_exp_poly β' Q' S h_loc_11548, ← h.2.2.2 m, ← h' m, sub_self])
    (β i) (hmem i)
  rw [← homogeneous_coordinate_coeff_apply_of_injective Q h.1 i]
  exact (sub_eq_zero.mp hz).symm

theorem class_form_nat_degree_eq_zero {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence_1 k H a u) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : IsClassForm_1 u L r β Q) (i : Fin s) : (Q i).natDegree = 0 := by
  obtain ⟨K, _, _, σ, _, z, γ, _, _, _, hz, _, _, _, _, complex_function_pairing⟩ := intermediate_field_height_condition_holds k H a u hu
  have com_102 : ∀ m, (u (L * m + r) : ℂ) =
      expPolySum_1 (fun j => σ (z j) ^ L) (fun j => C (σ (γ j) * σ (z j) ^ r)) m := by
    intro m
    have e : σ (u (L * m + r) : K) = σ (∑ j, γ j * z j ^ (L * m + r)) :=
      congrArg σ (complex_function_pairing (L * m + r))
    rw [_root_.map_intCast, _root_.map_sum] at e
    unfold expPolySum_1
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    show σ (γ j * z j ^ (L * m + r)) =
      (C (σ (γ j) * σ (z j) ^ r)).eval (m : ℂ) * (σ (z j) ^ L) ^ m
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow]
    ring
  have eva_108 : ∀ j, σ (z j) ^ L ≠ 0 := fun j => pow_ne_zero L ((_root_.map_ne_zero σ).mpr (hz j))
  rw [← class_form_comparison h com_102 eva_108 i]
  exact nat_degree_const_coordinate_eq_zero _ (fun j => σ (γ j) * σ (z j) ^ r) _

theorem list_recurrence_dominant_degree_zero :
    ∀ a init : List ℤ, IsSimpleList_1 a init → IsRecList_1 a init ∧
      ClassesSatisfy_1 (fun _ β Q => dominantDegree_1 β Q = 0) a.length (listRecurrence_1 a init) := by
  intro a init h
  have hrec : IsRecList_1 a init := ⟨h.1, h.2.2⟩
  obtain ⟨coefficient_linear_map_3, h0, ha, hi⟩ := skolem_threshold_condition_holds a init hrec
  have hs : IsSimpleRecurrence_1 a.length (recurrence_size a init) (fun i => a.get i)
      (listRecurrence_1 a init) := ⟨coefficient_linear_map_3, h.2.1, h0, ha, hi⟩
  refine ⟨hrec, ?_⟩
  intro r _ s β Q complex_function_pairing _
  show ((dominantIndices_1 β).sup fun i => (Q i).natDegree) = 0
  exact Nat.le_zero.mp (Finset.sup_le fun i _ =>
    (class_form_nat_degree_eq_zero hs complex_function_pairing i).le)

theorem exists_simple_positivity_decider :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList_1 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence_1 a init m) := by
  obtain ⟨f, hf, h_mem_1416⟩ := positivity_simple_dominant.1
  exact ⟨f, hf, fun a init h =>
    h_mem_1416 a init (list_recurrence_dominant_degree_zero a init h).1 (list_recurrence_dominant_degree_zero a init h).2⟩

theorem exists_simple_eventual_positivity_decider :
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList_1 a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence_1 a init m) := by
  obtain ⟨g, hg, h_mem_1416⟩ := positivity_simple_dominant.2
  exact ⟨g, hg, fun a init h =>
    h_mem_1416 a init (list_recurrence_dominant_degree_zero a init h).1 (list_recurrence_dominant_degree_zero a init h).2⟩

end w_arith.Roth_1.Positivity_1
