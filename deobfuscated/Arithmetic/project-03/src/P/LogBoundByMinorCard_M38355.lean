module

public import P.InrMemIff_M40673

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : FiniteFamilyData B}
  (t : FiniteIndexData_1 D Z W)

theorem log_bound_by_minor_card : ∑ b, t.prime_measure_scale_estimate b = ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) * Real.log (Fintype.card t.ArithmeticCompatibility) +
    ∑ j, D.sum_nat_abs_coeff_le j * Real.log (Fintype.card t.auxiliary_matrix_minor) := by
  simp only [FiniteIndexData_1.prime_measure_scale_estimate, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem based_comparison_of_filtered_indices :
    BasedComparisonFamily (exists_bounded_integer_kernel_generators (operator_family_lipschitz_bound (fun _ : B => t.ArithmeticCompatibility) fun b => sum_filtered_indices V fun q : Q D => q.isLeft ∧ faithful_killing_representation D q = b)
      (operator_family_lipschitz_bound (fun _ : D.J => t.auxiliary_matrix_minor) fun j => sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (eval2_pderiv_sum_smul_map t V ∅) := by
  rw [operator_family_lipschitz_bound, operator_family_lipschitz_bound, product_block_expansion]
  refine based_comparison_reindex (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.loc_of_precomp (fun _ => Classical.arbitrary _) fun h _ x => by simp [lattice_test_pairing, agree_on_incident_indices]
  have hf : ∀ (h : complex_function_condition_2 t) (k : NatBoundIndex t), lattice_test_pairing t V ∅ (.inr q) h (k, Classical.arbitrary _) = algebraic_independent_of_adjoin_eq_top (k = bound_index t q h) :=
    fun h k => slice_eq_indicator_of_not t (not_finite_constraint_empty q) ..
  rcases q with a | j | j
  · exact Loc.bound_index (bound_index t (.inl a)) _ (fun x k => algebraic_independent_of_adjoin_eq_top (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [bound_index, faithful_killing_representation, agree_on_incident_indices]
  · exact Loc.bound_index (bound_index t (.inr (.inl j))) _ (fun x k => algebraic_independent_of_adjoin_eq_top (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [bound_index, agree_on_incident_indices]
  · exact Loc.bound_index (bound_index t (.inr (.inr j))) _ (fun x k => algebraic_independent_of_adjoin_eq_top (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [bound_index, agree_on_incident_indices]

theorem coordinate_factor_empty_ne_zero : eval2_pderiv_sum_smul_map t V ∅ ≠ 0 :=
  (based_comparison_of_filtered_indices t).local_factor_congruence (siegel_product_ne_zero (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _))

theorem eval_section_le_extend_coordinates (F : Flat) (y : V → double_block_equiv) :
    ∑ b, t.prime_measure_scale_estimate b ≤ F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V ∅) (D.extend_block_coordinates y)) := by
  have h := F.exists_residue_specialization (based_comparison_of_filtered_indices t) (D.extend_block_coordinates y)
  rw [F.mul _ _ _ (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _), flat_eval_formula, flat_eval_formula] at h
  simpa only [witness_indices_eq_image, image_left_fiber, paired_image_measure, log_bound_by_minor_card] using h

def weighted_witt_matrix_condition (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.index_map_1 j ∈ H
  | q => ¬finite_constraint_condition H q

def indexed_coordinate_map (H : Finset D.C) : V ⊕ Q D → complex_function_condition_2 t × LatticeSpanningWitness t → NatBoundIndex t × LatticeSpanningWitness t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => slice_intersection_dimension_bound t (finite_constraint_condition H (.inl a)) (.inl a) (bound_index t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    algebraic_independent_of_adjoin_eq_top (x.2 j = h.2 j) * if D.index_map_1 j ∈ H then 1 else algebraic_independent_of_adjoin_eq_top (x.1 = bound_index t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => algebraic_independent_of_adjoin_eq_top (x.1 = bound_index t (.inr (.inr j)) h.1) *
    if D.index_map_1 j ∈ H then t.η j (h.1.1 (D.indexed_value j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem finite_constraint_iff_index_mem {H : Finset D.C} {j : D.J} : finite_constraint_condition H (.inr (.inl j)) ↔ D.index_map_1 j ∈ H := by simp [finite_constraint_condition, optional_coordinate_1]

omit [Fintype B] [DecidableEq B] in
theorem not_constraint_right {H : Finset D.C} {j : D.J} : ¬finite_constraint_condition H (.inr (.inr j)) := by simp [finite_constraint_condition, optional_coordinate_1]

omit [DecidableEq V] in
theorem identity_add_column_apply (H : Finset D.C) : eval2_pderiv_sum_smul_map t V H = power_series_lift_of_generators (fun _ => 1) (indexed_coordinate_map t H) := by
  funext x
  simp only [eval2_pderiv_sum_smul_map, power_series_lift_of_generators, one_mul, Fintype.sum_prod_type (α₁ := complex_function_condition_2 t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, lattice_test_pairing, indexed_coordinate_map, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [slice_eq_indicator_of_not t not_constraint_right]
    by_cases hj : D.index_map_1 j ∈ H
    · simp [slice_bound_eq_post t (finite_constraint_iff_index_mem.2 hj), hj, post, bound_index, mul_comm]
    · simp [slice_eq_indicator_of_not t (mt finite_constraint_iff_index_mem.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [indexed_coordinate_map, indicator_eq_zero_of_not hj.symm])

theorem coordinate_factor_based_comparison (H : Finset D.C) :
    BasedComparisonFamily (eval2_pderiv_sum_smul_map t V H) (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (operator_family_lipschitz_bound (fun _ : B => t.ArithmeticCompatibility) fun b => sum_filtered_indices V fun q : Q D => weighted_witt_matrix_condition H q ∧ faithful_killing_representation D q = b)
      (operator_family_lipschitz_bound (fun _ : D.J => t.auxiliary_matrix_minor) fun j => sum_filtered_indices V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.index_map_1 j ∉ H ∧ q = .inr (.inl j))))
      (operator_family_lipschitz_bound t.Dc fun j => sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ (D.index_map_1 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [identity_add_column_apply, operator_family_lipschitz_bound, operator_family_lipschitz_bound, operator_family_lipschitz_bound, product_block_expansion, product_block_expansion]
  refine based_comparison_reindex (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.loc_of_indicator_factor (equivalence_prod (equivalence_prod (incident_agreement_equivalence _ p) (incident_agreement_equivalence _ p))
    (incident_agreement_equivalence _ p)) id (indexed_coordinate_map t H p) ?_ (fun h _ y => by rw [indicator_and_1, indicator_and_1]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : finite_constraint_condition H (.inl a)
    · simp [indexed_coordinate_map, slice_bound_eq_post t ha, post]
    · simp [indexed_coordinate_map, bound_index, hl (D.node a) (inr_mem_iff.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.index_map_1 j ∈ H
    · simp [indexed_coordinate_map, hj, hcj]
    · simp [indexed_coordinate_map, bound_index, hj, hcj, hm j (by simp [hj]), hl (D.indexed_value j) (inr_mem_iff.2 ⟨mt finite_constraint_iff_index_mem.1 hj, rfl⟩)]
  · have h_le_2117 := hm j (by simp)
    by_cases hj : D.index_map_1 j ∈ H
    · simp [indexed_coordinate_map, bound_index, hj, h_le_2117, hc j (by simp [hj]), hl (D.indexed_value j) (inr_mem_iff.2 ⟨hj, rfl⟩)]
    · simp [indexed_coordinate_map, bound_index, hj, h_le_2117]

theorem flat_weight_le_log_card_sum (F : Flat) (y : V → double_block_equiv) (H : Finset D.C) :
    F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V H) (D.extend_block_coordinates y)) ≤
      ∑ b, witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | weighted_witt_matrix_condition H q ∧ faithful_killing_representation D q = b}) * Real.log (Fintype.card t.ArithmeticCompatibility) +
        ∑ j, D.sum_nat_abs_coeff_le j * Real.log (Fintype.card t.auxiliary_matrix_minor) - ∑ j with D.index_map_1 j ∈ H,
          D.sum_nat_abs_coeff_le j * (Real.log (Fintype.card t.auxiliary_matrix_minor) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.exists_residue_specialization (coordinate_factor_based_comparison t H) _).trans ?_
  rw [F.mul _ _ _ (siegel_product_ne_zero (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _)) (operator_lipschitz_bound_ne_zero _ _),
    F.mul _ _ _ (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _), flat_eval_formula, flat_eval_formula, flat_eval_formula, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [witness_indices_eq_image]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.index_map_1 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, singleton_image_measure_zero, paired_image_measure, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, singleton_image_measure_zero, or_comm (a := _ = Sum.inr (Sum.inr j)),
      paired_image_measure, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀)
include hD

theorem valuation_empty_factor_le_sum (F : Flat) (y : V → double_block_equiv) :
    F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V ∅) (D.extend_block_coordinates y)) ≤ ∑ b, t.prime_measure_scale_estimate b := by
  refine (flat_weight_le_log_card_sum t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, log_bound_by_minor_card]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (witt_lift_image_le hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem witt_lift_weighted_image (i : D.C) :
    witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | weighted_witt_matrix_condition {i} q ∧ faithful_killing_representation D q = D.output_map i}) ≤ witt_lift_binary_variable_weight (D.exists_finite_valuation_test (D.output_map i)) - D.component_weight i := by
  refine le_trans (bounded_set_bound_mono ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (singleton_constraint_iff.2 h)⟩, rfl⟩
  · exact .inl ⟨D.kronecker_mul_vec_apply_1 j, ⟨hq.2, fun h => hq.1 (singleton_constraint_iff.2 ((hD.lookup_eq_some j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem flat_bound_sub_coarsening (F : Flat) (y : V → double_block_equiv) (i : D.C) :
    F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V {i}) (D.extend_block_coordinates y)) ≤ ∑ b, t.prime_measure_scale_estimate b - t.etale_solution_of_coarsening i := by
  refine (flat_weight_le_log_card_sum t F y {i}).trans ?_
  have h : ∑ b, witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | weighted_witt_matrix_condition {i} q ∧ faithful_killing_representation D q = b}) ≤ ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - D.component_weight i := by
    rw [← add_sum_erase _ _ (mem_univ (D.output_map i)), ← add_sum_erase _ _ (mem_univ (D.output_map i))]
    have := sum_le_sum (s := univ.erase (D.output_map i)) fun b _ =>
      witt_lift_image_le (r := fun q => weighted_witt_matrix_condition {i} q ∧ faithful_killing_representation D q = b) hD fun _ h => h.2
    linarith [witt_lift_weighted_image hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.ArithmeticCompatibility))
  simp only [mem_singleton, log_bound_by_minor_card, FiniteIndexData_1.etale_solution_of_coarsening, ← sum_mul]
  linarith

end Ari_102.FiniteConfigurations.FiniteSelections
