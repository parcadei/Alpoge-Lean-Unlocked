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
      (operator_family_lipschitz_bound (fun _ : D.J => t.auxiliary_matrix_minor) fun j =>
        sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (eval2_pderiv_sum_smul_map t V ∅) := by
  rw [operator_family_lipschitz_bound, operator_family_lipschitz_bound, product_block_expansion, eval2_pderiv_sum_smul_map]
  refine based_comparison_reindex (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.loc_of_precomp (fun _ => Classical.arbitrary (NatBoundIndex t × LatticeSpanningWitness t)) fun h _ y => by
      simp [agree_on_incident_indices, lattice_test_pairing]
  · exact Loc.bound_index (bound_index t _) (fun k => (k, Classical.arbitrary (LatticeSpanningWitness t)))
      (fun y k => algebraic_independent_of_adjoin_eq_top (y.1 (D.node a) = k.1)) (fun h _ k => slice_eq_indicator_of_not t (not_finite_constraint_empty _) _ _ _ _)
      fun h _ y => by simp [agree_on_incident_indices, bound_index, faithful_killing_representation]
  all_goals
    exact Loc.bound_index (bound_index t _) (fun k => (k, Classical.arbitrary (LatticeSpanningWitness t)))
      (fun y k => algebraic_independent_of_adjoin_eq_top (y.2 j = k.2)) (fun h _ k => slice_eq_indicator_of_not t (not_finite_constraint_empty _) _ _ _ _)
      fun h _ y => by simp [agree_on_incident_indices, bound_index, faithful_killing_representation]

theorem coordinate_factor_empty_ne_zero : eval2_pderiv_sum_smul_map t V ∅ ≠ 0 :=
  (based_comparison_of_filtered_indices t).local_factor_congruence (siegel_product_ne_zero (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _))

theorem eval_section_le_extend_coordinates (F : Flat) (y : V → double_block_equiv) :
    ∑ b, t.prime_measure_scale_estimate b ≤ F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V ∅) (D.extend_block_coordinates y)) := by
  refine Eq.trans_le ?_ (F.exists_residue_specialization (based_comparison_of_filtered_indices t) _)
  rw [F.mul _ _ _ (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _), flat_eval_formula, flat_eval_formula, log_bound_by_minor_card]
  simp only [witness_indices_eq_image, image_left_fiber, paired_image_measure]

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
theorem finite_constraint_iff_index_mem {H : Finset D.C} {j : D.J} : finite_constraint_condition H (.inr (.inl j)) ↔ D.index_map_1 j ∈ H := by
  simp [finite_constraint_condition, optional_coordinate_1]

omit [Fintype B] [DecidableEq B] in
theorem not_constraint_right {H : Finset D.C} {j : D.J} : ¬finite_constraint_condition H (.inr (.inr j)) := by
  simp [finite_constraint_condition, optional_coordinate_1]

omit [DecidableEq V] in
theorem identity_add_column_apply (H : Finset D.C) : eval2_pderiv_sum_smul_map t V H = power_series_lift_of_generators (fun _ => 1) (indexed_coordinate_map t H) := by
  funext x
  simp only [eval2_pderiv_sum_smul_map, power_series_lift_of_generators, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [lattice_test_pairing, indexed_coordinate_map, Sum.elim_inr]
    by_cases hj : D.index_map_1 j ∈ H
    · rw [slice_bound_eq_post t (finite_constraint_iff_index_mem.2 hj), slice_eq_indicator_of_not t not_constraint_right, if_pos hj, if_pos hj]
      simp [post, bound_index, mul_comm]
    · rw [slice_eq_indicator_of_not t (mt finite_constraint_iff_index_mem.1 hj), slice_eq_indicator_of_not t not_constraint_right, if_neg hj, if_neg hj]
      simp
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (indicator_eq_zero_of_not (Ne.symm hj)) _)

theorem coordinate_factor_based_comparison (H : Finset D.C) :
    BasedComparisonFamily (eval2_pderiv_sum_smul_map t V H) (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (operator_family_lipschitz_bound (fun _ : B => t.ArithmeticCompatibility) fun b =>
            sum_filtered_indices V fun q : Q D => weighted_witt_matrix_condition H q ∧ faithful_killing_representation D q = b)
      (operator_family_lipschitz_bound (fun _ : D.J => t.auxiliary_matrix_minor) fun j => sum_filtered_indices V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.index_map_1 j ∉ H ∧ q = .inr (.inl j))))
      (operator_family_lipschitz_bound t.Dc fun j =>
        sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ (D.index_map_1 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [identity_add_column_apply, operator_family_lipschitz_bound, operator_family_lipschitz_bound, operator_family_lipschitz_bound, product_block_expansion, product_block_expansion]
  refine based_comparison_reindex (Equiv.refl _) (fun _ => by simp) fun p => Loc.loc_of_indicator_factor
    (equivalence_prod (equivalence_prod (incident_agreement_equivalence _ p) (incident_agreement_equivalence _ p))
      (incident_agreement_equivalence _ p)) id (indexed_coordinate_map t H p) ?_ (fun h _ y => by rw [indicator_and_1, indicator_and_1] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : finite_constraint_condition H (.inl c)
    · simp only [indexed_coordinate_map, slice_bound_eq_post t hA]; rfl
    · simp only [indexed_coordinate_map, bound_index, h1 (D.node c) (inr_mem_iff.2 ⟨hA, rfl⟩)]
  · have spe_100 := h3 j (inr_mem_iff.2 (Or.inl rfl))
    by_cases hj : D.index_map_1 j ∈ H
    · simp only [indexed_coordinate_map, if_pos hj, spe_100]
    · simp only [indexed_coordinate_map, if_neg hj, bound_index, spe_100,
        h1 (D.indexed_value j) (inr_mem_iff.2 ⟨mt finite_constraint_iff_index_mem.1 hj, rfl⟩),
        h2 j (inr_mem_iff.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (inr_mem_iff.2 (Or.inl rfl))
    by_cases hj : D.index_map_1 j ∈ H
    · simp only [indexed_coordinate_map, if_pos hj, bound_index, e2, h1 (D.indexed_value j) (inr_mem_iff.2 ⟨hj, rfl⟩),
        h3 j (inr_mem_iff.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [indexed_coordinate_map, if_neg hj, bound_index, e2]

theorem flat_weight_le_log_card_sum (F : Flat) (y : V → double_block_equiv) (H : Finset D.C) :
    F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V H) (D.extend_block_coordinates y)) ≤
      ∑ b, witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | weighted_witt_matrix_condition H q ∧ faithful_killing_representation D q = b}) * Real.log (Fintype.card t.ArithmeticCompatibility) +
        ∑ j, D.sum_nat_abs_coeff_le j * Real.log (Fintype.card t.auxiliary_matrix_minor) - ∑ j with D.index_map_1 j ∈ H,
          D.sum_nat_abs_coeff_le j * (Real.log (Fintype.card t.auxiliary_matrix_minor) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.exists_residue_specialization (coordinate_factor_based_comparison t H) _).trans_eq ?_
  rw [F.mul _ _ _ (siegel_product_ne_zero (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _)) (operator_lipschitz_bound_ne_zero _ _),
    F.mul _ _ _ (operator_lipschitz_bound_ne_zero _ _) (operator_lipschitz_bound_ne_zero _ _), flat_eval_formula, flat_eval_formula, flat_eval_formula, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [witness_indices_eq_image]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.index_map_1 j ∈ H <;>
    simp only [hj, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or,
      or_comm, singleton_image_measure_zero, paired_image_measure, ↓reduceIte] <;> ring

variable {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀)
include hD

theorem valuation_empty_factor_le_sum (F : Flat) (y : V → double_block_equiv) :
    F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V ∅) (D.extend_block_coordinates y)) ≤ ∑ b, t.prime_measure_scale_estimate b := by
  refine (flat_weight_le_log_card_sum t F y ∅).trans ?_
  simp only [log_bound_by_minor_card, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (witt_lift_image_le hD fun q h => h.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype B] in
theorem witt_lift_weighted_image (i : D.C) :
    witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | weighted_witt_matrix_condition {i} q ∧ faithful_killing_representation D q = D.output_map i}) ≤
      witt_lift_binary_variable_weight (D.exists_finite_valuation_test (D.output_map i)) - D.component_weight i := by
  have hR : (D.com_108 i).Finite := (Set.toFinite _).union (Set.toFinite _)
  refine (bounded_set_bound_mono ?_ hR.isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.kronecker_mul_vec_apply_1 j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.lookup_eq_some j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

theorem flat_bound_sub_coarsening (F : Flat) (y : V → double_block_equiv) (i : D.C) :
    F.val (is_term_eval_section (eval2_pderiv_sum_smul_map t V {i}) (D.extend_block_coordinates y)) ≤ ∑ b, t.prime_measure_scale_estimate b - t.etale_solution_of_coarsening i := by
  have hL : 0 ≤ Real.log (Fintype.card t.ArithmeticCompatibility) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (flat_weight_le_log_card_sum t F y {i}).trans ?_
  rw [log_bound_by_minor_card, FiniteIndexData_1.etale_solution_of_coarsening, ← add_sum_erase _ _ (mem_univ (D.output_map i)),
    ← add_sum_erase _ _ (mem_univ (D.output_map i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (witt_lift_weighted_image hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.output_map i)) => mul_le_mul_of_nonneg_right
      (witt_lift_image_le hD (r := fun q => weighted_witt_matrix_condition {i} q ∧ faithful_killing_representation D q = b) fun q h => h.2) hL]

end Ari_102.FiniteConfigurations.FiniteSelections
