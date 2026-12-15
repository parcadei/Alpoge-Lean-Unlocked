import P.IterateGrowthBounds_M33989
import P.ExistsMonicDivisionDegreeBound_M50957
set_option autoImplicit false
namespace UniformPoints_1.ValuationIntegrality_7.W
open UniformPoints_1.W UniformBounds_1 Set
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)

theorem torsion_orbit_matrix_bound (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (differential_valuation_family_of_cone : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates) (mem_of_iterate_smul_relation : UniformPoints_1.W.theta_locus_cardinality_criterion) (log : UniformPoints_1.W.polynomial_relation_condition_18) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.W.theta_addition_law_of_etale_solutions := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ι _ ξ top s m g one rel commuting_span_involution_bound H
  refine mem_valuation_submodule_iff.2 fun O hO => ?_
  have s0 : s ≠ 0 := localized_indicator_weight_sub_eq (rel 1 (by omega) ![1] fun i => by rw [Matrix.cons_val_fin_one]; exact Submodule.subset_span one)
  have is_compatible_lie_extension : s * s ≠ 0 := mul_ne_zero s0 s0
  obtain ⟨A, β, h, h_mem_1044, distinguished_submodule, matrix_reduction_of_auxiliary_bounds⟩ := commuting_span_involution_bound O hO.2
  obtain ⟨h_loc_18859, h_ne_zero_720, hA⟩ := matrix_reduction_of_auxiliary_bounds.mem
  obtain ⟨evaluation_hom_condition, exists_support_pairing, -⟩ := matrix_reduction_of_auxiliary_bounds.aev_100
  obtain ⟨complex_block_matrix, blo_104⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ h exists_support_pairing.tb).2 z D exists_valuation_comparison_family
  have h0 : ∀ j, h j ≠ 0 := exists_support_pairing.tb.1.ne_zero
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have key : ∀ O', has_bounded_polynomial_representation k σ A O' → (g * ((∏ j, h j) / eval_complexity_bound D h) ^ m) ^ (s * s) / β ^ m ∈ O' ∧ ∀ j, β ^ (s * s) / h j ∈ O' := fun O' pa => by
    obtain ⟨c1, c2⟩ := (differential_valuation_family_of_cone k K fg σ h evaluation_hom_condition exists_support_pairing ∅ A β matrix_reduction_of_auxiliary_bounds).2 O' pa
    obtain ⟨a1, u, i, du, eval_det_mul_det_mem⟩ := pa
    obtain ⟨bounded_complexity_of_uniform_implication, quotient_valuation_subring, ⟨π, un⟩, analytic_complexity_bound, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O' u i du
    rcases ((O'.valuation_le_one_iff β).2 (a1 β h_loc_18859)).eq_or_lt with e | e
    · obtain ⟨w, h_mem_248, hw⟩ := H O' u h i du (.inl ⟨fun j n => h_mem_1044 (eval_det_mul_det_mem j n), range_subset_iff.2 fun j => h_mem_1044 (hA j), c1 e⟩)
      obtain ⟨-, D', f', valuation_specialization_of_integral_generator⟩ := c1 e
      rw [blo_104 D' f' w] at hw
      refine ⟨exists_bounded_homogeneous_matrix (t := 1) complex_block_matrix h_ne_zero_720 hw ((O'.valuation_le_one_iff _).2 (mul_mem (prod_mem fun j _ => a1 _ (hA j)) ((O'.valuation_le_one_iff _).1
        ((nonarchimedean_det_le_prod O' _ (fun _ => 1) fun a b => (O'.valuation_le_one_iff _).2 (valuation_specialization_of_integral_generator a _ trivial (h_mem_248 b))).trans_eq Finset.prod_const_one)))) (by rw [one_pow, e]), fun j => ?_⟩
      rw [exists_monic_division_degree_bound (h0 j), map_pow, e, one_pow, matrix_reduction_of_auxiliary_bounds.unit O' bounded_complexity_of_uniform_implication.2 a1 e _ (.inr ⟨j, rfl⟩)]
    · have exists_gl_of_dyadic_inverse : is_valuation_minimal k O' (Function.update u i β) i := valuation_of_transcendence_basis bounded_complexity_of_uniform_implication.2 du.1 quotient_valuation_subring du.2.2 h_ne_zero_720 e
      have h_mem_118 : ∀ j, Function.update u i β j ∈ range ξ := fun j => by
        by_cases q : j = i
        · rw [q, Function.update_self]
          exact h_mem_1044 h_loc_18859
        · rw [Function.update_of_ne q]
          exact h_mem_1044 (eval_det_mul_det_mem j q)
      have permuted_coordinate_valuation_gap : ∀ a ∈ A, a ≠ 0 → O'.valuation π ^ (s * s) ≤ O'.valuation a := fun a m a0 => by
        obtain ⟨l, rfl⟩ := h_mem_1044 m
        exact ((mem_of_iterate_smul_relation k K fg σ z D exists_valuation_comparison_family ι ξ top s _ i one rel (range_subset_iff.2 h_mem_118)).2 O' π exists_gl_of_dyadic_inverse un).2.1 l a0
      have aeval_rational_section := H O' _ h i exists_gl_of_dyadic_inverse (.inr fun j => by
        obtain ⟨a, complex_linear_part_basis⟩ := h_mem_118 j
        exact ⟨a, a, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, complex_linear_part_basis]⟩)
      have hw := ((finite_bound_of_analytic_condition k K fg σ z D exists_valuation_comparison_family O' bounded_complexity_of_uniform_implication).2.1 _ i m g 1 (analytic_complexity_bound π un) (by rwa [Function.update_self])).1 aeval_rational_section
      rw [blo_104 evaluation_hom_condition exists_support_pairing] at hw
      refine ⟨exists_bounded_homogeneous_matrix complex_block_matrix h_ne_zero_720 hw ((valuation_prod_mul_det_le O' _ h _ i (dvd_of_frequently_pow_dvd k K fg σ O' _ i (analytic_complexity_bound π un)).2.1 fun a b => c2 e a _).trans_eq (by rw [Function.update_self])) (permuted_coordinate_valuation_gap β h_loc_18859 h_ne_zero_720), fun j => ?_⟩
      rw [exists_monic_division_degree_bound (h0 j), map_pow]
      exact (pow_le_pow_left₀ zero_le (un.2.2 β e) _).trans (permuted_coordinate_valuation_gap _ (hA j) (h0 j))
  have ist_101 := height_pair_one k K fg σ z D exists_valuation_comparison_family A (hypersurface_bound_of_jacobian exists_support_pairing.tb hA) _ (fun O' pa => (key O' pa).1) O hO.2 distinguished_submodule
  have ite_101 := fun j => (exists_monic_division_degree_bound (h0 j)).1 (height_pair_one k K fg σ z D exists_valuation_comparison_family A (hypersurface_bound_of_jacobian exists_support_pairing.tb hA) _ (fun O' pa => (key O' pa).2 j) O hO.2 distinguished_submodule)
  have evr_100 := (O.valuation_le_one_iff β).2 (distinguished_submodule β h_loc_18859)
  rcases dvd_of_locally_bounded_ratio k K fg σ z D exists_valuation_comparison_family O hO with a | ⟨v, i, automorphic_relation_bound, un⟩
  · obtain ⟨w, h_mem_248, hw⟩ := a (eval_complexity_bound D h / ∏ j, h j)
    refine ⟨w, h_mem_248, valuation_le_of_power_ratio_mem (t := 1) complex_block_matrix P0 h_ne_zero_720 is_compatible_lie_extension ist_101 (by rwa [one_pow]) ?_⟩
    rwa [one_mul, pow_one, map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, ← mul_one (O.valuation (eval_complexity_bound D h))] at hw
  obtain ⟨-, distinguished_relation_term_1, -, -, valuation_bound_of_zero_free_polydisc, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O v i automorphic_relation_bound
  rcases le_total (O.valuation β) (O.valuation (v i) ^ (s * s)) with q | q
  · obtain ⟨⟨Isr_100, subspace_discrepancy, -⟩, r⟩ := exists_homogeneous_of_bounded_polynomial k K fg σ v automorphic_relation_bound.1
    refine ⟨v, distinguished_relation_term_1, valuation_le_of_power_ratio_mem complex_block_matrix P0 h_ne_zero_720 is_compatible_lie_extension ist_101 q ?_⟩
    rw [(r z D exists_valuation_comparison_family).2 Isr_100 subspace_discrepancy h, map_mul, map_mul, mul_assoc, ← map_mul, map_prod]
    exact mul_le_mul_right (valuation_bound_of_zero_free_polydisc Isr_100 subspace_discrepancy h).1 _
  rcases log k K fg σ z D exists_valuation_comparison_family O v h i (s ^ 4) automorphic_relation_bound un (fun j => ⟨distinguished_submodule _ (hA j), by
    rw [show s ^ 4 = s * s * (s * s) by ring, pow_mul]
    exact (pow_le_pow_left₀ zero_le q _).trans ((map_pow _ _ _).ge.trans (ite_101 j))⟩) with a | ⟨i₀, y, exists_gl_of_dyadic_inverse, e, r⟩
  · exact ⟨v, distinguished_relation_term_1, valuation_le_of_power_ratio_mem (t := 1) complex_block_matrix P0 h_ne_zero_720 is_compatible_lie_extension ist_101 (by rwa [one_pow]) (by rwa [mul_one])⟩
  refine H O y h i₀ exists_gl_of_dyadic_inverse (.inr fun j => ?_)
  obtain ⟨a, complex_linear_part_basis⟩ := h_mem_1044 (hA j)
  obtain ⟨b, antilinear_part_eq⟩ := h_mem_1044 (hA i₀)
  by_cases c : j = i₀
  · exact ⟨b, b, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, antilinear_part_eq, c, e]⟩
  · exact ⟨a, b, by rw [complex_linear_part_basis, antilinear_part_eq]; exact r j c⟩

end UniformPoints_1.ValuationIntegrality_7.W
