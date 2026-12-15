import P.ScaleDominates_M61470
import P.DifferentialValuationFamilyOfCone_M75970
import P.EtaleSolutionProductRatio_M69536

set_option autoImplicit false
namespace UniformPoints_1.ProjectiveRelations.C
open IntermediateField Set UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J UniformPoints_1.W UniformPoints_1.IntermediateValuations_1.W
open ValuedFieldExtensions_6 (Over)

theorem local_orbit_comparison (analytic_estimate_of_homogeneous_cone : UniformPoints_1.W.valued_field_extension_condition) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {u : σ → K}
    {E : σ → Derivation k K K} (f : OrthogonalTripotentDecomposition u E) {T : Finset K} (adjoint_relation_of_local_coordinates : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ OrthogonalParitySystem k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := analytic_estimate_of_homogeneous_cone
  have f' := tripotent_decomposition_congr_1 f (Fintype.equivFin σ).symm
  obtain ⟨s, θ, a, b, d, e, g⟩ := valuation_estimate_of_local_coordinates norm_kronecker_eq_mul f' T
  obtain ⟨Ξ, -, -, commuting_span_involution_bound⟩ := hc s _ k K _ θ T ⟨a, f'.tb, b, d, e, adjoint_relation_of_local_coordinates, fun t m => g t (by simpa using m)⟩
  obtain ⟨A, β, h, -, m, ⟨p, q, D, specialize_bivariate_coeffs_2, r⟩⟩ := commuting_span_involution_bound O o
  exact ⟨A, β, h ∘ Fintype.equivFin σ, m, ⟨p.1, p.2.1, fun i => p.2.2 _⟩, fun O o m v t ht => q O o m v t (ht.imp_right fun x => range_comp_subset_range _ _ x),
    _, tripotent_decomposition_congr_1 specialize_bivariate_coeffs_2 _, fun i => r _⟩

theorem exists_reduced_coordinate_family (analytic_estimate_of_homogeneous_cone : UniformPoints_1.W.valued_field_extension_condition) (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (differential_valuation_family_of_cone : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode)
    (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (log : UniformBounds_1.polynomial_relation_condition_18) : UniformPoints_1.C.coefficient_compatibility_and_derivation_order := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ _ lo cs f d p derivation_residue_set f' A μ g m m0 ⟨_, _, ⟨eval_det_mul_det_mem, D, specialize_bivariate_coeffs_2, valuation_specialization_of_integral_generator⟩, analytic_polynomial_data_condition_1, only⟩ ⟨T, hT⟩ one exists_congruent_lift_of_small_coordinates
  obtain rfl : D = E := (exists_homogeneous_of_bounded_polynomial k L f.fg σ u f.tb).1.unique specialize_bivariate_coeffs_2 f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have u0 := f.tb.1.ne_zero i
  have int : GeneratedFunctionAlgebra k A (u i ^ (m + 1) * g) := height_pair_one k L f.fg σ u D f A (ValuationIntegrality_7.W.hypersurface_bound_of_jacobian f.tb eval_det_mul_det_mem) _ fun U pa => by
    have h_loc_11046 := fun a => (iterated_ratio_analytic_criterion k L f.fg σ A U (D a) pa).1 (finite_generator_algebra k A) (fun b => generated_function_algebra_of_mem) (adjoin_eq_top_of_transcendence_basis f.tb eval_det_mul_det_mem)
    obtain ⟨is_admissible_matrix, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := dvd_of_frequently_pow_dvd k L f.fg σ U t j dt
    have lie_generators_eq_smul := (uniform_points_of_dehomogenization_1 k L f.fg σ u D f U u o.2 ⟨fun j => is_admissible_matrix _ (eval_det_mul_det_mem j), D, f, fun a => h_loc_11046 a fun x hx => ⟨hx U o.2 is_admissible_matrix, valuation_specialization_of_integral_generator a x hx⟩⟩).2.1
    simp only [eval_complexity_eq_one f, map_one, one_pow, mul_one] at lie_generators_eq_smul
    have a := exists_congruent_subgroup_factor (exists_congruent_lift_of_small_coordinates U o π q)
    rcases ((U.valuation_le_one_iff _).2 (is_admissible_matrix _ (eval_det_mul_det_mem i))).eq_or_lt with e | l
    · rw [one U o is_admissible_matrix e, ceil_div_identities, pow_zero, mul_one, lie_generators_eq_smul] at a
      exact mul_mem (pow_mem (is_admissible_matrix _ (eval_det_mul_det_mem i)) _) ((U.valuation_le_one_iff _).1 a)
    · refine (U.valuation_le_one_iff _).1 (le_trans ?_ ((lie_generators_eq_smul _ _ _).1 (etale_solution_mono q a)))
      rw [mul_comm, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (q.2.2 _ l) _)
  have h_loc_24446 : Over k O := fun c => (cs c).1
  refine ⟨fun U n o => ?_, int O h_loc_24446 analytic_polynomial_data_condition_1, fun P o π q => ?_⟩
  · have pl : (∀ a ∈ A, a ∈ U) → EtaleSolution D U 1 (u i)⁻¹ 1 := fun is_admissible_matrix => (coordinate_pow_mem_of_homogeneous_system exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio aev_100 f o fun j => is_admissible_matrix _ (eval_det_mul_det_mem j)).resolve_right fun x => n (only U is_admissible_matrix x)
    refine ⟨fun π q => ?_, pl⟩
    rw [convex_coordinate_chart_mono]
    by_cases is_admissible_matrix : ∀ a ∈ A, a ∈ U
    · have := ((pl is_admissible_matrix).pow (m + 1)).smul (g' := u i ^ (m + 1) * g * π ^ m) (γ' := 1) (by
        rw [one_pow, mul_one, U.valuation_le_one_iff]
        exact mul_mem (int U o.2 is_admissible_matrix) (pow_mem ((U.valuation_le_one_iff _).1 q.2.1.le) _))
      rwa [mul_one, mul_comm, mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)] at this
    · obtain ⟨a, x⟩ := not_forall.1 is_admissible_matrix
      obtain ⟨ha, x⟩ := Classical.not_imp.1 x
      exact etale_solution_cancel_uniformizer q x (etale_solution_coordinate_mul (etale_solution_mono q (exists_congruent_lift_of_small_coordinates U o π q)) ⟨a, ha⟩)
  rw [convex_coordinate_chart_mono]
  obtain ⟨Q, hQ⟩ := comp φ P
  have h_loc_5627 : Over k Q := fun c => (hQ _).2 ⟨(cs c).1, (cs c).2 ▸ o.2 c⟩
  have h_mem_628 : π ∈ P := (P.valuation_le_one_iff _).1 q.2.1.le
  by_cases divisor_section_space_1 : ∀ a ∈ A, a ∈ Q
  · refine etale_solution_of_orthogonal_decomposition f' (fun j => ?_) (mul_mem ((hQ _).1 (int Q h_loc_5627 divisor_section_space_1)).2 (pow_mem h_mem_628 _))
    obtain ⟨j, rfl⟩ := ε.surjective j
    exact (derivation_residue_set j).2 ▸ ((hQ _).1 (divisor_section_space_1 _ (eval_det_mul_det_mem j.1))).2
  obtain ⟨a, x⟩ := not_forall.1 divisor_section_space_1
  obtain ⟨ha, x⟩ := Classical.not_imp.1 x
  classical
  obtain ⟨B, β, h, h_loc_16592, matrix_reduction_of_auxiliary_bounds⟩ := local_orbit_comparison analytic_estimate_of_homogeneous_cone norm_kronecker_eq_mul f (Finset.notMem_erase 0 T) h_loc_5627
  obtain ⟨D', exists_support_pairing, -⟩ := matrix_reduction_of_auxiliary_bounds.aev_100
  have complex_block_matrix := ((exists_homogeneous_of_bounded_polynomial k L f.fg σ h exists_support_pairing.tb).2 u D f).1
  have H : GeneratedFunctionAlgebra k B (a * g * ((∏ j, h j) / eval_complexity_bound D h) ^ (m + 1)) := height_pair_one k L f.fg σ u D f B (ValuationIntegrality_7.W.hypersurface_bound_of_jacobian exists_support_pairing.tb matrix_reduction_of_auxiliary_bounds.mem.2.2) _ fun U pa => by
    obtain ⟨c1, c2⟩ := (differential_valuation_family_of_cone k L f.fg σ h D' exists_support_pairing _ B β matrix_reduction_of_auxiliary_bounds).2 U pa
    obtain ⟨finite_growth_condition, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := dvd_of_frequently_pow_dvd k L f.fg σ U t j dt
    rcases ((U.valuation_le_one_iff _).2 (finite_growth_condition _ matrix_reduction_of_auxiliary_bounds.mem.1)).eq_or_lt with e | l
    · have b := etale_solution_coordinate_mul (exists_congruent_lift_of_small_coordinates U o π q) ⟨a, ha⟩
      rw [hT U o fun t m => ?_, ceil_div_identities, pow_zero, mul_one, (uniform_points_of_dehomogenization_1 k L f.fg σ u D f U h o.2 (c1 e)).2.1, one_mul, ← map_pow,
        ← ValuationIntegrality_7.W.exists_monic_division_degree_bound (pow_ne_zero _ complex_block_matrix)] at b
      · rw [div_pow, mul_div_left_comm]
        exact mul_mem (pow_mem (prod_mem fun j _ => finite_growth_condition _ (matrix_reduction_of_auxiliary_bounds.mem.2.2 j)) _) b
      · by_cases z : t = 0
        · exact z ▸ U.zero_mem
        · exact (U.valuation_le_one_iff _).1 (matrix_reduction_of_auxiliary_bounds.unit U o.2 finite_growth_condition e t (Or.inl (Finset.mem_erase.2 ⟨z, m⟩))).le
    · exact eta_100 exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f exists_support_pairing dt (c2 l) fun π q => (mul_assoc a g _).symm ▸ etale_solution_coordinate_mul (etale_solution_mono q (exists_congruent_lift_of_small_coordinates U o π q)) ⟨a, ha⟩
  obtain ⟨h_arg_5728, HP⟩ := (hQ _).1 (H Q h_loc_5627 h_loc_16592)
  obtain ⟨r, eval_append_rename_right, hr⟩ := exists_specialization_algebra exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio aev_100 log φ lo ε cs f d p derivation_residue_set f' (fun b => ((hQ _).1 (h_loc_16592 _ (matrix_reduction_of_auxiliary_bounds.mem.2.2 b))).1) exists_support_pairing.tb.1.ne_zero
  refine etale_solution_cancel_uniformizer q (a := φ ⟨a, analytic_polynomial_data_condition_1 a ha⟩) (fun y => x ((hQ a).2 ⟨_, y⟩)) ?_
  have := ((hr P π o q).pow (m + 1)).smul (γ' := 1) (by rw [one_pow, mul_one]; exact (P.valuation_le_one_iff _).2 HP)
  rw [mul_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at this
  rw [← mul_assoc, ← map_mul]
  convert this using 3
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => exists_support_pairing.tb.1.ne_zero j
  refine Subtype.ext (show a * (u i ^ (m + 1) * g) = a * g * ((∏ j, h j) / eval_complexity_bound D h) ^ (m + 1) * (r : L) ^ (m + 1) from ?_)
  rw [eval_append_rename_right, mul_assoc _ _ (_ ^ _), ← mul_pow, mul_left_comm _ (u i), div_mul_div_cancel₀ complex_block_matrix, div_self P0]
  ring

end UniformPoints_1.ProjectiveRelations.C
