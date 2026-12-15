import P.OrthogonalTripotentDecomposition_M32657
import P.ExistsResidueSpecialization_M50603
set_option autoImplicit false

noncomputable section
namespace UniformBounds_1.ValuationFamily
open IntermediateField ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set

theorem van_200 (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (eta : UniformBounds_1.differential_measure_bound_by_function) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (isi_100 : UniformBounds_1.matrix_descent_1) : UniformBounds_1.scalar_extension_hypothesis := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g exists_valuation_comparison_family affine_relation_system_and al M0 symmetric_shear_conjugation hw hg
  have arithmetic_analytic_parametrization_base_change : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have complex_function_space : extension_valuation_condition k K := fg_of_algebraic_extension x exists_valuation_comparison_family.fg
  obtain ⟨z₀, b₀⟩ := is_transcendence_basis_sum_elim K exists_valuation_comparison_family.tb
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial k K complex_function_space σ z₀ b₀).1
  have c0 : eval_complexity_bound D (algebraMap K L ∘ z₀) ≠ 0 := ((exists_homogeneous_of_bounded_polynomial k L exists_valuation_comparison_family.fg σ _ (up b₀)).2 z D exists_valuation_comparison_family).1
  obtain ⟨e, e0, N, is_compatible_lie_extension, hN⟩ := isi_100 K L al _ (div_ne_zero symmetric_shear_conjugation (pow_ne_zero M c0))
  refine (exi_138 k K complex_function_space σ z₀ D₀ f₀ κ x).2 affine_relation_system_and (M * e) (mul_pos M0 e0) N is_compatible_lie_extension fun h_loc_21430 bounded_complexity_of_uniform_implication => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L h_loc_21430 x
  rcases dvd_of_locally_bounded_ratio k K complex_function_space σ z₀ D₀ f₀ h_loc_21430 bounded_complexity_of_uniform_implication with a | ⟨u, i, exists_monic_division_degree_bound, un⟩
  · obtain ⟨b, hb⟩ := h_loc_21430.valuation_surjective (max 1 (h_loc_21430.valuation N * ht x h_loc_21430))
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := a b
    exact ⟨u, u1, tendsto_of_flat_valuation_transfer (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans mem_subfield_of_algebraic_sequence)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = h_loc_21430 →
      O.valuation (g / eval_complexity_bound D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (eval_complexity_bound D₀ u ^ M / h)) := fun O o => by
    have inst_normalized_inverse_data_linear : is_valuation_minimal k O (algebraMap K L ∘ u) i := ⟨up exists_monic_division_degree_bound.1, valuation_eval_var_lt_one o exists_monic_division_degree_bound.2.1, fun P p0 p1 => valuation_aeval_eq_one_map o (exists_monic_division_degree_bound.2.2 P p0 p1)⟩
    obtain ⟨h_arg_1777, -, -, -, analytic_bound_of_sum, -⟩ := dvd_of_frequently_pow_dvd k L exists_valuation_comparison_family.fg σ O _ i inst_normalized_inverse_data_linear
    obtain ⟨y, multiindex_coefficient, hy⟩ := hg O h_arg_1777
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := exists_homogeneous_of_bounded_polynomial k L exists_valuation_comparison_family.fg σ _ inst_normalized_inverse_data_linear.1
    obtain ⟨D₁, f₁, -⟩ := (exists_homogeneous_of_bounded_polynomial k K complex_function_space σ u exists_monic_division_degree_bound.1).1
    rw [(ch z D exists_valuation_comparison_family).2 D₂ f₂ y, evaluation_base_change_factor b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine prime_power_modulus_comparison hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, exists_unique_adic_variable_lift⟩ := hw l
      refine (eval_le_of_perm_products y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := sum_mul_vec_smul (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := sum_mul_vec_smul (D₁ (τ b))
      have k₁ := aev_100 k K complex_function_space σ h_loc_21430 u i δ₁ exists_monic_division_degree_bound un fun a m _ => by
        rw [r₁]
        exact completion_limit_of_lie_relations f₁.dual h_loc_21430 _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (exists_unique_adic_variable_lift O h_arg_1777.2 c) ?_ (y b) (t.ge trivial) (multiindex_coefficient b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, exists_residue_specialization exists_monic_division_degree_bound.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (pow_mul_mem_of_span_mul_le o).2 (k₁ a trivial ((pow_mul_mem_of_span_mul_le o).1 m))
    · exact coordinate_pow_mem_of_homogeneous_system o un.2.2 c ((analytic_bound_of_sum D₂ f₂ y).2 multiindex_coefficient)
  have fin := hN h_loc_21430 _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (dvd_of_frequently_pow_dvd k K complex_function_space σ h_loc_21430 u i exists_monic_division_degree_bound).2.1, exists_rescaled_parameter_bounds e0 (le_max_left _ _) fin⟩

end UniformBounds_1.ValuationFamily
