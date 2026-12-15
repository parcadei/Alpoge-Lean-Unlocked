import P.NatFunctionGrowthCondition_M40368
import P.ExistsQuarticDuplicationMatrix_M21137
import P.ScalarExtensionValuationEstimate_M92515

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.R.C
open Matrix Complex finite_scale_index finite_scale_index.H finite_scale_index.H.U SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility exi_101)
open is_admissible_matrix.galois_equivariant_correspondence_growth (definable_coordinate_bounds ht DifferentialHeightData matrix_subspace_map_condition FiniteVariableFamily number_field_valuation_condition_5)
open scoped IntermediateField
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {ζ : ℂ}
theorem scalar_extension_valuation_estimate {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (h_le_5470 : polynomial_bound_condition_4) (hST : binary_polynomial_valuation_condition) (h_arg_2923 : SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition) (h_arg_1014 : SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle) (hW : FiniteVariableFamily) (h_arg_4781 : number_field_valuation_condition_5) (exists_alg_equiv_of_fixed_values : local_number_field_condition_1) (uniform_points_of_local_bounds_2 : valuation_extension_condition_9)
    (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (complex_of_rooted_direction_system : number_field_valuation_condition_12) (operator_relations_of_anticommutation : graded_family_valuation_condition C) (z : complex_valuation_condition C ζ) (m₀ m c₁ n : ℕ) (exi_122 : m₀ ≤ valuation_filtration_piece) (evr_100 : m ≤ valuation_filtration_piece) (blm_100 : c₁ ≤ valuation_filtration_piece) (def_100 : n ≤ valuation_filtration_piece)
    (h_loc_21044 : ∃ c ≤ PolynomialMethods.A 260 valuation_filtration_piece, ArithmeticAlgebra.R.finite_pair_index_2 C ζ m n c) (cont_diff_at_smul_fderiv_apply : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.H.finite_family_2 C ζ m₀ c) : ∃ c ≤ PolynomialMethods.A 261 valuation_filtration_piece,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : PairedCoordinateIndices C m) x (k : Equ_100) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : PadicComplexValuation), ModularDivisibilityData I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    padic_coordinate_condition I ζ m₀ c₁ P x y 𝒬 → projective_point_field_condition D (x false) (X ^ c) ∨ DifferentialHeightData k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, definable_formula_exists_arrays, h_loc_21044⟩ := h_loc_21044
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, eva_104, hH⟩ := exists_valuation_index_le_three uniform_points_of_local_bounds_2 aut D C ζ z m n
  obtain ⟨curve_point_bound_of_auxiliary_bounds, normal_level_polynomial_bound, h_le_5470⟩ := PolynomialMethods.H.determinant_equations_of_extension (h_le_5470 n valuation_filtration_piece definable_vector_combination def_100)
  obtain ⟨valuation_extension_of_approximation, definable_determinant_product_equations, cont_diff_at_smul_fderiv_apply⟩ := cont_diff_at_smul_fderiv_apply
  obtain ⟨polynomial_reduction_of_finite_count, h_loc_15742, h7⟩ := PolynomialMatrix_4.period_lattice.ex <| (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow valuation_extension_of_approximation)).pow c₁).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow valuation_extension_of_approximation)).add
    ((PolynomialMatrix_4.period_lattice.const m).add ((PolynomialMatrix_4.period_lattice.const 2).mul ((PolynomialMatrix_4.period_lattice.const m₀).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow valuation_extension_of_approximation))))
  obtain ⟨c, q, hc⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 261) (PolynomialMethods.H.determinant_equations_of_extension (exists_uniform_number_field_constant n c2 (curve_point_vanishing_of_fiber_hypotheses + 1) 3 curve_point_bound_of_auxiliary_bounds polynomial_reduction_of_finite_count (PolynomialMethods.A 260 valuation_filtration_piece) (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound def_100) definable_formula_exists_arrays (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega))
    (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) (PolynomialMethods.NumberFieldPolynomials_5.up normal_level_polynomial_bound) (by
      subst h_loc_15742
      exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd int_109 eventually_det_norm_controls_sum hpr homogeneous_component_function rel hQ => ?_⟩
  clear q definable_formula_exists_arrays eva_104 normal_level_polynomial_bound definable_determinant_product_equations h_loc_15742 exi_122 evr_100 blm_100 def_100
  have log_product_ratio_le_matrix_bound := hd.two
  have nor_101 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X log_product_ratio_le_matrix_bound 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_loc_21044 L I x _ X Z T ξ ev N U N₀ v (complex_function_space n c2 X) hd (nor_101.trans int_109) eventually_det_norm_controls_sum hpr with h | ⟨J, ScaleDominates, blo_104, h_loc_12285, h_arg_3187, h_le_2509, hl⟩
  · exact .inl (polynomial_valuation_bound_mono h (by exact_mod_cast nor_101))
  right
  have AnalyticGeometry : X ≤ valuation_cutoff_1 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, weierstrass_coordinates, prime_exponent, height_one_prime_weight, ⟨Λ⟩⟩ := cont_diff_at_smul_fderiv_apply (valuation_cutoff_1 n c2 X) ScaleDominates (log_product_ratio_le_matrix_bound.trans AnalyticGeometry) h_arg_3187
    (h_le_2509.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (log_product_ratio_le_matrix_bound.trans AnalyticGeometry)
  replace hc := fun N => hc X log_product_ratio_le_matrix_bound _ N le_rfl
  beta_reduce at h7
  generalize valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation = Y at prime_exponent Λ h7
  generalize valuation_cutoff_1 n c2 X ^ polynomial_reduction_of_finite_count = b at h7 hc
  obtain ⟨w, hw, G, eval_sum_eq_zero_map, O, hd', ok, hto, sep, exists_invariant_of_bounded_degree, hex, hB⟩ := hl m₀ l Y Λ lp height_one_prime_weight (by omega)
  obtain ⟨M, M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  obtain ⟨v', hM⟩ := hM w (paired_relations_of_projection C complex_of_rooted_direction_system (fun σ u m => operator_relations_of_anticommutation σ _ u U N₀ v m eventually_det_norm_controls_sum hpr) hw)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ valuation_cutoff_1 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z eval_sum_eq_zero_map N m₀ l Y Λ G hd'.mod log_product_ratio_le_matrix_bound ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have is_compatible_lie_extension : 0 < Module.finrank (matrix_submodule T) (G.K T ξ) := Module.finrank_pos
  have eventually_zero_of_wronskian_eq_zero : 0 < (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) := pow_pos (by omega) _
  have singleton_height_bound_iff : X + b ≤ (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) := Nat.le_self_pow (by omega) _
  have polynomial_differentiation_condition_1 : (X + Y) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (matrix_submodule T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have exists_subst_hom_preserving_constant := IntermediateField.subset_adjoin (matrix_submodule T) (E := L)
  obtain ⟨ψ, psi_cast_add, hψ, h_loc_6117⟩ := h_le_5470 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (exists_subst_hom_preserving_constant _ ⟨.inl i, rfl⟩), (un _ Y _).1 (exists_subst_hom_preserving_constant _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (exists_subst_hom_preserving_constant _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (exists_subst_hom_preserving_constant _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (exists_subst_hom_preserving_constant _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (exists_subst_hom_preserving_constant _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono polynomial_differentiation_condition_1 (pow_le_pow_right₀ one_le_two polynomial_differentiation_condition_1)) blo_104 h_loc_12285 sep exists_invariant_of_bounded_degree sat (weighted_counting_bound is_compatible_lie_extension eventually_zero_of_wronskian_eq_zero hBc)
  clear hc singleton_height_bound_iff polynomial_differentiation_condition_1
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels T (ψ : L) ≤ Module.finrank (matrix_submodule T) (G.K T ξ) := finite_conjugates_of_integral_tuple _ ψ
  generalize Module.finrank (matrix_submodule T) (G.K T ξ) = N₁ at hF is_compatible_lie_extension hψ h_loc_6117 exists_weighted_homogeneous_monic_relation
  generalize (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) = W at hF eventually_zero_of_wronskian_eq_zero hψ h_loc_6117
  have lie_derivation_defects : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have leibniz_defect_le_1 : N₁ * W * definable_relation_of_terms n X = X * ((n + 3) * (N₁ * W)) * X := by unfold definable_relation_of_terms; ring
  rw [lie_derivation_defects] at hψ
  change finite_place_sum T (ψ : L) _ (2 ^ even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁) at hψ
  rw [leibniz_defect_le_1] at h_loc_6117
  unfold arithmetic_parameter_bound_3 at hF
  have padic_field_derivation : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_loc_6117 padic_field_derivation
  generalize even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁ = E at hF hψ
  have x0 : val eval_sum_eq_zero_map (ψ : L) ≠ 0 := fun e => psi_cast_add (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval_sum_eq_zero_map ψ D E N₁ Z hd'.mod.indep hψ exists_weighted_homogeneous_monic_relation (by omega) (by omega) e))
  have vector_submodule_of_matrix : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_arg_1014 m _ L _ X Z T ξ eval_sum_eq_zero_map N ψ D _ hd'.mod vector_submodule_of_matrix hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_lt_183 : 0 < X * D := Nat.mul_pos (by omega) padic_field_derivation
  have p0 : 0 < N * M := Nat.mul_pos hd'.mod.pos M0
  refine differential_height_data_mono (differential_height_of_cover hW ((hW k).2.1 _ p0) (h_arg_4781 k (Fin m) y (y I.z) (val eval_sum_eq_zero_map ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le vector_submodule_of_matrix (one_le_pow₀ one_le_two)) (Nat.mul_pos h_lt_183 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · intro h_loc_21430 hp q hn
    obtain ⟨coordinate_exponent_2, wz⟩ := hQ.1 h_loc_21430 q
    have u : ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = h_loc_21430.comap (algebraMap k ℂ) →
        ∀ a : ℕ, a ∣ N * M → O'.valuation (a : ℂ) = 1 := by
      rintro O' e a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (N * M : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_comap_lt_one_iff_map_lt_one, e, valuation_comap_lt_one_iff_map_lt_one, map_natCast] at this
    refine ⟨wz, fun O' e => ?_⟩
    have h_loc_16217 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ coordinate_exponent_2 i)
    have infinite_place_nat_cast_5 := u O' e N (Dvd.intro _ rfl)
    obtain ⟨F, _, le, hE⟩ := valuation_of_coordinate_field exists_alg_equiv_of_fixed_values hd'.mod ok hto infinite_place_nat_cast_5 (fun f a => rel f (a.mono homogeneous_component_function (pow_le_pow_right₀ one_le_two homogeneous_component_function))) _
      (hM h_loc_21430 O' q hp (u h_loc_21430 rfl M (Dvd.intro_left _ rfl)) e)
    refine h_arg_2923 m n L _ X Z T ξ eval_sum_eq_zero_map N I.z Q F O O' ψ _ hd'.mod hT (le (exists_subst_hom_preserving_constant _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 exists_invariant_of_bounded_degree infinite_place_nat_cast_5 h_loc_16217
      fun σ h1 h2 => h_loc_6117 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
    simpa [eval_int_mv_polynomial] using (evaluation_preserves_extension exists_invariant_of_bounded_degree σ (MvPolynomial.X i)).1
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have exh_100 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) exists_square_decomposition_of_quartic
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_lt_183
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := le_div_add_of_mul_le (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    (b := (E + X * D : ℕ)) a1 a2 (Nat.cast_nonneg _) (by
      rw [Nat.cast_mul (X * D) X, mul_div_cancel₀ _ (by positivity)]; linarith)
  have mul_vec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow (a := X + b) p0 (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have determinant_product_equations_of_pos : ((E + X * D : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have := Nat.le_mul_of_pos_left (E + X * D) (show 0 < X by omega)
    have : E + X * D + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem uniform_points_of_valuation_extension_1 (h2 : integer_witness_or_projective_image) (h_le_5470 : polynomial_bound_condition_4) (hST : binary_polynomial_valuation_condition) (h_arg_6606 : SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle) (h_arg_2923 : SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition) (h_arg_1014 : SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle) (exists_alg_equiv_of_fixed_values : local_number_field_condition_1) (uniform_points_of_local_bounds_2 : valuation_extension_condition_9)
    (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (hW : FiniteVariableFamily) (h_arg_4781 : number_field_valuation_condition_5) (complex_of_rooted_direction_system : number_field_valuation_condition_12) (h_loc_21044 : ArithmeticAlgebra.R.residue_specialization_mem_principle) : ArithmeticAlgebra.R.number_field_valuation_condition_22 := by
  intro D K ζ valuation_filtration_piece m₀ m c₁ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero operator_relations_of_anticommutation exi_122 evr_100 blm_100 cont_diff_at_smul_fderiv_apply
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  choose! cn hC uniform_point_valuation_bound using fun n (h : n < m) => scalar_extension_valuation_estimate K definable_vector_combination h_le_5470 hST h_arg_2923 h_arg_1014 hW h_arg_4781 exists_alg_equiv_of_fixed_values uniform_points_of_local_bounds_2 aut complex_of_rooted_direction_system operator_relations_of_anticommutation prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100 m₀ m c₁ n exi_122 evr_100 blm_100 (h.le.trans evr_100)
    (h_loc_21044 D K ζ valuation_filtration_piece m n prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 (h.le.trans evr_100)) cont_diff_at_smul_fderiv_apply
  obtain ⟨c1, bracket_quadratic_form_le, hR⟩ := exists_uniform_weighted_degree_bound K definable_vector_combination h_arg_6606 m evr_100 (le_self_add.trans prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1)
  obtain ⟨C, q, integral_finset, hC⟩ : ∃ C ≤ PolynomialMethods.A 261 valuation_filtration_piece, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PolynomialMethods.NumberFieldPolynomials_5.up bracket_quadratic_form_le, hC⟩
  obtain ⟨C', q', h2⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 266) (PolynomialMethods.H.determinant_equations_of_extension (h2 m C _ (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound evr_100) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun I x k _ y P 𝒬 hat his hz BinaryPolynomial_1 hQ => ?_⟩
  obtain ⟨U, N, v, eventually_det_norm_controls_sum, hpr⟩ := exists_homogeneous_metric_data count_le_succ_height_mul_pi (hat.2 false).1
  have h0 := ht_nonneg_of_number_field y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial_1 with ⟨G, Q, period_function_space, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, homogeneous_component_function, MatrixNorm_1, mod, height_ratio_le⟩
  · right
    have extend_with_witnesses : 0 < G.natAbs := Int.natAbs_pos.2 period_function_space
    refine differential_height_data_mono ((hW k).2.1 _ extend_with_witnesses) (fun O q => ?_) ?_
    · obtain ⟨coordinate_exponent_2, wz⟩ := hQ.1 O q
      have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O coordinate_exponent_2 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;>
        simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using a2
    have s2 := log_le_of_le_two_pow (a := P ^ C') extend_with_witnesses (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have mul_vec_eq_zero_of_det_ne_zero : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have log_product_ratio_le_matrix_bound : 2 ≤ X := BinaryPolynomial_1.trans homogeneous_component_function
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left MatrixNorm_1 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod log_product_ratio_le_matrix_bound (up _ integral_finset)
  rcases uniform_point_valuation_bound n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨log_product_ratio_le_matrix_bound, mod, height_ratio_le, hat, r2 (map_of_bound_le (algebraMap k ℂ) his homogeneous_component_function)⟩
    (up _ (hC n nm)) eventually_det_norm_controls_sum hpr homogeneous_component_function r1 hQ with h | h
  · exact .inl (polynomial_valuation_bound_mono h top)
  · exact .inr (differential_height_data_mono h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 homogeneous_component_function)) top))
theorem siegel_geometry_of_local_compatibility (hW : FiniteVariableFamily) (cls : ArithmeticAlgebra.R.number_field_valuation_condition_22) (s1 : ArithmeticAlgebra.R.boolean_condition true) (s2 : ArithmeticAlgebra.R.boolean_condition false) : ArithmeticAlgebra.R.local_valuation_bound_of_finite_reduction := by
  intro S D ζ valuation_filtration_piece m₀ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero operator_relations_of_anticommutation exi_122 cont_diff_at_smul_fderiv_apply
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  choose m c map_mod_principal qc sp using fun t => (show ArithmeticAlgebra.R.boolean_condition t by cases t; exacts [s2, s1]) D _ ζ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100 m₀ valuation_filtration_piece prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exi_122
  choose e matrix_intertwines_complexification he using fun t => PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.up (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) operator_relations_of_anticommutation (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound exi_122) (map_mod_principal t) (qc t) (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition cont_diff_at_smul_fderiv_apply))
  choose d period_lattice_transform hd using fun t => PolynomialMatrix_4.period_lattice.ex <| ((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow (c t)).add (PolynomialMatrix_4.period_lattice.const 1)).add
    (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow (c t)).pow 2).mul ((((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow (c t)).pow 3).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).pow (e t)))
  replace period_lattice_transform : ∀ t, d t ≤ PolynomialMethods.A 340 valuation_filtration_piece := fun t => by
    rw [period_lattice_transform]
    have := qc t
    have := matrix_intertwines_complexification t
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := period_lattice_transform true
    have := period_lattice_transform false
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun exists_bezout_on_zero_locus => ?_⟩
  have eta_pos := ht_nonneg_of_number_field ξ
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two hA 3
    nlinarith⟩
  have BinaryPolynomial_1 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key : ∀ t : Bool, DifferentialHeightData k (fun O => (CoprimeTripleSequence (S.C D) y O ↔ ¬ t) ∧ (t → matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y')) O ∧
      y' ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y})) (2 * (ht ξ / P) + A ^ (4 * (d false + d true))) := fun t => by
    obtain ⟨ℱ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := sp t y y' k ξ P pt hy' BinaryPolynomial_1
    have hd := hd t P BinaryPolynomial_1
    have has_maximal_galois_displacement : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at f2 map_ring_bifiltration_exp_mul_exp
    beta_reduce at hd
    generalize P ^ c t = Q at f1 f2 map_ring_bifiltration_exp_mul_exp hd has_maximal_galois_displacement
    have u1 : P ≤ Q ^ 3 * P := Nat.le_mul_of_pos_left P (pow_pos has_maximal_galois_displacement 3)
    have mem_subfield_of_algebraic_sequence : Q ≤ Q ^ 3 * P := (Nat.le_self_pow (by omega) Q).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : (Q : ℝ) + 1 + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have weighted_value_condition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 has_maximal_galois_displacement
    have galois_extension_condition_3 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ weighted_value_condition
    have wei_121 : (0 : ℝ) ≤ ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by positivity
    have o := (hW k).1 PadicComplexValuation ℱ (fun q => q) (fun _ => Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t))
      (fun O => ∃ q ∈ ℱ, q O) (fun q hq => by
        obtain ⟨I, x, k', _, η, le, rfl, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := map_ring_bifiltration_exp_mul_exp q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 def_100 (differential_height_data_mono ((he t I x k' η _ q evr_100 (auxiliary_height_bound _ mem_subfield_of_algebraic_sequence).1 blm_100 (BinaryPolynomial_1.trans u1)
          (auxiliary_height_bound _ mem_subfield_of_algebraic_sequence).2).resolve_left fun h => exists_bezout_on_zero_locus (polynomial_valuation_bound_mono h ?_)) (fun _ h => h) (by gcongr))
        rw [pow_succ A]; nlinarith [top t, mul_le_mul_of_nonneg_right galois_extension_condition_3 wei_121]) fun _ _ h => h
    refine differential_height_data_mono (differential_height_of_cover hW o f2 fun O _ a b => ⟨a.1, a.2, fun q hq h => b ⟨q, hq, h⟩⟩) (fun _ h => h) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 f1)
      (show 0 ≤ (Q : ℝ) * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t) by positivity)
    have e1 : (Q : ℝ) * (Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t)) =
        ht ξ / P + 1 / P + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by
      generalize ((Q ^ 3 * P : ℕ) : ℝ) ^ e t = w
      push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    linarith [top t]
  have spe_100 : 4 * (ht ξ / P) ≤ ht ξ / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  refine differential_height_data_mono (differential_height_of_cover hW (key false) (key true) fun O _ a b => ?_) (fun _ h => h) (by rw [pow_succ A]; nlinarith)
  have nb : ¬ CoprimeTripleSequence (S.C D) y O := fun h => b ⟨by simpa using h, by simp⟩
  exact ⟨by simpa using nb, fun _ => Or.resolve_left a nb⟩
end ArithmeticMatrix.R.C
