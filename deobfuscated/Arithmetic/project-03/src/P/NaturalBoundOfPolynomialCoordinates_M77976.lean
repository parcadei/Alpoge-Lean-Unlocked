module
public import P.DegreeGrowthCondition_M60167
public import P.UniformCoordinateCondition_M46431
public import P.UniformLengthDegreeBounds_M99186
public import P.ArithmeticPolynomialOfAuxiliaryConditi_M17582

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

def natural_growth_condition_2 : Prop :=
  differential_continuity_condition_8 → uniformization_differentiability_condition → multivariate_polynomial_condition_2 → exists_double_period_translation_1 →
    exists_congruent_symplectic_siegel_action →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ), degree_growth_condition_4 k → polynomial_bound_condition_6 m →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → polynomial_complexity_condition_9 g M

def natural_divisibility_condition : Prop :=
  uniformization_differentiability_condition → finite_matrix_condition_6 → exists_compatible_nonzero_theta_chart →
    ∀ g K₁ K₂ K₃ : ℕ, (∀ M : ℕ, 0 < M → 2 * K₁ ∣ M → polynomial_complexity_condition_9 g M) →
      theta_level_change_condition g 2 K₂ → coordinate_bound_condition g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → scaled_period_frame_eq_of_paired_theta_eq g M

def natural_bound_condition : Prop :=
  finite_matrix_condition_6 → exists_compatible_nonzero_theta_chart →
    ∀ g K K₂ : ℕ, (∀ M : ℕ, 0 < M → 2 * K ∣ M → polynomial_complexity_condition_9 g M) →
      uniform_coordinate_condition_1 g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → paired_theta_eval_local_lifting g M

def composite_parameter_bound (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (AffineLieMorphism B B' endomorphism_condition parity_subring Moc_103 h_le_3440 : ℕ → ℕ) (g : ℕ) : ℕ :=
  4 * combined_polynomial_bound_3 (combined_polynomial_bound AffineLieMorphism B B') (degree_parameter_lcm k m fun _ N => 2 * N) g *
    (2 * max (B g) 1) * (2 * m g 2 (k g) * 4 * parity_subring g) *
    (4 * max (B' g) 1 * (2 * m g 2 (k g) * endomorphism_condition g)) * combined_polynomial_bound AffineLieMorphism B B' g * Moc_103 g * h_le_3440 g

theorem natural_bound_of_polynomial_coordinates
    (h_arg_4019 : natural_growth_condition_2) (h_loc_4502 : natural_divisibility_condition)
    (h_arg_9975 : natural_bound_condition) (h_arg_6307 : polynomial_derivation_condition)
    (h_loc_23449 : polynomial_growth_condition_11) (h_arg_668 : analytic_polynomial_bound_of_eventual_rank)
    (h_arg_7895 : polynomial_dimension_of_eventual_growth) (h_arg_7111 : polynomial_level_of_dimension_and_bound)
    (h_arg_13759 : positive_level_of_indexed_polynomials) (h_arg_11320 : polynomial_estimate_condition_2)
    (h_arg_3842 : polynomial_complexity_condition_1) (h_arg_6996 : continuous_polynomial_condition_8)
    (h_arg_10473 : polynomial_continuity_hypothesis) (h_arg_7010 : continuous_evaluation_condition_4)
    (h_arg_14515 : polynomial_family_condition_3) (h_arg_9253 : polynomial_continuity_condition)
    (h_arg_12803 : polynomial_continuity_bound) (h_arg_5910 : continuous_polynomial_transfer)
    (h_arg_8477 : coordinate_continuity_of_level_bounds) (h_arg_4909 : continuous_polynomial_condition_of_elimination)
    (h_arg_14279 : polynomial_bound_of_theta_degree)
    (hBD : polynomial_relation_condition_28) (h_arg_4149 : exists_double_period_translation_1) (h_arg_6093 : multivariate_polynomial_condition_2)
    (h_le_3177 : uniformization_differentiability_condition) (h_arg_14186 : smooth_extension_condition)
    {k : ℕ → ℕ} (hk : degree_growth_condition_4 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : polynomial_bound_condition_6 m) {AffineLieMorphism : ℕ → ℕ}
    (h_finite_79 : ∀ g, 0 < AffineLieMorphism g ∧ ∀ M : ℕ, 0 < M → AffineLieMorphism g ∣ M → continuous_level_condition g M)
    {c : ℕ → ℝ} (hc : continuous_polynomial_bound_1 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → exists_nonzero_period_frame_value g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → rank_polynomial_exponential_decay g (c g) M) {endomorphism_condition : ℕ → ℕ}
    (polynomial_height_condition_holds_8 : ∀ g, 0 < endomorphism_condition g ∧ uniform_coordinate_condition_1 g 2 (endomorphism_condition g)) {parity_subring : ℕ → ℕ}
    (hKs : ∀ g, 0 < parity_subring g ∧ coordinate_bound_condition g (parity_subring g)) {Moc_103 : ℕ → ℕ}
    (h_loc_6854 : ∀ g, 0 < Moc_103 g ∧ ∀ M : ℕ, 0 < M → Moc_103 g ∣ M → genus_measure_bound g M)
    {h_le_3440 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 D) :
    scale_growth_condition_1 (composite_parameter_bound k m AffineLieMorphism B B' endomorphism_condition parity_subring Moc_103 h_le_3440) D := by
  have hχ : mv_polynomial_degree_condition_4 := polynomial_degree_condition_holds_4
  have h_le_6850 : model_measure_condition := number_field_measure_condition_holds
  have hprime : number_field_measure_condition := number_field_measure_property matrix_function_bound_holds
  have h_loc_11411 : uniform_model_arithmetic_height_condition := number_field_measure_bound_1 matrix_function_bound_holds
    real_matrix_condition_1 h_arg_14186 h_le_6850
  have h_loc_16160 : finite_matrix_condition_6 := finite_matrix_relation_condition_holds h_arg_4149 h_le_3177
  have finite_group_eq : exists_compatible_nonzero_theta_chart := complex_matrix_polynomial_property h_le_3177
  have h_loc_3372 : polynomial_descent_condition := differentiable_polynomial_estimate
    matrix_differential_property h_le_3177 h_arg_4149 real_matrix_condition_1
    matrix_differentiation_condition_holds
  have hJ2 : exists_congruent_symplectic_siegel_action :=
    finite_matrix_polynomial_bound real_matrix_condition_1 h_le_3177 h_loc_3372
  have hU : ∀ g : ℕ, genus_polynomial_condition g :=
    polynomial_level_condition_holds finite_fourier_identity
  have h_loc_6304 := h_arg_11320 h_arg_668 h_arg_7895 h_arg_7111 (polynomial_relation_condition_is_satisfied hBD) AffineLieMorphism B B' c h_finite_79 hc hB hB'
  have hm0 : ∀ g, 0 < m g 2 (k g) := fun g => (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).1
  have h_loc_19963 : uniform_elimination_bound (degree_parameter_lcm k m fun _ N => 2 * N) := fun g =>
    ⟨Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num), fun M hM hd =>
      h_loc_23449 complex_matrix_condition_holds h_le_3177 h_arg_6093 h_arg_4149 hJ2 finite_group_eq k m (fun _ N => 2 * N) hk hm
        h_arg_6307 g M hM ((Nat.dvd_lcm_left _ _).trans hd) ((Nat.dvd_lcm_right _ _).trans hd)⟩
  have hconj := h_arg_3842 h_arg_13759 hprime h_loc_11411 h_le_3177 _ _ h_loc_6304 h_loc_19963
  have h_loc_4241 : ∀ (g M : ℕ) (hM : 0 < M), intermediate_field_level_condition g M hM := fun g M hM =>
    intermediate_field_level_of_positive_level g M hM
      (positive_level_polynomial_of_bounds g M hM (level_polynomial_condition_holds_1 (g := g) (M := M))
        (matrix_level_property g M) (hU g) (polynomial_condition_of_pos g M hM))
  intro g
  have analytic_polynomial_condition_of_special_linear : 0 < combined_polynomial_bound AffineLieMorphism B B' g := by
    unfold combined_polynomial_bound; have := (h_finite_79 g).1; positivity
  have hs0 : 0 < degree_parameter_lcm k m (fun _ N => 2 * N) g :=
    Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num)
  have hc0 : 0 < combined_polynomial_bound_3 (combined_polynomial_bound AffineLieMorphism B B') (degree_parameter_lcm k m fun _ N => 2 * N) g := by
    unfold combined_polynomial_bound_3; exact Nat.mul_pos two_pos (Nat.lcm_pos four_pos (Nat.lcm_pos analytic_polynomial_condition_of_special_linear hs0))
  refine ⟨?_, fun M hM hd => ?_⟩
  · unfold composite_parameter_bound
    have := hm0 g; have := (polynomial_height_condition_holds_8 g).1; have := (hKs g).1; have := (h_loc_6854 g).1; have := (h_loc_4113 g).1
    positivity
  set CompatibleTorsionAction := combined_polynomial_bound_3 (combined_polynomial_bound AffineLieMorphism B B') (degree_parameter_lcm k m fun _ N => 2 * N) g
  set ArithmeticCompatibility := combined_polynomial_bound AffineLieMorphism B B' g with h_arg_4679
  set Z := 2 * max (B g) 1
  set W := 2 * m g 2 (k g) * 4 * parity_subring g
  set P := 4 * max (B' g) 1 * (2 * m g 2 (k g) * endomorphism_condition g)
  have hd' : 4 * CompatibleTorsionAction * Z * W * P * ArithmeticCompatibility * Moc_103 g * h_le_3440 g ∣ M := hd
  have h4 : 4 ∣ M := dvd_trans ⟨CompatibleTorsionAction * Z * W * P * ArithmeticCompatibility * Moc_103 g * h_le_3440 g, by ring⟩ hd'
  have hLc : CompatibleTorsionAction ∣ M := dvd_trans ⟨4 * Z * W * P * ArithmeticCompatibility * Moc_103 g * h_le_3440 g, by ring⟩ hd'
  have int_109 : Z ∣ M := dvd_trans ⟨4 * CompatibleTorsionAction * W * P * ArithmeticCompatibility * Moc_103 g * h_le_3440 g, by ring⟩ hd'
  have hW : W ∣ M := dvd_trans ⟨4 * CompatibleTorsionAction * Z * P * ArithmeticCompatibility * Moc_103 g * h_le_3440 g, by ring⟩ hd'
  have hP : P ∣ M := dvd_trans ⟨4 * CompatibleTorsionAction * Z * W * ArithmeticCompatibility * Moc_103 g * h_le_3440 g, by ring⟩ hd'
  have h_ne_zero_1086 : ArithmeticCompatibility ∣ M := dvd_trans ⟨4 * CompatibleTorsionAction * Z * W * P * Moc_103 g * h_le_3440 g, by ring⟩ hd'
  have h_loc_17650 : Moc_103 g ∣ M := dvd_trans ⟨4 * CompatibleTorsionAction * Z * W * P * ArithmeticCompatibility * h_le_3440 g, by ring⟩ hd'
  have h_loc_12381 : h_le_3440 g ∣ M := dvd_trans ⟨4 * CompatibleTorsionAction * Z * W * P * ArithmeticCompatibility * Moc_103 g, by ring⟩ hd'
  have h_loc_14362 : AffineLieMorphism g ∣ M :=
    dvd_trans ⟨2 * max (B g) 1 * (4 * max (B' g) 1), by rw [h_arg_4679]; unfold combined_polynomial_bound; ring⟩ h_ne_zero_1086
  have h_le_4192 : B' g ≤ M := by
    have h1 : 4 * max (B' g) 1 ∣ M := dvd_trans ⟨2 * m g 2 (k g) * endomorphism_condition g, by ring⟩ hP
    have h2 := Nat.le_of_dvd hM h1
    have h3 := le_max_left (B' g) 1
    omega
  have h_loc_13762 : ∀ M' : ℕ, 0 < M' → 2 * m g 2 (k g) ∣ M' → polynomial_complexity_condition_9 g M' :=
    h_arg_4019 complex_matrix_condition_holds h_le_3177 h_arg_6093 h_arg_4149 hJ2 k m hk hm g
  have h_loc_19349 : theta_level_change_condition g 2 4 := fun M' h0 h1 h2 =>
    (h_arg_6307 g 2 le_rfl).2 M' h0 h1 h2
  have h_loc_7991 : continuous_level_condition g M := (h_finite_79 g).2 M hM h_loc_14362
  have h_loc_114 : analytic_polynomial_condition_2 g M :=
    h_arg_668 matrix_group_condition_holds polynomial_factor_condition_holds_1 polynomial_elimination
      g (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM int_109
  have h_loc_24531 : mem_paired_locus_of_rank_relations g M := (h_loc_6304 g).2 M hM h_ne_zero_1086
  have h_loc_13825 : scaled_period_frame_eq_of_paired_theta_eq g M :=
    h_loc_4502 h_le_3177 h_loc_16160 finite_group_eq g (m g 2 (k g)) 4 (parity_subring g) h_loc_13762 h_loc_19349 (hKs g).2 M hM hW
  have h_loc_11299 : paired_theta_eval_local_lifting g M :=
    h_arg_9975 h_loc_16160 finite_group_eq g (m g 2 (k g)) (endomorphism_condition g) h_loc_13762 (polynomial_height_condition_holds_8 g).2 M hM
      (dvd_trans ⟨4 * max (B' g) 1, by ring⟩ hP)
  have hbdd : theta_coordinate_condition g M :=
    h_arg_5910 continuous_matrix_property matrix_group_generation_condition_holds h_le_3177 g (c g)
      (hc g).1 (hc g).2 (B' g) (fun M' h => hB' g M' h) M hM h4 h_le_4192
  have h_loc_19040 : nearby_realization_of_paired_theta_evaluation g M :=
    h_arg_12803 continuous_matrix_property g M hM hbdd h_loc_11299
  have hwc : continuous_on_theta_coordinate_expression g M :=
    h_arg_4909 polynomial_elimination g M hM h_loc_13825 h_loc_24531 h_loc_19040
  have h_loc_14159 : paired_coordinate_map_injective_fderiv g M := h_arg_14515 polynomial_elimination g M hM h_loc_7991 h_loc_114
  have hcov : theta_relation_condition_1 g M := h_arg_9253 hχ g M hM h4 h_loc_24531 h_loc_19040
  have hgp : exists_separating_frame_at_theta_pair g M := h_arg_7010 hχ differential_prime_property
    (polynomial_measure_of_haar_evaluation polynomial_normalization_property
      integral_resultant_condition measure_regularity_condition_holds polynomial_measure_condition_holds_2
      integral_polynomial_estimate
      (polynomial_measure_comparison_of_conditions polynomial_measure_condition_holds
        (polynomial_measure_of_closed_locus polynomial_measure_bound_holds
          exists_polynomial_vanishing_on_normalized_locus))
      jacobian_polynomial_condition differentiable_polynomial_condition) g M hM h4 h_loc_14159 hcov
  obtain ⟨hD0, hden⟩ := (h_loc_4113 g).2 M hM h_loc_12381
  have h_loc_11655 : period_frame_monic_theta_relation g M := fun I => by
    obtain ⟨q, hq, -, hrel⟩ := hden I
    exact ⟨q, hq, hrel⟩
  have h_loc_15231 : coordinate_continuity_condition g M :=
    h_arg_8477 (continuous_polynomial_result
        (continuous_polynomial_condition_of_eval analytic_resultant_condition))
      integral_polynomial_identity differential_prime_property number_field_extension_condition_holds_12
      matrix_function_bound_holds integral_polynomial_system hχ g M hM h4 h_loc_11655 h_loc_13825 hwc hgp
  have h_loc_7900 : exists_bihomogeneous_rank_relation g M :=
    h_arg_6996 (fun g M => polynomial_condition_of_matrix_uniqueness
      (level_polynomial_condition_holds_1 (g := g) (M := M)) (matrix_level_property g M) (hU g))
      g M hM h_loc_15231
  have exists_bounded_lattice_generators_1 : siegel_coefficient_evaluation_identity g M hM :=
    h_arg_10473 h_loc_4241 (number_field_extension_of_algebraic_extension intermediate_field_finset_property)
      (number_field_extension_condition_holds_8
        (analytic_subfield_result matrix_function_bound_holds analytic_finiteness_principle)
        number_field_subextension_condition_holds_3 matrix_function_bound_holds)
      (arithmetic_bound_of_polynomial_hypothesis h_loc_11411) number_field_extension_condition_holds_12 intermediate_field_condition_holds_8
      complex_field_condition number_field_extension_theorem_1 hχ g M hM h4 h_loc_7900 ((h_loc_6854 g).2 M hM h_loc_17650) h_loc_114
  have h_loc_19016 : number_field_degree_bound_condition g M hM (D g M) :=
    degree_bound_of_arithmetic_polynomial_bound scaled_wedge_of_ratio_differentials number_field_degree_condition_holds_3
      differential_polynomial_condition_holds_2 finite_support_condition_holds_1 eq_zero_of_ae_eval_eq_zero twisted_period_evaluation_aeval
      twisted_eval_ae_eq_theta_derivative_ratio hχ g M hM (D g M) h4 (h_arg_14279 g M (D g M) hD0 hden)
  exact ⟨hD0, uniform_level_of_degree_bound complex_field_condition number_field_polynomial_bound_holds_5
    complex_arithmetic_bound arithmetic_polynomial_condition_holds_17 g M hM (D g M)
    (theta_level_of_positive_level complex_field_condition number_field_extension_theorem_1 g M hM
      ((hconj g).2 M hM hLc)) exists_bounded_lattice_generators_1 h_loc_19016⟩

theorem arithmetic_polynomial_of_dedekind_bound {L : ℕ → ℕ} {N : ℕ → ℕ → ℕ}
    (h : scale_growth_condition_1 L N) : polynomial_condition_over_number_field_1 := fun g =>
  ⟨L g, (h g).1, fun M hM hd => ⟨N g M, ((h g).2 M hM hd).1, ((h g).2 M hM hd).2⟩⟩

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
