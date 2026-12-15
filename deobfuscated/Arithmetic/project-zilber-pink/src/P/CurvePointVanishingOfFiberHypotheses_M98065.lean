import P.ExistsHomogeneousOfBoundedPolynomial_M81382

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField IsLocalRing
open Subring (inclusion)
open valuation_matrix_subring (OrderedFamilyIso PeriodGrowthBounds)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {p : ℕ} [hp : Fact p.Prime] {v : PadicComplexValuation p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ModularDivisibilityData v M R} {δ' : W.ModularDivisibilityData v M' R'} {a : AnalyticLocalSection v C s M} {b : AnalyticLocalSection v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem exists_congruent_factor (A : W.LocalArithmeticCompatibility H N) (P : W.GoodReductionPrime N v) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (admissible_weight_of_local_factorization : witt_lift_analytic_polynomial_condition) (tendsto_of_completion_fixed : modular_matrix_condition_9) (smo_100 : differential_valuation_condition_2) (ring_condition_of_valuation : number_field_local_estimate) (fib : analytic_continuation_hypothesis_1) (new : arithmetic_valuation_condition_2) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6)
    (exists_level_compatible_map : valuation_product_condition_3) {𝒢} (ok : W.integer_domain_family_condition N 𝒢) (h' : BaseChangeCompatibility b δ' ι') (hα : WeightedPullbackData D D d α) (exists_continuous_polynomial_divided_difference : M' * d ^ 2 ∣ M) (cp : M.Coprime p) (m : y ∈ D.X) {x'}
    (t : b.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E) : ∃ a ∈ W.local_section_set v M, ∃ x η c, (∃ E, a.power_series_evaluation_condition x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c α := by
  have compatible_lift_of_unit_eval := P.norm_sq_mul_pow_le_sum_of_squares d α⁻¹ _ (exists_left_inverse_pullback hα) (b.fr _ _ _ t).1
  rw [← action_iff_mul_action, inv_mul_of_weighted_pullback hα, trace_one_ne_zero_of_finite_extension] at compatible_lift_of_unit_eval
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := new _ _ _ _ W _ H _ A p v P
  obtain ⟨j, ε₀, t₀⟩ := n1 y compatible_lift_of_unit_eval
  obtain ⟨S, mul_mem_both, cs, le⟩ := ((ring_condition_of_valuation _ _ _ _ W _ H _ A p v P j).2.2 δ'.j d α M hα cp).1 ((mul_dvd_mul_right δ'.mul_mem_both.exists_finite_valuation_neighborhood.1.2 _).trans exists_continuous_polynomial_divided_difference)
  have t' := etale_solution_of_power_series h' t
  have pl : ∀ a : W.S δ'.j, W.IntegralMatrixHypotheses y (W.π α a) (x' (ι' (δ'.φ a))) := fun a => (A.pull d α hα y m _ _).2 (t'.exists_residue_specialization δ'.mul_mem_both.le a)
  obtain ⟨ε, h_arg_5848⟩ := exists_valuation_ring_lift v fun s u => (mem_normalized_weight_iff m).1 (subgroup_inclusion_of_action mul_mem_both.exists_finite_valuation_neighborhood (local_action_le_weight A (A.exi_103 t₀)) (le.trans (valuation_space_mono (sup_le (sup_le (subspace_le_valuation_weight t₀)
    fun _ ⟨a, u, e⟩ => (mem_normalized_weight_iff m).2 ⟨_, (x' _).2, e ▸ pl ⟨a, u⟩⟩) (specialization_le_weight A m)))) u)
  obtain ⟨R₀, _, φ, g, x₀, exists_unique_adic_variable_lift, is, e₀⟩ := exists_homogeneous_of_bounded_polynomial smo_100 ok (ε.comp (inclusion mul_mem_both.le))
  obtain ⟨Q₀, _, δ₀, -, x₁, rfl, rfl, -, -, -, t₁, -⟩ := power_growth_estimate_of_le_pow M j S mul_mem_both ε y R₀ φ g x₀ cp h_arg_5848 exists_unique_adic_variable_lift is e₀
  obtain ⟨Q, _, η, η', ζ, transfer_invariant_valuation_predicate, cm, rfl, e, -⟩ := admissible_weight_of_local_factorization _ Q₀ _ δ₀.transfer_invariant_valuation_predicate.1 p _ R' v.V (δ₀.lam.comp
    (((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ₀.S fun a => cs.1 ⟨a, a.2, rfl⟩)) δ'.φ (maximalIdeal v.V) x₁ (x'.comp ι')
    hp.out (modular_phi_etale A etale_reduction_of_etale_coordinates δ') inferInstance (projection_mem_bound v) is_unit_one_add_of_mem_maximal_ideal (RingHom.ext fun a => Subtype.ext ((t₁ ⟨W.π α a, _⟩).lift_unique_of_jacobian (pl a)))
  obtain ⟨δ₁, local_congruence_of_intertwining, t₂, -⟩ := (fib _ _ _ _ W _ H _ A p v P M Q (push δ₀ η transfer_invariant_valuation_predicate ζ t₁) M' R' δ').2 d α η' ζ y hα exists_continuous_polynomial_divided_difference cs
    (fun a c u => (RingHom.congr_fun cm a).symm.trans (congrArg (η.comp δ₀.lam) (Subtype.ext u))) t₁ (e ▸ t')
  obtain ⟨a, ι, h⟩ := mk A P tendsto_of_completion_fixed is_adic_complete_of_cauchy_limits δ₁
  obtain ⟨x, rfl, o⟩ := on tendsto_of_completion_fixed P h t₂
  obtain ⟨θ, c, k⟩ := exists_common_local_extension A P tendsto_of_completion_fixed exists_level_compatible_map h h' local_congruence_of_intertwining e
  exact ⟨a, pow_mul_mem_of_span_mul_le h, x, θ, c, o, k⟩

theorem curve_point_vanishing_of_fiber_hypotheses (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (admissible_weight_of_local_factorization : witt_lift_analytic_polynomial_condition) (tendsto_of_completion_fixed : modular_matrix_condition_9) (smo_100 : differential_valuation_condition_2) (reg : independent_multiples_small_span_bound) (ring_condition_of_valuation : number_field_local_estimate) (fib : analytic_continuation_hypothesis_1) (new : arithmetic_valuation_condition_2) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6) (exists_level_compatible_map : valuation_product_condition_3) : vanishing_of_many_curve_points_2 := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  have fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ W.local_section_set v (3 * M), 𝓕.Finite ∧ ∀ y, admissible_real_coordinates v C y → ∃ a ∈ 𝓕, ∃ x E, a.power_series_evaluation_condition x y E := fun M c => by
    obtain ⟨n, R, _, δ, k, -⟩ := (new _ _ _ _ W _ H _ A p v P).2.2 𝒢 ok _ (eventually_distance_bound_of_rationality P c).1 (eventually_distance_bound_of_rationality P c).2
    choose a ι h using fun i => mk A P tendsto_of_completion_fixed is_adic_complete_of_cauchy_limits (δ i)
    refine ⟨Set.range a, Set.range_subset_iff.2 fun i => pow_mul_mem_of_span_mul_le (h i), Set.finite_range a, fun y u => ?_⟩
    obtain ⟨i, x, t⟩ := k y u
    obtain ⟨x, -, o⟩ := on tendsto_of_completion_fixed P (h i) t
    exact ⟨_, ⟨i, rfl⟩, x, o⟩
  refine ⟨fun M y c u => ?_, fin, ?_, ?_, ?_⟩
  · obtain ⟨𝓕, w, -, k⟩ := fin M c
    exact (k y u).imp fun a h => ⟨w h.1, h.2⟩
  · rintro M d α y b ⟨R, _, δ, ι, h⟩ x' E c c' hα m t
    exact exists_congruent_factor A P etale_reduction_of_etale_coordinates admissible_weight_of_local_factorization tendsto_of_completion_fixed smo_100 ring_condition_of_valuation fib new is_adic_complete_of_cauchy_limits exists_level_compatible_map ok h hα dvd_rfl ((eventually_distance_bound_of_rationality P c).2.mul_left (c'.pow_left 2)) m t
  · rintro L M u c b ⟨R, _, δ, ι, h⟩ x' y E t
    exact exists_congruent_factor A P etale_reduction_of_etale_coordinates admissible_weight_of_local_factorization tendsto_of_completion_fixed smo_100 ring_condition_of_valuation fib new is_adic_complete_of_cauchy_limits exists_level_compatible_map ok h orbit_approximation_even_scale (by simpa using u) (eventually_distance_bound_of_rationality P c).2 (etale_solution_of_power_series h t).pow_mul_mem_of_span_mul_le ((trace_one_ne_zero_of_finite_extension y).symm ▸ t)
  · rintro M a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x x' y E E' t t'
    have F := fib _ _ _ _ W _ H _ A p v P M
    have t := etale_solution_of_power_series h t
    have t' := etale_solution_of_power_series h' t'
    obtain ⟨Q, _, δ₁, η, η', ζ, local_congruence_of_intertwining, period_pairing_sequence, logarithmic_error_bound_1, cm, e, e'⟩ := (F R δ M R' δ').1 v.V (maximalIdeal v.V) (x.comp ι) (x'.comp ι') inferInstance
      (projection_mem_bound v) is_unit_one_add_of_mem_maximal_ideal P.pr.2.2.1.toIsHausdorff fun l l' a b a' b' h1 h2 h3 h4 => Subtype.ext <|
        (congrArg₂ (· * ·) (lift_eq_theta_ratio A (t.exists_residue_specialization δ.mul_mem_both.le) h1) (lift_eq_theta_ratio A (t'.exists_residue_specialization δ'.mul_mem_both.le) h4)).trans
          (Eq.trans (by ring) (congrArg₂ (· * ·) (lift_eq_theta_ratio A (t.exists_residue_specialization δ.mul_mem_both.le) h2) (lift_eq_theta_ratio A (t'.exists_residue_specialization δ'.mul_mem_both.le) h3)).symm)
    have exists_square_decomposition_of_quartic : W.S δ'.j ≤ δ₁.S := logarithmic_error_bound_1 ▸ le_sup_right
    have t₁ : δ₁.EtaleSolution ζ y := WittCoordinateLift.exists_residue_specialization (ε := ((valuation_nat_eq_one_of_comap_eq v ζ).comp δ₁.lam).comp (inclusion logarithmic_error_bound_1.ge)) (WittCoordinateLift.ana_100 (fun r => by
      obtain ⟨u, w⟩ := local_congruence_of_intertwining.2.1 r
      have := t r
      rw [← e] at this
      exact (congrArg (fun z => W.IntegralMatrixHypotheses y r (ζ z : ℂ)) (w.trans (congrArg δ₁.lam (Subtype.ext (A.one_action_apply _))))).mp this) fun r => by
      have := t'.exists_residue_specialization δ'.mul_mem_both.le r
      rw [← e'] at this
      exact (congrArg (fun z => W.IntegralMatrixHypotheses y r (ζ z : ℂ)) (cm r ⟨r.1, exists_square_decomposition_of_quartic r.2⟩ rfl)).mp this) logarithmic_error_bound_1.le
    obtain ⟨δ₂, exists_projective_image_data, t₂, k⟩ := (F Q δ₁ M R' δ').2 1 1 η' ζ y orbit_approximation_even_scale (by simp) ⟨A.unit_action_1.le.trans exists_square_decomposition_of_quartic, fun r r' => by
      have := (reg _ _ _ _ W _ H _ A δ₁.j δ'.j).2.1 1 (one_mem _) r r'
      rw [Units.val_one, det_bound_one] at this
      exact this.imp (sup_le δ₁.mul_mem_both.le exists_square_decomposition_of_quartic ·) (sup_le δ₁.mul_mem_both.le exists_square_decomposition_of_quartic ·)⟩ (fun r r' u => cm r r' ((A.one_action_apply _).symm.trans u)) t₁
      (by rw [trace_one_ne_zero_of_finite_extension, e']; exact t')
    obtain ⟨c, ι₂, h₂⟩ := mk A P tendsto_of_completion_fixed is_adic_complete_of_cauchy_limits δ₂
    obtain ⟨z, rfl, o⟩ := on tendsto_of_completion_fixed P h₂ t₂
    obtain ⟨θ, g, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_common_local_extension A P tendsto_of_completion_fixed exists_level_compatible_map h₂ h (k _ _ δ _ _ local_congruence_of_intertwining) e
    obtain ⟨θ', g', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := exists_common_local_extension A P tendsto_of_completion_fixed exists_level_compatible_map h₂ h' exists_projective_image_data e'
    exact ⟨c, pow_mul_mem_of_span_mul_le h₂, θ, θ', g, g', z, mul_106, scaled_product_le_scaled_sq, shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, o⟩

end finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
