import P.ExistsPrimeLeOfDerivativeDetNotMem_M40755
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsSiegelStepLift_M90560
import P.LocalCoefficientCriterion_M11738
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L M N d : ℕ} {r : BoundedProductRing e.toLoc} {𝔞 : period_map_absolute_value_bound r N} {P P' Q Q' : WittCoordinateLift e}
namespace ExponentialActionHypotheses
open finite_scale_index.RankedValueSpace.X.PrimeMatrixBounds
variable (κ : ExponentialActionHypotheses e)
include κ
theorem generating_system_of_siegel_step (integral_prime_property_1 : local_coefficient_scale_condition (rfl : prime_integrality_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (prime_ideal_compatibility_holds : rational_matrix_algebra_condition e) (derivative_transformed_section : satisfies_local_ideal_condition e) (integral_matrix_hypotheses_of_growth : rational_matrix_algebra_condition_1 e) (f : DifferentialGeneratingSystem P 𝔞.h 𝔞.b)
    {a a' : AnalyticLocalSection e.w 𝒞 e.s 3} {x x'} (s : 𝔞.SiegelGeneratorStep a a' x x' P Q) : DifferentialGeneratingSystem Q (e.twisted_mul_iterate 𝔞.b N 𝔞.h') 𝔞.b := by
  have b := κ.mem_growth_subalgebra_of_generating_system integral_prime_property_1 f
  obtain ⟨ha, ha', m, m', z, k, z', k', rfl, rfl, ⟨F, E₀, h_loc_18639, w₀⟩, ⟨F', W'⟩, l⟩ := s
  obtain ⟨d, i, I, π, R⟩ := κ.pow_100 r N 𝔞
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨y, Y, n, ty, -, h⟩ := R.valuation_eq_one_and_power_bound 1 (Nat.coprime_one_left p) a ha a' ha' _ _ _ _ _ _ _ l F F'
  obtain ⟨α, _, hk, c, E, E', o, o', q⟩ := h t ev v
  let j := e.w.V.subtype.comp e.ι
  have A := (filtered_condition_iff.1 F).1
  have A' := (filtered_condition_iff.1 F').1
  have wf := κ.exists_primitive_element_over_basis r N 𝔞
  obtain ⟨g₁, m₁, q₁⟩ := integral_matrix_hypotheses_of_growth _ α _ _ hk (subgroup_decomposition_preserved (L := 1) hk c (mul_mem_matrix_set m' (inv_mem_matrix_set κ.binary_cubic_covariant_holds m))) (a'.fr _ _ _ o').2.1
  obtain ⟨g₂, m₂, q₂⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound _ _ a ha a' ha' _ _ _ _ _ _ o o'
  obtain ⟨g₃, m₃, q₃⟩ := lie_compatibility_left_mul (lie_endomorphism_compatibility_map (κ.lie_endomorphism_compatibility_pair prime_ideal_compatibility_holds b).1 (r.φ₁ ^ N)) (lie_compatibility_twisted_product (φ := r.φ₁) (κ.lie_endomorphism_compatibility_pair prime_ideal_compatibility_holds b).2 N) ℂ
    (e.w.V.subtype.comp (ev.comp i))
  have m₄ : (k.map (ev.comp i)).map e.w.V.subtype ∈ growth_subalgebra.G e.H ⊤ ⊤ := κ.group_mem_of_residue_comparison prime_ideal_compatibility_holds (map_aeval_matrix A _) (map_aeval_matrix A (e.ι.comp constantCoeff))
    (fun _ _ => (R.ev t ev v).2.2 _) (by
      obtain ⟨k₃, -, -, u, c₃, x₃, t₃, -⟩ := f
      obtain ⟨E₃, residue_measure_scale, w₃⟩ := exists_evaluation_factorization κ.binary_cubic_covariant_holds t₃ m
      obtain ⟨g, scaled_observable_preserves_invariant_tensors, rfl⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound _ _ a ha c₃ t₃.1 _ _ _ _ _ _ h_loc_18639 residue_measure_scale
      exact κ.mem_group_of_mul_mem_left j (map_mem_of_maps_to_subring e.K.subtype exists_rescaled_parameter_bounds (fun _ _ => trivial) wf.2.1.1) ((analytic_growth_of_local_bounds h_loc_18639 ((Matrix.mul_assoc _ _ _).trans
        (w₃.symm.trans w₀))).trans (bound_const_mul _ _ _) ▸ mul_mem (map_mem_of_maps_to_subring e.K.subtype exists_rescaled_parameter_bounds (fun _ _ => trivial) u) scaled_observable_preserves_invariant_tensors))
  obtain ⟨coordinate_local_weight, weierstrass_coordinate_data⟩ := κ.projection_congruent_one ha' R.pd n ty
  have h_loc_20820 : (Y.map ev).map e.w.V.subtype ∈ growth_subalgebra.G e.H ⊤ ⊤ := κ.group_mem_of_residue_comparison prime_ideal_compatibility_holds (map_aeval_matrix coordinate_local_weight _) (map_aeval_matrix one_action_witt_lift ev)
    (fun s s' => map_sub ev _ _ ▸ span_singleton_le_comap ev (R.ev t ev v).1 (weierstrass_coordinate_data s s') : ∀ s s', ev (Y s s') - ev ((1 : transform_compatible _ _) s s') ∈ _)
    (by rw [Matrix.map_map, Matrix.map_one _ (by simp) (by simp)]; exact one_mem _)
  rw [q₁, show E' = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  have q := analytic_growth_of_local_bounds o q
  simp only [Matrix.map_mul] at q
  rw [show (((coordinate_bounds_double_dim r.φ₁ 𝔞.G 𝔞.Γ N).map i).map ev).map e.w.V.subtype = _ from q₃, mul_smul_comm, smul_mul_assoc, mul_smul_comm, two_mul] at q
  have h_loc_8124 := κ.group_mem_of_residue_comparison prime_ideal_compatibility_holds (map_aeval_matrix (eval_fixed_of_mem A') (e.ι.comp constantCoeff)) (map_aeval_matrix (eval_fixed_of_mem A') (ev.comp i)) (fun _ _ => analytic_matrix_bounds_symm (R.ev t ev v).2.2 _)
    (κ.mem_group_of_mul_mem j m₃ (κ.mem_group_of_mul_mem j m₄ (κ.mem_group_of_mul_mem_left j h_loc_20820 (smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)) q ▸ mul_mem m₁ m₂))))
  obtain ⟨φ, affine_lie_morphism_of_torsion_fixed, A₀, B₀, G₁, fb, cm⟩ := matrix_endomorphism_map F' constantCoeff (constant_coeff_commutes_with_lift r)
  have h_loc_14531 := map_mem_of_maps_to_subring e.W.subtype (κ.exists_ring_maps_with_nilpotent_images (.id _)) (A' := e.W.toSubring) (fun w _ => w.2) (κ.mem_group_of_mul_mem_left (.id _) (h := k'.map constantCoeff)
    (derivative_transformed_section _ (map_aeval_matrix (eval_fixed_of_mem A') constantCoeff).1 h_loc_8124) (by rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries A'), nonsing_inv_mul _ (analytic_at_det_of_entries A₀)]; exact one_mem _))
  have wf := twisted_iterate_lie_congruences b wf.2.2 N
  exact ⟨_, h_loc_14531, induced_homology_map B₀ _, mul_mem wf.1 (coordinate_valuation_data h_loc_14531), a', _, ⟨ha', ⟨W'.elim fun _ h => is_algebraic_of_forall_valuation_subrings h.1, m'.1⟩, Q, eq_refl, m', W'⟩, φ, G₁, affine_lie_morphism_of_torsion_fixed, fb,
    frobenius_matrix_product_eq wf.2.2 (constant_coeff_twisted_iterate r _ N ▸ cm)⟩
theorem etale_solution_congruent_factor (h : 𝔞.EtaleSolution M P Q) {k} (m : k ∈ exists_subgroup_matrix_decomposition D p (3 * M ^ 2)) : 𝔞.EtaleSolution M P (Q.exists_congruent_factor k) :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', s, congruent_factor_compatibility t k, κ.siegel_step_congruent_factor w m⟩
variable (exs : local_coefficient_scale_condition (rfl : orbit_approximation_matrix_bounds = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (f : DifferentialGeneratingSystem P 𝔞.h 𝔞.b) (m : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (c : M.Coprime p)
include exs f m c
theorem exists_etale_solution_of_det_transform : ∃ Q : WittCoordinateLift e, Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ 𝔞.EtaleSolution M P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.integral_matrix_bound_data.cover _ _ (c.pow_left 2) (affine_relations_of_generators f).1
  obtain ⟨x, -, rfl, -⟩ := κ.exists_weierstrass_coordinate_lift f (κ.exists_primitive_element_over_basis r N 𝔞).2.1 m c ha o
  obtain ⟨a', x', Q, s⟩ := exs r κ.zero_free_polydisc_iff_ring_bifiltration N 𝔞 P f m M c a ha x _ o
  exact ⟨Q, s.2.2.2.1, P, Q, a, a', x, x', eq_refl, eq_refl, s⟩
variable (m' : Q.a ∈ exists_subgroup_matrix_decomposition D p 3)
include m'
theorem exists_prime_le_of_derivative_det_not_mem (c' : d.Coprime p) (h : 𝔞.EtaleSolution (M * d) P Q) {α α' θ} (k : WeightedPullbackData D D d α) (k' : WeightedPullbackData D D d α') (n : P'.a ∈ exists_subgroup_matrix_decomposition D p 3)
    (n' : Q'.a ∈ exists_subgroup_matrix_decomposition D p 3) (u : P'.y = trdeg_of_independent_coordinate_polynomials α P.y ∧ P'.a = skew_adjoint_of_hermitian_contraction p α * P.a * θ ∧ P'.E * intermediate_field_of_polynomial_hypotheses α = P.E)
    (v : Q'.y = trdeg_of_independent_coordinate_polynomials α' Q.y ∧ Q'.a = skew_adjoint_of_hermitian_contraction p α' * Q.a * θ ∧ Q'.E * intermediate_field_of_polynomial_hypotheses α' = Q.E) : 𝔞.EtaleSolution M P' Q' := by
  have cp := c.pow_left 2
  obtain ⟨b, hb, z, E, o⟩ := e.integral_matrix_bound_data.cover _ _ cp (e.norm_sq_mul_pow_le_sum_of_squares _ _ _ k (affine_relations_of_generators f).1)
  obtain ⟨b', hb', z', E', o'⟩ := e.integral_matrix_bound_data.cover _ _ cp (e.norm_sq_mul_pow_le_sum_of_squares _ _ _ k' (affine_relation_of_etale_solution h).1)
  obtain ⟨a, ha, x, η, g, _, w, -, s⟩ := exists_pullback_evaluation (L := 3 * (M * d) ^ 2) hb (by ring) cp c' k ((affine_relations_of_generators f).1.elim fun _ h => h.1) o
  obtain ⟨a', ha', x', η', g', _, w', -, s'⟩ := exists_pullback_evaluation (L := 3 * (M * d) ^ 2) hb' (by ring) cp c' k' ((affine_relation_of_etale_solution h).1.elim fun _ h => h.1) o'
  obtain ⟨x, x', -, -, t⟩ := κ.etale_section_comparison exs (c.mul_left c') f h m m' ha ha' w w'
  exact ⟨_, _, b, b', _, _, eq_refl, eq_refl, κ.weighted_pullback_level_compatibility t hb hb' c' (mul_pow M d 2).symm.dvd k k' s s' n n' u v⟩
theorem etale_solution_of_dvd {M₀} (l : M₀ ∣ M) (h : 𝔞.EtaleSolution M P Q) : 𝔞.EtaleSolution M₀ P Q := by
  obtain ⟨d, rfl⟩ := l
  have k : WeightedPullbackData D D d 1 := weighted_pullback_self (differential_square_estimate c.coprime_mul_left)
  exact κ.exists_prime_le_of_derivative_det_not_mem (θ := 1) exs f m c.coprime_mul_right m' c.coprime_mul_left h k k m m' identity_fixes_data identity_fixes_data
theorem exists_generator_step_of_etale_solution (h : 𝔞.EtaleSolution M P Q) : ∃ a a' x x', 𝔞.SiegelGeneratorStep (L := 3 * M ^ 2) a a' x x' P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.integral_matrix_bound_data.cover _ _ (c.pow_left 2) (affine_relations_of_generators f).1
  obtain ⟨a', ha', x', E', o'⟩ := e.integral_matrix_bound_data.cover _ _ (c.pow_left 2) (affine_relation_of_etale_solution h).1
  obtain ⟨x, x', -, -, t⟩ := κ.etale_section_comparison exs c f h m m' ha ha' o o'
  exact ⟨a, a', x, x', t⟩
theorem level_relation_of_generator_step (h : 𝔞.EtaleSolution M P Q) (n : Q'.a ∈ exists_subgroup_matrix_decomposition D p 3) (h' : 𝔞.EtaleSolution M P Q') {γ} (u : γ ∈ D.norm_kronecker_eq_mul 3) (y : Q'.y = trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) Q.y) :
    matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * Q.a) Q'.a := by
  obtain ⟨a, a', x, x', s⟩ := κ.exists_generator_step_of_etale_solution exs f m c m' h
  obtain ⟨_, o⟩ := (exists_paired_evaluation_bounds s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.integral_matrix_bound_data.cover _ _ (c.pow_left 2) (affine_relation_of_etale_solution h').1
  obtain ⟨_, z, q, -, t⟩ := κ.etale_section_comparison exs c f h' m n s.1 hb o o'
  obtain ⟨k, mk, t⟩ := κ.exists_congruent_level_factor (c.pow_left 2) s (comp_inclusion_injective q ▸ t)
  obtain ⟨δ, v, y', w, -⟩ := intermediate_field_of_inverse_eq_base κ.binary_cubic_covariant_holds t m' (mul_mem_matrix_set n (subgroup_mem_of_dvd mk (dvd_mul_right _ _)))
  have := exists_embedding_transcendental_image κ.binary_cubic_covariant_holds (affine_relation_of_etale_solution h).1 (mul_mem (inv_mem u) v) (by
    rw [matrix_cast_mul_1, action_iff_mul_action, ← y', ← matrix_mul_inv_and_inv_mul]; exact (inverse_pullback_action (exists_intertwining_congruence_element u)).symm.trans (congrArg _ y.symm))
  rw [matrix_cast_mul_1, ← matrix_mul_inv_and_inv_mul] at this
  rw [matrix_congruent_cancel κ.binary_cubic_covariant_holds (mul_mem_matrix_set (hermitian_contraction_mem u) m') n, right_inv_eq_right_inv (inv_mul_of_weighted_pullback (exists_intertwining_congruence_element u)) this, ← w, WittCoordinateLift.exists_congruent_factor, ← mul_assoc, inv_mul_of_mem_fiber κ.binary_cubic_covariant_holds n.1, one_mul]
  exact subgroup_mem_of_dvd mk ((dvd_pow_self M two_ne_zero).mul_left 3)
omit c
theorem exists_congruent_subgroup_factor (h : 𝔞.EtaleSolution 1 P Q) (n : Q'.a ∈ exists_subgroup_matrix_decomposition D p 3) (h' : 𝔞.EtaleSolution 1 P Q') : ∃ k ∈ exists_subgroup_matrix_decomposition D p 3, Eq Q (Q'.exists_congruent_factor k) := by
  have c := Nat.coprime_one_left p
  obtain ⟨a, a', x, x', s⟩ := κ.exists_generator_step_of_etale_solution exs f m c m' h
  obtain ⟨_, o⟩ := (exists_paired_evaluation_bounds s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.integral_matrix_bound_data.cover _ _ (c.pow_left 2) (affine_relation_of_etale_solution h').1
  obtain ⟨_, z, q, -, t⟩ := κ.etale_section_comparison exs c f h' m n s.1 hb o o'
  obtain rfl := comp_inclusion_injective q
  obtain ⟨k, mk, t⟩ := κ.exists_congruent_level_factor (c.pow_left 2) s t
  exact ⟨k, subgroup_mem_of_dvd mk (dvd_mul_right _ _), t⟩
omit m'
theorem exists_simultaneous_etale_lift : ∃ Q : WittCoordinateLift e, Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∀ M : ℕ, M.Coprime p → 𝔞.EtaleSolution M P Q := by
  obtain ⟨Q, m', h⟩ := κ.exists_etale_solution_of_det_transform exs f m (Nat.coprime_one_left p)
  have : ∀ M : ℕ, M.Coprime p → ∃ u ∈ exists_subgroup_matrix_decomposition D p 3, 𝔞.EtaleSolution M P ⟨Q.y, u, Q.E⟩ := fun M c => by
    obtain ⟨Q', n, h'⟩ := κ.exists_etale_solution_of_det_transform exs f m c
    obtain ⟨k, mk, t⟩ := κ.exists_congruent_subgroup_factor exs f m n (κ.etale_solution_of_dvd exs f m c n (one_dvd M) h') m' h
    exact ⟨_, mul_mem_matrix_set m' mk, etale_solution_congr h' eq_refl t⟩
  choose! u mu hu using this
  have g1 : inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 := det_bound_one
  obtain ⟨a, ha⟩ := K.uniform_bound_of_projective_generators prod_vars_is_homogeneous u fun M M' _ c l => by
    have c₀ := c.coprime_dvd_left l
    simpa only [g1, endpoint_order_one, one_mul] using κ.level_relation_of_generator_step exs f m c₀ (mu M c₀) (hu M c₀) (mu M' c)
      (κ.etale_solution_of_dvd exs f m c (mu M' c) l (hu M' c)) (one_mem _) (by rw [g1, trace_one_ne_zero_of_finite_extension])
  have i := inv_mem_matrix_set κ.binary_cubic_covariant_holds m
  have n := mul_mem_matrix_set (subgroup_decomposition_membership κ.binary_cubic_covariant_holds (κ := a * P.a⁻¹) fun M c => by
    obtain ⟨_, _, _, _, -, -, -, -, _, _, _, _, -, -, -, -, _, _, -, ψ⟩ := κ.exists_generator_step_of_etale_solution exs f m c (mu M c) (hu M c)
    obtain ⟨α, k, t⟩ := exists_weighted_pullback_1 (fun z => r.matrix_bound_of_embedding_weights.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 z))) ψ
    exact ⟨α, k, valuation_condition_iff_cartier_1.2 fun q => ((valuation_condition_iff_cartier_1.1 t q).mono (padic_norm_le_of_dvd q ((dvd_pow_self M two_ne_zero).mul_left 3))).trans
      ((valuation_condition_iff_cartier_1.1 (ha M (differential_square_estimate c) c) q).coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (cartier_operator_and_inv (mu M c)) (cartier_operator_and_inv i)),
      subgroup_decomposition_preserved k t (mul_mem_matrix_set (mu M c) i)⟩) m
  rw [mul_assoc, inv_mul_of_mem_fiber κ.binary_cubic_covariant_holds m.1, mul_one] at n
  refine ⟨⟨Q.y, a, Q.E⟩, n, fun M c => ?_⟩
  have c' := (curve_point_vanishing_of_fiber_hypotheses κ.binary_cubic_covariant_holds).mul_left (c.pow_left 2)
  have := κ.etale_solution_congruent_factor (κ.etale_solution_of_dvd exs f m c' (mu _ c') ((dvd_pow_self M two_ne_zero).mul_left 3) (hu _ c'))
    ((matrix_congruent_cancel κ.binary_cubic_covariant_holds n (mu _ c')).1 (valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 (ha _ (differential_square_estimate c') c') q).symm))
  rwa [WittCoordinateLift.exists_congruent_factor, ← mul_assoc, mul_inv_of_mem_fiber κ.binary_cubic_covariant_holds (mu _ c').1, one_mul] at this
omit m
theorem tow (integral_prime_property_1 : local_coefficient_scale_condition (rfl : prime_integrality_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (prime_ideal_compatibility_holds : rational_matrix_algebra_condition e) (derivative_transformed_section : satisfies_local_ideal_condition e) (integral_matrix_hypotheses_of_growth : rational_matrix_algebra_condition_1 e) :
    (∃ Q, 𝔞.RationalBoxApproximation P Q) ∧ ∀ Q Q', 𝔞.RationalBoxApproximation P Q → 𝔞.RationalBoxApproximation P Q' → Eq Q Q' := by
  obtain ⟨P', t, m⟩ := exists_equivalent_level_representative f
  have f' := normalized_coordinates_mem_adjoin t f
  have c := Nat.coprime_one_left p
  refine ⟨?_, fun Q Q' s s' => ?_⟩
  · obtain ⟨Q, n, h⟩ := κ.exists_simultaneous_etale_lift exs f' m
    obtain ⟨a, a', x, x', s⟩ := κ.exists_generator_step_of_etale_solution exs f' m c n (h 1 c)
    exact ⟨Q, f, κ.generating_system_of_siegel_step integral_prime_property_1 prime_ideal_compatibility_holds derivative_transformed_section integral_matrix_hypotheses_of_growth f' (a := a) (a' := a') s, fun M c => etale_solution_congr (h M c) (equivalence_symm t) eq_refl⟩
  obtain ⟨T, u, n⟩ := exists_equivalent_level_representative s.2.1
  obtain ⟨T', u', n'⟩ := exists_equivalent_level_representative s'.2.1
  obtain ⟨k, mk, v⟩ := κ.exists_congruent_subgroup_factor exs f' m n (etale_solution_congr (s.2.2 1 c) t u) n' (etale_solution_congr (s'.2.2 1 c) t u')
  obtain ⟨γ, g, y, -, w⟩ := intermediate_field_of_inverse_eq_base κ.binary_cubic_covariant_holds v n (mul_mem_matrix_set n' mk)
  exact eq_trans_1 u (eq_trans_1 (eq_of_transformed_field_eq (Q := T') g ⟨y, (eq_of_all_level_congruences prod_vars_is_homogeneous κ.binary_cubic_covariant_holds fun M l => κ.level_relation_of_generator_step exs f' m l.2.2 n (etale_solution_congr (s.2.2 M l.2.2) t u) n'
    (etale_solution_congr (s'.2.2 M l.2.2) t u') g y).symm, w⟩) (equivalence_symm u'))
omit f
theorem exists_weighted_pullback (red : local_coefficient_scale_condition (rfl : prime_integral_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (integral_prime_property_1 : local_coefficient_scale_condition (rfl : prime_integrality_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (gi : e.eventual_transform_set ⊆ fib_100 D p)
    (exists_extension_matrix_data : ∀ a ∈ fib_100 D p, ∃ d α, Nat.Coprime d p ∧ WeightedPullbackData D D d α ∧ (skew_adjoint_of_hermitian_contraction p α)⁻¹ * a ∈ exists_subgroup_matrix_decomposition D p 3) (s : 𝔞.RationalBoxApproximation P Q) {θ} (u : θ ∈ e.eventual_transform_set) :
    𝔞.RationalBoxApproximation (P.exists_congruent_factor θ) (Q.exists_congruent_factor θ) := ⟨κ.differential_generators_of_transform red integral_prime_property_1 s.1 u, κ.differential_generators_of_transform red integral_prime_property_1 s.2.1 u, fun M c => by
  obtain ⟨P', t, m⟩ := exists_equivalent_level_representative s.1
  obtain ⟨Q', t', m'⟩ := exists_equivalent_level_representative s.2.1
  obtain ⟨d, α, c₁, k, n⟩ := exists_extension_matrix_data _ (mul_mem_fiber_index m.1 (gi u))
  obtain ⟨d', α', c₂, k', n'⟩ := exists_extension_matrix_data _ (mul_mem_fiber_index m'.1 (gi u))
  rw [inv_skew_adjoint_eq k] at n
  rw [inv_skew_adjoint_eq k'] at n'
  have c₃ := c₁.mul_left c₂
  have l := weighted_pullback_mul_1 (exists_left_inverse_pullback k) k'.1
  have l' := mul_comm d' d ▸ weighted_pullback_mul_1 (exists_left_inverse_pullback k') k.1
  exact etale_solution_congr (κ.exists_prime_le_of_derivative_det_not_mem (P' := aeval_preserves_congruence _ (P'.exists_congruent_factor θ)) (Q' := aeval_preserves_congruence _ (Q'.exists_congruent_factor θ)) exs (normalized_coordinates_mem_adjoin t s.1) m c m' c₃ (etale_solution_congr (s.2.2 _ (c.mul_left c₃)) t t')
    l l' n n' ⟨rfl, (mul_assoc _ _ _).symm, congruence_transform_mul_eq l⟩ ⟨rfl, (mul_assoc _ _ _).symm, congruence_transform_mul_eq l'⟩)
    (equivalence_symm (eq_trans_1 (congruent_factor_compatibility t θ) (masked_extension_iff l c₃))) (equivalence_symm (eq_trans_1 (congruent_factor_compatibility t' θ) (masked_extension_iff l' c₃)))⟩
end ExponentialActionHypotheses
theorem local_prime_comparison (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 10)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e => LaurentSeriesSpecialization e → ExponentialActionHypotheses e) (exs : orbit_approximation_matrix_bounds) (integral_prime_property_1 : prime_integrality_condition) (prime_ideal_compatibility_holds : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) rational_matrix_algebra_condition) (derivative_transformed_section : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) satisfies_local_ideal_condition) (integral_matrix_hypotheses_of_growth : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 7)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) rational_matrix_algebra_condition_1) : exists_unique_rational_box_approximation := finite_scale_index.RankedValueSpace.bounded_product_condition.up (
  (k.eve_100 (local_coefficient_condition.eve_100 exs (local_coefficient_condition.eve_100 integral_prime_property_1 (prime_ideal_compatibility_holds.eve_100 (derivative_transformed_section.eve_100 integral_matrix_hypotheses_of_growth))))).mono fun _ ⟨κ, a, b, c, d, g⟩ _ zero_free_polydisc_iff_ring_bifiltration _ _ _ f => (κ zero_free_polydisc_iff_ring_bifiltration).tow a f b c d g)
theorem local_prime_bound (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 10)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e => LaurentSeriesSpecialization e → ExponentialActionHypotheses e) (exs : orbit_approximation_matrix_bounds) (red : prime_integral_condition) (integral_prime_property_1 : prime_integrality_condition) (grp : integral_prime_condition) : prime_ideal_reduction_condition_2 := finite_scale_index.RankedValueSpace.bounded_product_condition.up (
  (k.eve_100 (local_coefficient_condition.eve_100 exs (local_coefficient_condition.eve_100 red (local_coefficient_condition.eve_100 integral_prime_property_1 (uniform_prime_matrix_specialization grp))))).mono fun _ ⟨κ, a, b, c, _, g⟩ _ zero_free_polydisc_iff_ring_bifiltration _ _ _ _ s =>
    ⟨fun _ => (κ zero_free_polydisc_iff_ring_bifiltration).exists_weighted_pullback a b c g.2.1 (fun a h => (g.2.2.1 a h).2) s, fun _ => adic_lifting_of_prime_integrality (κ zero_free_polydisc_iff_ring_bifiltration).toPrimeAdicLiftingHypotheses c s⟩)
end finite_scale_index.RankedValueSpace.X
