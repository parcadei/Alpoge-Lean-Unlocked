import P.AlgebraicAdjoinOfDimensionGap_M78672
import P.AlgebraicDependenceOverTower_M26930
import P.CompatibleLevelOperators_M07053
import P.ExistsSimultaneousValuationWitness_M65830

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E finite_scale_index.E.comm_ring_condition MeasureTheory RealInnerProductSpace
open W (BoundedCentralizerWitness bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation SubspaceDivisorData WronskianValuationBounds)
open SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 (Int_100)
open H.PolynomialValuations (mem_of_pow_mem_3)

theorem padic_adjoint_generation_bound {D : IsHypersurfacePresentation} {r : ℕ} [hr : Fact r.Prime] [gp : Fact prime_power_residue_ring] (tau : prime_continuity_condition) (matrix_condition_of_eq_one : analytic_continuity_criterion) (analytic_polynomial_of_matrix_bounds : graded_fraction_analytic_polynomial_bound) (sp : W.valuative_differential_condition D) (linear_bound_le_ack : 16 ≤ r) {Z}
    (T : AdjointGeneratingTriple D Z) {ν : transform_compatible D.n ℚ_[r] → ℝ → Prop} {b : ℝ} (n1 : ν 1 1) (power_growth_estimate_of_le_pow : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b))
    (polynomial_bound_by_sixth_power : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (definable_of_reindexed_polynomials D (t • Z i j)) b) (hu : ∀ α ∈ PeriodIsogenyData D r 3, bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D) {y} (hy : y ∈ D.X)
    (h : measure_space_data D) {c c' V R E W : ℕ} (mixed_anticommutator_eq_scaled_delta : quadratic_forms_eq_sum_embeddings D y y ≤ c') (E2 : 16 * c' * W + 2 ≤ E)
    (op : ∀ g : measure_space_data D, deriv_div_sub_of_eigenvectors D y (g.1 *ᵥ y) ≤ c ^ 2 → NumberFieldGenerationBounds (D.exists_exponential_summability y) R g.1 ∧ NumberFieldGenerationBounds (D.exists_exponential_summability y) R g⁻¹.1)
    (derivative_transformed_section : ∀ x, x = y ∨ x = h.1 *ᵥ y → ∀ γ ∈ D.norm_kronecker_eq_mul 3, γ ≠ 1 → 1 ≤ W * deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ x)) {p : ℕ → complex_coordinate_condition D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ i, 0 < m i ∧ SubspaceDivisorData D 1 (arithmeticAction_1 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, SubspaceDivisorData D 1 y (p i) → m i ≤ {γ ∈ D.norm_kronecker_eq_mul 3 | SubspaceDivisorData D c (arithmeticAction_1 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) {j : ℕ}
    (hj : 2 * ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n * V < 2 ^ j) :
    ∃ α ∈ PeriodIsogenyData D r 3, ∃ g, ν g ((b ^ 4) ^ (j + 1)) ∧ ‖intermediate_field_of_polynomial_hypotheses ℚ_[r] α‖ ≤ ‖g‖ + 1 ∧
      ∀ v, quadratic_forms_eq_sum_embeddings D (h.1 *ᵥ y) ((bifiltration_and_deriv_compatibility_of_over α - h.1) *ᵥ v) ≤ (4 / E) ^ 2 * quadratic_forms_eq_sum_embeddings D y v := by
  letI : MeasurableSpace (measure_space_data D) := borel _
  haveI : BorelSpace (measure_space_data D) := ⟨rfl⟩
  obtain ⟨N, hN⟩ := exists_normalized_weight_coordinates_1 (mem_homogeneous_system_1 hy).2
  have indexed_polynomial_row : (16 * c' * W + 2 : ℝ) ≤ E := by exact_mod_cast E2
  have decode_assignment : (2 : ℝ) ≤ E := le_trans (by simp; positivity) indexed_polynomial_row
  have inverse_matrix_relations : (0 : ℝ) < E := by linarith
  have nn : ∀ v, 0 ≤ quadratic_forms_eq_sum_embeddings D y v := fun v => (mem_homogeneous_system_1 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  have om : ∀ (A) (a : ℝ) v, N A ≤ a → quadratic_forms_eq_sum_embeddings D y (A *ᵥ v) ≤ a ^ 2 * quadratic_forms_eq_sum_embeddings D y v := fun A a v l =>
    (hN.op A v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN.nn A) l 2) (nn v))
  obtain ⟨κ, hκ⟩ : ∃ κ : measure_space_data D → ℝ, ∀ g, κ g = max 0 (1 - E * N (g.1 - 1)) := ⟨_, fun _ => rfl⟩
  have shifted_commutator_sandwich_eq_zero : Continuous κ := funext hκ ▸ continuous_const.max (continuous_const.sub (continuous_const.mul
    (hN.matrix_reduction_of_auxiliary_bounds.comp (continuous_subtype_val.sub continuous_const))))
  have mul_106 : ∀ g, κ g ≠ 0 → N (g.1 - 1) < 1 / E := fun g n => (lt_div_iff₀' inverse_matrix_relations).2 (by_contra fun l =>
    n ((hκ g).trans (max_eq_left (by linarith))))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ g, 0 ≤ κ g ∧ κ g ≤ 1 := fun g => hκ g ▸ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hN.nn (g.1 - 1)])⟩
  have com_109 : κ 1 ≠ 0 := by rw [hκ, show (1 : measure_space_data D).1 - 1 = 0 from sub_self _, hN.z]; simp
  have scaled_product_le_scaled_sq : HasCompactSupport κ := .intro ((gp.out D).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((gp.out D).2.2.2.2 y hy).1 ((1 / E) ^ 2 * quadratic_forms_eq_sum_embeddings D y y))) fun g n => by_contra fun z => n ⟨g.2, by
      simpa only [sub_mulVec, one_mulVec, deriv_div_sub_of_eigenvectors] using om _ _ y (mul_106 g z).le⟩
  have connected_invariant_open_comparison : ∀ (g w x : measure_space_data D) v, κ x ≠ 0 → κ (g⁻¹ * w * x) ≠ 0 → quadratic_forms_eq_sum_embeddings D (g.1 *ᵥ y) ((w.1 - g.1) *ᵥ v) ≤ (4 / E) ^ 2 * quadratic_forms_eq_sum_embeddings D y v :=
    fun g w x v a b => by
    rw [show w.1 - g.1 = g.1 * ((g⁻¹ * w).1 - 1) by
      rw [mul_sub, mul_one]; exact congrArg (·.1 - g.1) (mul_inv_cancel_left g w).symm, ← mulVec_mulVec, quadratic_form_action_invariant_1, div_eq_mul_one_div]
    exact om _ _ v (hN.mab_100 (one_div_le_one_div_of_le two_pos decode_assignment) (mul_106 x a) (mul_106 _ b))
  have fr : ∀ g : measure_space_data D, g = 1 ∨ g = h → ∀ γ ∈ level_subgroup_2 D 3, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1 := by
    rintro g e w ⟨γ, m, hw⟩ x a b
    by_contra n
    have l := derivative_transformed_section (g.1 *ᵥ y) (by rcases e with rfl | rfl; exacts [.inl (one_mulVec y), .inr rfl]) γ m fun e =>
      n (Subtype.ext (hw.trans ((congrArg (exists_congruent_lift_of_small_coordinates ℝ) e).trans matrix_lift_one)))
    rw [mul_assoc g⁻¹] at b
    have u := connected_invariant_open_comparison g (w * g) x y a b
    rw [sub_mulVec, show (w * g).1 *ᵥ y = arithmeticAction_1 γ (g.1 *ᵥ y) from (mulVec_mulVec y w.1 g.1).symm.trans (congrArg (· *ᵥ g.1 *ᵥ y) hw)] at u
    replace l := l.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left mixed_anticommutator_eq_scaled_delta (sq_nonneg _))) (Nat.cast_nonneg W))
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at l
    nlinarith
  have : DiscreteTopology (level_subgroup_2 D 3) := discreteTopology_of_isOpen_singleton_one (by
    rw [show ({1} : Set (level_subgroup_2 D 3)) = {γ | κ γ.1 ≠ 0} from Set.ext fun γ => ⟨fun e : γ = 1 => e ▸ com_109, fun e =>
      Subtype.ext (fr 1 (.inl rfl) γ γ.2 1 com_109 (by simpa using e))⟩]
    exact isOpen_ne_fun (shifted_commutator_sandwich_eq_zero.comp continuous_subtype_val) continuous_const)
  obtain ⟨F, fd, weighted_residue_average⟩ := exists_positive_divisor_index Measure.haar hu hy v1 v2 v3
  replace weighted_residue_average := weighted_residue_average.trans (mul_le_mul_left (eli_100 Measure.haar hN (U := {g | 1 / 2 ≤ κ g}) (M := 2 * D.n ^ 4 * R * E + 1) (Nat.succ_pos _) op
    fun g l => (hκ g).ge.trans' (le_max_of_le_right (by
      rw [← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity)] at l
      push_cast at l
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * D.n ^ 4 * R * E + 1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l inverse_matrix_relations.le]))) _)
  generalize ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n = K at hj weighted_residue_average
  have fin : K * Measure.haar {g | 1 / 2 ≤ κ g} * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ((measure_mono fun g (a : _ ≤ _) =>
    subset_tsupport κ (one_half_pos.trans_le a).ne').trans_lt scaled_product_le_scaled_sq.isCompact.measure_lt_top).ne) (by simp)
  obtain ⟨Q, k, e, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := rep _ Measure.haar (level_subgroup_2 D 3) (measure_stabilizer_1 D r) (fun j => level_subgroup_2 D (3 * r ^ j)) F κ (monomial_circuit_antitone dvd_rfl) rfl
    (fun i j l g m => m.imp fun γ => And.imp_left fun a => generated_le_of_subset (mul_dvd_mul_left 3 (pow_dvd_pow r l)) a) (conjugate_mem_scaled_level (by omega) hu) fd
    (weighted_residue_average.trans_lt fin.lt_top) shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have := lie_102 (level_subgroup_2 D 3)
  have fixed_subfield : 0 < Measure.haar.real F := ENNReal.toReal_pos (fd.measure_ne_zero (NeZero.ne _)) (weighted_residue_average.trans_lt fin.lt_top).ne
  have s1 : 1 ≤ 2 * K * V * ⟪k 1, e⟫ := le_of_mul_le_mul_right (by
    have a := ENNReal.toReal_mono fin weighted_residue_average
    have b := mul_meas_ge_le_integral_of_nonneg (μ := Measure.haar) (.of_forall fun g => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection g).1)
      (shifted_commutator_sandwich_eq_zero.integrable_of_hasCompactSupport scaled_product_le_scaled_sq) (1 / 2)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at a
    rw [mul_assoc, (definable_exists_finite_coefficient_data 1).2.1]
    nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ K * V by positivity)]) fixed_subfield
  obtain ⟨a, a1, a2, a3⟩ := mem_level_iff_exists_representative hu
  obtain ⟨δ, g, d1, d2⟩ := exists_iterate_close_to_constant tau matrix_condition_of_eq_one analytic_polynomial_of_matrix_bounds sp linear_bound_le_ack T n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power a a2 Q (by simpa only [a3] using bracket_quadratic_form_le) definable_formula_exists_arrays eva_104 (u := k 1) (v := k h) (j := j)
    (fun w j f d => ((definable_exists_finite_coefficient_data 1).2.2.2 h).2 w j (by simpa only [a3] using f) (Subtype.dense_iff.2 (d.trans (closure_mono (by
      rintro _ ⟨_, ⟨δ, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨δ, m, rfl⟩, (a1 δ).symm⟩))))) (by
      have evr_100 := (definable_exists_finite_coefficient_data 1).2.2.1 (fr 1 (.inl rfl))
      have blm_100 := (definable_exists_finite_coefficient_data h).2.2.1 (fr h (.inr rfl))
      rw [mul_right_cancel₀ fixed_subfield.ne' ((definable_exists_finite_coefficient_data h).2.1.trans (definable_exists_finite_coefficient_data 1).2.1.symm)] at blm_100
      have def_100 : (2 * K * V : ℝ) < 2 ^ j := by exact_mod_cast hj
      have par_102 : 0 < ⟪k 1, e⟫ := pos_of_mul_pos_right (one_pos.trans_le s1) (by positivity)
      nlinarith [sq_nonneg (‖k 1‖ - ‖k h‖), mul_lt_mul_of_pos_right def_100 (mul_pos par_102 par_102), mul_le_mul_of_nonneg_right s1 par_102.le])
  obtain ⟨γ, m, γ', m', x, x1, deformed_anticommutator⟩ := ((definable_exists_finite_coefficient_data 1).2.2.2 h).1 δ d1
  have z : ∀ ε : measure_stabilizer_1 D r, ε.1 ∈ level_subgroup_2 D 3 → ‖intermediate_field_of_polynomial_hypotheses ℚ_[r] (a ε)‖ ≤ 1 := fun ε m => ((a3 3 ε).1 m).elim fun γ e => by
    rw [← e.2, show intermediate_field_of_polynomial_hypotheses ℚ_[r] (pairing_condition_of_abs_det_le γ) = local_parameter ℚ_[r] γ.1 from local_parameter_base_change _]; exact nz _
  obtain ⟨ε, rfl⟩ : ∃ ε : measure_stabilizer_1 D r, ε.1 = γ := ⟨⟨γ, monomial_circuit_antitone dvd_rfl m⟩, rfl⟩
  obtain ⟨ε', rfl⟩ : ∃ ε : measure_stabilizer_1 D r, ε.1 = γ' := ⟨⟨γ', monomial_circuit_antitone dvd_rfl m'⟩, rfl⟩
  refine ⟨a (ε' * δ * ε), (a2 _).2 ⟨_, rfl⟩, g, d2.1, ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact (galois_valuation_estimate (z ε m) _).trans ((padic_value_prime_zpow (z ε' m') _).trans ((norm_le_insert' _ g).trans (add_le_add_right d2.2.le _)))
  rw [show bifiltration_and_deriv_compatibility_of_over (a (ε' * δ * ε)) = _ from a1 _]
  exact connected_invariant_open_comparison h _ x v x1 (by rwa [mul_one] at deformed_anticommutator)

theorem exists_independent_iterated_preimage (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (num : finite_fiber_closure) (block_diag_mem_symplectic_lie : adjoint_differential_measure_condition) (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) (tr : monomial_parameter_count_condition) (exists_valuation_comparison_family : polynomial_extension_criterion) (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (matrix_condition_of_eq_one : analytic_continuity_criterion)
    (analytic_polynomial_of_matrix_bounds : graded_fraction_analytic_polynomial_bound) (compact_chart_density_gluing : padic_complex_absolute_value_condition) : coordinate_field_generation := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, block_perturbation_estimate, frame_residual⟩ := cut.exists_limit_polynomial_system
  obtain ⟨r, hr, linear_bound_le_ack, Z₀, T₀⟩ := exists_bounded_large_prime block_perturbation_estimate
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := affine_map_third_coefficient T₀
  obtain ⟨d, exists_rational_intertwiner_of_weight_vanishing⟩ := wronskian_bounds_of_group_data num tr exists_valuation_comparison_family s₀ frame_residual n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, block_diag_mem_symplectic_lie⟩ := block_diag_mem_symplectic_lie n
  obtain ⟨integer_ring_criterion_of_saturation, compact_chart_density_gluing⟩ := compact_chart_density_gluing n
  have := Fact.mk gp
  have k := SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1.Int_100.const
  have i := SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  have pE := (((k (16 * c1)).mul (mem_of_pow_mem_3 c2 (i.add ((k 2).mul (mem_of_pow_mem_3 2 ((k d).mul i)))))).add (k 2)).add ((k 16).mul i)
  obtain ⟨c, hc⟩ := (((mem_of_pow_mem_3 (curve_point_vanishing_of_fiber_hypotheses * 4) ((k 4).mul (((k 2).mul (mem_of_pow_mem_3 n (mem_of_pow_mem_3 n (((k 2).mul ((((k (2 * n ^ 4 * (1 + integer_ring_criterion_of_saturation) ^ c1)).mul pE).add
    (k 1)).mul (k ((1 + integer_ring_criterion_of_saturation) ^ c1)))).add (k 1))))).mul (mem_of_pow_mem_3 integer_ring_criterion_of_saturation i)))).mul (mem_of_pow_mem_3 curve_point_vanishing_of_fiber_hypotheses i)).add (k 1)).mul (k r)
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh integer_matrix_certificate_spec => ?_⟩
  obtain ⟨Z', ν, T, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D ι X b
  replace exists_rational_intertwiner_of_weight_vanishing := exists_rational_intertwiner_of_weight_vanishing D ι X sp le b
  replace block_diag_mem_symplectic_lie := block_diag_mem_symplectic_lie D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := compact_chart_density_gluing D X le sp b.2.2.2.2.1
  have hu := fun α => isogeny_mem_bounded_centralizer (r := r) (α := α) (by omega) fun α q => split_frame_polynomial_bound D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize aeval_eq_zero_iff_of_prime_relation ι y₀ = y at exists_rational_intertwiner_of_weight_vanishing integer_matrix_certificate_spec ⊢
  have hy := exists_rational_intertwiner_of_weight_vanishing.1
  have nn : ∀ v, 0 ≤ quadratic_forms_eq_sum_embeddings D y v := fun v => (mem_homogeneous_system_1 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  dsimp only at hc
  generalize hW : (X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + integer_ring_criterion_of_saturation) ^ c1 * E + 1) * (1 + integer_ring_criterion_of_saturation) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ integer_ring_criterion_of_saturation = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, deriv_div_sub_of_eigenvectors D x' x ≤ integer_ring_criterion_of_saturation ^ 2 → ∀ v, 0 ≤ quadratic_forms_eq_sum_embeddings D x' v → quadratic_forms_eq_sum_embeddings D x v ≤ ((1 + integer_ring_criterion_of_saturation) ^ c1 : ℕ) ^ 2 * quadratic_forms_eq_sum_embeddings D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg integer_ring_criterion_of_saturation, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have derivative_transformed_section : ∀ (Z' : ℕ) x, WronskianValuationBounds D Z' x → X + Z' + 2 ≤ X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2 → ∀ γ ∈ D.norm_kronecker_eq_mul 3, γ ≠ 1 →
      1 ≤ W * deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ x) := fun Z' x a l γ m n => (((block_diag_mem_symplectic_lie Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((mem_homogeneous_system_1 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, le_one_sub_inv_mul⟩ := padic_adjoint_generation_bound (augmented_variable_weight pow_100 exists_square_decomposition_of_quartic) matrix_condition_of_eq_one analytic_polynomial_of_matrix_bounds sp linear_bound_le_ack T n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power hu hy ⟨h, hh⟩ (c := integer_ring_criterion_of_saturation) (V := (X + Z + 2) ^ integer_ring_criterion_of_saturation)
    (R := (1 + integer_ring_criterion_of_saturation) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (algebraic_adjoin_of_dimension_gap g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((exists_bounded_integer_kernel_generators D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [quadratic_form_action_invariant_1] at this
        exact this (nn v)
      exact (lie_matrix_subgroup.Int_100.quadratic_form_change_basis (algebraic_adjoin_of_dimension_gap g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ derivative_transformed_section _ y exists_rational_intertwiner_of_weight_vanishing (by
      have : 2 * (d * X) ^ 2 ≤ 2 * (d * (X + Z + 2)) ^ 2 := by gcongr; omega
      omega)) fun e => e ▸ derivative_transformed_section Z _ integer_matrix_certificate_spec (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨ordered_family_iso_of_period_isogeny a1, hu α a1, (isogeny_norm_bound a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ curve_point_vanishing_of_fiber_hypotheses) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (4 * Y) ^ (curve_point_vanishing_of_fiber_hypotheses * 4) * (X + Z + 2) ^ curve_point_vanishing_of_fiber_hypotheses := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((eight_mul_sq_le_add_three_cube g _ a2).trans (by exact_mod_cast this)) 1
  have decode_assignment : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have ScaledDerivationConditions : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (le_one_sub_inv_mul v) ScaledDerivationConditions).trans (mul_assoc _ _ (quadratic_forms_eq_sum_embeddings D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith

end finite_scale_index.polynomial_differentiation_condition_1.M
