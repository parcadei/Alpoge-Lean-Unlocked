import P.ExistsIntermediateFieldWithIndepGenera_M29043
import P.EvenHeightInequalities_M73985

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
open Matrix NormedSpace int_102 finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms Module
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings ModularDivisibilityData)
open polynomial_differentiation_condition_1.A
open NumberFieldLinearAlgebra (exists_bounded_integer_kernel_generators mem_fixed_kernel_iff rank_eq_rank_mul_add_kernel_finrank homogeneous_gluing_base_change exists_ring_maps_with_nilpotent_images exp_pair_mem_1 aeval_pair_mem_1)

variable {D₀ : IsHypersurfacePresentation} {m₀ : ℕ} (ρ₀ : Fin D₀.n → transform_compatible m₀ ℚ) (h_loc_16503 a₀ : transform_compatible m₀ ℚ) (z₀ : transform_compatible m₀ ℝ) (y₀ : complex_coordinate_condition D₀.n ℝ) (t₀ : Fin 2 → transform_compatible D₀.n ℚ)
  (e₀ : Fin 2 → transform_compatible m₀ ℚ)
def minpoly_estimate (η : ℝ) : Prop := ∀ D ι X t m ρ ψ a z e q, bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e X q →
  ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e X → ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x,
    (∀ i, polynomial_differentiation_condition_1.LieEndomorphismCompatibility D B (α i) ∧ l i * α i = α i * t i ∧ PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over (α i)) (e i) (e' i)) →
      polynomial_differentiation_condition_1.paired_transform_approximation D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem minpoly_condition_eq_modular_divisibility : polynomial_minpoly_condition = ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀, ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, minpoly_estimate ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ η := rfl
theorem valuation_parameter_estimate (pos : signed_level_modular_matrix_condition) {F : ℕ → ℕ} (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators F) (eta : PolynomialMethods.weighted_residue_bound.differential_measure_bound_by_function F) {R : ℕ} (b : PolynomialMethods.ContainsSpecialLinear_1 R) (sl : PolynomialMethods.weighted_residue_bound.EvenHeightInequalities R D₀) (mem_theta_addition_law_iff : m₀ ≤ R)
    (ay : PolynomialMethods.dependent_automorphy_entries ℝ R y₀) (al : PolynomialMethods.dependent_automorphy_entries ℝ R (fun i => bifiltration_and_deriv_compatibility_of_over (ρ₀ i), bifiltration_and_deriv_compatibility_of_over h_loc_16503, bifiltration_and_deriv_compatibility_of_over a₀, fun i => bifiltration_and_deriv_compatibility_of_over (t₀ i), fun i => bifiltration_and_deriv_compatibility_of_over (e₀ i)))
    (d : ModularDivisibilityData ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀) : 0 < F R ∧ minpoly_estimate ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ (F R : ℝ)⁻¹ := by
  have fixed_subfield : 0 < F R := ((ack_pos 6 _).trans_eq (Function.iterate_succ_apply' (ack 6) 8 R).symm).trans_le (transfer_invariant_valuation_predicate.le R)
  obtain ⟨p, mp, p0, pp, hη⟩ := eta D₀ m₀ ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ R b sl mem_theta_addition_law_iff ay al d
  have constraint_indicator_product : (0 : ℝ) < F R := Nat.cast_pos.2 fixed_subfield
  simp only [← le_inv_mul_iff₀ constraint_indicator_product] at hη
  have eta_pos := inv_pos.2 constraint_indicator_product
  refine ⟨fixed_subfield, ?_⟩
  generalize (F R : ℝ)⁻¹ = η at hη eta_pos
  clear eta transfer_invariant_valuation_predicate b sl ay al
  rintro D ι X t m ρ ψ a z e q eval_eq_zero_of_aeval_eq_zero_of_indep ex r ⟨κ, transcendence_basis_specialization_step, -⟩ B T α l e' x hα ⟨-, -, h, mul_height_le_exp_of_log_height, norm_lt_one_of_trace_bounds⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => paired_structures_commute (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (transcendence_basis_specialization_step b).1
  have on : ∀ x, Commute (bifiltration_and_deriv_compatibility_of_over a₀) x → ∃ y, (x, y) ∈ GradedFractionGenerators κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (GradedFractionGenerators κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, base_change_mem_invariant_space κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (mem_adjoin_of_commute q₀ k₀ d.congruent_up_to_unit_transfer c.symm)
    exact ⟨_, u⟩
  have option_equiv_left_rename_some : ∀ c ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a₀}, ∃ c' ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, (c, c') ∈ GradedFractionGenerators κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (NumberFieldLinearAlgebra.base_change_mem_adjoin ((transcendence_basis_specialization_step ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), aeval_pair_mem_1 (base_change_mem_invariant_space κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (bifiltration_and_deriv_compatibility_of_over (e₀ i), bifiltration_and_deriv_compatibility_of_over (e i)) ∈ GradedFractionGenerators κ := fun i => by
    obtain ⟨w, u⟩ := on _ (complex_linear_part_basis q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := exists_rational_linear_projection u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (transcendence_basis_specialization_step b).2.2.2.1 i this ▸ base_change_mem_invariant_space κ b
  have h_mem_1257 : ∀ u, (optional_sum_weight ρ₀ u, optional_sum_weight ρ (exists_positive_trace_ratio ι *ᵥ u)) ∈ GradedFractionGenerators κ := fun u => by
    rw [show optional_sum_weight ρ (exists_positive_trace_ratio ι *ᵥ u) = _ from NumberFieldLinearAlgebra.eval_mul_vec_eq_sum_columns ρ (exists_positive_trace_ratio ι) u, optional_sum_weight, prod_mk_sum]
    exact sum_mem fun j _ => (GradedFractionGenerators κ).smul_mem (x := (_, _)) (by
      have := base_change_mem_invariant_space κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(transcendence_basis_specialization_step _).2.2.1 j rfl, extend_sum_smul] at this) _
  obtain ⟨p', h_loc_17328, gp⟩ := option_equiv_left_rename_some p mp
  have h_loc_7498 : p' * p' = p' := sub_eq_zero.1 (eq_zero_of_vertical_mem (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, measure_normalization_constant, hY, P0⟩ : ∃ ε Y, lie_coordinate_transform D ε ∧ Y ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a} ∧ (∀ u, optional_sum_weight ρ (ε *ᵥ u) = Y * optional_sum_weight ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := exists_hypersurface_presentation D
    obtain ⟨-, -, -, ht⟩ := NumberFieldLinearAlgebra.hat (R := ℝ) q₁
    choose Y measure_normalization_constant hY using fun j => ht (ε j) (E.ArithmeticCoordinates_2.chain_matrix_conditions_iff_descends.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := NumberFieldLinearAlgebra.exists_bounded_integral_polynomial q₁ r.pair.2.2 r.congruent_up_to_unit_transfer r.cut.1.1
    obtain rfl : p' = 0 := NumberFieldLinearAlgebra.polynomial_estimate_of_height_data hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (NumberFieldLinearAlgebra.mem_adjoin_of_mem_adjoin_square (measure_normalization_constant j)) (hY j), zero_mul]
    refine p0 (dependent_pair_germ_bound fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := exists_rational_linear_projection gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ exists_bounded_conjugate_fields q₀.cm.2.2.2.1 (NumberFieldLinearAlgebra.map_mem_adjoin_of_mem_base_change φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := exists_etale_factorization_1 eval_eq_zero_of_aeval_eq_zero_of_indep pm
  have ad_commutes_with_local_operators := mul_mem h_loc_17328 measure_normalization_constant
  let 𝓡 := ConvexEquivariantParametrization κ (p' * Y) fun w u => (commute_of_mem_adjoin (gc u).2.symm ad_commutes_with_local_operators).symm
  have le : ∀ {w}, w ∈ GradedFractionGenerators κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← commute_of_mem_adjoin (commute_of_mem_adjoin rfl h_loc_17328).symm measure_normalization_constant, ← mul_assoc, h_loc_7498]⟩
  have r2 : ∀ x, (optional_sum_weight ρ₀ (s *ᵥ x), optional_sum_weight ρ x) ∈ 𝓡 := fun x => ⟨_, h_mem_1257 _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.zero_free_polydisc_iff_ring_bifiltration]⟩
  have all := algebraic_independent_of_adjoin_eq_top (D := D) (P := fun g => ∃ g₀ ∈ BoundedCentralizerWitness D₀, ∃ A₀ A, Lift ρ₀ h_loc_16503 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * exists_positive_trace_ratio ι)) = 1 - s * (ε * exists_positive_trace_ratio ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, one_mem_bounded_centralizer, 1, 1, lift_one_1, lift_one_1, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, le_one_sub_inv_mul⟩ => ⟨_, bounded_centralizer_mul_mem (exp_ad_mem_centralizer _) m₀, _, _, lift_mul_1 (lift_exp_ad q₀ (s *ᵥ x)) u₀, lift_mul_1 (lift_exp_ad q₁ x) u,
      mul_mem (exp_pair_mem_1 (S := exists_ring_maps_with_nilpotent_images s) (intertwine_ad_mul_vec pm S x)) (show (g₀, g) ∈ exists_ring_maps_with_nilpotent_images s from a1), by
      have := exp_pair_mem_1 (S := exists_ring_maps_with_nilpotent_images (1 - s * (ε * exists_positive_trace_ratio ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, adjoint_intertwining_1 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (exp_pair_mem_1 (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem le_one_sub_inv_mul (exp_pair_mem_1 (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := valuation_growth_sequence_bound q₁ h mul_height_le_exp_of_log_height
  have scaled_observable_preserves_invariant_tensors := fun i => bounded_centralizer_mul_mem (bounded_centralizer_inv mul_height_le_exp_of_log_height) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 le_one_sub_inv_mul using fun i => all _ (scaled_observable_preserves_invariant_tensors i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : IsHypersurfacePresentation} {ω} {t : transform_compatible D.n ℚ}, ind_102 D ω → (∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) → bifiltration_and_deriv_compatibility_of_over t * ω = ω * bifiltration_and_deriv_compatibility_of_over t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {bifiltration_and_deriv_compatibility_of_over _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm rational_matrix_to_real_1) (mem_span_of_matrix_system c) _ rfl
    rw [hypersurface_bound_of_jacobian S.zero_free_polydisc_iff_ring_bifiltration S.matrix_transform_bound_mono_1 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((matrix_transform_mul_1 (t i) ι).symm.trans ((congrArg exists_positive_trace_ratio (ex i).1).trans (matrix_transform_mul_1 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (exists_column_submatrix_factorization (scaled_observable_preserves_invariant_tensors i)).1 (exists_column_submatrix_factorization (m₀ i)).2]
    refine specialization_of_eventually_local pm S d.cut.exists_limit_polynomial_system.2.2.2 r.cut.2.1 eta_pos.le (fun v => ?_) v
    rw [← quadratic_pairing_invariant mul_height_le_exp_of_log_height, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show bifiltration_and_deriv_compatibility_of_over (l i) * bifiltration_and_deriv_compatibility_of_over (α i) = bifiltration_and_deriv_compatibility_of_over (α i) * bifiltration_and_deriv_compatibility_of_over (t i) from
      (map_mul rational_matrix_to_real_1 _ _).symm.trans ((congrArg rational_matrix_to_real_1 (hα i).2.1).trans (map_mul rational_matrix_to_real_1 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (finite_family_of_mem_centralizer mul_height_le_exp_of_log_height).1.1]
    simpa only [← mul_assoc, (exists_column_submatrix_factorization mul_height_le_exp_of_log_height).1, one_mul, mul_assoc _ (bifiltration_and_deriv_compatibility_of_over (α i)), (exists_column_submatrix_factorization (hα i).1.2.1).1, mul_one] using norm_lt_one_of_trace_bounds i v⟩
  clear hη norm_lt_one_of_trace_bounds all ex eval_eq_zero_of_aeval_eq_zero_of_indep transcendence_basis_specialization_step
  have block_matrix_complexity_bound := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (complex_linear_part_basis q₀ i)).mul_left (exists_analytic_local_left_inverse q₀ (m₀ i) (u₀ i)).2.1).symm
  have coordinate_matrix_linear_map_2 := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (le_one_sub_inv_mul i)
  have scaled_pairing_coeff_square_bound : ∀ i, A i * bifiltration_and_deriv_compatibility_of_over (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * bifiltration_and_deriv_compatibility_of_over (e' i) := fun i => by
    obtain ⟨C, theta_coefficient_1, c⟩ := (hα i).2.2
    have v := lift_mul_1 (exists_analytic_local_left_inverse q₁ (scaled_observable_preserves_invariant_tensors i) (u i)) (lift_mul_1 (exists_analytic_local_left_inverse q₁ mul_height_le_exp_of_log_height uH) theta_coefficient_1)
    rw [(exists_column_submatrix_factorization (scaled_observable_preserves_invariant_tensors i)).2] at v
    have := commute_of_mem_adjoin (complex_linear_part_basis q₁ i) (mem_adjoin_of_commutes r.congruent_up_to_unit_transfer v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (lift_inverse q₁ theta_coefficient_1).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (lift_inverse q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := exists_commuting_bezout_relation (Q := bifiltration_and_deriv_compatibility_of_over h_loc_16503 * coordinate_exponent_2 ρ₀ z₀ y₀) (a := bifiltration_and_deriv_compatibility_of_over a₀) k₀ (by
      rw [← mul_assoc, transpose_mul_eq_neg_mul q₀, neg_mul, mul_assoc, (commute_coordinate_exponent q₀ (.refl _) (commute_of_representation q₀ y₀).symm).eq, mul_assoc])
    ((exists_bounded_conjugate_fields q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map rational_matrix_to_real_1) (block_matrix_complexity_bound 1) ((block_matrix_complexity_bound 0).mul_right (commute_of_mem_adjoin rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← commute_of_mem_adjoin (block_matrix_complexity_bound 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, conjugate_idempotent q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := selector_eq_iff_eventually_eq (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (coordinate_matrix_linear_map_2 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (coordinate_matrix_linear_map_2 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * bifiltration_and_deriv_compatibility_of_over (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have h_loc_12339 := lift_inverse q₁ uH
  clear coordinate_matrix_linear_map_2 block_matrix_complexity_bound rk a1 a2 a3 le_one_sub_inv_mul u₀ m₀ ge h_mem_1257 hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm scaled_observable_preserves_invariant_tensors
  rw [rank_eq_rank_mul_add_kernel_finrank (e' 1) (e' 0)]
  refine Nat.add_le_add_left (exists_intermediate_field_with_indep_generators r ad_commutes_with_local_operators P0 (gc g₃).2 uH.2.1 h_loc_12339.1 (fun b valuation_det_le_of_span => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (transform_compatible m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (bifiltration_and_deriv_compatibility_of_over a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, commute_of_mem_adjoin w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := mem_adjoin_of_commute q₁ r.pair.2.2 r.congruent_up_to_unit_transfer valuation_det_le_of_span.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, com_124, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, commute_of_representation q₁ _, ((one_mul _).trans (weighted_sum_single j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := option_equiv_left_rename_some c₀ m₀
    have := selector_eq_iff_eventually_eq (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have coordinate_field_const := commute_of_mem_adjoin (commute_of_mem_adjoin rfl ad_commutes_with_local_operators).symm com_124
    refine ⟨c * c', Subalgebra.mul_mem _ com_124 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', commute_of_mem_adjoin (gc g₃).2.symm com_124, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, coordinate_field_const, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (mem_fixed_kernel_iff (rational_matrix_to_real_injective ((map_mul rational_matrix_to_real_1 _ _).trans ((IsUnit.of_mul_eq_one _ h_loc_12339.1).mul_left_cancel (by
    rw [← mul_assoc, ← rational_transform_eq, ← scaled_pairing_coeff_square_bound, mul_assoc, ← scaled_pairing_coeff_square_bound, ← mul_assoc, conjugate_idempotent q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * bifiltration_and_deriv_compatibility_of_over (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field v = H⁻¹ *ᵥ cartier_operator_of_perfect_field (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, scaled_pairing_coeff_square_bound, ← mulVec_mulVec, ← lifted_matrix_mul_vec]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show cartier_operator_of_perfect_field (0 : complex_coordinate_condition m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
