import P.ThetaIntegralityCondition_M68704
import P.EqOfCoefficientMapEq_M01032
import P.LatticeProductComparison_M64255
import P.PowerBasisDifferentBound_M82393

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Sym_100.B Module
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR congruent_at_prime)
open int_102 in
theorem completion_limit_of_lie_relations (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) {D D' : IsHypersurfacePresentation} {T : CompatibleLevelSystem D} {T' : CompatibleLevelSystem D'} {σ U α y u y₁ v}
    (pa : Pair T T') (r : CanonicalAnticommutationRelations D D' U α y y₁) (m : T.GaloisLevelCompatibility σ y y u) (m' : T'.GaloisLevelCompatibility σ y₁ y₁ v) : root_coroot_transform_condition u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pa
  obtain ⟨g1, -, lift_compatibility_of_intertwining⟩ := canonical_height_estimate D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ y₁ v m').1
  have mp := (i σ _ _ fun N => block_diagonal_adjoint e (u N) (v N)).2 ⟨y, y, u, y₁, y₁, v, m, m', rfl, rfl, fun _ _ => conjugate_period_lattice_refl⟩
  have c := descends_to_subfield.prefix_permutation_of_compatibility map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds co mp (((lift_compatibility_of_intertwining U α G g).2.2 y y₁).2 r)
  rw [prefix_permutation_iff (P.wf _ _ _ _ mp).2.2.2.1, block_adjoint_base_change] at c
  refine (reduction_intertwines_mul_vec w.c w'.c).2 fun z a => And.right (a := rational_matrix_bound_base u *ᵥ z ∈ variable_degree_and_coeff_le U) ?_
  rw [← mem_transformed_space_iff g, ← block_diagonal_mul_vec_1]
  exact c _ ((mem_transformed_space_iff g).2 ⟨a, rfl⟩)

theorem comparison_of_fixed_algebraics (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) (sp : graded_fraction_analytic_growth_condition) (cont_diff_at_smul_fderiv_apply : valuation_extension_condition_9) (zero_free_polydisc_iff_ring_bifiltration : ClosedProjectiveEmbedding) : ClosedProjectiveEmbedding.theta_prime_valuation_condition := by
  rintro S D g U ρ σ y u τ v ⟨r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, r, polynomial_comparison, diff_integral_of_matrix_bounds⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  obtain ⟨T, t, ex⟩ := cont_diff_at_smul_fderiv_apply g E _ π s
  obtain ⟨w, monodromy_sup, a⟩ := ex σ τ τ v m' c
  obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, commute_or_bounded_common_multiple ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.exists_specialization_preimage (mul_pow_add_sq_le x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ derivation_residue_set U, commute_or_bounded_common_multiple ℝ b (exists_positive_trace_ratio α *ᵥ z) = r z := fun z => linear_map_eq_on_root_span (f := commute_or_bounded_common_multiple ℝ b ∘ₗ (exists_positive_trace_ratio α).mulVecLin) fun x p => by
    rw [polynomial_comparison, ← e x p, rational_common_multiple_cast, map_mul_vec_eq_mul_vec_map_1]; rfl
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := completion_limit_of_lie_relations map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds canonical_height_estimate (α := α) (zero_free_polydisc_iff_ring_bifiltration g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.common_multiple_map_injective (by rw [h.exists_integral_commutator_expansion, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (mul_pow_add_sq_le x p).2 x' p']),
      h.common_multiple_map_injective (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : cartier_operator_of_perfect_field x ∈ derivation_residue_set U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← diff_integral_of_matrix_bounds _ o, h.exists_integral_commutator_expansion, map_mul_vec_eq_mul_vec_map_1, e' _ o, h.complex_of_rooted_direction_system τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m monodromy_sup
  obtain ⟨u', wf, -⟩ := (m0 D (graded_matrix_ring (S.C D)) σ y y u m).1
  refine ⟨d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · refine SiegelGeometry.scaled_corrections_mem_valuation_subring.congruent_at_prime_trans (a N o (A₀ *ᵥ x) A _ (by rw [hA, derivation_mul_vec_eq eA, map_smul, e _ p]) (rational_coordinate_cast _))
      (SiegelGeometry.scaled_corrections_mem_valuation_subring.congruent_intertwiner_mul ?_ (SiegelGeometry.scaled_corrections_mem_valuation_subring.congruent_at_prime_refl _ _))
    obtain rfl : B = commute_or_bounded_common_multiple ℤ b (B₀ *ᵥ x') := integral_matrix_transform_injective (by rw [hB, rational_coordinate_cast, derivation_mul_vec_eq eB, map_smul, e _ p'])
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.cyclotomic_exponents_compatible N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, fixed_pair_count, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end finite_scale_index.fib_100.coordinate_neighborhood
