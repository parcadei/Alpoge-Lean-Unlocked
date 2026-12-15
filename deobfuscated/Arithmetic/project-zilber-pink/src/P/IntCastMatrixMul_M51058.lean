import P.ExistsUniformTraceBound_M52879

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open RationalBoxApproximation (projection_inverse_identities)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 up to_real_of_int)
open finite_scale_index.polynomial_differentiation_condition_1.T (clear complexify_matrix_rat_smul_1 complexify_matrix_eq)
variable {g : ℕ} {σ σ' : WittCoordinateLift g}

open scoped MatrixOrder in
theorem trace_ratio_eq {ι : Type} [Fintype ι] [DecidableEq ι] {Q N : Matrix ι ι ℝ} (h : Q.PosDef) (n : N.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ N *ᵥ v ≤ (Q⁻¹ * N).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, trace_mul_comm, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := coordinate_sq_le_inv_diag h.posSemidef v (Q⁻¹ *ᵥ A i)
  rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, sq, dotProduct_comm v, mul_comm (_ ⬝ᵥ Q *ᵥ v),
    dotProduct_comm _ (A i)] at this
  exact this
theorem int_cast_matrix_mul {ι d : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ) (S : Matrix ι d ℤ) :
    (F * S).map (Int.cast : ℤ → ℂ) = not_mem_of_residue_relations F * S.map (Int.cast : ℤ → ℂ) := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem exists_bounded_period_matrix (h : σ ∈ exi_130 g) (h' : σ' ∈ exi_130 g) {N : ℕ} {φ : upper_half_plane_relation g ℚ} (i : level_period_relation N σ σ' φ) : ∃ (Λ : WittCoordinateLift g) (F : upper_half_plane_relation g ℤ) (q : ℕ),
    derivation_to_triples σ' * com_124 φ = Λ * derivation_to_triples σ ∧ 0 < q ∧ q ≤ N ∧ Λ.det ≠ 0 ∧ (∀ S, zero_free_polydisc_iff_ring_bifiltration σ' (F * S) = q ^ g * Λ.det * zero_free_polydisc_iff_ring_bifiltration σ S) ∧ ∀ s,
      |(real_matrix_of_int F *ᵥ s) ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system σ') *ᵥ (real_matrix_of_int F *ᵥ s)| ≤ N ^ 3 * |s ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system σ) *ᵥ s| := by
  obtain ⟨base_change_morphism, ⟨q, q0, bracket_quadratic_form_le, hq⟩, transformed_chart_value, c⟩ := i
  obtain ⟨F, hF : exists_derivation_over_algebraic_extension F = _⟩ := clear hq
  have r1 : exists_nonzero_twisted_power_sum (toR φ) = com_124 φ := Matrix.ext fun i j => ofReal_ratCast _
  have e := factor_of_mul_period_eq_zero (τ := σ) (Y := derivation_to_triples σ' * com_124 φ) (by
    have := congrArg (fun M => derivation_to_triples σ' * exists_nonzero_twisted_power_sum M * stacked_period_matrix σ) c
    simp only [map_mul, r1, ← Matrix.mul_assoc (derivation_to_triples σ'), (isolate_weight_component h').2.2.1, Matrix.mul_assoc _ (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system σ)), (isolate_weight_component h).2.1, Matrix.smul_mul,
      Matrix.mul_smul] at this
    refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination (norm := module) this)
  refine ⟨_, F, q, e, q0, bracket_quadratic_form_le, left_ne_zero_of_mul (b := (derivation_to_triples σ * (com_124 φ⁻¹ * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) :) :).det) ?_, fun S => ?_,
    fun s => ?_⟩
  · rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (com_124 φ), ← T.of_real_matrix_mul_1, mul_nonsing_inv _ base_change_morphism.isUnit,
      ← SiegelGeometry.finite_place_chordal_distance_properties.T.extension_map_one, complexify_matrix_eq, map_one, Matrix.one_mul, derivation_to_triples, fromCols_mul_fromRows]
    simp
  · generalize (derivation_to_triples σ' * com_124 φ).toCols₁ = Λ at e
    rw [zero_free_polydisc_iff_ring_bifiltration, zero_free_polydisc_iff_ring_bifiltration, int_cast_matrix_mul, ← complexify_matrix_eq, hF, complexify_matrix_rat_smul_1,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, det_smul, det_mul, Fintype.card_fin, Rat.cast_natCast,
      mul_assoc]
  obtain ⟨-, ist_101, ite_101, -⟩ := (coefficient_norm_estimate g).1 σ h
  obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 σ' h'
  have k : ∀ σ ∈ exi_130 g, ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system σ) *ᵥ s| = s ⬝ᵥ SiegelGeometry.finite_type_of_open_fiber_point σ *ᵥ s := fun σ h s => by
    rw [← abs_neg, ← dotProduct_neg, ← neg_mulVec]
    exact abs_of_nonneg (((coefficient_norm_estimate g).1 σ h).2.2.1.posSemidef.dotProduct_mulVec_nonneg s)
  have c2 : (toR φ)ᴴ * SiegelGeometry.finite_type_of_open_fiber_point σ' * toR φ = SiegelGeometry.finite_type_of_open_fiber_point σ * -toR (J (Fin g) ℚ * φᵀ * J (Fin g) ℚ * φ) := by
    have := congrArg transpose c
    rw [transpose_mul, transpose_mul] at this
    rw [SiegelGeometry.finite_type_of_open_fiber_point, SiegelGeometry.finite_type_of_open_fiber_point, ← eq_neg_of_add_eq_zero_left ist_101, ← eq_neg_of_add_eq_zero_left derivation_coordinate_eq_sum, conjTranspose_eq_transpose_of_trivial,
      SiegelGeometry.finite_place_chordal_distance_properties.T.to_real_mul, SiegelGeometry.finite_place_chordal_distance_properties.T.to_real_mul, SiegelGeometry.finite_place_chordal_distance_properties.T.to_real_mul, SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_form_to_real, show toR φᵀ = (toR φ)ᵀ from rfl]
    linear_combination (norm := noncomm_ring) ((complex_of_rooted_direction_system σ)ᵀ * J_squared (Fin g) ℝ * (toR φ)ᵀ - this) * J (Fin g) ℝ * toR φ
  have := trace_ratio_eq ite_101 (deriv_eq_sub_base_value.posSemidef.conjTranspose_mul_mul_same (toR φ)) s
  nth_rw 2 [c2] at this
  rw [nonsing_inv_mul_cancel_left _ _ ite_101.det_pos.ne'.isUnit, trace_neg, SiegelGeometry.finite_place_chordal_distance_properties.T.trace_to_real_1, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose] at this
  rw [k _ h, k _ h', ← to_real_of_int, hF, SiegelGeometry.finite_place_chordal_distance_properties.T.to_real_rat_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Rat.cast_natCast, pow_three, mul_assoc, mul_assoc]
  have s0 : 0 ≤ s ⬝ᵥ SiegelGeometry.finite_type_of_open_fiber_point σ *ᵥ s := k _ h s ▸ abs_nonneg _
  have s1 : 0 ≤ (toR φ *ᵥ s) ⬝ᵥ SiegelGeometry.finite_type_of_open_fiber_point σ' *ᵥ toR φ *ᵥ s := k _ h' _ ▸ abs_nonneg _
  gcongr
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast transformed_chart_value) s0)

theorem differential_integral_of_submodule_bounds : is_adjoint_weight_basis.differential_integrality_bound_1 := fun derivative_transformed_section commuting_span_involution_bound scaled_matrix_product_expansion is g => by
  obtain ⟨M₀, m0, scaled_matrix_product_expansion⟩ := scaled_matrix_product_expansion g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, scaled_matrix_product_expansion⟩ := scaled_matrix_product_expansion M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, commuting_span_involution_bound⟩ := commuting_span_involution_bound n g q
  obtain ⟨h_loc_8047, derivative_transformed_section⟩ := derivative_transformed_section n
  obtain ⟨K, e1, e2, spe_100⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_loc_8047 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * h_loc_8047, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_arg_12912 γ φ y n1 s1 shifted_commutator_sandwich_eq_zero hB h h' a f f' s i eventually_eq_of_equal_invariants h_ne_zero_2 evaluate_at => ?_⟩
  have hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := ⟨s.1.1, f⟩
  have hy' : arithmeticAction_1 γ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l') := ⟨(wronskian_bounds_action a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((commuting_span_involution_bound D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := U s
  obtain ⟨P, hP⟩ := (derivative_transformed_section D B n1 s1 shifted_commutator_sandwich_eq_zero 3 B y s.1).1
  obtain ⟨Λ, F, q₀, ist_101, q0, bracket_quadratic_form_le, h_loc_11639, ite_101, ite_102⟩ := exists_bounded_period_matrix (exists_combined_theta_data h hy) (exists_combined_theta_data h' hy') i
  have H := scaled_matrix_product_expansion _ (exists_combined_theta_data h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(mem_subfield_of_algebraic_sequence A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int ((mem_subfield_of_algebraic_sequence A' m').2.2 A m)).trans (real_matrix_of_int_mul_3 _ _))) _ u1).eq,
      by exact_mod_cast (mem_subfield_of_algebraic_sequence A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (exists_combined_theta_data h hy) _ (exists_combined_theta_data h' hy') φ B _ Λ (by positivity) i ist_101 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_loc_14697, ht'⟩ := evaluate_at ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have deformed_anticommutator : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have cubic_parameter_bound : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have delta_le_initial_mul_pow_two : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact pow_le_restrict_scalars deformed_anticommutator l
  obtain ⟨I, hI⟩ := exists_nonvanishing_inverse_minor (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, exists_integral_regular_representation D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (projection_gram_det_ne_zero_and hB hy.1).1
    rw [Matrix.mul_assoc, ← matrix_mul_cancel_of_mul_eq_one (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, det_mul_eq_dot_product] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [exists_integral_regular_representation, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (siegel_geometry_of_analytic_data (exists_combined_theta_data h hy) δ hδ (I j)).1.trans (cubic_parameter_bound _)
  have w := fun j => (hP (I' j)).trans ((cubic_parameter_bound _).trans (delta_le_initial_mul_pow_two _ spe_100))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (delta_le_initial_mul_pow_two _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (cast_mul_vec γ.1 (P.1ᵀ (I' j)))).trans (quadratic_form_action_invariant_2 a y _)).trans_le (w j)⟩)
  have le_one_sub_inv_mul := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (ite_102 _).trans ((mul_le_pow_add_of_le_pow deformed_anticommutator (pow_le_pow_left₀ constantZero_1 (by linarith) 3) (v j) (abs_nonneg _)).trans (delta_le_initial_mul_pow_two _ e2)) using 3 <;>
      simp only [real_matrix_of_int, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have iterate_two_pow_le_ack : exists_integral_regular_representation D B₀ (arithmeticAction_1 γ y) (γ.1 * P.1.submatrix id I') * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y = exists_integral_regular_representation D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := exists_frame_change_det_automorphy hB a hy.1
    rw [exists_integral_regular_representation, exists_integral_regular_representation, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, int_cast_matrix_mul,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (scaled_mul_mem_filtration D.L ℂ),
      Matrix.mul_assoc _ _ (not_mem_of_residue_relations γ.1), show (not_mem_of_residue_relations γ.1)ᵀ * scaled_mul_mem_filtration D.L ℂ * not_mem_of_residue_relations γ.1 = _ from transpose_mul_form_mul_eq_1 (algebraic_adjoin_of_dimension_gap a)]
  have automorphy_factor_pow_ne_zero_and_continuous := local_automorphy_factor_ne_zero hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, ite_101] at a1 a2 a3 le_one_sub_inv_mul
  rw [← iterate_two_pow_le_ack] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := deformed_anticommutator.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (nat_cast_le_pow_self deformed_anticommutator k).trans (pow_le_restrict_scalars deformed_anticommutator l)
  have m₁ : ∀ {z}, BoundedAlgebraicInteger ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → BoundedAlgebraicInteger (((B + 2) ^ L) ^ 1) z := fun z => W.IntegralLinearIndependence.mono z
    ((up deformed_anticommutator (by positivity) (by push_cast; rfl) c₁).trans ((pow_le_restrict_scalars deformed_anticommutator f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => ten_101 t (d b (by omega)) (W.IntegralLinearIndependence.mono (hs i) ((up deformed_anticommutator (by positivity) ((add_le_add ((up deformed_anticommutator (by positivity)
    (by push_cast; exact cubic_parameter_bound _) c₂).trans (pow_le_restrict_scalars deformed_anticommutator (Nat.le_succ _))) (x1 _)).trans (ana_101 deformed_anticommutator _)) c₃).trans ((pow_le_restrict_scalars deformed_anticommutator f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ automorphy_factor_pow_ne_zero_and_continuous) (mul_ne_zero eventually_eq_of_equal_invariants (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * exists_integral_regular_representation D B₀ (arithmeticAction_1 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * zero_free_polydisc_iff_ring_bifiltration (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_loc_14697, left_ne_zero_of_mul hI', hI, h_loc_11639, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert height_linear_forms_le t (mul_comp_group_hom t (mul_comp_group_hom t (mul_comp_group_hom t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (ten_101 t (d b (by omega)) (ten_101 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 bracket_quadratic_form_le).trans ((x1 0).trans (pow_le_restrict_scalars deformed_anticommutator (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, valuation_bound_weighted_family, Int.cast_natCast]
    ring
  · convert height_linear_forms_le t (mul_comp_group_hom t (mul_comp_group_hom t (m₁ a1) (m₁ le_one_sub_inv_mul)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, valuation_bound_weighted_family, Pi.smul_apply, smul_eq_mul]
    ring

end finite_scale_index.polynomial_differentiation_condition_1.R
