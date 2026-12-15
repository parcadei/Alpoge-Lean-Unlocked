import P.ExistsRationalIntertwinerOfWeightVanis_M91064
import P.ExistsResidueSpecialization_M95536

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
open Matrix SiegelGeometry int_102
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over BoundedCentralizerWitness ThetaLevelHypotheses Pair rational_matrix_bound_2)
open polynomial_differentiation_condition_1 (eval_ratio_field_descent auxiliary_matrix_minor quadratic_forms_eq_sum_embeddings LieEndomorphismCompatibility IterateGrowthBounds commute_or_bounded_common_multiple level_period_relation FilteredValuationUnit pairing_condition_of_abs_det_le)
variable {m g g' X Y B : ℕ} {D : IsHypersurfacePresentation} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a e' e₂ : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {x x' y : complex_coordinate_condition D.n ℝ} {q : ℚ} {i : Fin 2} {l l' : transform_compatible D.n ℚ} {S T : Matrix (power_series_order_ideal g) (Fin m ⊕ power_series_order_ideal g') ℚ}
  {S' T' : Matrix (Fin m ⊕ power_series_order_ideal g') (power_series_order_ideal g) ℚ} {σ : WittCoordinateLift g'} {h k : transform_compatible D.n ℝ}
variable (R : LieRepresentationData ρ ψ a z y t e X q) (V : Ari_100 ρ ψ a e' z e y q i l) (F : ControlledFiberMap ψ e' S S') (hσ : σ ∈ exi_130 g')
include R
theorem matrix_intertwines_actions {A : transform_compatible m ℝ} (u : A * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * A) (v : ∀ x, A * optional_sum_weight ρ x = optional_sum_weight ρ (k *ᵥ x) * A) (w : PeriodUniformization ρ ψ a h (e i) e')
    (w' : PeriodUniformization ρ ψ a (k * h) (e i) e₂) : bifiltration_and_deriv_compatibility_of_over e₂ * A = A * bifiltration_and_deriv_compatibility_of_over e' := by
  have p := R.pair.1
  obtain ⟨A₁, a1, evr_100⟩ := w
  obtain ⟨A₂, a2, blm_100⟩ := w'
  have ite_101 := (lift_inverse p a2).2.1
  obtain ⟨c, hc⟩ : ∃ c, A₂ * c = A * A₁ := ⟨A₂⁻¹ * (A * A₁), by rw [← mul_assoc, ite_101, one_mul]⟩
  have U := IsUnit.of_mul_eq_one _ ite_101
  have := commute_of_mem_adjoin ((over_mul _ _).symm.trans ((congrArg bifiltration_and_deriv_compatibility_of_over (p.inv i).2.2.2.2.2.1.symm).trans (over_mul _ _))) (mem_adjoin_of_commutes (A := c) R.congruent_up_to_unit_transfer
    (U.mul_left_cancel (by rw [← mul_assoc, hc, mul_assoc, a1.2.1, ← mul_assoc, u, ← mul_assoc, a2.2.1, mul_assoc, mul_assoc, hc]))
    fun x => U.mul_left_cancel (by
      rw [← mul_assoc, hc, mul_assoc, a1.2.2, ← mul_assoc, v, ← mul_assoc, a2.2.2, mul_assoc, mul_assoc, hc, mulVec_mulVec]))
  exact (IsUnit.of_mul_eq_one _ (lift_inverse p a1).2.1).mul_right_cancel (by
    rw [mul_assoc, ← hc, ← mul_assoc, blm_100, mul_assoc, this, ← mul_assoc, hc, mul_assoc, mul_assoc, evr_100])
include V F hσ
theorem recursive_weight_bound (V' : Ari_100 ρ ψ a e₂ z e y q i l') (F' : ControlledFiberMap ψ e₂ T T') (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hx' : k *ᵥ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l')) (d : auxiliary_matrix_minor Y T)
    (d' : auxiliary_matrix_minor Y S') (b : auxiliary_matrix_minor Y e') {A : transform_compatible m ℤ} (o : A.det ≠ 0) (s : (ψ⁻¹ * (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A)ᵀ * ψ * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A).trace + (g' + g' : ℕ) ≤ Y)
    (u : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A * a = a * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) (v : ∀ x, bifiltration_and_deriv_compatibility_of_over (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) * optional_sum_weight ρ x = optional_sum_weight ρ (k *ᵥ x) * bifiltration_and_deriv_compatibility_of_over (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A)) (w : PeriodUniformization ρ ψ a h (e i) e')
    (w' : PeriodUniformization ρ ψ a (k * h) (e i) e₂) (hB : (Y + 2) ^ 3 ≤ B) : ∃ φ, level_period_relation B (uniform_points_of_uniform_bounds ρ z S S' σ x) (uniform_points_of_uniform_bounds ρ z T T' σ (k *ᵥ x)) φ := by
  have p := R.pair.1
  have projective_filtration_family : auxiliary_matrix_minor 1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) := singleton_minor_iff_exists_multiplier.2 ⟨1, one_pos, le_rfl, by rw [Nat.cast_one, one_smul]; exact adjoint_conjugate_bracket_coordinates A⟩
  replace o : IsUnit (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A).det := ((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 o)).isUnit
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = A at *
  replace u := (over_mul _ _).symm.trans ((congrArg bifiltration_and_deriv_compatibility_of_over u).trans (over_mul _ _))
  have c : e₂ * A = A * e' := rational_matrix_to_real_injective ((over_mul _ _).trans ((matrix_intertwines_actions R u v w w').trans (over_mul _ _).symm))
  have j : bifiltration_and_deriv_compatibility_of_over A * real_coordinate_matrix_1 ρ z x = real_coordinate_matrix_1 ρ z (k *ᵥ x) * bifiltration_and_deriv_compatibility_of_over A := by
    simp only [real_coordinate_matrix_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, v, commute_of_mem_adjoin u p.cm.2.2.2.2.2.1]
  have eval_tensor_polynomial : matrix_pair_compatibility_1 ψ A (ψ⁻¹ * Aᵀ * ψ) := by rw [matrix_pair_compatibility_1, mul_assoc, mul_nonsing_inv_cancel_left _ _ p.cm.2.1.isUnit]
  have aeval_tower_eq_eval_map := (V.mv x hx).2.2.1
  have tr := weighted_sum_on_count_fibre (zero_free_polydisc_iff_ring_bifiltration R hx.1) (zero_free_polydisc_iff_ring_bifiltration R hx'.1) (intertwine_coordinates j) eval_tensor_polynomial.r ((over_mul _ _).symm.trans (congrArg bifiltration_and_deriv_compatibility_of_over V.id.1)) V.id.2.1.r
    (aeval_tower_eq_eval_map.smul_right _).exp_right
  rw [← over_mul, ← over_mul, scalar_extension_trace, scalar_extension_trace, Rat.cast_le] at tr
  refine ⟨_, exists_bounded_period_matrix R V F hσ V' F' hσ hx hx' d d' (φ := fromBlocks (A * e') 0 0 1) (φ' := fromBlocks A⁻¹ 0 0 1)
    (auxiliary_minor_from_blocks (one_mul Y ▸ auxiliary_minor_mul projective_filtration_family b) map_zeta_ratio_inv_action) (by simp [fromBlocks_multiply, nonsing_inv_mul_cancel_left _ _ o])
    (by simp [fromBlocks_multiply, ← c, ← mul_assoc, V'.id.1]) (by simp [fromBlocks_multiply, mul_assoc, V.id.1]) ?_
    ((eval_tensor_polynomial.mul V.id.2.1).block_diagonal_adjoint matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer) (le_trans ?_ ((add_le_add_left tr _).trans s)) hB⟩
  · rw [show siegel_lattice_integrality (fromBlocks (A * e') 0 0 (1 : upper_half_plane_relation g' ℚ)) = fromBlocks (bifiltration_and_deriv_compatibility_of_over (A * e')) 0 0 1 by simp [fromBlocks_map, bifiltration_and_deriv_compatibility_of_over], over_mul]
    simp [fromBlocks_multiply, mul_assoc, aeval_tower_eq_eval_map.eq, ← mul_assoc (bifiltration_and_deriv_compatibility_of_over A), j]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, trace_block_diagonal, trace_one, Fintype.card_sum, Fintype.card_fin]
    rw [mul_assoc e', trace_mul_comm e', mul_assoc, mul_assoc A, V.id.1, ← mul_assoc]
theorem coefficient_property_of_finite_expansion (d : auxiliary_matrix_minor Y S) (d' : auxiliary_matrix_minor Y S') {A : Set (complex_coordinate_condition D.n ℝ)} (hA : A ⊆ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {d₀ : ℕ} (d0 : 0 < d₀)
    (variable_degree_and_coeff_le : ∀ (N : ℕ) (G : transform_compatible m ℤ), 0 < N → ∀ x ∈ A, ∀ x' ∈ A, ConjugatePeriodLattice (d₀ * N) G 1 → (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero G)ᵀ * ψ * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero G = ψ → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero G * (1 - e') = 1 - e' →
      bifiltration_and_deriv_compatibility_of_over (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero G) * (real_coordinate_matrix_1 ρ z x * bifiltration_and_deriv_compatibility_of_over e') = real_coordinate_matrix_1 ρ z x' * bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero G) → ∃ γ ∈ D.norm_kronecker_eq_mul N, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ ∧ finite_scale_index.arithmeticAction_1 γ '' A = A ∧
        finite_scale_index.arithmeticAction_1 γ x = x' ∧ ∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → bifiltration_and_deriv_compatibility_of_over (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero G) * (real_coordinate_matrix_1 ρ z y * bifiltration_and_deriv_compatibility_of_over e') = real_coordinate_matrix_1 ρ z (finite_scale_index.arithmeticAction_1 γ y) * bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero G)) :
    ∃ d ≤ d₀ * (Y * Y) * (8 * g' + 1), FilteredValuationUnit D l (uniform_points_of_uniform_bounds ρ z S S' σ) D.norm_kronecker_eq_mul A d := by
  obtain ⟨n, n0, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_common_block_denominator d d'
  refine ⟨d₀ * n * (8 * g' + 1), by gcongr, by positivity, fun N is_compatible_lie_extension _ x hx x' hx' δ cg w => ?_⟩
  have G : ControlledFiberMap (bifiltration_and_deriv_compatibility_of_over ψ) (bifiltration_and_deriv_compatibility_of_over e') (siegel_lattice_integrality S) (siegel_lattice_integrality S') := F.map (Rat.castHom ℝ)
  have ok := fun {y} => uniform_point_mem_relation (x := y) R V F hσ
  have ac : ∀ τ ∈ exi_130 g, SiegelGeometry.arithmeticAction_1 δ.1 τ ∈ exi_130 g ∧ siegel_lattice_integrality (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1) * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 τ) * siegel_lattice_integrality (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1) := fun τ h =>
    (show number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over δ.1 = siegel_lattice_integrality (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm) ▸ number_field_prime_condition_16.valuation_estimate_action nondegenerate_matrix_conditions_hold δ h
  have c1 := (ac _ (ok (hA hx)).1).2
  rw [← w] at c1
  choose K hK using cg
  have eK : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1 - 1 = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • (n : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (of K) := Matrix.ext fun a b => by
    have := congrArg (Int.cast : ℤ → ℚ) (hK a b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, of_apply, smul_eq_mul, eq_intCast] at this ⊢
    push_cast at this ⊢
    rw [this]; ring
  have sp : (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1)ᵀ * J (Fin g) ℚ * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1 = J (Fin g) ℚ := by
    rw [← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 δ.2]
  have exists_uniform_adjoint_residual_bound : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1 * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ⁻¹.1 = 1 := Matrix.map_mul.symm.trans (by
    rw [show δ.1 * δ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), Matrix.map_one _ (map_zero _) (map_one _)])
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ⁻¹.1 = Δ' at exists_uniform_adjoint_residual_bound
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero δ.1 = Δ at *
  have eval_tensor_polynomial : matrix_pair_compatibility_1 (J (Fin g) ℚ) Δ Δ' := by rw [matrix_pair_compatibility_1, ← congrArg (· * Δ') sp, mul_assoc, exists_uniform_adjoint_residual_bound, mul_one]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = exists_rational_intertwiner_of_weight_vanishing S S' (0, 1) := ⟨_, rfl⟩
  have ae : matrix_pair_compatibility_1 (J (Fin g) ℚ) ε ε := hε ▸ F.exists_spanning_families_of_power_bound F (matrix_pair_compatibility_1.block_diagonal_adjoint (M := 0) (M' := 0) (by simp [matrix_pair_compatibility_1]) matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer)
  have cartan_sum_bracket_generators : (ε * ε).trace = 2 * g' := by rw [hε, quadratic_bracket_valuation_bound F, block_intertwiner_trace F]; simp [two_mul]
  have symplectic_comparison_of_auxiliary_bounds : Z ((n : ℚ) • ε) := hε ▸ power_growth_estimate_of_le_pow _ (Z.block_diagonal_adjoint (fun _ _ => zero_mem _) map_zeta_ratio_inv_action)
  have ce : ∀ y ∈ A, ∀ y' ∈ A, siegel_lattice_integrality ε * complex_of_rooted_direction_system (uniform_points_of_uniform_bounds ρ z S S' σ y) = complex_of_rooted_direction_system (uniform_points_of_uniform_bounds ρ z S S' σ y') * siegel_lattice_integrality ε := fun y u y' v => by
    rw [(ok (hA u)).2, (ok (hA v)).2, hε, siegel_lattice_integrality, map_rational_intertwiner, quadratic_bracket_valuation_bound G, quadratic_bracket_valuation_bound G, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), zero_mul, zero_mul, mul_zero, one_mul, mul_one]
  have lt : 4 * (2 * g' : ℚ) < ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) ^ 2 := by
    have : 8 * g' + 1 ≤ d₀ * N * (8 * g' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast (by nlinarith : 4 * (2 * g') < (d₀ * N * (8 * g' + 1)) ^ 2)
  have e1 : Δ * ε = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [siegel_lattice_integrality, Matrix.map_mul, mul_assoc, ce x hx x hx, ← mul_assoc, c1, mul_assoc]) (ce x hx x' hx')
    (by rw [← sub_one_mul, eK, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]) ((adjoint_conjugate_bracket_coordinates _).mul symplectic_comparison_of_auxiliary_bounds) (by
      rw [descent_eq_neg_trace (eval_tensor_polynomial.mul ae), mul_assoc, ← mul_assoc Δ', mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound, one_mul, cartan_sum_bracket_generators]) (by rw [descent_eq_neg_trace ae, cartan_sum_bracket_generators]) lt
  have e2 : ε * Δ = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [siegel_lattice_integrality, Matrix.map_mul, mul_assoc, c1, ← mul_assoc, ce x' hx' x' hx', mul_assoc]) (ce x hx x' hx')
    (by rw [← mul_sub_one, eK, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc]) (symplectic_comparison_of_auxiliary_bounds.mul (adjoint_conjugate_bracket_coordinates _)) (by
      rw [descent_eq_neg_trace (ae.mul eval_tensor_polynomial), ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, exists_uniform_adjoint_residual_bound, one_mul, cartan_sum_bracket_generators]) (by rw [descent_eq_neg_trace ae, cartan_sum_bracket_generators]) lt
  obtain ⟨g₀, b, c, f, hg⟩ : ∃ g₀ b c f, S' * Δ * S = fromBlocks g₀ b c f := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have s1 : ε * S = S * fromBlocks (0 : transform_compatible m ℚ) 0 0 (1 : upper_half_plane_relation g' ℚ) := by
    rw [hε, theta_translate_eq_exp_mul, Matrix.mul_assoc, F.e, Matrix.mul_assoc]; simp [fromBlocks_multiply]
  have s2 : S' * ε = fromBlocks (0 : transform_compatible m ℚ) 0 0 (1 : upper_half_plane_relation g' ℚ) * S' := by
    rw [hε, theta_translate_eq_exp_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.e]; simp [fromBlocks_multiply]
  have f1 : fromBlocks g₀ b c f * fromBlocks (0 : transform_compatible m ℚ) 0 0 (1 : upper_half_plane_relation g' ℚ) = fromBlocks e' 0 0 1 * fromBlocks (0 : transform_compatible m ℚ) 0 0 (1 : upper_half_plane_relation g' ℚ) := by
    rw [← hg, ← F.e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc Δ, e1]
  have f2 : fromBlocks (0 : transform_compatible m ℚ) 0 0 (1 : upper_half_plane_relation g' ℚ) * fromBlocks g₀ b c f = fromBlocks (0 : transform_compatible m ℚ) 0 0 (1 : upper_half_plane_relation g' ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc S' ε, e2]
  have map_ring_bifiltration_exp_mul_exp : fromBlocks g₀ b c f * fromBlocks e' 0 0 1 = fromBlocks g₀ b c f := by rw [← hg, Matrix.mul_assoc, F.matrix_evaluations_eq_on_domain]
  have lie_bracket_matrix_intertwine : fromBlocks e' 0 0 1 * fromBlocks g₀ b c f = fromBlocks g₀ b c f := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r]
  have bracket_eq_zero_of_fixed : (fromBlocks g₀ b c f)ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks g₀ b c f =
      fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, transpose_mul, transpose_mul, Matrix.mul_assoc Sᵀ, Matrix.mul_assoc Δᵀ, F.a, ← Matrix.mul_assoc _ S',
      ← neg_neg (_ * S'), ← F.b, ← congrArg (fun M => -(Sᵀ * M) * S) sp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S S', F.i, Matrix.one_mul]
  have bracket_map_of_fixed_vector : Δ = S * fromBlocks g₀ b c f * S' := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.i, Matrix.one_mul, Matrix.mul_assoc, F.i, Matrix.mul_one]
  obtain ⟨K₁, shifted_commutator_sandwich_eq_zero⟩ := Z.ex (A := ((n : ℚ) • (S' * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (of K) * S)).toBlocks₁₁) fun a b => polynomial_bound_by_sixth_power _ (adjoint_conjugate_bracket_coordinates _) _ _
  have trace_matrix_mul_vec_eq_zero : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (1 + (d₀ * N * (8 * g' + 1)) • K₁) = g₀ + (1 - e') := by
    have := congrArg (fun M => (S' * M * S).toBlocks₁₁) eK
    simp only [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_one, F.e, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [add_sub_left_comm, show g₀ - e' = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero K₁ from shifted_commutator_sandwich_eq_zero ▸ this, Nat.cast_smul_eq_nsmul]
    exact (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_nsmul]; rfl)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    fromBlocks_inj] at f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine
  obtain ⟨-, rfl, -, rfl⟩ := f1
  obtain ⟨-, -, rfl, -⟩ := f2
  replace bracket_eq_zero_of_fixed : g₀ᵀ * ψ * g₀ = ψ * e' := by simpa [fromBlocks_multiply, fromBlocks_transpose] using bracket_eq_zero_of_fixed
  have eval_product_coeff_relation := V.id.1
  have g1 : bifiltration_and_deriv_compatibility_of_over g₀ * bifiltration_and_deriv_compatibility_of_over e' = bifiltration_and_deriv_compatibility_of_over g₀ := (over_mul _ _).symm.trans (congrArg bifiltration_and_deriv_compatibility_of_over map_ring_bifiltration_exp_mul_exp.1)
  have g2 : bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over g₀ = bifiltration_and_deriv_compatibility_of_over g₀ := (over_mul _ _).symm.trans (congrArg bifiltration_and_deriv_compatibility_of_over lie_bracket_matrix_intertwine.1)
  have eq : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ y' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), siegel_lattice_integrality Δ * complex_of_rooted_direction_system (uniform_points_of_uniform_bounds ρ z S S' σ y) = complex_of_rooted_direction_system (uniform_points_of_uniform_bounds ρ z S S' σ y') * siegel_lattice_integrality Δ ↔
      bifiltration_and_deriv_compatibility_of_over (g₀ + (1 - e')) * (real_coordinate_matrix_1 ρ z y * bifiltration_and_deriv_compatibility_of_over e') = real_coordinate_matrix_1 ρ z y' * bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over (g₀ + (1 - e')) := fun y u y' v => by
    have c := (V.mv y u).2.2.1.eq
    rw [(ok u).2, (ok v).2, bracket_map_of_fixed_vector, ← theta_translate_eq_exp_mul, siegel_lattice_integrality, map_rational_intertwiner, quadratic_bracket_valuation_bound G, quadratic_bracket_valuation_bound G, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
      intertwiner_eq_iff_corner_eq G, show g₀.map (Rat.castHom ℝ) = bifiltration_and_deriv_compatibility_of_over g₀ from rfl, g1, mul_assoc (real_coordinate_matrix_1 ρ z y'), g2, ← mul_assoc, g2, mul_assoc (bifiltration_and_deriv_compatibility_of_over g₀), ← c, ← mul_assoc,
      ← mul_assoc (bifiltration_and_deriv_compatibility_of_over (_ + _)), mul_assoc (real_coordinate_matrix_1 ρ z y'), ← over_mul (_ + _), ← over_mul _ (_ + _), add_mul, mul_add, sub_mul, mul_sub, eval_product_coeff_relation, map_ring_bifiltration_exp_mul_exp.1,
      lie_bracket_matrix_intertwine.1, one_mul, mul_one, sub_self, add_zero, g1, ← mul_assoc (bifiltration_and_deriv_compatibility_of_over e'), (V.mv y' v).2.2.1.eq, mul_assoc, mul_assoc, ← mul_assoc (bifiltration_and_deriv_compatibility_of_over e'),
      g2, g1]
  obtain ⟨γ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := variable_degree_and_coeff_le N _ is_compatible_lie_extension x hx x' hx' (fun a b => ⟨(8 * g' + 1) * K₁ a b, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩) (by
      rw [trace_matrix_mul_vec_eq_zero, transpose_add, add_mul, (matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis V.id.2.1 :), add_mul, mul_add, bracket_eq_zero_of_fixed, ← lie_bracket_matrix_intertwine.1, transpose_mul, mul_assoc g₀ᵀ, V.id.2.1]
      simp [mul_assoc, mul_add, mul_sub, sub_mul, eval_product_coeff_relation, ← mul_assoc e' e'])
    (by rw [trace_matrix_mul_vec_eq_zero, add_mul, mul_sub, map_ring_bifiltration_exp_mul_exp.1, mul_one, sub_self, zero_add, (IsIdempotentElem.one_sub eval_product_coeff_relation).eq])
    (trace_matrix_mul_vec_eq_zero ▸ (eq x (hA hx) x' (hA hx')).1 c1)
  refine ⟨γ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, fun y u => ?_⟩
  have v : finite_scale_index.arithmeticAction_1 γ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := ⟨(((L.canonical_heights D N).1 γ).1 m1).1.2.le ⟨y, u.1, rfl⟩, show aeval_eq_zero_iff_of_prime_relation l _ = _ by
    rw [← PolynomialRelations_8.induced_action_eq_arithmetic_action, ← PolynomialRelations_8.rational_action_mul, ← dot_product_singleton_words, PolynomialRelations_8.rational_action_mul, show aeval_eq_zero_iff_of_prime_relation l y = y from u.2]⟩
  exact (coefficient_norm_estimate g).2.1 (ok v).1 (ac _ (ok u).1).1 (((IsUnit.of_mul_eq_one _ exists_uniform_adjoint_residual_bound).map (Rat.castHom ℝ).mapMatrix).mul_right_cancel
    (((eq y u _ v).2 (trace_matrix_mul_vec_eq_zero ▸ core_condition_22 y u.2)).symm.trans (ac _ (ok u).1).2))

end finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
