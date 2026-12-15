import P.ExistsRingMapsWithNilpotentImages_M83870
import P.NormKroneckerEqMul_M44960

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open Matrix Module Complex finite_scale_index.L finite_scale_index.Top.U IntermediateField
open has_prescribed_valuation_exponents (InvariantTensorStabilizer definable_coordinate_bounds)
open multivariate_polynomial_analytic_hypothesis (Pad_200)
open integral_matrix_polynomial_bound (WeightedPullbackData)
open SiegelGeometry (HomogeneousEliminationData)
open fib_100.descends_to_subfield (add_le_pow_add_succ_1 pow_le_pow_mul_of_le_pow_1)

def submodule_valuation_approximation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (v : Pad_200 p) x δ, c < p → IntegralValuations_3.val_166 v → v.σ ζ = ζ →
  D.complex_matrix_function_condition x → BoundedProductRing D v x δ → ∀ x' u, (S.C D).GaloisLevelCompatibility v.σ x x' u → ∃ α, (∃ j, WeightedPullbackData D D (p ^ j) α) ∧ integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α x = x' ∧
    ∀ d β, Nat.Coprime d p → WeightedPullbackData D D d β → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β x' = x → ∀ (z : complex_coordinate_condition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (I • block_mem_lie_algebra_iff x) *ᵥ z = (k : ℂ) • z → integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (β * α) *ᵥ z = a • z → v.ν a = v.ν p ^ k
def integral_extension_condition_26 : Prop := ∀ (D : IsHypersurfacePresentation), ∀ x ∈ D.X, ∀ δ, D.Hom D δ → δ.det ≠ 0 → exists_positive_trace_ratio δ *ᵥ x = x → (minpoly ℚ δ).Separable ∧ ∀ b ∈ definable_coordinate_bounds δ, ‖b‖ = 1

theorem mem_and_fixed_by_compatible_automorphisms.homogeneous_ideal_linear_specialization {Y Y' M M' T} (h : mem_and_fixed_by_compatible_automorphisms Y M) (h' : mem_and_fixed_by_compatible_automorphisms Y' M') (a : M ∣ T) (b : M' ∣ T) (t : 0 < T) : mem_and_fixed_by_compatible_automorphisms (Y ∪ Y') T :=
  ⟨t, fun l O σ p v i d x m => m.elim (h.2 l O σ p v i (fun e => d (e.trans a)) x) (h'.2 l O σ p v i (fun e => d (e.trans b)) x)⟩
theorem homogeneous_elimination_of_weighted_matrix {κ : Type} {x : κ → ℂ} (h : x ≠ 0) {σ τ : InvariantTensorStabilizer} (e : ∀ i j, σ (x i / x j) = τ (x i / x j)) :
    HomogeneousEliminationData (fun i => σ (x i)) fun i => τ (x i) := by
  obtain ⟨j, a : x j ≠ 0⟩ := Function.ne_iff.1 h
  have b := (map_ne_zero τ).2 a
  exact ⟨τ (x j) / σ (x j), div_ne_zero b ((map_ne_zero σ).2 a), funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← map_div₀, e, map_div₀, div_mul_cancel₀ _ b]⟩
theorem exists_exponential_counting_parameters (C C₀ c n : ℕ) (c0 : 0 < C₀) : ∃ a : ℕ, ∀ d N q E : ℕ, 0 < d → 0 < N → N ≤ C * E ^ 2 → E ≤ ((q * 2) ^ n) ^ n →
    q ≤ (⌈Real.log (C₀ * N : ℕ)⌉₊ + d + 2) ^ c → (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a := by
  refine ⟨C + ((C₀ + 1 + 1 + 1 + 1) * c + 1) * n * n * 2, fun d N q E d0 is_compatible_lie_extension h1 h2 h3 => ?_⟩
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := log_three_mul_bounds is_compatible_lie_extension
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d0
  have t := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (C₀ * N))).le
  generalize ⌈Real.log (C₀ * N : ℕ)⌉₊ = m at t h3
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 c0.ne') (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')] at t
  have exi_119 := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 c0)
  have x1 : Real.log N ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have deformed_anticommutator : (d : ℝ) + 2 ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x0 : 2 ≤ d * Real.log (3 * N) + 2 := by nlinarith
  generalize d * Real.log (3 * N) + 2 = X at *
  have mixed_anticommutator_eq_scaled_delta : (q : ℝ) ≤ _ := (show (q : ℝ) ≤ (m + d + 2 : ℝ) ^ c by exact_mod_cast h3).trans (pow_le_pow_mul_of_le_pow_1 (by positivity)
    (le_trans (by linarith) (add_le_pow_add_succ_1 x0 (add_le_pow_add_succ_1 x0 (le_of_le_off_zero x0 C₀) x1) deformed_anticommutator)) c)
  have y2 : (E : ℝ) ≤ _ := (show (E : ℝ) ≤ ((q * 2 : ℝ) ^ n) ^ n by exact_mod_cast h2).trans (pow_le_pow_mul_of_le_pow_1 (by positivity)
    (pow_le_pow_mul_of_le_pow_1 (by positivity) ((mul_le_mul mixed_anticommutator_eq_scaled_delta x0 zero_le_two (by positivity)).trans_eq (pow_succ X _).symm) n) n)
  rw [pow_add]
  exact (show (N : ℝ) ≤ C * (E : ℝ) ^ 2 by exact_mod_cast h1).trans
    (mul_le_mul (le_of_le_off_zero x0 C) (pow_le_pow_mul_of_le_pow_1 (by positivity) y2 2) (by positivity) (by positivity))
theorem sqrt_error_le_log_bound {p : ℕ} (v : Pad_200 p) {k : ℤ} (h : |k| ≤ 1) {a : ℂ} (e : v.ν a = v.ν p ^ k) : v.ν (p * a) ≤ 1 := by
  have := v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)
  rw [map_mul, e, ← zpow_one_add₀ this.ne']
  exact zpow_le_one₀ this (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v).le (by have := abs_le.1 h; omega)
theorem action_iff_mul_action {D : IsHypersurfacePresentation} (α β : transform_compatible D.n ℚ) (x) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (α * β) x = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β x) :=
  (congrArg (· *ᵥ x) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec _ _ _).symm
theorem valuation_transport_cancel {D : IsHypersurfacePresentation} {α β : transform_compatible D.n ℚ} (h : α * β = 1) (x) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β x) = x :=
  (action_iff_mul_action α β x).symm.trans (h ▸ (congrArg (· *ᵥ x) trace_ratio_one).trans (one_mulVec x))

theorem canonical_height_valuation_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (local_valuation_bound_holds_2 : SiegelGeometry.finite_place_chordal_distance_properties.valuation_esymm_at_threshold_card) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (derivative_transformed_section : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (matrix_map_mul_1 : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (ch : E.analytic_matrix_condition_17) (pl : IntegralValuations_3.valuation_conditions_comap_iff)
    (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (weighted_projectors_mul_inverse : integral_extension_condition_26) (S : DerivationEmbeddingInvariance) (fr : submodule_valuation_approximation_condition S) {D : IsHypersurfacePresentation} (complexity_select_option : Top.is_admissible_form D) : theta_hypersurface_compatibility S D := by
  classical
  obtain ⟨c₀, ζ, h_arg_3227, fr⟩ := fr D complexity_select_option
  obtain ⟨B, a3⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨f, pair_eq_code_of_equality, h_loc_6440, h_loc_10098, map_ring_bifiltration_exp_mul_exp⟩ : ∃ f : Polynomial ℚ, f ≠ 0 ∧ I ∈ f.rootSet ℂ ∧ ζ ∈ f.rootSet ℂ ∧ (S.C D).ζ 3 ∈ f.rootSet ℂ := by
    obtain ⟨f, a, b⟩ : IsAlgebraic ℚ I := (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).isAlgebraic
    obtain ⟨⟨g, a', b'⟩, h, a'', b''⟩ := And.intro h_arg_3227 a3
    have := mul_ne_zero (mul_ne_zero a a') a''
    exact ⟨_, this, by simp only [Polynomial.mem_rootSet_of_ne this, map_mul, b, b', b'', mul_zero, zero_mul, and_self]⟩
  obtain ⟨M₀, u0⟩ := exists_base_value_of_inertia_fixed (f.rootSet_finite ℂ) (fun σ _ => has_prescribed_valuation_exponents.factorization_residue_coordinates σ) fun a m => ⟨f, pair_eq_code_of_equality, (Polynomial.mem_rootSet.1 m).2⟩
  obtain ⟨c, two⟩ := exists_rescaled_parameter_bounds local_valuation_bound_holds_2 f1 derivative_transformed_section matrix_map_mul_1 ch pl ((f.rootSet ℂ).ncard + (2 * D.n + 1) ^ D.n * D.n)
  have C0 : 0 < M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) := by
    have := u0.1; have := Int.natAbs_pos.2 (evaluated_matrix_inverse D); positivity
  obtain ⟨a, nm⟩ := exists_exponential_counting_parameters (D.n.factorial * (D.n + 1) ^ D.n * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) _ c D.n C0
  obtain ⟨b, g⟩ := local_valuation_bound_holds_2.2 a
  refine ⟨b, fun x k hk cm => ?_⟩
  have ex := (count_le_succ_height_mul_pi D _ x (lie_compatible_of_small_range (small_range_sequence_of_det cm.1))).1
  have exi_145 := Nat.find_spec ex
  have exi_136 := fun N' => Nat.find_min' ex (m := N')
  generalize Nat.find ex = N at exi_145 exi_136
  refine ⟨N, ⟨_, small_range_sequence_of_det cm.1, (small_range_sequence_of_det cm.1).2.1, exi_145⟩, g _ _ ?_⟩
  have split_variable_equiv : {a | ∃ σ i, transfer_derivation_bounds x σ i = a} = (fun q : complex_coordinate_condition D.n ℂ × Fin D.n => q.1 q.2) ''
      (Set.range (transfer_derivation_bounds x) ×ˢ Set.univ) := Set.ext fun a => by simp
  have valuation_cutoff_1 := (exists_stable_bounded_residue_set cm).1.prod (Set.finite_univ (α := Fin D.n))
  have integral_exponent_matrix : (2 * D.n).factorial * (N * (scaled_mul_mem_filtration D.L ℤ).det).natAbs ∣
      M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) * N :=
    ⟨M₀ * (6 * c₀.factorial), by rw [Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
  obtain ⟨_, _, two⟩ := two _ _ ((f.rootSet_finite ℂ).union (split_variable_equiv.symm ▸ valuation_cutoff_1.image _ : {a | ∃ σ i, transfer_derivation_bounds x σ i = a}.Finite))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ((congrArg Set.ncard split_variable_equiv).trans_le ((Set.ncard_image_le valuation_cutoff_1).trans
      (Set.ncard_prod.trans_le (Nat.mul_le_mul (exists_stable_bounded_residue_set cm).2 (by simp))))) _))
    (fun σ a m => m.imp (has_prescribed_valuation_exponents.factorization_residue_coordinates σ) fun ⟨ρ, i, e⟩ => ⟨ρ.trans σ, i, congrArg σ e⟩)
    (u0.homogeneous_ideal_linear_specialization (lie_determinant_index_bound cm exi_145) (((dvd_mul_right _ _).mul_right _).mul_right N) integral_exponent_matrix (mul_pos C0 exi_145.1))
  have extend_matrix_subspace := subset_adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, transfer_derivation_bounds x σ i = a})
  generalize adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, transfer_derivation_bounds x σ i = a}) = K at *
  have admissible_of_bounded_matrix_tests : ∀ i, block_mem_lie_algebra_iff x i ∈ K := fun i => (congrArg (· ∈ K) (inv_mul_cancel_left₀ I_ne_zero _)).mp
    (mul_mem (inv_mem (extend_matrix_subspace (.inl h_loc_6440))) (extend_matrix_subspace (.inr ⟨.refl ℂ, i, rfl⟩)))
  have step := fun p (v : Pad_200 p) (h : ¬ p ∣ _ * N ∧ has_prescribed_valuation_exponents.One v K) =>
    have t : ¬ p ∣ 6 * c₀.factorial := fun z => h.1 (((z.mul_left M₀).mul_right _).mul_right N)
    have e := (S.C D).ex 3 v.σ three_pos dvd_rfl (h.2.exists_base_coordinates_of_galois_stable_line _ (extend_matrix_subspace (.inl map_ring_bifiltration_exp_mul_exp)))
    (e.1 x cm.1).imp fun x' m => And.intro (e.2 _ _ _ m.choose_spec.1 m.choose_spec.2)
      (fr p v x _ (not_le.1 fun z => t ((v.hp.1.dvd_factorial.2 z).mul_left 6)) h.2.1 (h.2.exists_base_coordinates_of_galois_stable_line _ (extend_matrix_subspace (.inl h_loc_10098))) cm
        (derivation_frame_base_change cm exi_145 v (fun z => t (z.mul_right _)) (fun z => h.1 (((Int.natCast_dvd.1 z).mul_left _).trans integral_exponent_matrix)) K
          (extend_matrix_subspace (.inl h_loc_6440)) admissible_of_bounded_matrix_tests h.2).choose_spec x' _ m.choose_spec.1)
  obtain ⟨p, p', v, v', pp, h, h', e, le⟩ := two k hk.2.1
  obtain ⟨_, exists_alg_equiv_of_fixed_values, α, ⟨j, hα⟩, rfl, fα⟩ := step p v h
  obtain ⟨_, symplectic_congruences, α', ⟨j', hα'⟩, rfl, h_arg_6377⟩ := step p' v' h'
  obtain ⟨γ, hγ, eγ⟩ := (B.sep _ exists_alg_equiv_of_fixed_values.2.1 _ symplectic_congruences.2.1).1 (div_eq_of_homogeneous_elimination_1 (div_eq_of_homogeneous_elimination_1 (polarization_symm exists_alg_equiv_of_fixed_values.2.2)
    (homogeneous_elimination_of_weighted_matrix (B.model.ne x cm.1) fun i j => e _ (hk.2.2.2 i j))) symplectic_congruences.2.2)
  replace eγ : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α' x = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α x) := eγ.trans (congrFun (local_approximation_bound.action_matrix_mul_vec γ) _).symm
  obtain ⟨β, hβ, h_loc_5247⟩ := exists_left_inverse_pullback hα
  obtain ⟨β', hβ', h_arg_14278⟩ := exists_left_inverse_pullback hα'
  have co := (Nat.coprime_primes v.hp.1 v'.hp.1).2 pp
  have e1 : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (β' * inv_height_bound_iff_mul_mem γ) (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α x) = x := by rw [action_iff_mul_action, ← eγ, valuation_transport_cancel h_arg_14278]
  have h_loc_13076 : inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 := (lift_mul_inv_and_inv_mul γ).2
  replace fα := fα _ _ (by simpa using co.symm.pow_left j') (weighted_pullback_comp hβ' (weighted_pullback_of_level lv hγ)) e1
  replace h_arg_6377 := h_arg_6377 _ _ (by simpa using co.pow_left j) (weighted_pullback_comp hβ (weighted_pullback_of_level lv (inv_mem hγ)))
    (by rw [action_iff_mul_action, eγ, valuation_transport_cancel h_loc_13076, valuation_transport_cancel h_loc_5247])
  have hη := weighted_pullback_comp (weighted_pullback_comp hβ' (weighted_pullback_of_level lv hγ)) hα
  have h_loc_3930 : β * inv_height_bound_iff_mul_mem γ⁻¹ * α' * (β' * inv_height_bound_iff_mul_mem γ * α) = 1 := by
    rw [mul_assoc β', mul_assoc, ← mul_assoc α', mul_eq_one_comm.1 h_arg_14278, one_mul, mul_assoc, ← mul_assoc _ (inv_height_bound_iff_mul_mem γ), h_loc_13076, one_mul, h_loc_5247]
  rw [← action_iff_mul_action] at e1
  generalize β' * inv_height_bound_iff_mul_mem γ * α = η, β * inv_height_bound_iff_mul_mem γ⁻¹ * α' = η' at *
  obtain ⟨s, galois_valuation_estimate⟩ := weighted_projectors_mul_inverse D x cm.1 η hη.2.1 (isUnit_det_of_left_inverse h_loc_3930).ne_zero e1
  have valuation_le_of_map_le := hom_intertwines_adjoint hη.2.1 e1 (.refl ℂ)
  have ev := fun a (m : a ∈ definable_coordinate_bounds η) => (mem_eval_image_iff.1 m).elim fun z w => exists_small_weight_eigenvector (adjoint_cube_eq_self cm.1 _) (commuting_preserves_eigenspace valuation_le_of_map_le a) w.2 w.1
  obtain ⟨A, hA⟩ := is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => (hη.2.2.choose_spec.2.2.2 i j).1
  obtain ⟨E, inverse_matrix_relations, decode_assignment, E2⟩ := scaled_ball_mean_le_integral a2 s galois_valuation_estimate v v' (fun a m => let ⟨u, u1, u0, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ev a m; sqrt_error_le_log_bound v shifted_commutator_sandwich_eq_zero (fα u k a u0 mul_106 u1))
    (fun a m => by
      obtain ⟨u, u1 : minpoly_eq_of_monic_irreducible ℂ η *ᵥ u = a • u, u0, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ev a m
      have t := congrArg (minpoly_eq_of_monic_irreducible ℂ η' *ᵥ ·) u1
      simp only [mulVec_mulVec, ← map_rational_matrix_mul_1, h_loc_3930, matrix_invariant_one, one_mulVec, mulVec_smul] at t
      have := h_arg_6377 u k a⁻¹ u0 mul_106 ((eq_inv_smul_iff₀ (norm_ne_zero_iff.1 ((galois_valuation_estimate a m).trans_ne one_ne_zero))).2 t.symm)
      exact sqrt_error_le_log_bound v' (k := -k) (by rwa [abs_neg]) (by rw [_root_.zpow_neg, ← this, map_inv₀, inv_inv]))
    (j := j + j') (A := (p ^ j' * p' ^ j : ℤ) • A) (Matrix.ext fun i l => by
      have : ((A i l : ℚ) : ℂ) = (((p' ^ j' * 1 * p ^ j : ℕ) * η i l : ℚ) : ℂ) := congrArg _ (congrFun₂ hA i l)
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      rw [this]; ring)
    (κ := fun a => Classical.epsilon fun k : ℤ => v.ν a = v.ν p ^ k) fun a z => wt (adjoint_cube_eq_self cm.1 (.refl ℂ)) valuation_le_of_map_le
      fun u k u0 _ u1 mem_subfield_of_algebraic_sequence => zpow_right_injective₀ (v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)) (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v).ne
        ((fα u k a u0 mem_subfield_of_algebraic_sequence u1).symm.trans (Classical.epsilon_spec (p := fun k : ℤ => v.ν a = v.ν p ^ k) ⟨k, fα u k a u0 mem_subfield_of_algebraic_sequence u1⟩))
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := den cm exi_145 (((v.hp.1.coprime_iff_not_dvd.2 fun z => h.1 (z.mul_left _)).mul_left
    (v'.hp.1.coprime_iff_not_dvd.2 fun z => h'.1 (z.mul_left _))).symm) inverse_matrix_relations (by rw [corrected_block_apply, ← ad_smul_of_comm_ring]; exact E2)
  have := hk.2.1
  exact nm _ _ _ _ finrank_pos exi_145.1 ((exi_136 N' power_growth_estimate_of_le_pow).trans n1) decode_assignment le

theorem submodule_polynomial_base_change {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {k y} (h : C.GeneratedFunctionAlgebra k y) : ∃ η, C.arithmetic_point_condition k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  obtain ⟨M, M0, e⟩ := exists_common_integral_multiplier (Set.finite_range fun i => C.θ 3 y i / C.θ 3 y j) (Set.forall_mem_range.2 fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have m := fun i => mul_mem (k.natCast_mem M) (h.2.2.2 i j)
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : (k →ₐ[ℚ] ℂ) × _ => ‖q.1 ⟨_, m q.2⟩‖).bddAbove
  refine ⟨|B|, abs_nonneg B, M / C.θ 3 y j, div_ne_zero (Nat.cast_ne_zero.2 M0.ne') a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨m i, e _ ⟨i, rfl⟩, fun σ => (hB ⟨(σ.toRingHom.toRatAlgHom.comp k.val, i), rfl⟩).trans
    (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩
theorem hypersurface_submodule_condition (en : Top.absolute_value_extension_condition) (dg : Top.affine_lie_arithmetic_point_transfer) (cd : Top.absolute_value_extension_condition_4) (S : DerivationEmbeddingInvariance) (h : ∀ D, Top.is_admissible_form D → theta_hypersurface_compatibility S D) (D : IsHypersurfacePresentation) : theta_hypersurface_compatibility S D := by
  obtain ⟨D', α, z, U, l, ⟨-, E, p, s, -⟩, -⟩ := en D
  obtain ⟨a, h⟩ := h D' ⟨E, p, s⟩
  obtain ⟨b, dg⟩ := dg D D' (S.C D) (S.C D') α z l
  obtain ⟨c, cd⟩ := cd D D' α z l
  refine ⟨((b + 1 + 1 + 1) * a + 1 + 1) * c, fun y k i cm => ?_⟩
  obtain ⟨η, hη⟩ := submodule_polynomial_base_change _ i
  obtain ⟨k', -, d, i', -⟩ := dg y k η i hη
  obtain ⟨N', x', n'⟩ := h _ k' i' ⟨i'.1, weighted_submodule_bot_iff.2 fun φ ψ => by
    have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad D'.L ℚ (ψ ∘ z) *ᵥ α *ᵥ x = 0 := fun ψ x => by
      rw [← linear_map_ad_mul_vec, ← lifted_matrix_mul_vec, mulVec_mulVec, l.exists_common_valuation_denominator.1, zero_mulVec, linear_map_comp_zero]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (exists_positive_trace_ratio α *ᵥ y + z) = α *ᵥ (ψ ∘ y) + ψ ∘ z := fun ψ => by
      rw [← linear_map_comp_rat_mul_vec]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, ad_add_3, add_mulVec, mulVec_add, mulVec_add, c, ← rectangular_matrix_condition.exists_integral_commutator_expansion l.lie, weighted_submodule_bot_iff.1 cm.2, weighted_submodule_bot_iff.1 l.exists_common_valuation_denominator.2, ad_mul_vec_eq_neg_swap, c]
    simp⟩
  obtain ⟨N, x, n⟩ := cd y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have com_109 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have x0 : (2 : ℝ) ≤ finrank ℚ k + 2 := by linarith
  have x1 := x0.trans_eq (pow_one _).symm
  have mixed_anticommutator_eq_scaled_delta : (finrank ℚ k' : ℝ) ≤ _ := (show (finrank ℚ k' : ℝ) ≤ b * finrank ℚ k by exact_mod_cast d).trans
    ((mul_le_mul (le_of_le_off_zero x0 b) (le_add_of_nonneg_right zero_le_two) com_109 (by positivity)).trans_eq (pow_succ _ _).symm)
  have y2 : (N' : ℝ) ≤ _ := (show (N' : ℝ) ≤ (finrank ℚ k' + 2 : ℝ) ^ a by exact_mod_cast n').trans
    (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 x0 mixed_anticommutator_eq_scaled_delta x1) a)
  exact_mod_cast (show (N : ℝ) ≤ (N' + 2 : ℝ) ^ c by exact_mod_cast n).trans (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 x0 y2 x1) c)
end finite_scale_index.analytic_polynomial_data_condition_1
