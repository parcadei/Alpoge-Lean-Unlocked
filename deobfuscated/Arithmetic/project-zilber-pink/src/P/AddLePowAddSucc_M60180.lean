import P.PairedBoundsOfParityReduction_M03795
import P.NormalizedInverseBranchMul_M70462
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.H
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
open W (BoundedArithmeticTheta siegel_family_number_field_valuation_condition)
open SiegelGeometry (exi_130 number_field_evaluation_estimate)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {κ κ' : Type} {β β' : ℝ}
theorem exists_polynomial_exponent {f : ℕ → ℕ} {e : ℕ} (h : ∀ W, 2 ≤ W → f W ≤ W ^ e) : ∃ a, a = e ∧ ∀ W, 2 ≤ W → f W ≤ W ^ a := ⟨e, rfl, h⟩
theorem add_le_pow_add_succ_2 {W x y i j : ℕ} (w : 2 ≤ W) (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x + y ≤ W ^ (i + j + 1) := by
  have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
  have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
  have := Nat.mul_le_mul_left (W ^ (i + j)) w
  rw [pow_succ]; omega
theorem mul_le_pow_add_of_le_pow_2 {W x y i j : ℕ} (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x * y ≤ W ^ (i + j) := (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
theorem pow_le_pow_mul_of_le {W x i c : ℕ} (a : x ≤ W ^ i) : x ^ c ≤ W ^ (i * c) := (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
theorem le_pow_of_two_le {W c : ℕ} (w : 2 ≤ W) : c ≤ W ^ c := (Nat.lt_pow_self w).le
theorem le_pow_one_1 (W : ℕ) : W ≤ W ^ 1 := (pow_one W).ge
set_option maxHeartbeats 800000 in
theorem linear_independence_height_estimate (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (mu : polynomial_substitution_condition_7) (up : multivariate_polynomial_substitution_condition) (recursive_bound_iff_norm_le : polynomial_specialization_hypothesis_2) (fg : differential_integrality_1) (differential_system_pairing : polynomial_restriction_condition_1) (torsion_vanishing_of_degree_bound : polynomial_dimension_condition_4) (homogeneous_bound_of_uniqueness : finite_scale_index.smooth_action_condition_1.independent_spanning_family_with_bounds) (re : finite_scale_index.smooth_action_condition_1.bounded_arithmetic_theta_scaling) :
    finite_scale_index.smooth_action_condition_1.rigidity_of_directional_bounds := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, dot_product_singleton_words, recursive_bound_iff_norm_le⟩ := mu g, recursive_bound_iff_norm_le g
  refine ⟨_, Nat.mul_pos m1 dot_product_singleton_words, fun M M0 d q p b c₁ _ combine_algebra_blocks D₀ y₀ t₀ C n => ?_⟩
  obtain ⟨cr, hr⟩ := PolynomialMethods.FiniteVariableFamily.integral_unfold_periodization re n
  obtain ⟨⟨eventually_one_le_weighted_norm_sq, up⟩, c₂, differential_system_pairing⟩ := up n g q, differential_system_pairing D₀ C.exists_limit_polynomial_system.1 n
  obtain ⟨⟨cs, _, -, torsion_vanishing_of_degree_bound⟩, cc, _, -, homogeneous_bound_of_uniqueness⟩ := torsion_vanishing_of_degree_bound D₀ y₀ t₀ C n, homogeneous_bound_of_uniqueness 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, h_arg_2632, p1⟩ := exists_polynomial_exponent (f := fun W => W * (W + 6 * M ^ 2) ^ eventually_one_le_weighted_norm_sq) fun W w => mul_le_pow_add_of_le_pow_2 (le_pow_one_1 W) (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w (le_pow_one_1 W) (le_pow_of_two_le w)))
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq h_arg_2632
  obtain ⟨a₂, h_arg_13417, p2⟩ := exists_polynomial_exponent (f := fun W => W ^ c₂ * W ^ a₁ * p ^ n) fun W w => mul_le_pow_add_of_le_pow_2 (mul_le_pow_add_of_le_pow_2 le_rfl le_rfl) (pow_le_pow_mul_of_le (le_pow_of_two_le w))
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq h_arg_13417
  obtain ⟨a₃, h_arg_2238, projection_eq_of_bracket_eq_zero⟩ := exists_polynomial_exponent (f := fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs) fun W w => add_le_pow_add_succ_2 w (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w (mul_le_pow_add_of_le_pow_2 (le_pow_of_two_le w) (le_pow_one_1 W)) (mul_le_pow_add_of_le_pow_2 (le_pow_of_two_le w) (le_pow_one_1 W)))) (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w (add_le_pow_add_succ_2 w (le_pow_one_1 W) le_rfl) (add_le_pow_add_succ_2 w (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w (mul_le_pow_add_of_le_pow_2 (le_pow_of_two_le w) (le_pow_one_1 W)) (mul_le_pow_add_of_le_pow_2 (le_pow_of_two_le w) (le_pow_one_1 W)))) (mul_le_pow_add_of_le_pow_2 (le_pow_of_two_le w) (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w le_rfl (le_pow_one_1 W)))))))
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq h_arg_2238
  obtain ⟨a₄, h_arg_6101, transpose_mul_form_eq_form_mul⟩ := exists_polynomial_exponent (f := fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁) fun W w => mul_le_pow_add_of_le_pow_2 (le_pow_one_1 W) (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w (add_le_pow_add_succ_2 w (le_pow_one_1 W) le_rfl) (pow_le_pow_mul_of_le le_rfl)))
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq h_arg_6101
  obtain ⟨a₅, h_arg_1226, closed_pair_orbit_bound⟩ := exists_polynomial_exponent (f := fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc)) fun W w => mul_le_pow_add_of_le_pow_2 (le_pow_one_1 W) (add_le_pow_add_succ_2 w le_rfl (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w (add_le_pow_add_succ_2 w le_rfl le_rfl) (le_pow_of_two_le w))))
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq h_arg_1226
  obtain ⟨a₆, h_arg_6808, mul_vec_mem⟩ := exists_polynomial_exponent (f := fun W => (W ^ a₂ + W + Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n) fun W w => add_le_pow_add_succ_2 w (add_le_pow_add_succ_2 w (pow_le_pow_mul_of_le (add_le_pow_add_succ_2 w (add_le_pow_add_succ_2 w (add_le_pow_add_succ_2 w le_rfl (le_pow_one_1 W)) (le_pow_of_two_le w)) le_rfl)) (mul_le_pow_add_of_le_pow_2 (le_pow_one_1 W) le_rfl)) (mul_le_pow_add_of_le_pow_2 le_rfl le_rfl)
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq h_arg_6808
  beta_reduce at p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound mul_vec_mem
  have := PolynomialMethods.FiniteVariableFamily.EtaleSolution.transfer_definable_iff_from_distinguished_model (show Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) ≤ M ^ (g + g) by simp)
  refine ⟨a₆, (), trivial, fun D ι B t s hn eval_eq_zero_of_aeval_eq_zero_of_indep E r τ 𝒥 Γ k commuting_span_involution_bound exists_rational_intertwiner_of_weight_vanishing L fr bs => ?_⟩
  obtain ⟨evr_100, blm_100⟩ := recursive_bound_iff_norm_le M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s commuting_span_involution_bound exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 commuting_span_involution_bound rfl (6 * M ^ 2) (by positivity)
  have h_loc_22342 : ∀ i, FilteredRationalSection D (Γ ⊓ Γ₁) 1 (p * 1) (valuation_bound_weighted_family D τ M b 𝒥 · i) := fun i => filtered_section_one_iff.2 ⟨by
      have := evr_100 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := commuting_span_involution_bound.exists_common_valuation_denominator
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := exists_bounded_integral_realization exists_square_decomposition_of_quartic st _ (sg y (mem_theta_level_one_iff_1.2 m)).1
    have := exists_rational_intertwiner_of_weight_vanishing.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (mem_theta_level_one_iff_1.2 m)
    rw [valuation_bound_weighted_family, valuation_bound_weighted_family, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, combine_algebra_blocks δ σ _ (sg y (mem_theta_level_one_iff_1.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold EmbeddingParameters at fr
  unfold GaloisRigidEquations at bs ⊢
  generalize valuation_bound_weighted_family D τ M b 𝒥 = θ at blm_100 h_loc_22342 fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have polynomial_differentiation_condition_1 : 2 ≤ W := by omega
  have L₂ : Sig_100 D (Γ ⊓ Γ₁) (W ^ a₁) := (signed_level_set_inf L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W polynomial_differentiation_condition_1))⟩
  have ir := minimal_relation_of_independent_eval count_le_succ_height_mul_pi D
  have en := differential_index_le_dimension.trans hn
  have pair_eq_code_of_equality : ∀ T y, GermExpressionBound D T y → bounded_complex_family ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [analytic_on_complex_ball.P.one_matrix_action] at this
    exact bounded_complex_family_of_range_subset this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, GermExpressionBound D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (pair_eq_code_of_equality T y x).1))
  have fin : ∀ {m} (φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, BoundedAlgebraicInteger β (l * θ y i)) → ∀ j,
      BoundedAlgebraicInteger (((W ^ a₂ + W + Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, aeval_eq_zero_iff_of_prime_relation 1 y = y → GermExpressionBound D T y →
      bounded_complex_family ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, analytic_at_of_local_condition, l1⟩ := pair_eq_code_of_equality T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (mul_vec_mem V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k analytic_at_of_local_condition, fun o => smooth_action_condition_1.P.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [smooth_action_condition_1.P.mono (mul_pow l _ k ▸ smooth_action_condition_1.P.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have matrix_reduction_of_auxiliary_bounds := @algebraic_relation_of_cofinite_specializations D _ ir L₂.1 (finite_and_finrank_le_of_independent L₂.1 fun j f => differential_system_pairing D ι B _ _ 0 j f s hn eval_eq_zero_of_aeval_eq_zero_of_indep L₂).1
    rw [z]
    by_cases v : ∃ T y, GermExpressionBound D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => filtered_section_one_iff.2 ⟨one_mem (intertwining_condition D), by simp⟩, fun f h =>
        (matrix_reduction_of_auxiliary_bounds (filtered_section_of_subgroup h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := matrix_reduction_of_auxiliary_bounds (z ▸ homogeneous_eval_filtered_section h_loc_22342 (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => filtered_section_one_iff.2 ⟨(intertwining_condition D).algebraMap_mem c, by simp⟩, fun f h =>
      (matrix_reduction_of_auxiliary_bounds (filtered_section_of_subgroup h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact smooth_action_condition_1.P.mono (smooth_action_condition_1.P.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have eva_104 := projection_eq_of_bracket_eq_zero W polynomial_differentiation_condition_1
  have definable_exists_finite_coefficient_data : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (transpose_mul_form_eq_form_mul W polynomial_differentiation_condition_1)
  have h_loc_4841 := fun x v => (one_mul _).ge.trans (definable_exists_finite_coefficient_data 1 x (by omega) v)
  have mollify_support_and_fderiv : ∀ j m (f : Fin m → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, FilteredRationalSection D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ differential_anticommutes_with_action D := fun j m f u v => (differential_system_pairing D ι B _ _ _ m f s hn eval_eq_zero_of_aeval_eq_zero_of_indep L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (differential_anticommutes_with_action D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W polynomial_differentiation_condition_1)))
  obtain ⟨m, φ, w, v, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, ⟨four_tuple_coordinates, y₁, mixed_anticommutator_eq_scaled_delta, y2⟩, h_loc_6351⟩ := homogeneous_bound_of_uniqueness D ι B t s hn eval_eq_zero_of_aeval_eq_zero_of_indep E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact smooth_action_condition_1.P.mono smooth_action_condition_1.P.tendsto_of_flat_valuation_transfer (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (h_loc_4841 _ (by omega))), dot_product_singleton_words, fun y e x => ⟨n0 _ y x, bounded_complex_family_of_range_subset (ad_cube_apply_eq_ad_apply _ y e x)
        (by norm_cast; exact h_loc_4841 _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (germ_bound_arithmetic_action (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => smooth_action_condition_1.P.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact definable_exists_finite_coefficient_data _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ smooth_action_condition_1.P.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (BoundedAlgebraicInteger _) (show (σ * (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (smooth_action_condition_1.P.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear homogeneous_bound_of_uniqueness fr bs combine_algebra_blocks mu recursive_bound_iff_norm_le up u evr_100 exists_rational_intertwiner_of_weight_vanishing commuting_span_involution_bound differential_system_pairing definable_exists_finite_coefficient_data p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul exists_square_decomposition_of_quartic L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ h_loc_22342 i) fun j f h => blm_100 _ 1 j f ⟨le_rfl, by simp⟩ (filtered_section_one_iff.2 h)
  obtain ⟨continuous_dbar_norm_sq_sum, c1, h_arg_2129⟩ := hr (differential_anticommutes_with_action D) (by omega)
  choose e e0 _ e1 using fun j => by
    have exists_injective_matrix_extension : ∀ o : Option (SiegelGeometry.FiniteRelationWitnesses g M), FilteredRationalSection D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [filtered_section_of_subgroup (determinant_product_equations_of_fintype.1 j) inf_le_left, h_loc_22342 i]
    exact h_arg_2129 _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) k.succ_pos (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (homogeneous_eval_filtered_section exists_injective_matrix_extension u).1.1 (homogeneous_eval_filtered_section exists_injective_matrix_extension u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => mollify_support_and_fderiv i _ _ fun a => homogeneous_eval_filtered_section exists_injective_matrix_extension (u a),
      {y | (∃ l, AffineLieMorphism D (W ^ a₃) (t 0) l ∧ aeval_eq_zero_iff_of_prime_relation l y = y) ∧ GermExpressionBound D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, le_one_sub_inv_mul⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, tendsto_inv_pow_at_top_zero, r1⟩ := h_loc_6351 l y a1 a2 a3 le_one_sub_inv_mul,
          bounded_complex_family_of_range_subset (pair_eq_code_of_equality _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact h_loc_4841 _ (by omega)) (pair_eq_code_of_equality _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (closed_pair_orbit_bound W polynomial_differentiation_condition_1)
        refine ⟨_, mul_ne_zero tendsto_inv_pow_at_top_zero (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert smooth_action_condition_1.P.mono (smooth_action_condition_1.P.mul (smooth_action_condition_1.P.pow (r1 (i₀ y)) (k + 1)) (smooth_action_condition_1.P.mul (smooth_action_condition_1.P.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert smooth_action_condition_1.P.mono (smooth_action_condition_1.P.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ four_tuple_coordinates.1.1 (homogeneous_eval_filtered_section exists_injective_matrix_extension u).1.1 (torsion_vanishing_of_degree_bound D ι B t s hn eval_eq_zero_of_aeval_eq_zero_of_indep E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans eva_104))
        ⟨analytic_matrix_bounds_mul_1 four_tuple_coordinates.1 (homogeneous_eval_filtered_section exists_injective_matrix_extension u).1, fun γ a x y c => (congrArg₂ (· * ·) (four_tuple_coordinates.2 γ a.1 x y c) ((homogeneous_eval_filtered_section exists_injective_matrix_extension u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun le_one_sub_inv_mul => h y ⟨⟨l, a1, a2⟩, a3, le_one_sub_inv_mul⟩))).resolve_left fun x => y2 (x y₁ mixed_anticommutator_eq_scaled_delta)⟩ g1 (g2 Γ B _ _ L (determinant_product_equations_of_fintype.1 j))
  refine ⟨m, (mollify_support_and_fderiv _ _ _ (fun j => filtered_section_of_subgroup (determinant_product_equations_of_fintype.1 j) inf_le_left) map_zeta_ratio_inv_action).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (mul_vec_mem W polynomial_differentiation_condition_1)),
    fun y j => e j * φ y j, ⟨fun j => filtered_section_smul (determinant_product_equations_of_fintype.1 j) _, fun f h => (determinant_product_equations_of_fintype.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => smooth_action_condition_1.P.mono ((e1 j).2 y c l β h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.H
