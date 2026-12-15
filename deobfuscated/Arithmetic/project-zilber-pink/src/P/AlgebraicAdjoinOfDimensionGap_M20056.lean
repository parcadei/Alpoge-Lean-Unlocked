import P.ExistsUniformResidueBound_M76108
import P.ExistsExponentialCountingParameters_M64142
import P.HomIntertwinesAd_M13423
import P.OneMatrixAction_M12715
import P.LieNormBound_M15518

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Std
open Matrix Complex Filter Topology finite_scale_index.polynomial_differentiation_condition_1
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData BoundedCentralizerWitness theta_relation_ideal_1 saturated_subfield_valuation_obstruction valuative_differential_condition bounded_presentation_embedding determinant_product_equations GermExpressionBound)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 differential_height_family_condition)
open L (exists_congruent_lift_of_small_coordinates)
open L (matrix_transform_mul_1 trace_ratio_one hom_intertwines_ad canonical_heights lift_mul_inv_and_inv_mul)
open W (matrix_sequence_congruence)
open analytic_on_complex_ball.P (automorphism_of_congruent_lift matrix_action_mem_of_maps_le norm_leading_coeff_mul_le rebase_carrier)
variable {D₀ D D' : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n} {x y : complex_coordinate_condition D.n ℝ} {l t α : transform_compatible D.n ℚ} {B Z : ℕ}

theorem intertwining_integral_transform {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ} {N X : ℕ} (b : bounded_presentation_embedding D₀ D' ι' N X) {t₀ : transform_compatible D₀.n ℚ}
    {t' : transform_compatible D'.n ℚ} {g : Matrix (Fin D.n) (Fin D'.n) ℝ} (a : t * ι = ι * t₀ ∧ ∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω)
    (a' : t' * ι' = ι' * t₀ ∧ ∀ ω ∈ matrix_sequence_congruence D', ω * t' = t' * ω) (e : g * exists_positive_trace_ratio ι' = exists_positive_trace_ratio ι)
    (h : ∀ ω ∈ matrix_sequence_congruence D', ∃ ω' ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), g * bifiltration_and_deriv_compatibility_of_over ω = ω' * g) : exists_positive_trace_ratio t * g = g * exists_positive_trace_ratio t' := by
  have k := b.2.2.2.2.2.trans ((Submodule.span_le (p := LinearMap.ker ((exists_positive_trace_ratio t * g - g * exists_positive_trace_ratio t').mulVecLin.restrictScalars ℚ ∘ₗ
      (Algebra.linearMap ℚ ℝ).compLeft _))).2 (by
    rintro _ ⟨ω, x, w, rfl⟩
    obtain ⟨ω', w', e'⟩ := h ω w
    have c : ω' * exists_positive_trace_ratio t = exists_positive_trace_ratio t * ω' := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (exists_positive_trace_ratio t))
      (LinearMap.mulLeft ℝ (exists_positive_trace_ratio t)))).2 (Set.forall_mem_image.2 fun z m => (matrix_transform_mul_1 z t).symm.trans
        ((congrArg exists_positive_trace_ratio (a.2 z m)).trans (matrix_transform_mul_1 t z))) w'
    change (exists_positive_trace_ratio t * g - g * exists_positive_trace_ratio t') *ᵥ cartier_operator_of_perfect_field (ω *ᵥ ι' *ᵥ x) = 0
    rw [mulVec_mulVec, show cartier_operator_of_perfect_field ((ω * ι') *ᵥ x) = exists_positive_trace_ratio (ω * ι') *ᵥ cartier_operator_of_perfect_field x from funext fun i => by simp [cartier_operator_of_perfect_field, exists_positive_trace_ratio, mulVec, dotProduct],
      mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc g, ← matrix_transform_mul_1, ← Matrix.mul_assoc t', ← a'.2 ω w, Matrix.mul_assoc ω, a'.1,
      matrix_transform_mul_1, matrix_transform_mul_1, matrix_transform_mul_1, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, show g * exists_positive_trace_ratio ω = _ from e',
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, e, ← matrix_transform_mul_1, ← a.1, matrix_transform_mul_1, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c, sub_self, zero_mulVec]))
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have : (exists_positive_trace_ratio t * g - g * exists_positive_trace_ratio t') *ᵥ cartier_operator_of_perfect_field (Pi.single j 1) = 0 := k (Submodule.mem_top (x := Pi.single j 1))
  rw [show cartier_operator_of_perfect_field (Pi.single j 1) = Pi.single j 1 from funext fun i => by by_cases e : i = j <;> simp [cartier_operator_of_perfect_field, e], mulVec_single_one] at this
  exact congrFun this i
theorem structure_matrix_involution (a : D.OrderedFamilyIso D l) (e : l * l = 1) : differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over l) ∧ bifiltration_and_deriv_compatibility_of_over l * bifiltration_and_deriv_compatibility_of_over l = 1 :=
  have k := (matrix_transform_mul_1 l l).symm.trans ((congrArg exists_positive_trace_ratio e).trans trace_ratio_one)
  ⟨⟨⟨isUnit_det_of_right_inverse k, hom_intertwines_ad a.2.2⟩, a.2.2.2⟩, k⟩
theorem exists_generators_and_derivations (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (gp : prime_power_residue_ring) (st : saturated_subfield_valuation_obstruction) (exists_valuation_comparison_family : polynomial_extension_criterion) (eval_eq_zero_of_aeval_eq_zero_of_indep : integral_differentiability_condition) {η : ℝ} (eta_pos : 0 < η) :
    local_section_map_property fun c D _ y t => ∃ c₁ ≤ c, right_index_finset c₁ η D y fun i => bifiltration_and_deriv_compatibility_of_over (t i) := fun D₀ y₀ t₀ C n => by
  have : ∀ m, ∃ c, ∀ D ι X t, valuative_differential_condition D → D.n = m → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → right_index_finset c η D (aeval_eq_zero_iff_of_prime_relation ι y₀) fun i => bifiltration_and_deriv_compatibility_of_over (t i) := fun m => by
    by_cases h : ∃ D ι X t, valuative_differential_condition D ∧ D.n = m ∧ bounded_presentation_embedding D₀ D ι X X ∧ determinant_product_equations D ι t₀ t
    swap
    · exact ⟨0, fun D ι X t a b c d => absurd ⟨D, ι, X, t, a, b, c, d⟩ h⟩
    obtain ⟨D', ι', X', t', a, rfl, b, d⟩ := h
    obtain ⟨_, _, -, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D₀ y₀ t₀ C D'.n
    obtain ⟨-, ⟨hy, -⟩, evr_100, blm_100⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D' ι' X' t' a le_rfl b d
    obtain ⟨c, hc⟩ := exists_uniform_involution_bound cn tr gp st (norm_leading_coeff_mul_le hy) (fun i => bifiltration_and_deriv_compatibility_of_over (t' i)) eta_pos (fun i => let r := structure_matrix_involution (blm_100 i).1 (blm_100 i).2.1
      ⟨⟨r.1.1, fun y m => (rebase_carrier hy).ge (r.1.2 y ((rebase_carrier hy).le m))⟩, r.2, (blm_100 i).2.2.1⟩) evr_100
    refine ⟨c, fun D ι X t a' e b' d' => ?_⟩
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := exists_valuation_comparison_family D₀ D' ι' D ι _ _ _ _ C.exists_limit_polynomial_system.1 a a' b b' e.symm
    have k : g *ᵥ aeval_eq_zero_iff_of_prime_relation ι' y₀ = aeval_eq_zero_iff_of_prime_relation ι y₀ := (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y₀) g2)
    exact k ▸ hc D g _ ⟨g1.1, g1.2.1, g1.2.2.1, k.symm ▸ b'.2.2.2.1 _ C.exists_limit_polynomial_system.2.2.2⟩ fun i => intertwining_integral_transform b (d' i) (d i) g2 lift_compatibility_of_intertwining
  choose c hc using this
  exact ⟨(Finset.range (n + 1)).sup c, (), trivial, fun D ι X t a l b d => ⟨_, Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    hc _ D ι X t a rfl b d⟩⟩

theorem algebraic_adjoin_of_dimension_gap (h : γ ∈ D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ := (((canonical_heights D 3).1 γ).1 h).1
theorem base_change_matrix_eq (γ : matrix_transformation_group D.n) : exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) = exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem real_cast_mem_centralizer (split_frame_polynomial_bound : differential_integrality_property) (s : valuative_differential_condition D) (h : γ ∈ D.norm_kronecker_eq_mul 3) : exists_congruent_lift_of_small_coordinates ℝ γ ∈ BoundedCentralizerWitness D := by
  choose A hA using (((canonical_heights D 3).1 γ).1 h).2
  exact base_change_matrix_eq γ ▸ split_frame_polynomial_bound D _ 1 s ((canonical_heights D 3).2 γ (algebraic_adjoin_of_dimension_gap h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [pairing_condition_of_abs_det_le, Matrix.one_apply, this])
theorem affine_lie_morphism_conj (gp : prime_power_residue_ring) (h : γ ∈ D.norm_kronecker_eq_mul 3) (g : exists_congruent_lift_of_small_coordinates ℝ γ ∈ BoundedCentralizerWitness D) (m : AffineLieMorphism D B t l) : AffineLieMorphism D B t (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, q, q0, bracket_quadratic_form_le, a3⟩, e⟩ := m
  have k := ((gp D).2.2.1 _ g).2.2 _ a2
  rw [← base_change_matrix_eq, show bifiltration_and_deriv_compatibility_of_over α = exists_positive_trace_ratio α from rfl, ← matrix_transform_mul_1] at k
  refine ⟨pairing_condition_of_abs_det_le γ * α, ⟨⟨(rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1)).trans a1.1, rfl,
    L.SurjectiveParabolicLieEndomorphism.mul (L.mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap h)) a1.2.2.1, ((gp D).2.2.1 _ k).1.2⟩, k, q, q0, bracket_quadratic_form_le, fun i j => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le γ⁻¹), show pairing_condition_of_abs_det_le γ⁻¹ * pairing_condition_of_abs_det_le γ = 1 from (lift_mul_inv_and_inv_mul γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
  rw [mul_apply]
  exact Finset.sum_induction _ (fun r : ℚ => r.den ∣ q) (fun a b p p' => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd p p'))
    (one_dvd q) fun p _ => (Rat.mul_den_dvd _ _).trans (by simpa [pairing_condition_of_abs_det_le] using a3 p j)
theorem quadratic_form_nonneg_of_mem (h : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D y v := (analytic_on_complex_ball.P.field_range_le_of_ratios_generate h).2.posSemidef.dotProduct_mulVec_nonneg v
theorem wronskian_valuation_bounds_mono_2 {Z' : ℕ} (h : WronskianValuationBounds D Z y) (l : Z ≤ Z') : WronskianValuationBounds D Z' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (quadratic_form_nonneg_of_mem h.1 _))⟩
theorem wronskian_bounds_arithmetic_action (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : WronskianValuationBounds D Z y) : WronskianValuationBounds D Z (arithmeticAction_1 γ y) := ⟨matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h) m.1, fun a n => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  have := m.2 (γ⁻¹.1 *ᵥ a) fun z => n (by rw [← e, z, mulVec_zero])
  rwa [← quadratic_forms_eq_sum_embeddings, ← quadratic_pairing_invariant_1 (automorphism_of_congruent_lift (algebraic_adjoin_of_dimension_gap h)), show exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ a)) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ.1 *ᵥ γ⁻¹.1 *ᵥ a)) from funext fun i => by
    generalize γ⁻¹.1 *ᵥ a = b; simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct], e] at this⟩
theorem wronskian_of_subspace_distance (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : finite_fiber_closure) : homogeneous_point_criterion_1 fun c D => ∀ Z x y, WronskianValuationBounds D Z y → SubspaceDivisorData D 1 x y → WronskianValuationBounds D (2 ^ c * Z) x := fun n =>
  (nm n).imp fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (quadratic_form_nonneg_of_mem k.1 _)))
      Z.cast_nonneg
    rw [← ((exists_bounded_integer_kernel_generators D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show deriv_div_sub_of_eigenvectors D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem fin (h : y ∈ D.X) (r : ℝ) : {γ ∈ D.norm_kronecker_eq_mul 3 | SubspaceDivisorData D r (arithmeticAction_1 γ y) y}.Finite := by
  obtain ⟨C, C0, b⟩ := analytic_on_complex_ball.P.exists_arithmetic_entry_bound (D := D) L.lie_norm_bound
  obtain ⟨μ, _, mu_ne_zero, -, a⟩ := exists_rescaled_parameter_bounds h
  obtain ⟨R, hR⟩ := exists_nat_ge (C * ((1 + ‖y‖) * (1 + (‖y‖ + √(r ^ 2 / μ)))))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).preimage (f := fun γ : matrix_transformation_group D.n => γ.1)
    Units.val_injective.injOn).subset fun γ m i j => abs_le.1 ?_
  have k := Real.le_sqrt_of_sq_le ((le_div_iff₀' mu_ne_zero).2 ((a _).1.trans m.2.2))
  exact_mod_cast (b γ (algebraic_adjoin_of_dimension_gap m.1) y h i j).trans (le_trans (by gcongr; linarith [norm_sub_norm_le (arithmeticAction_1 γ y) y]) hR)
theorem exists_uniform_integral_span_bound {S B X k Z c₁ c a w b e : ℕ} (h : X + k + Z + 2 ≤ S) (l : c₁ ≤ c) (p : S ^ (c + (2 * a + 1) + (a + c + 4) * w + e) ≤ B) :
    (X + (2 ^ a * Z + c₁ * k ^ 2) + 2) ^ w ≤ B ∧ 2 ^ a * (2 ^ a * Z) ≤ B ∧ S ≤ B ∧ X + ((X + B + 2) ^ b + B) + 2 ≤ B ^ (2 * b + 3) := by
  have s : ∀ {i j}, i ≤ j → S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega)
  have com_109 : 2 ^ a ≤ S ^ a := Nat.pow_le_pow_left (by omega) a
  have shifted_commutator_sandwich_eq_zero : 2 ^ a * Z ≤ S ^ (a + 1) := Nat.mul_le_mul com_109 (by omega)
  have mul_106 : c₁ * k ^ 2 ≤ S ^ (c + 2) := pow_add S c 2 ▸ Nat.mul_le_mul (l.trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_left (by omega) 2)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : S ≤ B := (Nat.le_self_pow (by omega) S).trans p
  have scaled_product_le_scaled_sq : S ^ (a + c + 2) * 2 ^ 2 ≤ S ^ (a + c + 4) := pow_add S (a + c + 2) 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have connected_invariant_open_comparison : B * 2 ≤ B ^ 2 := sq B ▸ Nat.mul_le_mul_left _ (by omega)
  have card_orthogonal_set_le : B ^ (2 * b + 2) * 2 ≤ B ^ (2 * b + 3) := Nat.mul_le_mul_left _ (by omega)
  have differential_generating_system_seven := (Nat.pow_le_pow_left (show X + B + 2 ≤ B ^ 2 by omega) b).trans ((pow_mul B 2 b).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)))
  have differential_generating_system_2 : B ^ 2 ≤ B ^ (2 * b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(Nat.pow_le_pow_left (m := S ^ (a + c + 4)) ?_ w).trans ((pow_mul _ _ _).ge.trans ((s (by omega)).trans p)),
    (Nat.mul_le_mul com_109 shifted_commutator_sandwich_eq_zero).trans ((pow_add _ _ _).ge.trans ((s (by omega)).trans p)), ad_mul_vec_eq_inclusion_mul_ad_mul_projection, by omega⟩
  have := Nat.le_self_pow (n := a + c + 2) (by omega) S
  have := s (show a + 1 ≤ a + c + 2 by omega)
  have := s (show c + 2 ≤ a + c + 2 by omega)
  omega
theorem filtered_section_of_local_factorization (cn : smooth_continuity_condition_2) {Γ : Subgroup (matrix_transformation_group D.n)} {k : ℕ} {u : complex_coordinate_condition D.n ℝ → ℂ} {c : ℝ} (h : D.DifferentiablePointGerm u)
    (b : ∀ y ∈ D.X, isi_100 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * u y) : FilteredRationalSection D Γ 1 k u := by
  obtain ⟨C, e, a, -⟩ := (cn D).2.2.2.2
  refine ⟨⟨h, c * |C| ^ k, e * k, fun y m => ?_⟩, fun γ i _ y m => (b y m.1).2 γ i⟩
  obtain ⟨a1, a2, -, a3, -⟩ := a y m.1
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (a3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) a1.le)))).trans ?_
  rw [mul_pow, mul_comm _ (analytic_on_complex_ball.sum_100 D y ^ k), ← mul_assoc, mul_assoc c, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ a1.le a2) two_ne_zero)) (norm_nonneg _)).trans (b y m.1).1) (by positivity)

theorem exists_uniformization_lattice (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (nm : finite_fiber_closure) (exists_valuation_comparison_family : polynomial_extension_criterion) (split_frame_polynomial_bound : differential_integrality_property) (exists_diagonalizing_matrix : coordinate_field_generation) (norm_lt_one_of_trace_bounds : differential_valuation_condition_5) (st : saturated_subfield_valuation_obstruction)
    (eval_eq_zero_of_aeval_eq_zero_of_indep : integral_differentiability_condition) : integral_derivative_condition := fun η eta_pos D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, dyadic_quadratic_valuation_bound⟩ := exists_generators_and_derivations cn tr gp st exists_valuation_comparison_family eval_eq_zero_of_aeval_eq_zero_of_indep eta_pos D₀ y₀ t₀ C n
  obtain ⟨b, _, -, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D₀ y₀ t₀ C n
  obtain ⟨w, _, -, exists_diagonalizing_matrix⟩ := exists_diagonalizing_matrix D₀ y₀ t₀ C n
  obtain ⟨e, norm_lt_one_of_trace_bounds⟩ := norm_lt_one_of_trace_bounds n
  obtain ⟨a, -, exists_rational_intertwiner_of_weight_vanishing⟩ := wronskian_of_subspace_distance exists_bounded_integer_kernel_generators nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l evr_100 blm_100 Γ Y B v k Z f dot_product_ad_eq p T q => ?_⟩
  obtain ⟨c₁, c1, dyadic_quadratic_valuation_bound⟩ := dyadic_quadratic_valuation_bound D ι X t s l evr_100 blm_100
  obtain ⟨-, ⟨hy, -⟩, -, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D ι X t s l evr_100 blm_100
  replace exists_diagonalizing_matrix := exists_diagonalizing_matrix D ι X t s l evr_100 blm_100
  replace norm_lt_one_of_trace_bounds := norm_lt_one_of_trace_bounds D X l s evr_100.2.2.2.2.1
  replace exists_rational_intertwiner_of_weight_vanishing := exists_rational_intertwiner_of_weight_vanishing D l
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_uniform_integral_span_bound (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have closed_pair_orbit_bound := (Nat.pow_le_pow_left transpose_mul_form_eq_form_mul e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have com_109 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize aeval_eq_zero_iff_of_prime_relation ι y₀ = y at *
  have eta_100 := fun γ (m : γ ∈ Γ) => real_cast_mem_centralizer split_frame_polynomial_bound s (v.1 m)
  obtain ⟨-, g1, g2, -, lift_compatibility_of_intertwining⟩ := gp D
  have affine_lie_morphism_of_torsion_fixed : ∀ i l, AffineLieMorphism D B (t i) l → ∃ α ∈ BoundedCentralizerWitness D, bifiltration_and_deriv_compatibility_of_over l * α = α * bifiltration_and_deriv_compatibility_of_over (t i) ∧ α *ᵥ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := fun i l ⟨α, m, e⟩ =>
    have e' : bifiltration_and_deriv_compatibility_of_over l * bifiltration_and_deriv_compatibility_of_over α = bifiltration_and_deriv_compatibility_of_over α * bifiltration_and_deriv_compatibility_of_over (t i) := (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio e).trans (matrix_transform_mul_1 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ y = y from (eval_eq_zero_of_aeval_eq_zero_of_indep i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × transform_compatible D.n ℚ // AffineLieMorphism D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, pairing_condition_of_abs_det_le γ.1 * q.1.2 * pairing_condition_of_abs_det_le γ.1⁻¹), affine_lie_morphism_conj gp (v.1 γ.2) (eta_100 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show pairing_condition_of_abs_det_le 1 * _ * pairing_condition_of_abs_det_le 1⁻¹ = _ by
        rw [inv_one, show pairing_condition_of_abs_det_le 1 = 1 from L.matrix_lift_one, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show exists_congruent_lift_of_small_coordinates ℚ (γ.1 * δ.1) * _ * exists_congruent_lift_of_small_coordinates ℚ (γ.1 * δ.1)⁻¹ =
        exists_congruent_lift_of_small_coordinates ℚ γ.1 * (exists_congruent_lift_of_small_coordinates ℚ δ.1 * _ * exists_congruent_lift_of_small_coordinates ℚ δ.1⁻¹) * exists_congruent_lift_of_small_coordinates ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.lift_mul_eq_lift_add, mul_assoc])) }
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := dyadic_quadratic_valuation_bound k com_109.2.1 Γ {x | WronskianValuationBounds D (2 ^ a * Z) x} {q : Fin 2 × transform_compatible D.n ℚ // AffineLieMorphism D B (t q.1) q.2} (·.1.1)
    (fun q => bifiltration_and_deriv_compatibility_of_over q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := affine_lie_morphism_of_torsion_fixed _ _ q.2
      obtain ⟨z, -, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (lift_compatibility_of_intertwining _ a3.1).2.2.1 x m.1
      have r := (eval_eq_zero_of_aeval_eq_zero_of_indep _).2.2.2.2 B _ q.2
      have r := (structure_matrix_involution r.1 r.2.1).1
      have cm : Commute (bifiltration_and_deriv_compatibility_of_over q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [determinant_product_equations_of_fintype _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← map_zeta_ratio_inv_action], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, bracket_quadratic_form_le, a3⟩, le_one_sub_inv_mul⟩ := exists_diagonalizing_matrix _ h h1 (wronskian_valuation_bounds_mono_2 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, bracket_quadratic_form_le.trans p1, a3⟩, e⟩, rfl, _, a2, (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio e).trans
        (matrix_transform_mul_1 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (quadratic_form_nonneg_of_mem h2.1 _)).trans (le_one_sub_inv_mul v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q bracket_quadratic_form_le x m d => by
      have r := fun i => (eval_eq_zero_of_aeval_eq_zero_of_indep _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, deformed_anticommutator, cubic_parameter_bound⟩ := norm_lt_one_of_trace_bounds ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (wronskian_valuation_bounds_mono_2 (exists_rational_intertwiner_of_weight_vanishing _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨deformed_anticommutator.1, cubic_parameter_bound i⟩, ?_, deformed_anticommutator.1, deformed_anticommutator.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 com_109.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(bracket_quadratic_form_le 0).1, (bracket_quadratic_form_le 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (bracket_quadratic_form_le i).1.subst (motive := fun z => AffineLieMorphism D B (t z) _) (q i).2) ⟨⟨wronskian_valuation_bounds_mono_2 x1.1 closed_pair_orbit_bound, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans closed_pair_orbit_bound, z.2⟩⟩, cubic_parameter_bound, h, h1, fun i => (bracket_quadratic_form_le i).2⟩,
    fun γ m => ⟨eta_100 γ m, fun _ => wronskian_bounds_arithmetic_action (v.1 m), fun x n e => congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image canonical_heights dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ.1 * q.1.2 * pairing_condition_of_abs_det_le γ.1⁻¹) * _ = _
      rw [matrix_transform_mul_1, matrix_transform_mul_1, base_change_matrix_eq, base_change_matrix_eq, mul_assoc, (lift_mul_inv_and_inv_mul γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := affine_lie_morphism_of_torsion_fixed _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, filtered_section_of_local_factorization cn u1 mem_subfield_of_algebraic_sequence, fun x m => (mem_subfield_of_algebraic_sequence x m).1.trans (Nat.cast_le.2 com_109.2.2), fun i l m x n z => triple_sub_one_mul_eq_zero ⟨(i, l), m⟩ x n fun _ => exists_rational_intertwiner_of_weight_vanishing _ _ _ z⟩

end finite_scale_index.is_adjoint_weight_basis.Std
