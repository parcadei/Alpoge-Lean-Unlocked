import P.IterateGrowthBounds_M82290
import P.FinrankAdjoinLeCardOfGaloisLabels_M47652
import P.UniformBoundSelfAdjointIntegralMatrix_M10432

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix SiegelGeometry SiegelGeometry.number_field_prime_condition_16
open scoped Kronecker
variable {g : ℕ}
section
variable {R : Type} [CommRing R] {x y : upper_half_plane_relation g R}
def coefficient_bound_of_algebraic_independence (x : upper_half_plane_relation g R) : upper_half_plane_relation g R := -J (Fin g) R * xᵀ * J (Fin g) R
theorem transpose_mul_symplectic_form (x : upper_half_plane_relation g R) : xᵀ * J (Fin g) R = J (Fin g) R * coefficient_bound_of_algebraic_independence x := by
  rw [coefficient_bound_of_algebraic_independence, ← mul_assoc, ← mul_assoc, mul_neg, J_squared, neg_neg, one_mul]
theorem valuation_control_of_series_evaluation (h : xᵀ * J (Fin g) R = J (Fin g) R * y) : coefficient_bound_of_algebraic_independence x = y := by
  rw [coefficient_bound_of_algebraic_independence, mul_assoc, h, ← mul_assoc, neg_mul, J_squared, neg_neg, one_mul]
theorem total_degree_mul_le_of_add_le (x y : upper_half_plane_relation g R) : coefficient_bound_of_algebraic_independence (x * y) = coefficient_bound_of_algebraic_independence y * coefficient_bound_of_algebraic_independence x :=
  valuation_control_of_series_evaluation (by rw [transpose_mul, mul_assoc, transpose_mul_symplectic_form, ← mul_assoc, transpose_mul_symplectic_form, mul_assoc])
theorem singleton_weight_matrix_equals_diagonal : coefficient_bound_of_algebraic_independence (1 : upper_half_plane_relation g R) = 1 := valuation_control_of_series_evaluation (by simp)
theorem coefficient_transform_neg (x : upper_half_plane_relation g R) : coefficient_bound_of_algebraic_independence (-x) = -coefficient_bound_of_algebraic_independence x := by simp [coefficient_bound_of_algebraic_independence]
theorem coefficient_transform_left_inverse (x : upper_half_plane_relation g R) : coefficient_bound_of_algebraic_independence (coefficient_bound_of_algebraic_independence x) = x := valuation_control_of_series_evaluation (by
  simpa [J_transpose] using (congrArg transpose (transpose_mul_symplectic_form x)).symm)
theorem place_specialization_iff_neg : PlaceSpecialization x ↔ coefficient_bound_of_algebraic_independence x = -x :=
  ⟨fun h => valuation_control_of_series_evaluation (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h), fun h => by rw [PlaceSpecialization, transpose_mul_symplectic_form, h, mul_neg, neg_add_cancel]⟩
theorem row_array_diagonal_iff {Γ : Subring R} (h : x ∈ Γ.matrix) : coefficient_bound_of_algebraic_independence x ∈ Γ.matrix := by
  have : J (Fin g) R ∈ Γ.matrix := by
    rw [← Matrix.map_J _ (Int.castRingHom R)]; exact fun i j => intCast_mem Γ _
  exact mul_mem (mul_mem (neg_mem this) fun i j => h j i) this
theorem conjugation_intertwines_mul {a a' b b' : upper_half_plane_relation g R} (h : x * a = b * x) (p : coefficient_bound_of_algebraic_independence a = a') (q : coefficient_bound_of_algebraic_independence b = b') : coefficient_bound_of_algebraic_independence x * b' = a' * coefficient_bound_of_algebraic_independence x := by
  rw [← p, ← q, ← total_degree_mul_le_of_add_le, ← h, total_degree_mul_le_of_add_le]
end
theorem algebraic_independence_bound (K : Type) [Field K] [CharZero K] (x : upper_half_plane_relation g ℚ) : skew_adjoint_of_hermitian_contraction K (coefficient_bound_of_algebraic_independence x) = coefficient_bound_of_algebraic_independence (skew_adjoint_of_hermitian_contraction K x) := by
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, map_mul, map_mul, map_neg, ← Matrix.map_J _ (Rat.castHom K)]; rfl
theorem transpose_period_matrix_intertwining (l1 : coefficientNorm_1) {τ₁ τ₂ : WittCoordinateLift g} (h₁ : τ₁ ∈ exi_130 g) (h₂ : τ₂ ∈ exi_130 g) {ψ : upper_half_plane_relation g ℝ} (h : ψ * complex_of_rooted_direction_system τ₁ = complex_of_rooted_direction_system τ₂ * ψ) :
    ψᵀ * finite_type_of_open_fiber_point τ₂ = finite_type_of_open_fiber_point τ₁ * coefficient_bound_of_algebraic_independence ψ := by
  have := conjugation_intertwines_mul h (place_specialization_iff_neg.1 ((l1 g).1 _ h₁).2.1) (place_specialization_iff_neg.1 ((l1 g).1 _ h₂).2.1)
  rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, ← mul_neg, ← mul_neg, ← mul_assoc, transpose_mul_symplectic_form, mul_assoc, this, mul_assoc]
def level_period_relation (δ : ℕ) (τ₁ τ₂ : WittCoordinateLift g) : Prop := ∃ 𝔞 : Submodule ℚ (upper_half_plane_relation g ℚ), (∃ φ ∈ 𝔞, IsUnit φ) ∧
  (∀ φ ∈ 𝔞, skew_adjoint_of_hermitian_contraction ℝ φ * complex_of_rooted_direction_system τ₁ = complex_of_rooted_direction_system τ₂ * skew_adjoint_of_hermitian_contraction ℝ φ) ∧ ∀ T, satisfies_polynomial_system_1 T → ∃ φ ∈ 𝔞, satisfies_polynomial_system_1 ((δ : ℚ) • φ) ∧ ∀ ψ ∈ 𝔞, (coefficient_bound_of_algebraic_independence ψ * φ).trace = (coefficient_bound_of_algebraic_independence ψ * T).trace
theorem level_period_relation.arithmeticAction_1 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {δ : ℕ} {τ₁ τ₂ : WittCoordinateLift g} (h₁ : τ₁ ∈ exi_130 g) (h₂ : τ₂ ∈ exi_130 g) (h : level_period_relation δ τ₁ τ₂) (γ₁ γ₂ : GermExpressionBound g) :
    level_period_relation δ (SiegelGeometry.arithmeticAction_1 γ₁.1 τ₁) (SiegelGeometry.arithmeticAction_1 γ₂.1 τ₂) := by
  obtain ⟨𝔞, ⟨φ, a, u⟩, b, c⟩ := h
  have k : ∀ γ : GermExpressionBound g, ∃ x : upper_half_plane_relation g ℚ, satisfies_polynomial_system_1 x ∧ satisfies_polynomial_system_1 (coefficient_bound_of_algebraic_independence x) ∧ coefficient_bound_of_algebraic_independence x * x = 1 ∧ ∀ τ ∈ exi_130 g, skew_adjoint_of_hermitian_contraction ℝ x * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 γ.1 τ) * skew_adjoint_of_hermitian_contraction ℝ x :=
    fun γ => ⟨exists_derivation_over_algebraic_extension γ.1, integer_matrix_satisfies_system _, row_array_diagonal_iff (Γ := (Int.castRingHom ℚ).range) (integer_matrix_satisfies_system _), by
      rw [coefficient_bound_of_algebraic_independence, mul_assoc, mul_assoc, ← mul_assoc _ᵀ, SymplecticGroup.mem_iff'.1 ((exists_square_decomposition_of_quartic g).2.1 γ).1, neg_mul, J_squared, neg_neg],
      fun τ m => by rw [(exists_square_decomposition_of_quartic g).1]; exact (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic ((exists_square_decomposition_of_quartic g).2.1 γ).1 m).2⟩
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := k γ₁
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := k γ₂
  have differential_criterion_of_chordal_bounds := mul_eq_one_comm.1 cubic_parameter_bound
  refine ⟨𝔞.map (LinearMap.mulLeft ℚ y ∘ₗ LinearMap.mulRight ℚ (coefficient_bound_of_algebraic_independence x)), ⟨_, ⟨φ, a, rfl⟩, (IsUnit.of_mul_eq_one_right _ h_le_4472).mul
    (u.mul (.of_mul_eq_one _ cubic_parameter_bound))⟩, ?_, fun T z => ?_⟩
  · rintro _ ⟨φ, a, rfl⟩
    refine ((IsUnit.of_mul_eq_one_right _ cubic_parameter_bound).map (skew_adjoint_of_hermitian_contraction ℝ)).mul_right_cancel ?_
    change skew_adjoint_of_hermitian_contraction ℝ (y * (φ * coefficient_bound_of_algebraic_independence x)) * _ * _ = _ * skew_adjoint_of_hermitian_contraction ℝ (y * (φ * coefficient_bound_of_algebraic_independence x)) * _
    rw [mul_assoc, ← delta_le_initial_mul_pow_two _ h₁, ← mul_assoc, mul_assoc (complex_of_rooted_direction_system _), ← map_mul, mul_assoc y, mul_assoc φ, cubic_parameter_bound, mul_one, map_mul, mul_assoc,
      b φ a, ← mul_assoc, distinguished_value_2 _ h₂, mul_assoc]
  · obtain ⟨φ, a, d, e⟩ := c _ (y2.mul (z.mul x1))
    refine ⟨_, ⟨φ, a, rfl⟩, by simpa using mixed_anticommutator_eq_scaled_delta.mul (d.mul deformed_anticommutator), ?_⟩
    rintro _ ⟨ψ, m, rfl⟩
    change (coefficient_bound_of_algebraic_independence (y * (ψ * coefficient_bound_of_algebraic_independence x)) * (y * (φ * coefficient_bound_of_algebraic_independence x))).trace = (coefficient_bound_of_algebraic_independence (y * (ψ * coefficient_bound_of_algebraic_independence x)) * T).trace
    simp only [total_degree_mul_le_of_add_le, coefficient_transform_left_inverse, mul_assoc, ← mul_assoc (coefficient_bound_of_algebraic_independence y) y, h_le_4472, one_mul]
    rw [trace_mul_comm x, trace_mul_comm x]
    simp only [mul_assoc, cubic_parameter_bound, mul_one, e ψ m]
theorem count_1 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (red : SiegelGeometry.valuation_reduction_principle) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (determinant_product_equations_of_pos : binary_relation_polynomials) (det_102 : obs_100) (g : ℕ) : ∃ c : ℕ, ∀ δ, 0 < δ →
    ∀ τ₁ ∈ exi_130 g, ∃ F : Finset (WittCoordinateLift g), F.card ≤ (δ + 2) ^ c ∧ ∀ τ₂ ∈ exi_130 g, level_period_relation δ τ₁ τ₂ → ∃ γ : GermExpressionBound g, SiegelGeometry.arithmeticAction_1 γ.1 τ₂ ∈ F := by
  obtain ⟨c₀, c0, red⟩ := red g
  obtain ⟨c₁, c1, determinant_product_equations_of_pos⟩ := determinant_product_equations_of_pos g c₀ c0
  obtain ⟨c₂, c2, s1⟩ := s1 (power_series_order_ideal g) c₁ c1
  have curve_point_vanishing_of_fiber_hypotheses := lt_min c1 c2
  obtain ⟨C, uniform_bound_self_adjoint_integral_matrix⟩ := finite_scale_index.R.uniform_bound_self_adjoint_integral_matrix det_102 (power_series_order_ideal g × power_series_order_ideal g) (pow_pos curve_point_vanishing_of_fiber_hypotheses 2)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨c, hc⟩ := exists_simple_lie_algebra_realization (((2 * (Polynomial.C A * (Polynomial.X * (Polynomial.X * Polynomial.C (Fintype.card (power_series_order_ideal g × power_series_order_ideal g))) + 1)) + 1) ^
    Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) ^ Fintype.card (power_series_order_ideal g × power_series_order_ideal g))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : IterateGrowthBounds _ fun τ => Med_100 c₀ τ ∧ level_period_relation δ (SiegelGeometry.arithmeticAction_1 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.arithmeticAction_1 exists_square_decomposition_of_quartic h₁ h₂ _ _⟩⟩
  generalize SiegelGeometry.arithmeticAction_1 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + 1) = X
  have : ∀ τ, Med_100 c₀ τ ∧ level_period_relation δ τ₁ τ → ∃ M : Matrix (power_series_order_ideal g × power_series_order_ideal g) (power_series_order_ideal g × power_series_order_ideal g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, real_matrix_of_int M *ᵥ w = elliptic_quotient_parameter T → T * complex_of_rooted_direction_system τ₁ = complex_of_rooted_direction_system τ * T) ∧ ∃ φ w, IsUnit φ ∧ real_matrix_of_int M *ᵥ w = elliptic_quotient_parameter φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 spe_100 using fun q : power_series_order_ideal g × power_series_order_ideal g => e (finite_type_countable_fibre_relations (single q.1 q.2 1)) (integer_matrix_satisfies_system _)
    choose Z int_109 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (power_series_order_ideal g × power_series_order_ideal g) (power_series_order_ideal g × power_series_order_ideal g) ℝ, P = Matrix.of fun p q => elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : real_matrix_of_int (Matrix.of fun p q : power_series_order_ideal g × power_series_order_ideal g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [real_matrix_of_int, finite_type_countable_fibre_relations, hP, elliptic_quotient_parameter] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (int_109 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((mul_vec_eq_zero_of_det_ne_zero _ (power_series_order_ideal g) _ _ _ curve_point_vanishing_of_fiber_hypotheses ((mul_vec_eq_zero_of_det_ne_zero _ (power_series_order_ideal g) _ _ _ c1 (determinant_product_equations_of_pos τ r).1).1 _ curve_point_vanishing_of_fiber_hypotheses (min_le_left _ _))).2 _ _
      ((mul_vec_eq_zero_of_det_ne_zero _ (power_series_order_ideal g) _ _ _ c2 (s1 _ _ (determinant_product_equations_of_pos τ₁ r₁).1).2).1 _ curve_point_vanishing_of_fiber_hypotheses (min_le_right _ _))).1
    have coordinate_field_condition_reindex := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ ψ) ᵥ* (finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ₁)⁻¹ * P) = elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ ψ) ᵥ* (finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := kronecker_pairing_eq_trace p1 (transpose_period_matrix_intertwining l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (skew_adjoint_of_hermitian_contraction ℝ (φ q))).trans ?_
      rw [← algebraic_independence_bound, ← map_mul, trace_rat_cast_matrix, spe_100 q ψ m, ← trace_rat_cast_matrix, map_mul, algebraic_independence_bound, ← this,
        show elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ (finite_type_countable_fibre_relations (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [elliptic_quotient_parameter, finite_type_countable_fibre_relations]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [elliptic_quotient_parameter, finite_type_countable_fibre_relations, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ₁)⁻¹ = G at w coordinate_field_condition_reindex k
    have s : Gᵀ = G := coordinate_field_condition_reindex.1
    have shifted_commutator_sandwich_eq_zero : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have mul_106 : Pᵀ * G = G * P := by
      have := congrArg transpose shifted_commutator_sandwich_eq_zero
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, shifted_commutator_sandwich_eq_zero, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := finite_scale_index.R.exists_nat_trace_of_idempotent (coordinate_field_condition_reindex.isUnit.mul_left_cancel (by rw [← mul_assoc, ← mul_106, mul_assoc, shifted_commutator_sandwich_eq_zero]) : P * P = P)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : P * P = P := coordinate_field_condition_reindex.isUnit.mul_left_cancel (by rw [← mul_assoc, ← mul_106, mul_assoc, shifted_commutator_sandwich_eq_zero])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ φ₀), u.map (skew_adjoint_of_hermitian_contraction ℝ), ?_⟩
    · have := uniform_bound_self_adjoint_integral_matrix G _ 1 1 _ (δ * (δ * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + 1) (one_mul 1) (by simpa [real_matrix_of_int] using w) coordinate_field_condition_reindex.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, mul_106, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, trace_smul, trace_smul, deriv_eq_sub_base_value, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • skew_adjoint_of_hermitian_contraction ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, elliptic_quotient_parameter, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← mul_106, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit coordinate_field_condition_reindex.isUnit this
  choose! f f1 f2 map_ring_bifiltration_exp_mul_exp using this
  refine growth_bounds_of_inj_on (iterate_growth_pi fun _ => iterate_growth_pi fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := map_ring_bifiltration_exp_mul_exp τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))

end finite_scale_index.ClosedProjectiveEmbedding
