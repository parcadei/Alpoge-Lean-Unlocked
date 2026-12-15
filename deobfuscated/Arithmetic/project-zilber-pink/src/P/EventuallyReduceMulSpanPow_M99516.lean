import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.AlgebraicAdjoinOfDimensionGap_M23200

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at.ConjugateIntegralOrder
open Matrix finite_scale_index.fib_100 finite_scale_index.fib_100.coordinate_neighborhood
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal GermExpressionBound PlaceSpecialization exists_derivation_over_algebraic_extension toR)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound rel_index_bound_and_finite_cover eval_sum_elim_eq_algebra_map_mul spe_100 is_projective_tensor_power IteratedIdealBounds rational_block_condition block_coordinate_linearity_and_recovery matrix_translation_half_bound upper_half_plane_action_laws low laurent_series_compatible quotient_curve_label algebraic_descent_of_valuation_tests theta_coordinate_value_pow_four_transform toC)
variable {g r : ℕ} {c c' t : ℚ} {a a' : upper_half_plane_relation g ℚ} {v v' u b : is_projective_tensor_power g r ℚ} {S S' : IteratedIdealBounds r ℚ}

theorem compressed_linear_combination (j : Fin r) (h : ∀ u : is_projective_tensor_power g r ℚ, a * u = a' * u) : a = a' := by
  ext i k
  simpa using congrFun₂ (h (single k j 1)) i j
theorem faithful_killing_representation (h : ∀ q : is_projective_tensor_power g r ℚ, (vᵀ * J (Fin g) ℚ * q).trace = (v'ᵀ * J (Fin g) ℚ * q).trace) : v = v' := by
  have := congrArg (· * J (Fin g) ℚ) (ext_iff_trace_mul_right.2 h)
  simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj, transpose_inj] using this
theorem transcendence_under_algebraic_extension (h : S.IsSymm) (p q : is_projective_tensor_power g r ℚ) : (S * bilinear_operation_bound p q).trace = -2 * ((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
  have e : (S * (qᵀ * J (Fin g) ℚ * p)).trace = -((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
    rw [trace_mul_comm, ← trace_transpose, Matrix.mul_assoc, transpose_mul, transpose_mul qᵀ, J_transpose, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [bilinear_operation_bound, Matrix.mul_sub, trace_sub, e, transpose_mul, h.eq]
  simp only [Matrix.mul_assoc]
  ring
theorem polynomial_expression_bound_map_of_monomials (j : Fin r) (α : is_projective_tensor_power g r ℚ →ₗ[ℚ] is_projective_tensor_power g r ℚ) (h : ∀ m : IteratedIdealBounds r ℚ, m.IsSymm → ∀ p, α (p * m) = α p * m) (p : is_projective_tensor_power g r ℚ) :
    α p = (of fun i k => α (single k j 1) i j : upper_half_plane_relation g ℚ) * p := by
  have s : ∀ (k : Fin r) (p : is_projective_tensor_power g r ℚ), α (p * (single j k 1 : IteratedIdealBounds r ℚ)) = α p * (single j k 1 : IteratedIdealBounds r ℚ) := fun k p => by
    by_cases e : j = k
    · exact h _ (by simp [IsSymm, e]) p
    · have : (single j k 1 : IteratedIdealBounds r ℚ) = single j j 1 * (single j k 1 + single k j 1) := by simp [mul_add, e]
      rw [this, ← Matrix.mul_assoc, h _ (by simp [IsSymm, add_comm]), h _ (by simp [IsSymm]),   Matrix.mul_assoc]
  induction p using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => rw [map_add, a, b, Matrix.mul_add]
  | h_std_basis i k x =>
    have : (single i k x : is_projective_tensor_power g r ℚ) = x • ((single i j 1 : is_projective_tensor_power g r ℚ) * (single j k 1 : IteratedIdealBounds r ℚ)) := by simp
    conv_lhs => rw [this, map_smul, s]
    ext a b
    by_cases e : b = k <;> simp [e, mul_comm]
def complex_coordinate_components : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] is_projective_tensor_power g r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => spe_100 g r (.inl i)) fun j => spe_100 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pS : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] IteratedIdealBounds r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => spe_100 g r (.inr (.inl i))) fun j => spe_100 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem projective_coordinates_eq : complex_coordinate_components (bounded_aeval_of_common_denominator c a v S) = v := by ext; change bounded_aeval_of_common_denominator c a v S _ _ = _; simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]
theorem projection_bounded_eval : pS (bounded_aeval_of_common_denominator c a v S) = S := by ext; change bounded_aeval_of_common_denominator c a v S _ _ = _; simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]
theorem bilinear_zero_and_self : bilinear_operation_bound v 0 = 0 := by simp [bilinear_operation_bound]
theorem dependent_of_analytic_membership : PlaceSpecialization (0 : upper_half_plane_relation g ℚ) := by simp [PlaceSpecialization]
structure SurjectiveParabolicLieEndomorphism (φ : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ) : Prop where
  par : ∀ A, rational_block_condition A → rational_block_condition (φ A)
  exists_integral_commutator_expansion : ∀ A B, rational_block_condition A → rational_block_condition B → φ (A * B - B * A) = φ A * φ B - φ B * φ A
  lie_bracket_intertwining : ∀ B, rational_block_condition B → ∃ A, rational_block_condition A ∧ φ A = B
  fix : ∀ S : IteratedIdealBounds r ℚ, S.IsSymm → φ (bounded_aeval_of_common_denominator 0 0 0 S) = bounded_aeval_of_common_denominator 0 0 0 S
section
variable (M : block_coordinate_linearity_and_recovery)
include M
theorem inj : bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1
theorem auxiliary_polynomial_substitution_1 (v v' : is_projective_tensor_power g r ℚ) : (bilinear_operation_bound v v').IsSymm := ((M g r).1 ℚ 0 0 0 0 0 v v' 0 0).2.2.2.1
theorem exists_integral_commutator_expansion (p : PlaceSpecialization a) (p' : PlaceSpecialization a') : bounded_aeval_of_common_denominator c a v S * bounded_aeval_of_common_denominator c' a' v' S' - bounded_aeval_of_common_denominator c' a' v' S' * bounded_aeval_of_common_denominator c a v S =
    bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S') :=
  ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p'
theorem evr_100 (p : PlaceSpecialization a) : bounded_aeval_of_common_denominator t a v S * bounded_aeval_of_common_denominator 0 0 u S' - bounded_aeval_of_common_denominator 0 0 u S' * bounded_aeval_of_common_denominator t a v S = bounded_aeval_of_common_denominator 0 0 (a * u - t • u) (bilinear_operation_bound v u - (2 * t) • S') := by
  rw [exists_integral_commutator_expansion M p dependent_of_analytic_membership]; simp
theorem blm_100 (p : PlaceSpecialization a) : bounded_aeval_of_common_denominator t a v S * bounded_aeval_of_common_denominator 1 0 b S' - bounded_aeval_of_common_denominator 1 0 b S' * bounded_aeval_of_common_denominator t a v S =
    bounded_aeval_of_common_denominator 0 0 (a * b + v - t • b) (bilinear_operation_bound v b + (2 : ℚ) • S - (2 * t) • S') := by
  rw [exists_integral_commutator_expansion M p dependent_of_analytic_membership]; simp
theorem add : bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 ℚ c c' 1 a a' v v' S S').1
theorem smul : t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) := by
  have z : bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) (0 : is_projective_tensor_power g r ℚ) 0 = 0 := by simpa using ((M g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simpa [z] using ((M g r).1 ℚ 0 c t 0 a 0 v 0 S).1
theorem exists_bounded_integral_realization {A : upper_half_plane_relation (g + r) ℚ} : rational_block_condition A ↔ ∃ c a v S, PlaceSpecialization a ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator c a v S :=
  ⟨fun ⟨p, c, q⟩ => ⟨-c, ((M g r).2.1 ℚ A (-c)).1 ⟨p, by simpa using q⟩⟩,
    fun ⟨c, q⟩ => let ⟨p, q⟩ := ((M g r).2.1 ℚ A c).2 q; ⟨p, _, q⟩⟩
theorem P (c : ℚ) (v : is_projective_tensor_power g r ℚ) (p : PlaceSpecialization a) (q : S.IsSymm) : rational_block_condition (bounded_aeval_of_common_denominator c a v S) := (exists_bounded_integral_realization M).2 ⟨c, a, v, S, p, q, rfl⟩
def projective_matrix_linear_map : is_projective_tensor_power g r ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ :=
  ⟨⟨fun v => bounded_aeval_of_common_denominator 0 0 v 0, fun v w => by rw [add M]; simp⟩, fun t v => by rw [smul M]; simp⟩
variable (j : Fin r) {φ : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} (h : SurjectiveParabolicLieEndomorphism φ)
include j h
theorem E (c : ℚ) (v : is_projective_tensor_power g r ℚ) (p : PlaceSpecialization a) (q : S.IsSymm) : ∃ a' v' S', PlaceSpecialization a' ∧ S'.IsSymm ∧ φ (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator c a' v' S' := by
  obtain ⟨c', a', v', S', p', q', e⟩ := (exists_bounded_integral_realization M).1 (h.par _ (P M c v p q))
  have := h.exists_integral_commutator_expansion _ _ (P M c v p q) (P M 0 0 dependent_of_analytic_membership isSymm_one)
  rw [e, h.fix _ isSymm_one, evr_100 M p, evr_100 M p'] at this
  simp only [Matrix.mul_zero, smul_zero, sub_zero, bilinear_zero_and_self, zero_sub] at this
  rw [h.fix _ (isSymm_one.smul _).neg, inj M] at this
  obtain rfl : c = c' := by simpa using congrFun₂ this.2.2.2 j j
  exact ⟨a', v', S', p', q', e⟩
theorem is_compatible_lie_extension (v : is_projective_tensor_power g r ℚ) : ∃ v' S', φ (bounded_aeval_of_common_denominator 0 0 v 0) = bounded_aeval_of_common_denominator 0 0 v' S' := by
  obtain ⟨a, v', S', p, q, e⟩ := E M j h 0 v dependent_of_analytic_membership isSymm_zero
  have D : ∀ b (u : is_projective_tensor_power g r ℚ), PlaceSpecialization b → (b * a - a * b) * a - a * (b * a - a * b) = 0 ∧
      (b * a - a * b) * v' - a * (b * v' - a * u) = 0 := fun b u pb => by
    obtain ⟨y, filtered_coefficient_height_estimate, specialize_coefficients⟩ := h.lie_bracket_intertwining _ (P M 0 u pb isSymm_zero)
    obtain ⟨t, a₀, v₀, S₀, p₀, q₀, rfl⟩ := (exists_bounded_integral_realization M).1 filtered_coefficient_height_estimate
    have shifted_commutator_sandwich_eq_zero := h.exists_integral_commutator_expansion _ _ filtered_coefficient_height_estimate (P M 0 v dependent_of_analytic_membership isSymm_zero)
    rw [evr_100 M p₀, smul_zero, sub_zero] at shifted_commutator_sandwich_eq_zero
    have mul_106 := h.exists_integral_commutator_expansion _ _ (P M 0 (a₀ * v - t • v) dependent_of_analytic_membership (auxiliary_polynomial_substitution_1 M v₀ v)) (P M 0 v dependent_of_analytic_membership isSymm_zero)
    rw [evr_100 M dependent_of_analytic_membership, shifted_commutator_sandwich_eq_zero, specialize_coefficients, e, exists_integral_commutator_expansion M pb p, exists_integral_commutator_expansion M (commutator_mem_chart pb p) p] at mul_106
    simp only [Matrix.zero_mul, zero_smul, sub_zero, add_zero, mul_zero, smul_zero] at mul_106
    rw [h.fix _ (auxiliary_polynomial_substitution_1 M _ _), inj M] at mul_106
    exact ⟨mul_106.2.1.symm, mul_106.2.2.1.symm⟩
  have a2 : a * a = 0 := compressed_linear_combination j fun u => by
    rw [Matrix.mul_assoc, Matrix.zero_mul]
    simpa using (D 0 u dependent_of_analytic_membership).2
  obtain rfl : a = 0 := exists_complex_absolute_value fun u => by
    have k : a * (a * coordinate_neighborhood.sq_le_sum_norm_pow_sq u u - coordinate_neighborhood.sq_le_sum_norm_pow_sq u u * a) - (a * coordinate_neighborhood.sq_le_sum_norm_pow_sq u u - coordinate_neighborhood.sq_le_sum_norm_pow_sq u u * a) * a = 0 := by
      rw [← (D _ 0 (pair_place_specialization u u)).1]; noncomm_ring
    have z : coordinate_neighborhood.sq_le_sum_norm_pow_sq 0 u = 0 := by simp [coordinate_neighborhood.sq_le_sum_norm_pow_sq]
    rw [commutator_bilinear_leibniz p, mul_add, add_mul, add_sub_add_comm, commutator_bilinear_leibniz p, commutator_bilinear_leibniz p, mulVec_mulVec, a2, zero_mulVec, mul_eq_smul_one_comm u, z] at k
    rw [zero_mulVec]
    exact by_contra fun n => n (eq_zero_of_weighted_square_eq_zero n (by linear_combination (norm := module) (2 : ℚ)⁻¹ • k))
  exact ⟨v', S', e⟩
theorem exists_symplectic_action_with_shift : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ σ : is_projective_tensor_power g r ℚ → IteratedIdealBounds r ℚ, ∀ v S, S.IsSymm →
    φ (bounded_aeval_of_common_denominator 0 0 v S) = bounded_aeval_of_common_denominator 0 0 (γ * v) (σ v + S) := by
  obtain ⟨α, hα⟩ : ∃ α : is_projective_tensor_power g r ℚ →ₗ[ℚ] is_projective_tensor_power g r ℚ, ∀ v, ∃ S', φ (bounded_aeval_of_common_denominator 0 0 v 0) = bounded_aeval_of_common_denominator 0 0 (α v) S' :=
    ⟨complex_coordinate_components ∘ₗ φ ∘ₗ projective_matrix_linear_map M, fun v => by
      obtain ⟨v', S', e⟩ := is_compatible_lie_extension M j h v
      exact ⟨S', by rw [show (complex_coordinate_components ∘ₗ φ ∘ₗ projective_matrix_linear_map M) v = v' from (congrArg complex_coordinate_components e).trans projective_coordinates_eq]; exact e⟩⟩
  choose σ hα using hα
  have characteristic_locus : ∀ m : IteratedIdealBounds r ℚ, m.IsSymm → ∀ p q, ((α p * m)ᵀ * J (Fin g) ℚ * α q).trace = ((p * m)ᵀ * J (Fin g) ℚ * q).trace :=
    fun m hm p q => by
      have k := h.exists_integral_commutator_expansion _ _ (P M 0 p dependent_of_analytic_membership isSymm_zero) (P M 0 q dependent_of_analytic_membership isSymm_zero)
      rw [hα, hα, evr_100 M dependent_of_analytic_membership, evr_100 M dependent_of_analytic_membership] at k
      simp only [Matrix.zero_mul, zero_smul, sub_zero, mul_zero] at k
      rw [h.fix _ (auxiliary_polynomial_substitution_1 M _ _), inj M] at k
      have := transcendence_under_algebraic_extension hm (α p) (α q)
      rw [← k.2.2.2, transcendence_under_algebraic_extension hm] at this
      linarith
  have finite_witnesses_for_derivation_defect_drop := characteristic_locus 1 isSymm_one
  simp only [Matrix.mul_one] at finite_witnesses_for_derivation_defect_drop
  have exists_injective_matrix_extension : Function.Surjective α := LinearMap.surjective_of_injective fun p p' e => faithful_killing_representation fun q => by rw [← finite_witnesses_for_derivation_defect_drop, e, finite_witnesses_for_derivation_defect_drop]
  obtain ⟨γ, e⟩ : ∃ γ : upper_half_plane_relation g ℚ, ∀ p, α p = γ * p :=
    ⟨_, polynomial_expression_bound_map_of_monomials j α fun m hm p => faithful_killing_representation fun q => by obtain ⟨q, rfl⟩ := exists_injective_matrix_extension q; rw [finite_witnesses_for_derivation_defect_drop, characteristic_locus m hm]⟩
  refine ⟨γ, SymplecticGroup.mem_iff'.2 (transpose_injective (compressed_linear_combination j fun p => transpose_injective ?_)), σ, fun v S q => ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul _ p, transpose_transpose]
    exact ext_iff_trace_mul_right.2 fun q => by simpa only [e, transpose_mul, Matrix.mul_assoc] using finite_witnesses_for_derivation_defect_drop p q
  · rw [show bounded_aeval_of_common_denominator 0 0 v S = bounded_aeval_of_common_denominator 0 0 v 0 + bounded_aeval_of_common_denominator 0 0 0 S by rw [add M]; simp, map_add, hα, h.fix S q, add M]
    simp [e]
theorem exi_138 (M2 : matrix_translation_half_bound) : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ b S₀, S₀.IsSymm ∧ φ (quotient_curve_label g r) = bounded_aeval_of_common_denominator 1 0 b S₀ ∧
    (∀ v, complex_coordinate_components (φ (bounded_aeval_of_common_denominator 0 0 v 0)) = γ * v) ∧ ∀ A, rational_block_condition A → φ A * rel_index_bound_and_finite_cover γ b ((2 : ℚ)⁻¹ • S₀) = rel_index_bound_and_finite_cover γ b ((2 : ℚ)⁻¹ • S₀) * A := by
  obtain ⟨γ, s, σ, N⟩ := exists_symplectic_action_with_shift M j h
  have A1 : ∀ {t a v S a' v' S'}, PlaceSpecialization a → S.IsSymm → PlaceSpecialization a' → φ (bounded_aeval_of_common_denominator t a v S) = bounded_aeval_of_common_denominator t a' v' S' → a' = γ * a * γ⁻¹ :=
    fun {t a v S a' v' S'} p q p' e => by
      have : a' * γ = γ * a := compressed_linear_combination j fun u => by
        have := h.exists_integral_commutator_expansion _ _ (P M t v p q) (P M 0 u dependent_of_analytic_membership isSymm_zero)
        rw [e, N _ _ isSymm_zero, evr_100 M p, evr_100 M p', smul_zero, sub_zero, N _ _ (auxiliary_polynomial_substitution_1 M _ _), inj M] at this
        have := this.2.2.1
        rw [Matrix.mul_sub, Matrix.mul_smul, sub_left_inj] at this
        rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
      rw [← this, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  obtain ⟨a₀, b, S₀, p₀, q₀, e₀⟩ := E M j h 1 0 dependent_of_analytic_membership isSymm_zero
  obtain rfl : a₀ = 0 := by simpa using A1 dependent_of_analytic_membership isSymm_zero p₀ e₀
  have A2 : ∀ {t a v S a' v' S'}, PlaceSpecialization a → S.IsSymm → PlaceSpecialization a' → φ (bounded_aeval_of_common_denominator t a v S) = bounded_aeval_of_common_denominator t a' v' S' →
      γ * v = a' * b + v' - t • b ∧ σ v + (2 : ℚ) • S = bilinear_operation_bound v' b + (2 : ℚ) • S' - (2 * t) • S₀ :=
    fun {t a v S a' v' S'} p q p' e => by
      have := h.exists_integral_commutator_expansion _ _ (P M t v p q) (P M 1 0 dependent_of_analytic_membership isSymm_zero)
      rw [e, e₀, blm_100 M p, blm_100 M p'] at this
      simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, bilinear_zero_and_self] at this
      rw [N _ _ (q.smul _), inj M] at this
      exact this.2.2
  refine ⟨γ, s, b, S₀, q₀, e₀, fun v => by rw [N _ _ isSymm_zero, projective_coordinates_eq], fun A is_term_of_coordinate_selection => ?_⟩
  obtain ⟨t, a, v, S, p, q, rfl⟩ := (exists_bounded_integral_realization M).1 is_term_of_coordinate_selection
  obtain ⟨a', v', S', p', -, e⟩ := E M j h t v p q
  have com_109 := (A2 dependent_of_analytic_membership isSymm_zero dependent_of_analytic_membership (N v 0 isSymm_zero)).2
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := A2 p q p' e
  rw [e, (((M2 g r).1 ℚ).2.2 γ s b _).2.2 t a v S p, ← A1 p q p' e]
  generalize γ * v = x at com_109 shifted_commutator_sandwich_eq_zero mul_106 ⊢
  generalize a' * b = z at shifted_commutator_sandwich_eq_zero ⊢
  obtain rfl : v' = x - z + t • b := by rw [shifted_commutator_sandwich_eq_zero]; abel
  congr 2
  simp only [bilinear_operation_bound, transpose_add, transpose_sub, transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at com_109 mul_106 ⊢
  linear_combination (norm := module) (-(2 : ℚ)⁻¹) • mul_106 + (-(2 : ℚ)⁻¹) • com_109
end
end ArithmeticMatrix.matrix_analytic_at.ConjugateIntegralOrder
