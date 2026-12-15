import P.BoundedDoubledCoordinates_M38260
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section permuted_coordinate_valuation_gap
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def fin_orthonormal_basis (K : ℝ) (E : Module.End R (HomogeneousDerivationPolynomial g R)) : Prop := ∀ μ y, has_normalized_inverse_data μ y → has_normalized_inverse_data (K * μ) (E y)
omit [NormOneClass R] in
theorem fin_orthonormal_basis.mono {K K' : ℝ} {E : Module.End R (HomogeneousDerivationPolynomial g R)} (h : fin_orthonormal_basis K E) (hK : K ≤ K') : fin_orthonormal_basis K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem fin_orthonormal_basis.mul {K K' : ℝ} {E E' : Module.End R (HomogeneousDerivationPolynomial g R)} (h : fin_orthonormal_basis K E) (h' : fin_orthonormal_basis K' E') : fin_orthonormal_basis (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem fin_orthonormal_basis.add {K K' : ℝ} {E E' : Module.End R (HomogeneousDerivationPolynomial g R)} (h : fin_orthonormal_basis K E) (h' : fin_orthonormal_basis K' E') : fin_orthonormal_basis (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact normalized_inverse_add (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem fin_orthonormal_basis.fg_adjoin_and_is_transcendence_basis {K K' : ℝ} {E E' : Module.End R (HomogeneousDerivationPolynomial g R)} (h : fin_orthonormal_basis K E) (h' : fin_orthonormal_basis K' E') : fin_orthonormal_basis (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact normalized_inverse_sub (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem fin_orthonormal_basis.smul {K : ℝ} {E : Module.End R (HomogeneousDerivationPolynomial g R)} (h : fin_orthonormal_basis K E) (r : R) : fin_orthonormal_basis (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem operator_bound_one : fin_orthonormal_basis 1 (1 : Module.End R (HomogeneousDerivationPolynomial g R)) := fun μ y hy => by rwa [one_mul]
theorem operator_bound_of_normalized_inverse {a : ℝ} {x : upper_half_plane_relation g R} (h : has_normalized_inverse_data a x) : fin_orthonormal_basis (4 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g) * a) (DomainScaleBound x x) :=
  fun μ y hy => normalized_inverse_mono (normalized_inverse_sub (normalized_inverse_data_mul_2 (normalized_inverse_double h) hy) (normalized_inverse_data_mul_2 hy (normalized_inverse_double h))) (le_of_eq (by ring))
end permuted_coordinate_valuation_gap

theorem orthonormal_basis_transfer {K : ℝ} {E : Module.End ℂ (HomogeneousDerivationPolynomial g ℂ)} (h : fin_orthonormal_basis K E) : fin_orthonormal_basis ((K + 4) ^ 3) (algebra_transform E) := by
  have h0 : fin_orthonormal_basis (K + 4) E := h.mono (by linarith)
  have h1 : fin_orthonormal_basis (K + 4) (E - (2 * I) • 1) := (h.fg_adjoin_and_is_transcendence_basis (operator_bound_one.smul _)).mono (by simp; norm_num)
  have h2 : fin_orthonormal_basis (K + 4) (E - (4 * I) • 1) := (h.fg_adjoin_and_is_transcendence_basis (operator_bound_one.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem domain_operator_commutator {R : Type} [CommRing R] (a b : upper_half_plane_relation g R) :
    DomainScaleBound a a * DomainScaleBound b b - DomainScaleBound b b * DomainScaleBound a a = DomainScaleBound (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, domain_scale_eq_ad_sub, matrix_bracket_eq_commutator]
  noncomm_ring
theorem domain_operator_smul {R : Type} [CommRing R] (r : R) (a : upper_half_plane_relation g R) : DomainScaleBound (r • a) (r • a) = r • DomainScaleBound a a := by
  ext1 y
  simp only [LinearMap.smul_apply, domain_scale_eq_ad_sub, terminal_map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem domain_operator_complexification (a : upper_half_plane_relation g ℝ) (y : HomogeneousDerivationPolynomial g ℝ) : DomainScaleBound (toC a) (toC a) (y.map ofReal) = (DomainScaleBound a a y).map ofReal := by
  have h : (is_term_add a).map ofReal = is_term_add (toC a) := map_relation_transform ofRealHom a
  have m : ∀ u v : HomogeneousDerivationPolynomial g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [domain_scale_eq_ad_sub, domain_scale_eq_ad_sub, ← h, ← m, ← m]
  ext p q
  simp

def CommutingMultiplicative (τ : WittCoordinateLift g) : upper_half_plane_relation g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem complex_structure_sq_eq_neg_one_1 (τ : WittCoordinateLift g) : CommutingMultiplicative τ * CommutingMultiplicative τ = -1 := by
  rw [CommutingMultiplicative, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem place_specialization_of_symmetric {τ : WittCoordinateLift g} (h : τ.IsSymm) : PlaceSpecialization (CommutingMultiplicative τ) := by
  rw [PlaceSpecialization, CommutingMultiplicative, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem complex_structure_projection_formula (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    CommutingMultiplicative τ * toC (complex_of_rooted_direction_system τ) - toC (complex_of_rooted_direction_system τ) * CommutingMultiplicative τ = (2 * I) • (toC (complex_of_rooted_direction_system τ) - CommutingMultiplicative τ) := by
  obtain ⟨-, commuting_matrix_polynomial_relation, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (complex_of_rooted_direction_system τ) * fromRows τ (1 : WittCoordinateLift g) = I • fromRows τ (1 : WittCoordinateLift g) := (hc _).2 rfl
  have h2 : CommutingMultiplicative τ + I • 1 = fromRows τ (1 : WittCoordinateLift g) * fromCols (0 : WittCoordinateLift g) ((2 * I) • (1 : WittCoordinateLift g)) := by
    rw [fromRows_mul_fromCols, CommutingMultiplicative, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (complex_of_rooted_direction_system τ) * (CommutingMultiplicative τ + I • 1) = I • (CommutingMultiplicative τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have blo_104 : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (complex_of_rooted_direction_system τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (complex_of_rooted_direction_system τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (complex_of_rooted_direction_system τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * complex_of_rooted_direction_system τ = 0 from commuting_matrix_polynomial_relation)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← blo_104]
    exact this
  have h5 : (CommutingMultiplicative τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * CommutingMultiplicative τ = 0 := place_specialization_of_symmetric hτ.1
  have h_le_2654 : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (complex_of_rooted_direction_system τ) = a at *
  generalize CommutingMultiplicative τ = b at *
  generalize J (Fin g) ℂ = w at *
  have abv_100 : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, abv_100, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have h_loc_9582 : b * a = I • (a - b) - 1 := by
    have h_loc_102 := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, h_le_2654,
      Matrix.one_mul] at h_loc_102
    rw [h_loc_102]
    module
  rw [abv_100, h_loc_9582]
  module

def HasBoundedRelationComplexity {m n : Type} (M : invariant_forms_submodule g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem HasBoundedRelationComplexity.mul {m n k : Type} [Fintype n] {M : invariant_forms_submodule g → Matrix m n ℂ} {N : invariant_forms_submodule g → Matrix n k ℂ} (h : HasBoundedRelationComplexity M) (h' : HasBoundedRelationComplexity N) :
    HasBoundedRelationComplexity fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem sym_bounded_relation_complexity : HasBoundedRelationComplexity (sym : invariant_forms_submodule g → WittCoordinateLift g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem differentiable_sym_transform : HasBoundedRelationComplexity fun w : invariant_forms_submodule g => is_term_add (CommutingMultiplicative (sym w)) := by
  have h : HasBoundedRelationComplexity fun w : invariant_forms_submodule g => CommutingMultiplicative (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (sym_bounded_relation_complexity i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem HasBoundedRelationComplexity.con_101 {y : invariant_forms_submodule g → HomogeneousDerivationPolynomial g ℂ} (h : HasBoundedRelationComplexity y) (r : ℂ) :
    HasBoundedRelationComplexity fun w => (DomainScaleBound (CommutingMultiplicative (sym w)) (CommutingMultiplicative (sym w)) - r • 1 : Module.End ℂ (HomogeneousDerivationPolynomial g ℂ)) (y w) :=
  fun p q => ((differentiable_sym_transform.mul h p q).sub (h.mul differentiable_sym_transform p q)).sub ((h p q).const_mul r)

theorem polynomial_differentiability_3 : differentiability_of_coefficient_norm := by
  intro l1 valuation_aeval_eq_one_map _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := valuation_aeval_eq_one_map g
  set m : ℝ := (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exists_pow_bound ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => algebra_transform (DomainScaleBound (CommutingMultiplicative (sym w)) (CommutingMultiplicative (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : HasBoundedRelationComplexity fun _ : invariant_forms_submodule g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.con_101 (4 * I)).con_101 (2 * I)
    exact fun p q => (differentiable_sym_transform.mul h1 p q).sub (h1.mul differentiable_sym_transform p q)
  change (DomainScaleBound (complex_of_rooted_direction_system (sym w)) (complex_of_rooted_direction_system (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system (sym w)) →
    _ ∧ (_ → has_normalized_inverse_data _ ((DomainScaleBound (complex_of_rooted_direction_system (sym w)) (complex_of_rooted_direction_system (sym w)) ^ 2) y))
  have hτ : sym w ∈ exi_130 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (complex_of_rooted_direction_system τ) * toC (complex_of_rooted_direction_system τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := domain_operator_commutator (CommutingMultiplicative τ) (toC (complex_of_rooted_direction_system τ))
  rw [complex_structure_projection_formula l1 hτ, domain_operator_smul, domain_scale_sub_add] at hb
  have hr := domain_operator_complexification (complex_of_rooted_direction_system τ)
  have def_101 : ∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → fin_orthonormal_basis (4 * m * B) (DomainScaleBound (toC (complex_of_rooted_direction_system τ)) (toC (complex_of_rooted_direction_system τ))) := fun B h => operator_bound_of_normalized_inverse (normalized_inverse_data_of_real_iff.2 h)
  have bracket_quadratic_form_le := domain_scale_annihilating_identity _ hsq
  have definable_formula_exists_arrays := domain_scale_annihilating_identity _ (complex_structure_sq_eq_neg_one_1 τ)
  have ist_100 : ∀ B, has_normalized_inverse_data B (CommutingMultiplicative τ) → fin_orthonormal_basis (4 * m * B) (DomainScaleBound (CommutingMultiplicative τ) (CommutingMultiplicative τ)) := fun B h => operator_bound_of_normalized_inverse h
  generalize DomainScaleBound (toC (complex_of_rooted_direction_system τ)) (toC (complex_of_rooted_direction_system τ)) = D at *
  generalize DomainScaleBound (CommutingMultiplicative τ) (CommutingMultiplicative τ) = E at *
  generalize DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ) = D₀ at *
  have shifted_commutator_sandwich_eq_zero := ops _ E D bracket_quadratic_form_le (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have mul_106 := ops _ D E definable_formula_exists_arrays (by rw [← hb]; noncomm_ring)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : algebra_transform D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [algebra_transform, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB blo_104 => ?_⟩
  · have z : (0 : HomogeneousDerivationPolynomial g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [shifted_commutator_sandwich_eq_zero, Module.End.mul_apply, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have submodule_independence : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_loc_4980 := (hE τ hτ).2.1 B (by linarith) blo_104
  have h_loc_10177 : has_normalized_inverse_data (2 * (C * B ^ 2)) (CommutingMultiplicative τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : WittCoordinateLift g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (bounded_one i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_loc_4980 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_loc_19584 : fin_orthonormal_basis K E := ist_100 _ h_loc_10177
  have h_loc_16357 : fin_orthonormal_basis K D := def_101 _ (normalized_inverse_mono blo_104 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_loc_1336 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((orthonormal_basis_transfer h_loc_19584).mono (le_trans ?_ hK1)) μ _ (normalized_inverse_data_of_real_iff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_loc_1336 (by nlinarith)
  · have matrix_criterion_of_valuation_reduction := ((orthonormal_basis_transfer h_loc_16357).mul ((operator_bound_one.smul r₀).add (h_loc_19584.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_loc_1336) hK1)
    have h1 := matrix_criterion_of_valuation_reduction μ _ hF p q
    rw [← Module.End.mul_apply, ← mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
