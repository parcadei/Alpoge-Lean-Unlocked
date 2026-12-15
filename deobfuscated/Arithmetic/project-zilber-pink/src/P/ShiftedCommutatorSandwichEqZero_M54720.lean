import P.ContainsSpecialLinear_M76433
import P.ExistsBoundedAnnihilatorOfAeval_M37478

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.matrix_index_condition
open Matrix Complex finite_scale_index
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1 derivation_to_triples stacked_period_matrix)
open SiegelGeometry.holds_for_admissible_forms (scalar_tower_polynomial_comparison sym)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform is_projective_tensor_power IteratedIdealBounds spe_100)
section
variable {g r : ℕ} {R R' : Type} [Field R] [Field R'] (f : R →+* R')
theorem wei_130 : (J (Fin g) R).map f = J (Fin g) R' := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem e721402 (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) : (bounded_aeval_of_common_denominator c a v S).map f = bounded_aeval_of_common_denominator (f c) (a.map f) (v.map f) (S.map f) := by
  have := fun i j => show f (J (Fin g) R i j) = _ from congrFun (congrFun (wei_130 f) i) j
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
    simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, this, mul_apply, one_apply, apply_ite f]
theorem matrix_map_mul_1 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B := Matrix.map_mul (f := ofRealHom)
end
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜] {H H₀ X : 𝒜}
theorem com_109 (h : H * H = -1) : (H - I • 1) * H = -I • (H - I • 1) ∧ H * (H + I • 1) = I • (H + I • 1) ∧
    (H - I • 1) * (H + I • 1) = 0 ∧ (H + I • 1) * (H - I • 1) = 0 := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> simp
theorem shifted_commutator_sandwich_eq_zero (h : H * H = -1) (Z : 𝒜) : (H - I • 1) * (H * Z - Z * H + (2 * I) • Z) * (H + I • 1) = 0 := by
  obtain ⟨a, b, -⟩ := com_109 h
  generalize H - I • 1 = P at *
  generalize H + I • 1 = Q at *
  rw [mul_add, mul_sub, ← mul_assoc, a, add_mul, sub_mul, mul_assoc P (Z * H), mul_assoc Z, b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  module
theorem mul_106 (h : H * H = -1) (e : H * X - X * H = -(2 * I) • X) : H * X = -I • X ∧ X * H = I • X := by
  have a : H * _ = H * _ := congrArg (H * ·) e
  have b : _ * H = _ * H := congrArg (· * H) e
  rw [mul_sub, ← mul_assoc, h, mul_smul_comm, neg_one_mul] at a
  rw [sub_mul, mul_assoc X, h, smul_mul_assoc, mul_neg_one, mul_assoc] at b
  have s : H * X + X * H = 0 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1
    (by linear_combination (norm := module) a + b)
  exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • s,
    by linear_combination (norm := module) (2 : ℂ)⁻¹ • s - (2 : ℂ)⁻¹ • e⟩
theorem ad_mul_vec_eq_inclusion_mul_ad_mul_projection (h : H * H = -1) (h₀ : H₀ * H₀ = -1) (u : IsUnit (H + H₀)) (x : X * H₀ = I • X) {c : ℂ}
    (e : (H - I • 1) * (c • H₀ + X) * (H + I • 1) = 0) : (H - I • 1) * (c • (H₀ + I • 1) + X) = 0 := u.mul_left_eq_zero.1 (by
  rw [show H + H₀ = (H + I • 1) + (H₀ - I • 1) by abel, mul_add _ (H + I • 1), mul_assoc _ _ (H₀ - I • 1), add_mul _ X, smul_mul_assoc,
    (com_109 h₀).2.2.2, mul_sub X, x, mul_smul_comm, mul_one, sub_self, smul_zero, add_zero, mul_zero, add_zero, smul_add, add_right_comm,
    mul_add _ _ (c • I • 1), add_mul _ _ (H + I • 1), e, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
    (com_109 h).2.2.1, smul_zero, smul_zero, add_zero])
end
variable {g r : ℕ} {T T' : WittCoordinateLift (g + r)}
section
variable {R : Type} [Field R] {c : R} {a : upper_half_plane_relation g R} {v : is_projective_tensor_power g r R} {S : IteratedIdealBounds r R} {X : upper_half_plane_relation (g + r) R}
def exists_subst_hom_preserving_constant {R : Type} (X : upper_half_plane_relation (g + r) R) : IteratedIdealBounds r R := X.submatrix (fun i => spe_100 g r (.inr (.inl i))) fun j => spe_100 g r (.inr (.inr j))
theorem lower_block_projection : exists_subst_hom_preserving_constant (bounded_aeval_of_common_denominator c a v S) = S := by ext; simp [exists_subst_hom_preserving_constant, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
theorem specialize_left_left (i j) : bounded_aeval_of_common_denominator c a v S (spe_100 g r (.inl i)) (spe_100 g r (.inl j)) = a i j := by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
theorem specialize_rename_apply (i j) : bounded_aeval_of_common_denominator c a v S (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j))) = v i j := by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
theorem det_ne_zero_of_common_denominator (hc : c ≠ 0) (ha : a.det ≠ 0) : (bounded_aeval_of_common_denominator c a v S).det ≠ 0 := by
  rw [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, det_reindex_self]
  intro e
  obtain ⟨u, ne, h⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨p, l, t, rfl⟩ : ∃ p l t, u = Sum.elim p (Sum.elim l t) :=
    ⟨u ∘ .inl, u ∘ .inr ∘ .inl, u ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec, zero_mulVec, zero_add,
    smul_mulVec, one_mulVec] at h
  obtain rfl : t = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inr j))
  obtain rfl : p = 0 := eq_zero_of_mulVec_eq_zero ha (funext fun i => by simpa using congrFun h (.inl i))
  obtain rfl : l = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inl j))
  exact ne (by simp)
theorem coefficient_bound_of_algebraic_independence [CharZero R] : X * bounded_aeval_of_common_denominator 1 0 0 0 - bounded_aeval_of_common_denominator 1 0 0 0 * X = (2 : R) • X ↔ X = bounded_aeval_of_common_denominator 0 0 0 (exists_subst_hom_preserving_constant X) := by
  rw [show (bounded_aeval_of_common_denominator 1 0 0 0 : upper_half_plane_relation (g + r) R) = diagonal (Sum.elim 0 (Sum.elim (-1) 1) ∘ (spe_100 g r).symm) by
    ext i j
    obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
      simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, diagonal_apply, one_apply, apply_ite (Neg.neg : R → R)], ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (X i j), ← sub_mul, mul_eq_mul_right_iff]
  obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
    simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, exists_subst_hom_preserving_constant] <;> norm_num
end
section
variable (l : coefficientNorm_1) (M : block_coordinate_linearity_and_recovery) (analytic_index_list_1 : upper_half_plane_action_laws) (h : T ∈ theta_coordinate_value_pow_four_transform g r)
include analytic_index_list_1 h
theorem derivation_action_eq_neg_i_smul : is_admissible_matrix.transfer_invariant_valuation_predicate T * is_admissible_matrix.transfer_invariant_valuation_predicate T = -1 ∧ is_admissible_matrix.transfer_invariant_valuation_predicate T * stacked_period_matrix T = I • stacked_period_matrix T ∧ derivation_to_triples T * is_admissible_matrix.transfer_invariant_valuation_predicate T = -I • derivation_to_triples T := by
  have u := (analytic_index_list_1 g r T h).1.isUnit
  refine ⟨?_, (((analytic_index_list_1 g r T h).2.1 _).2 rfl).1, ?_⟩
  · rw [is_admissible_matrix.transfer_invariant_valuation_predicate, mul_assoc, mul_assoc (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T), mul_assoc (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T), nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc _ _ (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T)⁻¹,
      show fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) = (-1 : upper_half_plane_relation (g + r) ℂ) by
        simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg], neg_one_mul, mul_neg, mul_nonsing_inv _ u]
  · rw [is_admissible_matrix.transfer_invariant_valuation_predicate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show derivation_to_triples T * is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T * (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) =
      -I • (derivation_to_triples T * is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T) by
      rw [is_admissible_matrix.exists_homogeneous_of_bounded_polynomial, mul_fromCols, show derivation_to_triples T * stacked_period_matrix T = 0 by simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows], fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
include M
theorem transfer_valuation_conditions : (is_admissible_matrix.transfer_invariant_valuation_predicate T).map re = bounded_aeval_of_common_denominator 0 (complex_of_rooted_direction_system (local_component_lifting T)) (-(complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T))
    (-((2 : ℝ) • (is_semisimple_ad_of_commuting T).map im) - (2 : ℝ)⁻¹ • bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) ∧ (is_admissible_matrix.transfer_invariant_valuation_predicate T).map im = bounded_aeval_of_common_denominator 1 0 (elliptic_quotient_parameter T) ((2 : ℝ) • (is_semisimple_ad_of_commuting T).map re) := by
  suffices e : is_admissible_matrix.transfer_invariant_valuation_predicate T = exists_nonzero_twisted_power_sum _ + I • exists_nonzero_twisted_power_sum _ by rw [e]; constructor <;> ext <;> simp [exists_nonzero_twisted_power_sum] <;> rfl
  rw [(analytic_index_list_1 g r T h).2.2.1, show ∀ c a v S, exists_nonzero_twisted_power_sum (bounded_aeval_of_common_denominator c a v S : upper_half_plane_relation (g + r) ℝ) = _ from e721402 ofRealHom,
    show ∀ c a v S, exists_nonzero_twisted_power_sum (bounded_aeval_of_common_denominator c a v S : upper_half_plane_relation (g + r) ℝ) = _ from e721402 ofRealHom, ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
  generalize complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T = w
  generalize bilinear_operation_bound (elliptic_quotient_parameter T) w = b
  congr 1
  · simp
  all_goals ext; apply Complex.ext <;> simp [exists_nonzero_twisted_power_sum]
include l
theorem adjoint_coordinate_identity : (is_admissible_matrix.transfer_invariant_valuation_predicate T).map im * (is_admissible_matrix.transfer_invariant_valuation_predicate T).map re - (is_admissible_matrix.transfer_invariant_valuation_predicate T).map re * (is_admissible_matrix.transfer_invariant_valuation_predicate T).map im = bounded_aeval_of_common_denominator 0 0 0 ((4 : ℝ) • (is_semisimple_ad_of_commuting T).map im) := by
  rw [(transfer_valuation_conditions M analytic_index_list_1 h).1, (transfer_valuation_conditions M analytic_index_list_1 h).2, ((M g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [PlaceSpecialization]) ((l g).1 (local_component_lifting T) h.2).2.1,
    show ∀ w, bilinear_operation_bound (elliptic_quotient_parameter T) (-w) = -bilinear_operation_bound (elliptic_quotient_parameter T) w from fun w => by simp [bilinear_operation_bound, sub_eq_add_neg, add_comm]]
  congr 1
  · simp
  · simp
  · module
variable (h' : T' ∈ theta_coordinate_value_pow_four_transform g r)
include h'
theorem valuation_predicate_add : IsUnit (is_admissible_matrix.transfer_invariant_valuation_predicate T + is_admissible_matrix.transfer_invariant_valuation_predicate T') := by
  rw [(analytic_index_list_1 g r T h).2.2.1, (analytic_index_list_1 g r T' h').2.2.1, ← one_smul ℂ (bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T'))) _ _), ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1,
    isUnit_iff_isUnit_det]
  refine (det_ne_zero_of_common_denominator (by simp [← two_mul]) ?_).isUnit
  have p := (((l g).1 (local_component_lifting T) h.2).2.2.1.add ((l g).1 (local_component_lifting T') h'.2).2.2.1).det_pos.ne'
  rw [SiegelGeometry.finite_type_of_open_fiber_point, SiegelGeometry.finite_type_of_open_fiber_point, ← neg_add, ← mul_add, ← neg_mul, det_mul] at p
  rw [one_smul, show exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) + exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T')) = ofRealHom.mapMatrix (complex_of_rooted_direction_system (local_component_lifting T) + complex_of_rooted_direction_system (local_component_lifting T')) from
    (map_add ofRealHom.mapMatrix _ _).symm,
    ← RingHom.map_det]
  exact ofReal_ne_zero.2 (right_ne_zero_of_mul p)
theorem semisimple_part_add_commuting {S : IteratedIdealBounds r ℂ} (e : is_admissible_matrix.transfer_invariant_valuation_predicate T' = is_admissible_matrix.transfer_invariant_valuation_predicate T + (bounded_aeval_of_common_denominator 0 0 0 S * is_admissible_matrix.transfer_invariant_valuation_predicate T - is_admissible_matrix.transfer_invariant_valuation_predicate T * bounded_aeval_of_common_denominator 0 0 0 S)) :
    local_component_lifting T' = local_component_lifting T ∧ elliptic_quotient_parameter T' = elliptic_quotient_parameter T ∧ is_semisimple_ad_of_commuting T' = is_semisimple_ad_of_commuting T + S := by
  have p : PlaceSpecialization (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) := by
    have := congrArg ofRealHom.mapMatrix ((l g).1 _ h.2).2.1
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply _ (J _ _), wei_130] at this
  rw [(analytic_index_list_1 g r T h).2.2.1, (analytic_index_list_1 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [PlaceSpecialization]) p, ← one_smul ℂ (bounded_aeval_of_common_denominator 0 _ _ _),
    ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : local_component_lifting T' = local_component_lifting T := (l g).2.1 h'.2 h.2 (Matrix.map_injective ofReal_injective
    (show exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T')) = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) by simpa using e.2.1))
  have b : elliptic_quotient_parameter T' = elliptic_quotient_parameter T := Matrix.ext fun i j => by simpa [exists_nonzero_twisted_power_sum] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, show ∀ w : is_projective_tensor_power g r ℂ, bilinear_operation_bound 0 w = 0 from fun w => by simp [bilinear_operation_bound]] at c
  exact ⟨a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination (norm := module) c)⟩
end
theorem row (analytic_index_list_1 : upper_half_plane_action_laws) (h : T ∈ theta_coordinate_value_pow_four_transform g r) (h' : T' ∈ theta_coordinate_value_pow_four_transform g r) {X : upper_half_plane_relation (g + r) ℂ} (p1 : (is_admissible_matrix.transfer_invariant_valuation_predicate T' + I • 1) * X = 0)
    (p2 : (is_admissible_matrix.transfer_invariant_valuation_predicate T - I • 1) * (is_admissible_matrix.transfer_invariant_valuation_predicate T' + I • 1 + X) = 0) (i) : let V := (is_admissible_matrix.transfer_invariant_valuation_predicate T' + I • 1 + X) * stacked_period_matrix T'
    V.toRows₂ᵀ.det ≠ 0 ∧ V.toRows₂ᵀ *ᵥ T i = V.toRows₁ i := by
  have bracket_quadratic_form_le := congrArg (fun P : upper_half_plane_relation (g + r) ℂ => derivation_to_triples T * P * stacked_period_matrix T') p2
  beta_reduce at bracket_quadratic_form_le
  have definable_formula_exists_arrays : (is_admissible_matrix.transfer_invariant_valuation_predicate T' + I • 1) * stacked_period_matrix T' = (I + I) • stacked_period_matrix T' := by
    rw [Matrix.add_mul, (derivation_action_eq_neg_i_smul analytic_index_list_1 h').2.1, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have eva_104 : (is_admissible_matrix.transfer_invariant_valuation_predicate T' + I • 1) * ((is_admissible_matrix.transfer_invariant_valuation_predicate T' + I • 1 + X) * stacked_period_matrix T') = ((I + I) * (I + I)) • stacked_period_matrix T' := by
    rw [← Matrix.mul_assoc, mul_add _ _ X, p1, add_zero, Matrix.mul_assoc, definable_formula_exists_arrays, Matrix.mul_smul, definable_formula_exists_arrays, smul_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, (derivation_action_eq_neg_i_smul analytic_index_list_1 h).2.2, Matrix.mul_smul, Matrix.mul_one, ← sub_smul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, smul_eq_zero_iff_right (by simp [Complex.ext_iff]; norm_num)] at bracket_quadratic_form_le
  generalize (is_admissible_matrix.transfer_invariant_valuation_predicate T' + I • 1 + X) * stacked_period_matrix T' = V at *
  rw [← fromRows_toRows V, derivation_to_triples, fromCols_mul_fromRows, one_mul, neg_mul, add_neg_eq_zero] at bracket_quadratic_form_le
  refine ⟨fun d => ?_, by rw [bracket_quadratic_form_le, mulVec_transpose]; rfl⟩
  obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 ((det_transpose _).symm.trans d)
  have := congrArg (· *ᵥ c) eva_104
  beta_reduce at this
  rw [← mulVec_mulVec, ← fromRows_toRows V, fromRows_mulVec, bracket_quadratic_form_le, ← mulVec_mulVec, q, mulVec_zero, Sum.elim_zero_zero, mulVec_zero] at this
  exact ne (funext fun j => by simpa [stacked_period_matrix, smul_mulVec, fromRows_mulVec, ← two_mul] using congrFun this (.inr j))
end ArithmeticMatrix.matrix_index_condition
