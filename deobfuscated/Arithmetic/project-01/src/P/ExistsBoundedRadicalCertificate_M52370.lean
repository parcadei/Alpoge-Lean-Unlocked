import P.ExistsGluedResidueData_M63090

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
open scoped InnerProductSpace
open SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector.vector_submodule_of_matrix

theorem addition_formula_derivatives {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {N L Λ h X : 𝔤} {ε : ℂ} (lefschetz_commutator : ⁅L, Λ⁆ = h) (hΛ : ⁅h, Λ⁆ = (-2 : ℂ) • Λ)
    (commute_generators : ⁅N, Λ⁆ = 0) (h_arg_4061 : ⁅L, X⁆ = 0) (hX : ⁅h, X⁆ = (1 : ℂ) • X) (h_arg_234 : ⁅N, X⁆ = ε • X)
    (sl : ∀ Z : 𝔤, ⁅L, Z⁆ = 0 → ⁅h, Z⁆ = (-3 : ℂ) • Z → Z = 0) :
    ⁅N + I • (L - Λ), X - I • ⁅Λ, X⁆⁆ = (ε + 1) • (X - I • ⁅Λ, X⁆) ∧
      ⁅N + I • (L - Λ), X + I • ⁅Λ, X⁆⁆ = (ε - 1) • (X + I • ⁅Λ, X⁆) := by
  rw [one_smul] at hX
  have h_loc_8211 : ⁅L, ⁅Λ, X⁆⁆ = X := by rw [leibniz_lie, lefschetz_commutator, h_arg_4061, hX, lie_zero, add_zero]
  have hY : ⁅h, ⁅Λ, X⁆⁆ = -⁅Λ, X⁆ := by rw [leibniz_lie, hΛ, hX, smul_lie]; module
  have h_loc_9198 : ⁅N, ⁅Λ, X⁆⁆ = ε • ⁅Λ, X⁆ := by rw [leibniz_lie, commute_generators, h_arg_234, zero_lie, zero_add, lie_smul]
  have Z : ⁅Λ, ⁅Λ, X⁆⁆ = 0 := sl _ (by rw [leibniz_lie, lefschetz_commutator, h_loc_8211, hY, neg_add_cancel])
    (by rw [leibniz_lie h, hΛ, hY, smul_lie, lie_neg]; module)
  constructor
  · simp only [add_lie, sub_lie, smul_lie, lie_sub, lie_smul, h_arg_234, h_arg_4061, h_loc_8211, h_loc_9198, Z]
    linear_combination (norm := module) -(I_mul_I • X)
  · simp only [add_lie, sub_lie, smul_lie, lie_add, lie_smul, h_arg_234, h_arg_4061, h_loc_8211, h_loc_9198, Z]
    linear_combination (norm := module) I_mul_I • X

section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {N L Λ h d σ c p q p' q' X Y : A}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem commutator_of_weight_vector {ε : ℂ} (lefschetz_commutator : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ) (commute_generators : Commute N Λ) (h_arg_4061 : Commute L X)
    (hX : h * X - X * h = (1 : ℂ) • X) (h_arg_234 : N * X - X * N = ε • X)
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) {T : A} (hT : T = N + I • (L - Λ)) (hY : Y = Λ * X - X * Λ) :
    T * (X - I • Y) - (X - I • Y) * T = (ε + 1) • (X - I • Y) ∧ T * (X + I • Y) - (X + I • Y) * T = (ε - 1) • (X + I • Y) := by
  subst hT hY
  exact addition_formula_derivatives (𝔤 := A) lefschetz_commutator hΛ (sub_eq_zero.2 commute_generators.eq) (sub_eq_zero.2 h_arg_4061.eq) hX h_arg_234 fun Z a b => sl Z (sub_eq_zero.1 a) b

theorem double_commutator_decomposition (lefschetz_commutator : L * Λ - Λ * L = h) (operators_commute : Commute N L) (commute_generators : Commute N Λ) (sq : d * d = 0) (LocalMatrixAlgebraData : Commute L d)
    (hd : h * d - d * h = (1 : ℂ) • d) (hc : c = N * d - d * N) (UnitRatioConditions : N * c - c * N = d)
    (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c)) :
    (p * p = 0 ∧ q * q = 0 ∧ q * p + p * q = 0 ∧ d = p + q) ∧ N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧
      h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧ Commute L p ∧ Commute L q := by
  rw [one_smul] at hd
  have e : N * h = h * N := lefschetz_commutator ▸ ((operators_commute.mul_right commute_generators).sub_right (commute_generators.mul_right operators_commute)).eq
  have CompatibleTorsionAction : Commute L c := hc ▸ (operators_commute.symm.mul_right LocalMatrixAlgebraData).sub_right (LocalMatrixAlgebraData.mul_right operators_commute.symm)
  have hc' : h * c - c * h = c := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * hd - hd * N - e * d + d * e
  have bounded_polynomial_projection : d * c + c * d = 0 := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * sq - sq * N
  have cc : c * c + c * c = 0 := by
    linear_combination (norm := noncomm_ring) N * bounded_polynomial_projection - bounded_polynomial_projection * N - d * UnitRatioConditions - UnitRatioConditions * d - sq - sq + hc * c + c * hc
  subst hp hq
  refine ⟨⟨?_, ?_, ?_, by module⟩, ?_, ?_, ?_, ?_, (LocalMatrixAlgebraData.add_right CompatibleTorsionAction).smul_right _, (LocalMatrixAlgebraData.sub_right CompatibleTorsionAction).smul_right _⟩
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq + (1 / 4 : ℂ) • bounded_polynomial_projection + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq - (1 / 4 : ℂ) • bounded_polynomial_projection + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • sq - (1 / 4 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • UnitRatioConditions - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      -((1 / 2 : ℂ) • UnitRatioConditions) - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd + (1 / 2 : ℂ) • hc'
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd - (1 / 2 : ℂ) • hc'

theorem conjugation_of_odd_difference (s : σ * σ = 1) (a : σ * (X - I • Y) = -((X - I • Y) * σ)) (b : σ * (X + I • Y) = (X + I • Y) * σ) :
    Y = I • -(σ * X * σ) := by
  have e : σ * X = I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y
theorem conjugation_of_odd_sum (s : σ * σ = 1) (a : σ * (X - I • Y) = (X - I • Y) * σ) (b : σ * (X + I • Y) = -((X + I • Y) * σ)) :
    Y = -I • -(σ * X * σ) := by
  have e : σ * X = -I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y

theorem dual_differential_square_zero (pp : p * p = 0) (qq : q * q = 0) (qp : q * p + p * q = 0) (s : σ * σ = 1) (hp : p' = -(σ * q * σ))
    (hq : q' = -(σ * p * σ)) (a : Λ * q - q * Λ = -I • p') (b : Λ * p - p * Λ = I • q') :
    q' * q' = 0 ∧ p' * p' = 0 ∧ q * p' + p' * q = 0 ∧ q' * p + p * q' = 0 ∧ q' * p' + p' * q' = 0 ∧
      p * p' + p' * p = q * q' + q' * q := by
  have a' : p' = I • (Λ * q - q * Λ) := by rw [a]; linear_combination (norm := module) I_mul_I • p'
  have b' : q' = -I • (Λ * p - p * Λ) := by rw [b]; linear_combination (norm := module) I_mul_I • q'
  have exists_alg_equiv_of_fixed_values : ∀ x y : A, -(σ * x * σ) * -(σ * y * σ) = σ * (x * y) * σ := fun x y => by
    linear_combination (norm := noncomm_ring) σ * x * s * y * σ
  refine ⟨by rw [hq, exists_alg_equiv_of_fixed_values, pp, mul_zero, zero_mul], by rw [hp, exists_alg_equiv_of_fixed_values, qq, mul_zero, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [a']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qq) - I • (qq * Λ)
  · rw [b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (pp * Λ) - I • (Λ * pp)
  · rw [hp, hq, exists_alg_equiv_of_fixed_values, exists_alg_equiv_of_fixed_values]
    linear_combination (norm := noncomm_ring) σ * qp * σ
  · rw [a', b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qp) - I • (qp * Λ)
end ring

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}

theorem matrix_map_identity_action : SplitLieQuotient (1 : Module.End ℂ S) 1 := fun _ _ => rfl
theorem split_lie_quotient_add (a : SplitLieQuotient X X') (b : SplitLieQuotient Y Y') : SplitLieQuotient (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
theorem map_action_sub (a : SplitLieQuotient X X') (b : SplitLieQuotient Y Y') : SplitLieQuotient (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, a, b]
theorem matrix_map_action_mul_1 (a : SplitLieQuotient X X') (b : SplitLieQuotient Y Y') : SplitLieQuotient (X * Y) (Y' * X') := fun u v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, a, b]
theorem split_lie_quotient_complex_smul (c : ℂ) (a : SplitLieQuotient X X') : SplitLieQuotient (c • X) ((starRingEnd ℂ c) • X') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, a]
theorem split_lie_quotient_real_smul (c : ℝ) (a : SplitLieQuotient X X') : SplitLieQuotient ((c : ℂ) • X) ((c : ℂ) • X') := by
  have b := split_lie_quotient_complex_smul c a
  rwa [conj_ofReal] at b
theorem split_lie_quotient_combination {N L Λ : Module.End ℂ S} (a : SplitLieQuotient N N) (b : SplitLieQuotient L Λ) : SplitLieQuotient (N + I • (L - Λ)) (N + I • (L - Λ)) := by
  have c := split_lie_quotient_add a (split_lie_quotient_complex_smul I (map_action_sub b b.symm))
  rwa [conj_I, neg_smul, ← smul_neg, neg_sub] at c
theorem dist_add_le (a : SplitLieQuotient X X') (s : X * X = 0) (u : S) : ‖(X + X') u‖ ^ 2 = ‖X u‖ ^ 2 + ‖X' u‖ ^ 2 := by
  have z : ⟪X u, X' u⟫_ℂ = 0 := by
    rw [← a (X u) u, ← Module.End.mul_apply, s, LinearMap.zero_apply, inner_zero_left]
  rw [LinearMap.add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
theorem exists_bounded_radical_certificate (a : SplitLieQuotient X X') (u : S) : ((‖(X + X') u‖ ^ 2 : ℝ) : ℂ) = ⟪u, ((X + X') * (X + X')) u⟫_ℂ := by
  have b := split_lie_quotient_add a a.symm
  rw [add_comm X'] at b
  rw [Module.End.mul_apply, ← b, inner_self_eq_norm_sq_to_K]
  simp

theorem prime_specialization_of_uniformizer {N L Λ h d σ T c p q d' p' q' : Module.End ℂ S} (lefschetz_commutator : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ)
    (operators_commute : Commute N L) (commute_generators : Commute N Λ) (sq : d * d = 0) (LocalMatrixAlgebraData : Commute L d) (hd : h * d - d * h = (1 : ℂ) • d)
    (hc : c = N * d - d * N) (UnitRatioConditions : N * c - c * N = d) (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c))
    (hT : T = N + I • (L - Λ)) (hd' : d' = -(σ * d * σ)) (hp' : p' = -(σ * q * σ)) (hq' : q' = -(σ * p * σ))
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) (s : σ * σ = 1)
    (s0 : ∀ X, T * X = X * T → σ * X = X * σ) (s1 : ∀ X, T * X - X * T = (2 : ℂ) • X → σ * X = -(X * σ))
    (s2 : ∀ X, T * X - X * T = (-2 : ℂ) • X → σ * X = -(X * σ)) (theta_conjugation_inverse_matrix : SplitLieQuotient N N)
    (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) :
    (AdjointDifferentialPairs q q' p p' ∧ d = p + q ∧ d' = p' + q') ∧
    (N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧ h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧
      Commute L p ∧ Commute L q) ∧ Λ * q - q * Λ = -I • p' ∧ Λ * p - p * Λ = I • q' ∧
    ∀ u, ‖(d + d') u‖ ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2 ∧ ‖(q + q') u‖ ^ 2 = ‖q u‖ ^ 2 + ‖q' u‖ ^ 2 ∧
      ‖(p + p') u‖ ^ 2 = ‖p u‖ ^ 2 + ‖p' u‖ ^ 2 ∧ ‖(d + d') u‖ ^ 2 = 2 * ‖(q + q') u‖ ^ 2 ∧ ‖(p + p') u‖ = ‖(q + q') u‖ := by
  obtain ⟨⟨pp, qq, qp, e⟩, r⟩ := double_commutator_decomposition lefschetz_commutator operators_commute commute_generators sq LocalMatrixAlgebraData hd hc UnitRatioConditions hp hq
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := commutator_of_weight_vector lefschetz_commutator hΛ commute_generators r.2.2.2.2.1 r.2.2.1 r.1 sl hT rfl
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := commutator_of_weight_vector lefschetz_commutator hΛ commute_generators r.2.2.2.2.2 r.2.2.2.1 r.2.1 sl hT rfl
  rw [one_add_one_eq_two] at shifted_commutator_sandwich_eq_zero
  rw [sub_self, zero_smul, sub_eq_zero] at mul_106
  rw [neg_add_cancel, zero_smul, sub_eq_zero] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  rw [show (-1 - 1 : ℂ) = -2 by norm_num] at scaled_product_le_scaled_sq
  have a : Λ * q - q * Λ = -I • p' := hp' ▸ conjugation_of_odd_sum s (s0 _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (s2 _ scaled_product_le_scaled_sq)
  have b : Λ * p - p * Λ = I • q' := hq' ▸ conjugation_of_odd_difference s (s1 _ shifted_commutator_sandwich_eq_zero) (s0 _ mul_106)
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := dual_differential_square_zero pp qq qp s hp' hq' a b
  have e' : d' = p' + q' := by rw [hd', hp', hq', e]; noncomm_ring
  have ad : SplitLieQuotient d d' := fun u v => by
    have z := st u (σ v)
    rw [← Module.End.mul_apply σ σ, s, Module.End.one_apply] at z
    rw [z, hd', LinearMap.neg_apply, inner_neg_right, Module.End.mul_apply, Module.End.mul_apply]
  have h_loc_14333 : σ * N = N * σ := s0 N (hT ▸ ((Commute.refl N).add_right ((operators_commute.sub_right commute_generators).smul_right I)).symm.eq)
  have ac : SplitLieQuotient c (σ * c * σ) := by
    have z := map_action_sub (matrix_map_action_mul_1 theta_conjugation_inverse_matrix ad) (matrix_map_action_mul_1 ad theta_conjugation_inverse_matrix)
    have y : d' * N - N * d' = σ * c * σ := by
      rw [hd', hc]; linear_combination (norm := noncomm_ring) -(σ * d * h_loc_14333) - h_loc_14333 * d * σ
    rwa [← hc, y] at z
  have mat_110 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have ap : SplitLieQuotient p p' := by
    have z := split_lie_quotient_real_smul (1 / 2) (split_lie_quotient_add ad ac)
    have y : (1 / 2 : ℂ) • (d' + σ * c * σ) = p' := by
      rw [hd', hp', hq]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [mat_110, ← hp, y] at z
  have matrix_relation_of_mem : SplitLieQuotient q q' := by
    have z := split_lie_quotient_real_smul (1 / 2) (map_action_sub ad ac)
    have y : (1 / 2 : ℂ) • (d' - σ * c * σ) = q' := by
      rw [hd', hq', hp]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [mat_110, ← hq, y] at z
  have l1 : (p + p') * (p + p') = (q + q') * (q + q') := by
    linear_combination (norm := noncomm_ring) pp + definable_formula_exists_arrays - qq - bracket_quadratic_form_le + definable_determinant_product_equations
  have exists_square_decomposition_of_quartic : (d + d') * (d + d') = (q + q') * (q + q') + (q + q') * (q + q') := by
    rw [e', e]; linear_combination (norm := noncomm_ring) l1 + qp + eva_104 + definable_exists_finite_coefficient_data + normal_level_polynomial_bound
  refine ⟨⟨⟨matrix_relation_of_mem, qq, ap, pp, bracket_quadratic_form_le, definable_formula_exists_arrays, qp, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩, e, e'⟩, r, a, b, fun u =>
    ⟨dist_add_le ad sq u, dist_add_le matrix_relation_of_mem qq u, dist_add_le ap pp u, ?_, ?_⟩⟩
  · have z := exists_bounded_radical_certificate ad u
    rw [exists_square_decomposition_of_quartic, LinearMap.add_apply (_ * _), inner_add_right, ← exists_bounded_radical_certificate matrix_relation_of_mem u, ← ofReal_add, ofReal_inj] at z
    rw [z, two_mul]
  · have z := exists_bounded_radical_certificate ap u
    rw [l1, ← exists_bounded_radical_certificate matrix_relation_of_mem u, ofReal_inj] at z
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 z

end ProjectiveVarieties_1.centralizes_rational_vector.vector_submodule_of_matrix
