import P.DerivationFinsetProd_M26840
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
open Matrix Finset finite_scale_index.L Adj_101 ModularMatrix_2
section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : complex_coordinate_condition n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
omit [CharZero K]
end
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : rational_transform_condition_1 n l} (d : LocalMatrixAlgebraData L l c a β B δ w t)
  {y : complex_coordinate_condition n ℚ_[l]}
theorem uniform_prime_lie_bound [PolynomialMethods.T.Sc] (parabolic_conjugation_integrality : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector) (c : ℕ) : PolynomialMethods.T.determinant_product_equations (PolynomialMethods.T.WeightedIrreducibilityBounds c) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 1) PolynomialMethods.T.WeightedIrreducibilityBounds fun C : ℕ => ∀ {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
    (d : LocalMatrixAlgebraData L l c a β B δ w t), ∃ π : ℤ → transform_compatible n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, parabolic_conjugation_integrality⟩ := parabolic_conjugation_integrality c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.conjugate_matrix_action_bound.2.1
  choose π p1 p2 projection_eq_of_bracket_eq_zero using fun k => parabolic_conjugation_integrality _ L _ _ _ d.ok.1 d.x (integral_matrix_realization_mono_2 z (by have := d.ok.1.1; omega)) (d.norm_sq_mul_pow_le_sum_of_squares.1 _ (by simp)) {k}
  refine ⟨π, exists_approx_of_decomposition_invariant z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨integral_realization_induction z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (commute_ad d)).eq, ← mulVec_mulVec, m],
    fun i => mul_vec_mem_weight (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← ad_mul_vec_eq_commutator, mem_weight_space_iff_ad_mul_vec_eq_smul.1 d.ty.1.conjugate_matrix_action_bound.2.2.1, Int.cast_zero, zero_smul, ad_zero_2]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (projection_eq_of_bracket_eq_zero k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (projection_eq_of_bracket_eq_zero i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(projection_eq_of_bracket_eq_zero k j y q).1 o, ← o]
    · rw [(projection_eq_of_bracket_eq_zero k j y q).2 o]; exact zero_mem _
theorem uniform_lie_level_bound [PolynomialMethods.T.Sc] (quadratic_form_le_of_weight_bound : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) (c : ℕ) : PolynomialMethods.T.determinant_product_equations (PolynomialMethods.T.WeightedIrreducibilityBounds c) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 1) PolynomialMethods.T.WeightedIrreducibilityBounds fun C : ℕ => ∀ {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {β : ℕ}, AffineRelationSystem L (exists_homogeneous_polynomial_over_algebra l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], determinant_product_equations L y g → determinant_product_equations L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), determinant_product_equations L y g → Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ (C * β + j))⁻¹ y → g ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) (l ^ j)⁻¹ := by
  obtain ⟨C, quadratic_form_le_of_weight_bound⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (quadratic_form_le_of_weight_bound _ L _ _ _ o).2.1 y g k⁻¹ e (mem_weight_space_iff.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, determinant_product_equations L y g → Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ (C * β + j))⁻¹ y → determinant_product_equations L (-y) g⁻¹ ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ j)⁻¹ (g.1 - 1) ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (quadratic_form_le_of_weight_bound _ L _ _ _ o).2.2 y e.1
      obtain rfl := exp_ad_and_neg_eq e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (derivation_finset_prod _)).trans (derivation_finset_prod β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (derivation_finset_prod _)).ne'] at this
      exact ⟨a, this, by simpa using (separating_level_coordinates_mono_1 this (inv_le_one_of_one_le₀ (derivation_finset_prod j))).add separating_identity⟩
  exact (mem_congruence_subgroup_iff_1 (by positivity)).2 ⟨exp_mem_growth_group e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (arithmetic_family_neg_3 p)).2.2⟩, (k y g e p).2.1⟩
end finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
