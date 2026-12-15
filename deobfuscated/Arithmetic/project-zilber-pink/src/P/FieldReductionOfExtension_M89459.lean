import P.FieldConditionOfPolynomialMethod_M62776
import P.ComplexMatrixHypotheses_M44436
import P.UniformPrimeLieBound_M26560

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
open Matrix Finset finite_scale_index.L Adj_101 ModularMatrix_2
theorem field_reduction_of_extension [PolynomialMethods.T.Sc] (de : finite_scale_index.finitary_prime_condition.T.polynomial_method_hypothesis) (quadratic_form_le_of_weight_bound : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) (parabolic_conjugation_integrality : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector) : finite_scale_index.finitary_prime_condition.T.scalar_field_condition_1 := by
  intro c
  obtain ⟨C₀, de⟩ := de c
  obtain ⟨ind_102, definable_of_coordinate_preservation⟩ := uniform_lie_level_bound quadratic_form_le_of_weight_bound c
  obtain ⟨ConjugatePeriodLattice, exists_padic_projection_decomposition⟩ := uniform_prime_lie_bound parabolic_conjugation_integrality c
  refine ⟨C₀ + 2 * (ind_102 + ConjugatePeriodLattice + 2), fun C hC => ?_⟩
  obtain ⟨_, de⟩ := de C (by omega)
  refine ⟨ind_102 + C + 4 + ConjugatePeriodLattice, fun n L l _ a β B δ w t d hB => ?_⟩
  replace de := de n L l a β B δ w t d
  obtain ⟨exists_alg_equiv_of_fixed_values, definable_of_coordinate_preservation⟩ := definable_of_coordinate_preservation d.ok.1
  obtain ⟨π, p1, p2⟩ := exists_padic_projection_decomposition d
  obtain ⟨s, j₀, e1, e2⟩ := exists_normalized_smul (exists_homogeneous_polynomial_over_algebra l) d.ty.1.mem.2.2.2.2.2
  have integral_function_subring : d.e *ᵥ s • d.E = s • d.E := by rw [mulVec_smul, d.ty.1.mem.2.1]
  have h_loc_18442 := (wt L d.h 0).smul_mem s d.ty.1.conjugate_matrix_action_bound.2.2.2.1
  have decode_assignment := (wt L d.x 1).smul_mem s (d.ty.1.one hB)
  generalize s • d.E = E at e1 e2 integral_function_subring h_loc_18442 decode_assignment
  obtain ⟨X, hX⟩ := exists_bounded_integral_realization (nilpotent_ad_of_nonzero_weight d.ty.1.conjugate_matrix_action_bound.2.1 decode_assignment one_ne_zero)
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ derivation_finset_prod 1
  have exi_122 : (0 : ℝ) ≤ l ^ β := by positivity
  obtain ⟨hb, be, -, theta_sign_exponent⟩ := d.norm_sq_mul_pow_le_sum_of_squares
  have K' : ∀ g ∈ prime_level_subgroup_1 L l, g ∈ projection_sum_smul_eq_self d.h' → g ∈ d.K' := fun g m f => ⟨m, mem_product_preservers_of_projection (norm_nonneg _) m f⟩
  have MatrixNorm_1 : ∀ j : ℕ, X (j * l ^ (ind_102 * β + C * β)) ∈ d.P C := fun j => by
    obtain ⟨v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := mem_of_determinant_product_equations d (hX (j * l ^ (ind_102 * β + C * β))).1 (by rw [mulVec_smul, integral_function_subring])
    have := definable_of_coordinate_preservation _ _ (C * β) (hX (j * l ^ (ind_102 * β + C * β))).1 (mul_one ((l : ℝ) ^ (ind_102 * β + C * β))⁻¹ ▸ arithmetic_function_family_smul (by
      rw [map_mul, ← zpow_natCast, padic_value_prime_zpow, _root_.zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (valuation_nat_cast_le_one_12 _ j)) e2)
    exact ⟨⟨⟨⟨this, v1⟩, v2⟩, mem_product_preservers_of_projection (by positivity) this (le_mul_pow_succ_of_div_le (Submodule.smul_mem _ _ h_loc_18442)).1⟩, mem_product_preservers_of_projection (by positivity) this v3⟩
  have z := d.ty.1.mem.2.2.2.1
  have eval_product_coeff_relation : d.e *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x := by rw [mulVec_mulVec, d.ty.1.clear_denominators_of_polynomial_relation.1]
  have x0 : d.e *ᵥ d.x ∈ wt L d.x 0 := mem_weight_space_iff_ad_mul_vec_eq_smul.2 (by
    rw [mulVec_mulVec, ← commute_ad, ← mulVec_mulVec, ad_mul_vec_self_1, mulVec_zero, Int.cast_zero, zero_smul])
  have h_loc_22729 : ∀ s, (X s).1 *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x - s • E := fun s => by
    have : ad L _ (s • E) *ᵥ d.e *ᵥ d.x = -(s • E) := by
      rw [ad_smul_of_comm_ring, smul_mulVec, mulVec_mulVec, (d.ty.1.clear_denominators_of_polynomial_relation.2.2 E integral_function_subring).1, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mem_weight_space_iff_ad_mul_vec_eq_smul.1 decode_assignment, Int.cast_one, one_smul,
        mulVec_neg, integral_function_subring, smul_neg]
    rw [action_eq_add_ad (hX s).1 (by rw [this, mulVec_neg, ad_mul_vec_self_1, neg_zero]), this, sub_eq_add_neg]
  have sep : ∀ j ∈ range (l ^ (a - (ind_102 + C + 4 + ConjugatePeriodLattice) * β)), ∀ j' ∈ range (l ^ (a - (ind_102 + C + 4 + ConjugatePeriodLattice) * β)), ∀ g : rational_transform_condition_1 n l,
      g.1 * d.e = d.e → (X (j' * l ^ (ind_102 * β + C * β)) * t)⁻¹ * g * (X (j * l ^ (ind_102 * β + C * β)) * t) ∈ prime_level_subgroup_1 L l → j = j' :=
    fun j m j' m' g ge k => by
    have := (normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 theta_sign_exponent ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 k).2.1 exi_122 one_pos.le) ⟨theta_sign_exponent.2, theta_sign_exponent.1⟩ (by positivity) exi_122).1.exi_110
      (be.exi_110 (hb d.x (by simp)) exi_122 exi_122) (by positivity) (by positivity)
    rw [show ∀ t₀ A A' : rational_transform_condition_1 n l, t₀⁻¹ * t * ((A' * t)⁻¹ * g * (A * t)) * (t₀⁻¹ * t)⁻¹ = t₀⁻¹ * (A'⁻¹ * (g * (A * t₀))) from
      fun _ _ _ => by group] at this
    simp only [Units.val_mul, ← mulVec_mulVec, d.tt.2.2 0 _ x0, mul_zero, zpow_zero, one_smul] at this
    rw [show g.1 *ᵥ (X _).1 *ᵥ d.e *ᵥ d.x = (X _).1 *ᵥ d.e *ᵥ d.x by
      rw [h_loc_22729, ← integral_function_subring, ← mulVec_smul, ← mulVec_sub, mulVec_mulVec, ge], mulVec_mulVec _ (X _)⁻¹.1, ← Units.val_mul, (hX _).2, h_loc_22729,
      mulVec_sub, mulVec_smul, inverse_action_on_weight d x0, inverse_action_on_weight d decode_assignment, mul_zero, neg_zero, zpow_zero, one_smul, smul_smul] at this
    have := (arithmetic_family_mono_2 (be.exi_110 (hb d.x (by simp)) exi_122 exi_122) (le_mul_of_one_le_left (by positivity) (by
      rw [mul_one, ← pow_add]; exact derivation_finset_prod _))).add (arithmetic_family_neg_3 this) j₀
    rw [← sub_eq_add_neg, sub_sub_cancel, Pi.smul_apply, e1, smul_eq_mul, mul_one, mul_one, ← sub_mul, map_mul, map_mul,
      ← zpow_natCast (l : ℚ_[l]), padic_value_prime_zpow, padic_value_prime_zpow, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm,
      mul_inv_le_iff₀ (by positivity)] at this
    exact congruence_of_matrix_intertwining (mem_range.1 m) (mem_range.1 m') (p := (ind_102 + C + 4) * β) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (this.trans_eq (by ring))
  have tb : ∀ (M : transform_compatible n ℚ_[l]) (f : ℤ → ℤ), (∀ k ∈ Icc (-2 : ℤ) 2, -f k ≤ (2 * a : ℕ)) → (∀ i, ∀ y ∈ wt L d.x i, M *ᵥ y =
      (l : ℚ_[l]) ^ f i • y) → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ (2 * a) * l ^ (ConjugatePeriodLattice * β)) M := fun M f h k i j => by
    rw [← mul_one M, ← p1, mul_sum, Matrix.sum_apply]
    refine log_sum_le_weighted_fibre_sum _ (by positivity) fun q m => ?_
    rw [show M * π q = (l : ℚ_[l]) ^ f q • π q from matrix_ext_of_eval_eq fun y => by rw [← mulVec_mulVec, k q _ ((p2 q).2 y).1, smul_mulVec]]
    exact arithmetic_function_family_smul (x := π q i) (by rw [padic_value_prime_zpow, ← zpow_natCast]; exact zpow_le_zpow_right₀ l1 (h q m)) ((p2 q).1 i) j
  have maps_to_sup := mem_intersection_of_projection_stabilizers d d.tt.1.1 d.tt.1.2
  classical
  refine ⟨l ^ (a - (ind_102 + C + 4 + ConjugatePeriodLattice) * β), ⟨⟨inf_le_left, fun g m => ad_mul_vec_eq_inclusion_mul_ad_mul_projection d (Nat.le_mul_of_pos_left _ (by omega)) m.1.1.1.1,
    fun g m => ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection d (le_add_left (Nat.le_mul_of_pos_left _ (by omega))) m, bounded_family_preserves_polynomials (by positivity)
      (bounded_linear_family_mono (by positivity) (inv_pow_antitone (by omega)) m)⟩, d.tt.1.1, ?_⟩, ⟨{↑(1 : rational_transform_condition_1 n l)}, (card_singleton _).le, fun k m o ho =>
      mem_singleton.2 ((congrArg (k • ·) (mem_singleton.1 ho)).trans (QuotientGroup.eq.2 (by
        simpa using K' k m.1 (mem_intersection_of_projection_stabilizers d m.1.1 m.2).2))), fun k m => ?_⟩, (range _).image fun j : ℕ => X (j * l ^ (ind_102 * β + C * β)),
    (card_image_of_injOn fun j m j' m' e => sep j m j' m' 1 (one_mul _) (by
      rw [show X _ = X _ from e, mul_one, inv_mul_cancel]; exact one_mem _)).trans (card_range _), forall_mem_image.2 fun j m =>
    ⟨MatrixNorm_1 j, ⟨_, inv_mem (Subgroup.subset_closure ⟨_, (hX _).1⟩), by
      rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _⟩, forall_mem_image.2 fun j' m' g _ ge k => by
        rw [sep j m j' m' g ge k]⟩⟩, by rw [← pow_add]; exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)⟩
  · have := normalized_inverse_data_mul_2 (g := d.t₀) ⟨tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) d.tt.2.2,
      tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) fun _ _ => inverse_action_on_weight d⟩ theta_sign_exponent (by positivity) exi_122
    rw [mul_inv_cancel_left, ← pow_add, ← pow_add] at this
    exact NumberFieldPrimes.normalized_inverse_mono this (prime_pow_le_pow (by nlinarith only [Nat.zero_le ((ind_102 + C + 3) * β)]))
  obtain ⟨m, hm, u, ⟨sl, -, rfl, hs⟩, shifted_commutator_sandwich_eq_zero⟩ := de k m
  have : t⁻¹ * sl.prod * t ∈ d.K' := by
    refine (fun h : sl.prod ∈ d.K'.comap (MulAut.conj t⁻¹).toMonoidHom => by simpa using h) (list_prod_mem fun g q => ?_)
    obtain ⟨y, ⟨⟨y, rfl⟩, mixed_anticommutator_eq_scaled_delta⟩, y2, h_le_4472⟩ := hs g q
    rw [neg_neg] at mixed_anticommutator_eq_scaled_delta
    change d.e *ᵥ y ∈ _ at mixed_anticommutator_eq_scaled_delta
    have specialize_coefficients : ∀ y, d.e *ᵥ d.e *ᵥ y = d.e *ᵥ y := fun y => by rw [mulVec_mulVec, d.ty.1.clear_denominators_of_polynomial_relation.1]
    have : t⁻¹ * g * t ∈ d.K' := K' _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection d le_rfl (definable_of_coordinate_preservation _ _ β (exists_alg_equiv_of_fixed_values _ g t d.tt.1.1 h_le_4472) (by
      have : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (1 * (l ^ (ConjugatePeriodLattice * β) * ((l : ℝ) ^ (C / 2 * β))⁻¹)) (d.t₀⁻¹.1 *ᵥ d.e *ᵥ y) := fun i => by
        rw [← one_mulVec (d.e *ᵥ y), ← p1, sum_mulVec, mulVec_sum, Finset.sum_apply]
        refine log_sum_le_weighted_fibre_sum _ (by positivity) fun q _ => ?_
        rw [inverse_action_on_weight d ((p2 q).2 _).1]
        rcases le_or_gt q 0 with o | o
        · exact arithmetic_function_family_smul (by rw [padic_value_prime_zpow]; exact zpow_le_one_of_nonpos₀ l1 (by nlinarith)) ((p2 q).1.exi_110 y2 (by positivity) (by positivity)) i
        · rw [← specialize_coefficients, weight_space_sup_induction (fun y => π q *ᵥ d.e *ᵥ y = 0) (by simp) (fun x y p p' => by rw [mulVec_add, mulVec_add, p, p', add_zero])
            (fun j o' y m => by_contra fun z => by
              obtain ⟨r1, r2, add_le_mul_add_div⟩ := (p2 q).2 (d.e *ᵥ y)
              have := (d.ty.1.differential_bound_of_chart_power _ j q (r2 (specialize_coefficients y)) (add_le_mul_add_div j (mul_vec_mem_weight (d.ty.1.clear_denominators_of_polynomial_relation.2.2 _ d.ty.1.mem.1).1.symm m)) r1 z (by omega)).2 hB
              nlinarith) mixed_anticommutator_eq_scaled_delta]
          simp; positivity
      have := theta_sign_exponent.2.exi_110 this exi_122 (by positivity)
      rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
      refine arithmetic_family_mono_2 this ?_
      rw [one_mul, ← mul_assoc, ← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
      exact prime_pow_le_pow (by nlinarith only [Nat.mul_le_mul_right β (by omega : ind_102 + ConjugatePeriodLattice + 2 ≤ C / 2)]))))
      (mul_mem (mul_mem (inv_mem maps_to_sup.2) (mem_of_determinant_product_equations d h_le_4472 (specialize_coefficients y)).2.2.1) maps_to_sup.2)
    simpa using this
  have := mul_mem this shifted_commutator_sandwich_eq_zero
  rw [show t⁻¹ * sl.prod * t * ((m * sl.prod * t)⁻¹ * (k * t)) = (m * t)⁻¹ * k * t by group] at this
  exact ⟨m * t, mul_mem ⟨hm.1.1, hm.2⟩ d.tt.1, mem_singleton.2 (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem this)), 1,
    one_mem _, by rw [mul_one]; exact this.1⟩
end finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
