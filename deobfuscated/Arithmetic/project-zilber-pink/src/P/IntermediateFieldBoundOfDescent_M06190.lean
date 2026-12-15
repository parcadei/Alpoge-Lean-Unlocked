import P.ArithmeticFamilyMono_M77201
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
section h_arg_4103
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}
end h_arg_4103
section h_arg_2466
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
end h_arg_2466
section h_arg_6202
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {x : complex_coordinate_condition n K} {π : ℤ → transform_compatible n K}
end h_arg_6202
section h_arg_13341
variable {l : ℕ} [Fact l.Prime]
end h_arg_13341
section h_arg_293
variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {x : complex_coordinate_condition n ℚ_[l]} {π : ℤ → transform_compatible n ℚ_[l]}
end h_arg_293
section h_arg_8807
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K]
end h_arg_8807
section h_arg_4345
variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {x : complex_coordinate_condition n ℚ_[l]} {π : ℤ → transform_compatible n ℚ_[l]}
end h_arg_4345
section h_arg_8053
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K]
end h_arg_8053
section h_arg_1305
variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {x : complex_coordinate_condition n ℚ_[l]} {π : ℤ → transform_compatible n ℚ_[l]}
end h_arg_1305
section h_arg_7461
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K]
variable [CharZero K]
end h_arg_7461
instance [PolynomialMethods.T.Sc] {S : PolynomialMethods.T.BoundedCoefficientFamily} {i : ℕ} (polynomial_index_type_3 reduction_fiber_set : ℕ) [PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds ((polynomial_index_type_3 + 1) * reduction_fiber_set + ((polynomial_index_type_3 + 1) * reduction_fiber_set + (polynomial_index_type_3 + 1)))) i] :
    PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (prime_fiber_bound polynomial_index_type_3 reduction_fiber_set)) i := normalized_inverse_of_weight_bounds (b := (polynomial_index_type_3 + 1) * reduction_fiber_set + ((polynomial_index_type_3 + 1) * reduction_fiber_set + (polynomial_index_type_3 + 1))) le_rfl
instance [PolynomialMethods.T.Sc] {S : PolynomialMethods.T.BoundedCoefficientFamily} {i : ℕ} (prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set : ℕ) [PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds ((prime_weight_condition_4 + (polynomial_index_type_3 + 1)) * reduction_fiber_set + (prime_weight_condition_4 + (polynomial_index_type_3 + 1)))) i] :
    PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (weighted_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set)) i := normalized_inverse_of_weight_bounds (b := (prime_weight_condition_4 + (polynomial_index_type_3 + 1)) * reduction_fiber_set + (prime_weight_condition_4 + (polynomial_index_type_3 + 1))) le_rfl
instance [PolynomialMethods.T.Sc] {S : PolynomialMethods.T.BoundedCoefficientFamily} {i : ℕ} (prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set : ℕ) [PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (prime_fiber_bound polynomial_index_type_3 reduction_fiber_set + (weighted_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set + 1))) i] :
    PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set)) i := normalized_inverse_of_weight_bounds (b := prime_fiber_bound polynomial_index_type_3 reduction_fiber_set + (weighted_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set + 1)) le_rfl
instance [PolynomialMethods.T.Sc] {S : PolynomialMethods.T.BoundedCoefficientFamily} {i : ℕ} (prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set : ℕ) [PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set * reduction_fiber_set + combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set)) i] :
    PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set)) i := normalized_inverse_of_weight_bounds (b := combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set * reduction_fiber_set + combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) le_rfl
instance [PolynomialMethods.T.Sc] {S : PolynomialMethods.T.BoundedCoefficientFamily} {i : ℕ} (prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set : ℕ) [PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set * reduction_fiber_set + prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set)) i] :
    PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (reduction_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set)) i := normalized_inverse_of_weight_bounds (b := prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set * reduction_fiber_set + prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) le_rfl
instance [PolynomialMethods.T.Sc] {S : PolynomialMethods.T.BoundedCoefficientFamily} {i : ℕ} (prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set : ℕ) [PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (reduction_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set + weighted_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set + prime_fiber_bound polynomial_index_type_3 reduction_fiber_set)) i] :
    PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (prime_weight_bound_of_indices prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set)) i := normalized_inverse_of_weight_bounds (b := reduction_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set + weighted_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set + prime_fiber_bound polynomial_index_type_3 reduction_fiber_set) le_rfl
theorem intermediate_field_bound_of_descent [PolynomialMethods.T.Sc] (parabolic_conjugation_integrality : T.exists_adjoint_weight_projector) (fb : finite_scale_index.finitary_prime_condition.T.ComplexMatrixHypotheses) (exists_right_inverse_in_group : finite_scale_index.finitary_prime_condition.T.polynomial_scale_condition_1) (quadratic_form_le_of_weight_bound : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) : finite_scale_index.finitary_prime_condition.T.scaled_polynomial_hypothesis := by
  intro c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := parabolic_conjugation_integrality c
  obtain ⟨polynomial_index_type_3, hCF⟩ := fb c
  obtain ⟨reduction_fiber_set, h_loc_19445⟩ := exists_right_inverse_in_group c
  obtain ⟨extend_local_section, hCE⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨0, fun C _ => ⟨4 * (polynomial_index_type_3 + 2 * prime_weight_condition_4) + 2 * prime_weight_condition_4 + prime_weight_bound_of_indices prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg has_independent_restrictions hκ
  obtain ⟨T, h_loc_10579⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, h_loc_10579] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← h_loc_10579]; exact d.tt.2.2
  have h_le_4013 : T ∈ G L ℚ_[l] := by rw [← h_loc_10579, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, noe_100⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have h_loc_2816 : AffineRelationSystem L (exists_homogeneous_polynomial_over_algebra l) c b := by rw [← noe_100]; exact d.ok.1
  have hb1 : 1 ≤ b := one_le_relation_bound L (exists_homogeneous_polynomial_over_algebra l) h_loc_2816
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := zero_le_one.trans hb1
  have level_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.clear_denominators_of_polynomial_relation.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.conjugate_matrix_action_bound
  have nor_101 : 2 ≤ c := by have := h_loc_2816.1; omega
  have hZc : IntegralMatrixRealization L c d.x := integral_matrix_realization_mono_1 hZ2 nor_101
  have hxb : Ari_100 (exists_homogeneous_polynomial_over_algebra l) b d.x := by rw [← noe_100]; exact d.norm_sq_mul_pow_le_sum_of_squares.1 d.x (by simp)
  have h_loc_8307 : ∀ j : ℤ, ∃ π : transform_compatible n ℚ_[l], SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ prime_weight_condition_4) π ∧
      ∀ i (y : complex_coordinate_condition n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, h_arg_2151, hπ⟩ := h_le_7729 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) b h_loc_2816 d.x hZc hxb {j}
    refine ⟨π, h_arg_2151, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π h_loc_10901 hπ using h_loc_8307
  have hB0 : 0 ≤ b ^ prime_weight_condition_4 := pow_nonneg analytic_polynomial_condition_of_special_linear prime_weight_condition_4
  have hx0 : d.x ∈ wt L d.x 0 := by rw [mem_wt_iff_ad_mul_vec, finite_scale_index.L.ad_mul_vec_self_1]; simp
  have h_loc_8028 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have h_loc_8160 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← h_loc_8028]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have h_loc_21685 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.clear_denominators_of_polynomial_relation.2.2 d.x hex).1
  have h_loc_17865 : d.e * T.1 = T.1 * d.e := matrix_ext_of_weight_spaces hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (mul_vec_mem_weight_of_commute h_loc_21685 hy)]
  have h_loc_2715 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right h_loc_17865).eq
  have h_mem_817 : k ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have h_loc_213 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_mem_817).1
  obtain ⟨⟨val_151, h_le_3296⟩, ⟨h_loc_5511, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 h_mem_817).2
  have h_cont_126 : (k : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have pullback_vector_eq : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 h_cont_126 _ (by simp)
  have h_loc_24192 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right pullback_vector_eq).eq
  have h_loc_3057 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L k.1 := h_loc_213.1.1
  have h_loc_15385 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (k⁻¹).1 := h_loc_213.1.2
  have h_loc_251 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_length)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, has_independent_restrictions]
  have h_loc_5415 : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (fixed_of_commuting_matrix pullback_vector_eq (fixed_of_commuting_matrix h_loc_17865 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨h_le_1469, -⟩, ⟨h_le_1329, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, h_mem_425⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have h_mem_291 : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← h_mem_425]; exact mem_range_iff_fixed_1 he
  have hVs : Lie.Sub L V := by rw [← h_mem_425]; exact lie_subalgebra_range_of_idempotent he fun a ha => (ty.clear_denominators_of_polynomial_relation.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← h_mem_425]; exact eq_zero_of_central_in_range he fun a ha => (ty.clear_denominators_of_polynomial_relation.2.2 a ha).2
  have hxV : d.x ∈ V := (h_mem_291 _).2 hex
  by_cases eval2_smul_of_is_homogeneous : a ≤ (polynomial_index_type_3 + 2 * prime_weight_condition_4) * β
  · have hs := weight_projection_congruence hZ2 hπ hB0 h_loc_10901 hT val_151 h_loc_5511
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ prime_weight_condition_4 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ prime_weight_condition_4) ≤
        (l : ℝ) ^ ((4 * (polynomial_index_type_3 + 2 * prime_weight_condition_4) + 2 * prime_weight_condition_4 + prime_weight_bound_of_indices prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) * β) := by
      rw [hz, ← noe_100, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_length (by nlinarith [eval2_smul_of_is_homogeneous, Nat.zero_le (prime_weight_bound_of_indices prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set * β)])
    exact ⟨separating_coordinates_mono hs.1 hle, separating_coordinates_mono hs.2 hle⟩
  have hlg : (polynomial_index_type_3 + 2 * prime_weight_condition_4) * β < a := not_le.1 eval2_smul_of_is_homogeneous
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ prime_weight_condition_4 * b ^ prime_weight_condition_4) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have h_ne_zero_1195 : b ^ polynomial_index_type_3 * (b ^ prime_weight_condition_4 * b ^ prime_weight_condition_4) = (l : ℝ) ^ ((polynomial_index_type_3 + 2 * prime_weight_condition_4) * β) := by
    rw [← noe_100, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ polynomial_index_type_3 * r < 1 := by
    have e1 : b ^ polynomial_index_type_3 * r = (l : ℝ) ^ ((polynomial_index_type_3 + 2 * prime_weight_condition_4) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← h_ne_zero_1195, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ level_ne_one hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have h_mem_490 : k.1 *ᵥ d.x ∈ V := (h_mem_291 _).2 (fixed_of_commuting_matrix pullback_vector_eq hex)
  have h_lt_1098 : IntegralMatrixRealization L c (k.1 *ᵥ d.x) := integral_matrix_realization_mul_vec h_loc_3057 hZc
  have h_loc_15240 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := h_le_3296.exi_110 hxb (abs_nonneg _) analytic_polynomial_condition_of_special_linear
    rw [sub_mulVec, one_mulVec] at h1
    exact arithmetic_family_mono h1 (mul_le_of_le_one_left analytic_polynomial_condition_of_special_linear h_loc_251)
  have h_le_515 : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [h_loc_5415 _ (fixed_of_commuting_matrix h_loc_2715 ((h_mem_291 z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_loc_19596 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (h_mem_291 _).2 (fixed_of_commuting_matrix h_loc_24192 ((h_mem_291 z).1 hz))
  have h_loc_142 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := mul_vec_mem_lower_filtration h_loc_15385 hz; rwa [h_loc_142] at this
  have h_loc_19040 : ∀ i, SquareCornerBounds (exists_homogeneous_polynomial_over_algebra l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrank_le_of_mul_vec_mem (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(h_mem_291 _).2 (fixed_of_commuting_matrix pullback_vector_eq ((h_mem_291 y).1 (Submodule.mem_inf.1 hy).1)), mul_vec_mem_lower_filtration h_loc_3057 (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := weight_projection_transfer hZ2 hπ hB0 h_loc_10901 hT h_le_1469 h_le_515 h_loc_5511 h_loc_19596 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) b h_loc_2816 V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc h_lt_1098 h_mem_490 h_loc_15240 hρ h_loc_19040
  have h_loc_12395 : b ≤ b ^ (polynomial_index_type_3 + 1) := le_self_pow₀ hb1 (by omega)
  have h_lt_505 : 0 ≤ b ^ polynomial_index_type_3 * r := mul_nonneg (pow_nonneg analytic_polynomial_condition_of_special_linear _) hr0
  have h_loc_21028 : b ^ polynomial_index_type_3 * r ≤ b ^ (polynomial_index_type_3 + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have h_loc_2587 : IntegralMatrixRealization L c (-d.x) := integral_matrix_realization_neg hZc
  have h_loc_14353 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) b (-d.x) := arithmetic_family_neg_2 hxb
  have h_mem_2383 : -d.x ∈ V := V.neg_mem hxV
  have dedekind_valuation := (h_loc_19445 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) (b ^ (polynomial_index_type_3 + 1)) (affine_relation_system_mono_1 h_loc_2816 h_loc_12395) V d.x (b ^ polynomial_index_type_3 * r) hZc
    (arithmetic_family_mono hxb h_loc_12395) hVs hxV h_lt_505 h_loc_21028).2
  obtain ⟨h_arg_13935, valuation_polynomial_data, h_loc_11579, huV, h_arg_13537, -⟩ := dedekind_valuation u hu
  obtain ⟨-, h_loc_3070, -, -, -, -⟩ := dedekind_valuation u⁻¹ h_loc_11579
  rw [← pow_succ] at hu'
  have h_loc_13369 := (h_loc_19445 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) (b ^ (polynomial_index_type_3 + 1)) (affine_relation_system_mono_1 h_loc_2816 h_loc_12395) V (-d.x) (b ^ (polynomial_index_type_3 + 1)) h_loc_2587
    (arithmetic_family_mono h_loc_14353 h_loc_12395) hVs h_mem_2383 (pow_nonneg analytic_polynomial_condition_of_special_linear _) le_rfl).2
  obtain ⟨h_arg_4146, h_arg_8932, h_arg_216, h_arg_7220, -, -⟩ := h_loc_13369 u' hu'
  obtain ⟨-, h_arg_3326, -, -, -, -⟩ := h_loc_13369 u'⁻¹ h_arg_216
  have hu1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ ((polynomial_index_type_3 + 1) * reduction_fiber_set)) u.1 := separating_coordinates_of_bound (separating_coordinates_mono valuation_polynomial_data (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg analytic_polynomial_condition_of_special_linear _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_lt_1125 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ ((polynomial_index_type_3 + 1) * reduction_fiber_set)) (u⁻¹).1 := separating_coordinates_of_bound (separating_coordinates_mono h_loc_3070 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg analytic_polynomial_condition_of_special_linear _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_loc_6528 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ ((polynomial_index_type_3 + 1) * reduction_fiber_set + (polynomial_index_type_3 + 1))) u'.1 :=
    separating_coordinates_of_bound (by rw [← pow_pow_mul_pow b (polynomial_index_type_3 + 1) reduction_fiber_set]; exact h_arg_8932) (one_le_pow₀ hb1)
  have h_loc_16672 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ ((polynomial_index_type_3 + 1) * reduction_fiber_set + (polynomial_index_type_3 + 1))) (u'⁻¹).1 :=
    separating_coordinates_of_bound (by rw [← pow_pow_mul_pow b (polynomial_index_type_3 + 1) reduction_fiber_set]; exact h_arg_3326) (one_le_pow₀ hb1)
  have matrix_comparison_of_local_data : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ 0) k.1 := by rw [pow_zero]; exact val_151
  have h_le_331 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact h_loc_5511
  obtain ⟨m, h_le_3771⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have h_loc_17460 := (hCE n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) b h_loc_2816).1
  have h_le_6811 : m ∈ G L ℚ_[l] := by rw [h_le_3771]; exact mul_mem (inv_mem (mul_mem (h_loc_17460 h_arg_13935) (h_loc_17460 h_arg_4146))) h_loc_213
  have h_loc_17746 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L m.1 := h_le_6811.1.1
  have h_le_8669 : m.1 *ᵥ d.x = d.x := by
    rw [h_le_3771, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (matrix_ext_of_weight_spaces hZ2 fun i _ y hy => by
    have h_loc_12911 : m.1 *ᵥ y ∈ wt L d.x i := by have := mul_vec_mem_weight_space_image h_loc_17746 hy; rwa [h_le_8669] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ h_loc_12911, mulVec_smul])
  have hk' : k = u * u' * m := by rw [h_le_3771, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [h_le_3771]; group
  have hm1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ prime_fiber_bound polynomial_index_type_3 reduction_fiber_set) m.1 := by
    rw [h_le_3771, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact separating_coordinates_power_transfer hb1 (le_of_eq (by unfold prime_fiber_bound; ring))
      (separating_coordinates_mul analytic_polynomial_condition_of_special_linear (separating_coordinates_mul analytic_polynomial_condition_of_special_linear h_loc_16672 h_lt_1125) matrix_comparison_of_local_data)
  have h_loc_20033 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ prime_fiber_bound polynomial_index_type_3 reduction_fiber_set) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact separating_coordinates_power_transfer hb1 (le_of_eq (by unfold prime_fiber_bound; ring))
      (separating_coordinates_mul analytic_polynomial_condition_of_special_linear h_le_331 (separating_coordinates_mul analytic_polynomial_condition_of_special_linear hu1 h_loc_6528))
  have h_mem_1721 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h_loc_19596 _ (mul_vec_mem_of_map_eq huV (mul_vec_mem_of_map_eq h_arg_7220 hy))
  have h_loc_16384 := (hCE n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) b h_loc_2816).2.1
  have h_loc_18466 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (T⁻¹).1 := h_le_4013.1.2
  have h_loc_25224 : ∀ (h : complex_coordinate_condition n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(h_mem_291 _).2 (fixed_of_commuting_matrix h_loc_2715 ((h_mem_291 y).1 (Submodule.mem_inf.1 hy).1)),
      by have := mul_vec_mem_lower_filtration h_loc_18466 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have h_loc_1461 : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, h_loc_8160]
  have hU' : PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c V (-d.x) (b ^ (prime_weight_condition_4 + (polynomial_index_type_3 + 1))) (T⁻¹ * u' * T) := by
    have := determinant_equations_conjugation (P := T⁻¹) (r' := b ^ (prime_weight_condition_4 + (polynomial_index_type_3 + 1))) h_loc_16384 h_loc_18466 (by rw [neg_neg]; exact h_loc_25224 d.x (-1) h_loc_8160)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact weight_projection_bound hZ2 hπ hB0 h_loc_10901 hT
          (lower_bound_mono L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg analytic_polynomial_condition_of_special_linear _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have denominator_mul_height_le_prod := weight_action_bound_of_projectors hZ2 hπ hB0 h_loc_10901 hT
  have hU : PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ prime_weight_condition_4 * (b ^ polynomial_index_type_3 * r)) (T⁻¹ * u * T) := by
    have := determinant_equations_conjugation (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ prime_weight_condition_4 * (b ^ polynomial_index_type_3 * r)) h_loc_16384 h_loc_18466 (h_loc_25224 (-d.x) (-1) h_loc_1461)
      (fun y _ hyr => denominator_mul_height_le_prod.2.exi_110 hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) h_lt_505) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (prime_weight_condition_4 + (polynomial_index_type_3 + 1)) := le_self_pow₀ hb1 (by omega)
  have double_le_scaled_pow := (h_loc_19445 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) (b ^ (prime_weight_condition_4 + (polynomial_index_type_3 + 1))) (affine_relation_system_mono_1 h_loc_2816 hb2) V (-d.x) (b ^ (prime_weight_condition_4 + (polynomial_index_type_3 + 1))) h_loc_2587
    (arithmetic_family_mono h_loc_14353 hb2) hVs h_mem_2383 (pow_nonneg analytic_polynomial_condition_of_special_linear _) le_rfl).2
  obtain ⟨-, h_mem_1584, h_arg_12266, -, -, -⟩ := double_le_scaled_pow _ hU'
  obtain ⟨-, h_arg_9280, -, h_arg_13022, -, -⟩ := double_le_scaled_pow _ h_arg_12266
  have hV1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ weighted_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) (T⁻¹ * u' * T).1 :=
    separating_coordinates_of_bound (by rw [weighted_prime_fiber_bound, ← pow_pow_mul_pow]; exact h_mem_1584) (one_le_pow₀ hb1)
  have hV1' : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ weighted_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) (T⁻¹ * u' * T)⁻¹.1 :=
    separating_coordinates_of_bound (by rw [weighted_prime_fiber_bound, ← pow_pow_mul_pow]; exact h_arg_9280) (one_le_pow₀ hb1)
  obtain ⟨stable_under_fiber_extension, h_loc_18223⟩ : ∃ stable_under_fiber_extension, stable_under_fiber_extension = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (b ^ combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) stable_under_fiber_extension := by
    rw [h_loc_18223]; exact arithmetic_family_mul_vec analytic_polynomial_condition_of_special_linear h_loc_20033 (arithmetic_family_mul_vec analytic_polynomial_condition_of_special_linear hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ stable_under_fiber_extension = stable_under_fiber_extension := (h_mem_291 _).1 (by rw [h_loc_18223]; exact h_mem_1721 _ (mul_vec_mem_of_map_eq h_arg_13022 hxV))
  have h_mem_1269 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ stable_under_fiber_extension := by
    rw [h_loc_5415 stable_under_fiber_extension hwV, h_loc_18223]
    conv_lhs => rw [h_mem_1269]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_mem_1178 : b ≤ b ^ combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set := le_self_pow₀ hb1 (by unfold combined_prime_fiber_bound; positivity)
  have h_loc_670 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (b ^ combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := h_le_1469.exi_110 hwb zero_le_one (pow_nonneg analytic_polynomial_condition_of_special_linear _); rwa [one_mul] at this
  have h_ne_201 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (b ^ combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    arithmetic_family_sub_1 h_loc_670 (arithmetic_family_mono hxb h_mem_1178)
  have h_mem_66 : d.x ∈ lo L (-d.x) 0 := weight_space_le_lower_filtration le_rfl (by simpa using mem_neg_weight_of_mem_weight hx0)
  have h_loc_6838 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, h_loc_8160]; simp only [Units.val_mul, ← mulVec_mulVec, h_loc_8028]
  have h_mem_1056 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [h_loc_6838]
    refine h_loc_25224 (-d.x) (-1) h_loc_1461 _ (Submodule.mem_inf.2 ⟨V.sub_mem (mul_vec_mem_of_map_eq huV hxV) hxV, ?_⟩)
    have := h_arg_13537 0 d.x h_mem_66; rwa [zero_sub] at this
  have h_loc_369 := h_loc_19445 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) (b ^ combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) (affine_relation_system_mono_1 h_loc_2816 h_mem_1178) V d.x (b ^ combined_prime_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) hZc
    (arithmetic_family_mono hxb h_mem_1178) hVs hxV (pow_nonneg analytic_polynomial_condition_of_special_linear _) le_rfl
  obtain ⟨ũ, h_arg_4366, h_arg_1907⟩ := h_loc_369.1 _ h_mem_1056 h_ne_201
  rw [pow_pow_mul_pow] at h_arg_4366
  have h_loc_15306 : b ≤ b ^ prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set :=
    h_mem_1178.trans (pow_le_pow_right₀ hb1 (by unfold prime_reduction_bound_3; exact Nat.le_add_left _ _))
  have h_loc_13516 := (h_loc_19445 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) (b ^ prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) (affine_relation_system_mono_1 h_loc_2816 h_loc_15306) V d.x (b ^ prime_reduction_bound_3 prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) hZc
    (arithmetic_family_mono hxb h_loc_15306) hVs hxV (pow_nonneg analytic_polynomial_condition_of_special_linear _) le_rfl).2
  obtain ⟨-, h_arg_4415, h_arg_7176, -, -, h_arg_14511⟩ := h_loc_13516 ũ h_arg_4366
  obtain ⟨-, h_arg_3764, -, -, -, -⟩ := h_loc_13516 ũ⁻¹ h_arg_7176
  have h_loc_14946 : ũ = T⁻¹ * u * T := h_arg_14511 _ _ hU (by rw [h_arg_1907, add_sub_cancel])
  have h_loc_12483 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ reduction_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) (T⁻¹ * u * T).1 :=
    separating_coordinates_of_bound (by rw [← h_loc_14946, reduction_fiber_bound, ← pow_pow_mul_pow]; exact h_arg_4415) (one_le_pow₀ hb1)
  have hUU' : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (b ^ reduction_fiber_bound prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) (T⁻¹ * u * T)⁻¹.1 :=
    separating_coordinates_of_bound (by rw [← h_loc_14946, reduction_fiber_bound, ← pow_pow_mul_pow]; exact h_arg_3764) (one_le_pow₀ hb1)
  have hfin : b ^ prime_weight_bound_of_indices prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set ≤ (l : ℝ) ^ ((4 * (polynomial_index_type_3 + 2 * prime_weight_condition_4) + 2 * prime_weight_condition_4 + prime_weight_bound_of_indices prime_weight_condition_4 polynomial_index_type_3 reduction_fiber_set) * β) := by
    rw [← noe_100, ← pow_mul]
    exact pow_le_pow_right₀ one_le_length (by nlinarith [Nat.zero_le ((4 * (polynomial_index_type_3 + 2 * prime_weight_condition_4) + 2 * prime_weight_condition_4) * β)])
  rw [heq]
  refine ⟨separating_coordinates_mono ?_ hfin, separating_coordinates_mono ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact separating_coordinates_mul analytic_polynomial_condition_of_special_linear (separating_coordinates_mul analytic_polynomial_condition_of_special_linear h_loc_12483 hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact separating_coordinates_power_transfer hb1 (le_of_eq (by unfold prime_weight_bound_of_indices; ring)) (separating_coordinates_mul analytic_polynomial_condition_of_special_linear (separating_coordinates_mul analytic_polynomial_condition_of_special_linear h_loc_20033 hV1') hUU')
end finite_scale_index.finitary_prime_condition
