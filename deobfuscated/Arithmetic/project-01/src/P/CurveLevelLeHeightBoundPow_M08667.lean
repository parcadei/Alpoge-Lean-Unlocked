import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.WeierstrassMultivariateIdentity_M36469
import P.WeierstrassDifferentialIdentity_M47005
import P.ThetaDivisionTowerAdd_M50973
import P.WeierstrassArithmeticConditionHolds_M30833
import P.WeierstrassArithmeticConditionHolds_M30097
import P.LegendreDiscriminant_M64050

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassReduction

open residue_matrix_condition_6 residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassModel_3

noncomputable section

theorem curve_level_le_height_bound_pow : EllipticFunctionArithmetic.G.elliptic_level_power_bound := by
  intro K _ _ W _ N l h_loc_1720 hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, h_loc_13869, K1, _, _, h_loc_21267, l1, r, level_ne_one, hg, exists_normalized_moment_derivative⟩ := weierstrass_model_arithmetic K W N l h_loc_1720 hst hN
  have h_loc_23988 : affineHeight_1 l1 = affineHeight_1 l := by
    rw [← weierstrass_arithmetic_condition_holds_2 K1 ℂ h_loc_21267 l1, level_ne_one, weierstrass_arithmetic_condition_holds_2 _ ℂ ι l]
  have hnn : 0 ≤ affineHeight_1 l := affine_height_nonneg_3 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have h_loc_20091 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_19003 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_le_5243 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_loc_19003
  have h_loc_18817 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have abv_100 := one_lt_log_six
  have hH : 26 ≤ 3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_loc_18817]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (ceil_scaled_log_height_bound (Module.finrank ℚ K) (affineHeight_1 l) N : ℝ) := Nat.le_ceil _
  have log_height_linear_family : lie_residual_commutes l1 Λ.N = 3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [lie_residual_commutes, h_loc_23988, h_loc_13869]
  generalize hℓ : ceil_scaled_log_height_bound (Module.finrank ℚ K) (affineHeight_1 l) N = ℓ at hceil ⊢
  have h_loc_9565 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have large_degree : 46000 ≤ ℓ := by exact_mod_cast h_loc_9565
  have h_loc_21473 : 1000 * (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N ≤ ℓ := by
    rw [log_height_linear_family]; nlinarith
  have h_loc_19600 : Height.logHeight (weierstrass_root_parameters l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ lie_residual_commutes l1 Λ.N := by
    have := weierstrass_arithmetic_condition_holds_3 (ι l) Λ K1 h_loc_21267 l1 r level_ne_one hg
    rw [log_height_linear_family]; rw [h_loc_13869, h_loc_23988] at this
    rw [h_loc_18817]; linarith
  obtain ⟨F, hF0, h_le_5286, h_irred_35⟩ := weierstrass_multivariate_identity (ι l) Λ ℓ K1 h_loc_21267 l1 r level_ne_one hg h_loc_19600 h_loc_21473 large_degree
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_ne_zero_224 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_lt_600 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < BoundedTranscendenceData ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_le_5286 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have h_loc_17868 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l h_loc_1720 ι Λ.L1 Λ.weighted_density
  have int_109 := weierstrass_differential_identity (ι l) Λ (BoundedTranscendenceData ℓ) (LocalModelCompatibility ℓ) (quadratic_lt_local_model_bound ℓ (by omega)) _ h_ne_zero_224 h_lt_600 h_irred_35 h_loc_17868
  rw [h_loc_13869] at int_109
  exact int_109.trans (nonneg_of_filtration_level ℓ (by omega))

theorem elliptic_curve_height_bound (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : EllipticFunctionArithmetic.G.char_zero_weierstrass_curve_condition W) (hst : curve_level_condition W N) :
    (N : ℝ) ≤ approximation_constant * ((Module.finrank ℚ K : ℝ) * (1 + affineHeight_1 W.j)) ^ curve_height_constant := by
  obtain ⟨l, h_loc_1720⟩ := WeierstrassHeights.exists_weierstrass_parameter W
  have := WeierstrassHeights.weierstrass_degree_le _ _ _ _ Module.finrank_pos (WeierstrassHeights.affine_height_nonneg_2 _)
    (affine_height_le_j_height_add_ten K W l h_loc_1720) (curve_level_le_height_bound_pow K W N l h_loc_1720 hno hst)
  unfold approximation_constant curve_height_constant
  exact this

theorem elliptic_number_field_estimate : EllipticFunctionArithmetic.G.elliptic_model_condition_1 := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ approximation_constant := by unfold approximation_constant; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ curve_height_constant := by unfold curve_height_constant; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_loc_15426 : (1024 : ℝ) ≤ (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast admissible_bound_ge_thousand_twenty_four hA B hd
  have hdk := residue_matrix_condition_6.F.NumberFieldExtension_2.degree_le_admissible_bound hA B (Module.finrank ℚ K)
  have h_loc_7060 := elliptic_curve_height_bound K W N hno hS
  have h_loc_19828 := residue_matrix_condition_6.GeometricAuxiliaryHypotheses.modular_weierstrass_bound_2 A B hA hU K W N hS
  generalize approximation_constant = c at hc h_loc_7060 ⊢
  generalize curve_height_constant = κ at hκ h_loc_7060 ⊢
  generalize shifted_commutator_sandwich_eq_zero = e at h_loc_19828 ⊢
  set k : ℝ := (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have ten_101 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [ten_101]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_loc_19828 with h1 | h2
  · have h_loc_21736 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have int_109 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have matrix_submodule_bound_combined : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans matrix_submodule_bound_combined
    have map_zeta_ratio : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans int_109
    have hZ2 := Real.self_le_rpow_of_one_le map_zeta_ratio (by linarith : (1 : ℝ) ≤ 2 * κ)
    have nor_101 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have log_height_linear_family : 0 ≤ affineHeight_1 W.j := residue_matrix_condition_6.F.NumberFieldExtension_2.affine_height_nonneg_2 _
    exact residue_matrix_condition_6.F.NumberFieldExtension_2.explicit_growth_bound N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk log_height_linear_family h2 h_loc_7060

theorem weierstrass_field_condition_14 : EllipticFunctionArithmetic.G.legendre_invariant_eq_map_j := by
  intro K _ _ W _ l' h_loc_1720
  obtain ⟨IterateGrowthBounds, h_loc_14091⟩ := h_loc_1720
  have e1 : (residue_matrix_condition_6.MarkedLabel l').c₄ = (↑IterateGrowthBounds.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← h_loc_14091, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (residue_matrix_condition_6.MarkedLabel l').Δ = (↑IterateGrowthBounds.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← h_loc_14091, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑IterateGrowthBounds.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end EllipticFunctionArithmetic.G.WeierstrassReduction

namespace EllipticFunctionArithmetic.G

theorem weierstrass_field_property_2 : legendre_invariant_eq_map_j := WeierstrassReduction.weierstrass_field_condition_14

theorem weierstrass_arithmetic_property : elliptic_level_power_bound := WeierstrassReduction.curve_level_le_height_bound_pow

theorem weierstrass_number_field_estimate_6 : elliptic_model_condition_1 := WeierstrassReduction.elliptic_number_field_estimate

end EllipticFunctionArithmetic.G
