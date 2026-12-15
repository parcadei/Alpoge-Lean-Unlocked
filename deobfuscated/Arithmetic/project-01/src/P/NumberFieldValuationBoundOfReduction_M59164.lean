import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsQuarticDuplicationMatrix_M37412

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (arithmetic_point_condition Pol_100)
open SmoothHypersurfaces_1.PolynomialGrowth (weighted_norm_bound)

theorem number_field_valuation_bound_of_reduction : ReductionAndAtlasHypotheses → exists_change_with_bounded_coefficients := by
  intro o s N n d a b c₀ ha
  have combine_algebra_blocks := o.matrix_action_on_polynomial
  have sh := o.logarithmic_height_condition_8
  obtain ⟨c₁, h1⟩ := o.galois_condition_2 c₀
  obtain ⟨c₆, abv_100⟩ := o.radial_contraction_of_theta_locus.2 s N d
  obtain ⟨c₂, c₃, c₄, h_loc_8047, h3⟩ := NumberFieldValuation.exists_quartic_duplication_matrix combine_algebra_blocks sh o.exists_supported_symplectic_reduction o.finite_field_condition_2 o.field_valuation_condition o.integral_valuation_condition_7 o.arithmetic_field_condition o.inertia_action_of_finite_order o.radial_contraction_of_theta_locus ha b s N n d c₁
  have h_loc_20596 : weighted_norm_bound fun X => (c₆ : ℝ) * X ^ c₆ := (weighted_norm_bound.const c₆).mul (weighted_norm_bound.analytic_at_matrix_of.pow c₆)
  have projection_eq_of_bracket_eq_zero := (weighted_norm_bound.const c₃).mul (h_loc_20596.pow c₃)
  obtain ⟨c, hc⟩ := (weighted_norm_bound.const c₂).mul ((h_loc_20596.add (((((weighted_norm_bound.const h_loc_8047).mul (((weighted_norm_bound.const 1).add projection_eq_of_bracket_eq_zero).pow (c₁ * (N * N)))).mul
    ((weighted_norm_bound.const c₄).mul (h_loc_20596.pow c₄))).mul weighted_norm_bound.analytic_at_matrix_of).mul projection_eq_of_bracket_eq_zero)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ M F H hM H1 hF hG ⟨L, _, _, _, g, hL, h_loc_5334⟩
  obtain ⟨L', _, _, _, h_loc_22745, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hX
  have exists_square_decomposition_of_quartic : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hX) H1
  have hS : ∀ α, Pol_100 ((M : ℝ) * |(discr K : ℝ)| * H) ((matrix_action_on_polynomial g.val (map (algebraMap K L) F)).coeff α) := fun α =>
    ⟨(h_loc_5334 α).1.imp fun _ k => ⟨k.1, k.2.1.trans l1, k.2.2⟩, fun ι => ((h_loc_5334 α).2 ι).trans l1⟩
  have hF' : matrix_polynomial_degree_bound d (map (algebraMap K L') F) := ((combine_algebra_blocks s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.multiadditive_extension
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : matrix_action_on_polynomial g'.val (map (algebraMap K L') F) = map (algebraMap L L') (matrix_action_on_polynomial g.val (map (algebraMap K L) F)) := by
    rw [((combine_algebra_blocks s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, h_le_1525, hT⟩ := (abv_100 L' (matrix_action_on_polynomial g'.val (map (algebraMap K L') F)) _ (((combine_algebra_blocks s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((combine_algebra_blocks s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) h_le_1525) hF hG hT
  refine ⟨γ, fun α => NumberFieldValuation.mono (hγ α) (le_trans ?_ (hc _ hH).2)⟩
  have first_variable_not_mem_ideal := zero_le_one.trans hH
  have pol_105 := zero_le_one.trans hX
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at exists_square_decomposition_of_quartic first_variable_not_mem_ideal ⊢
  generalize (M : ℝ) * |(discr K : ℝ)| = Y at exists_square_decomposition_of_quartic pol_105 ⊢
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic (by positivity)) (by positivity))) _) c₂.cast_nonneg

end ProjectiveVarieties_1
