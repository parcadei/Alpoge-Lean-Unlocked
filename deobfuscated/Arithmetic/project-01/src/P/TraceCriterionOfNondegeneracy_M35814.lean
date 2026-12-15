import P.LieSubalgebraPolynomialBound_M43306
import P.FgAdjoinAndIsTranscendenceBasis_M19245
import P.ToRealMul_M53340

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix IntegralMatrixLattices
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem trace_criterion_of_nondegeneracy (h1 : coefficientNorm_1) (h3 : period_coordinate_list) (h5 : lie_trace_nondegeneracy) : lie_subalgebra_polynomial_bound := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 4) * Fintype.card (power_series_order_ideal g × power_series_order_ideal g), PolynomialMatrix_4.valuation_comparison_of_relations hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N h_mem_1809 h_loc_14661 hle local_valuation_transfer_of_variable_family h_loc_14232 hN
  obtain ⟨hcc, -, hQ, dif_105, -⟩ := (h1 g).1 τ h_mem_1809.1
  obtain ⟨P, hP⟩ := local_implicit_function_estimate _ hQ
  have h_loc_13041 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at dif_105
    exact IsUnit.of_mul_eq_one_right _ dif_105
  obtain ⟨st, b, I, hst⟩ := exists_integral_left_inverse P P⁻¹ (Matrix.mul_nonsing_inv P h_loc_13041) (Matrix.nonsing_inv_mul P h_loc_13041)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, lie_subspace_compatible 𝔩 τ → ∀ x ∈ derivation_residue_set 𝔩, st x ∈ derivation_residue_set 𝔩 := by
    intro 𝔩 h_arg_3462 x hx
    have commuting_matrix_polynomial_relation : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (specialization_of_mem_residue h_arg_3462.2.1 x hx)
    have e : finite_type_of_open_fiber_point τ * st x = finite_type_of_open_fiber_point τ * (complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) := by
      rw [hst, finite_type_of_open_fiber_point, Matrix.mul_neg, ← Matrix.mul_assoc, commuting_matrix_polynomial_relation, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (complex_of_rooted_direction_system τ) x, Matrix.mul_assoc _ (complex_of_rooted_direction_system τ), ← Matrix.mul_assoc (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ h_arg_3462).1 x hx
  obtain ⟨-, -, -, wed_100, -, hpr⟩ := h5 g 𝔥 τ h_mem_1809
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_arg_10441⟩ := h5 g 𝔫 τ h_loc_14661
  obtain ⟨v, wed_100⟩ := (wed_100 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, spe_100, -⟩ := hpr N v wed_100
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, -⟩ := h_arg_10441 N₀ v₀ hv₀
  have he : IntegralFieldRealization (derivation_residue_set 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, spe_100⟩
  have hp₀ : IntegralFieldRealization (derivation_residue_set 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩
  have lie_103 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : IntegralFieldRealization (derivation_residue_set 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [homogeneous_family_smul_pow]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [homogeneous_family_smul_pow, hp₀.id x hx, smul_smul, inv_mul_cancel₀ lie_103]
    · rw [homogeneous_family_smul_pow, homogeneous_family_smul_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_le_3096, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_mem_1809) (hstab 𝔫 h_loc_14661)
    (real_span_le_of_mem _ fun A hA => to_real_mem_lie (hle hA)) (bracket_span_le local_valuation_transfer_of_variable_family) (trace_mul_eq_zero_of_commutators h_loc_14232)
  refine ⟨D, h_le_3096.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, submodule_independence⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [to_real_int_matrix]), fun Y hY => ?_⟩
  have h := submodule_independence _ (to_real_mem_lie hY)
  rw [← to_real_int_matrix, ← to_real_int_matrix, ← Rat.cast_natCast, ← to_real_rat_smul, ← to_real_sub, ← to_real_mul, trace_to_real_1] at h
  exact_mod_cast h

end SiegelGeometry
