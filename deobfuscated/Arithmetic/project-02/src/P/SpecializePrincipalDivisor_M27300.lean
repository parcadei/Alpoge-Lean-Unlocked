module
public import P.DegreeMapDomain_M53249
public import P.RatFuncDerivationReciprocal_M57812
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

variable {sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility} {z : L}

theorem specialization_place_condition.specialize_principal_divisor (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.PointTransferHypotheses) (hz : R.SeparatingIntegralElement z) :
    relative_derivation_at analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z) = (relative_derivation_at k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.residue_valuation_bound
  refine eq_of_le_of_degree_le (fun Q => ?_) ?_
  swap
  · rw [degree_map_domain, (derivation_dimension_eq hzs).1, (derivation_dimension_eq hzb).1, h.integral_basis_comparison]
  obtain ⟨x, hx⟩ := h.exists_dedekind_data
  obtain ⟨t, ht, h_loc_18107⟩ : ∃ t, R.DegreePreservingParameter t ∧ Q.1 (R.exists_surjective_residue_map_1 t) ≤ 1 := by
    rcases le_total (Q.1 (R.exists_surjective_residue_map_1 x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.exi_104, ?_⟩
      rw [residue_factorization_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := exists_prescribed_valuation_exponents ht.transcendental h_loc_18107
  obtain ⟨m₁, hm₁⟩ := ht.exists_residue_lift_mem h.integral_basis_comparison
  obtain ⟨b, hbL, analytic_polynomial_condition_of_special_linear, h_loc_24222, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, h_ne_zero_72, h_loc_11090, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : Isr_100 k L) ≤ m • (exists_monic_division_degree_bound k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := commuting_matrix_polynomial_relation _ _ (relative_derivation_mem_double_translate hzs hE h_ne_zero_72)
  rw [hz.residue_map_derivation a h_loc_11090, hab] at hd
  obtain ⟨has_matrix_derivative_at_ratio, h_loc_1230⟩ := order_deriv_eq_neg_relative hzb h_loc_24222
  have hQ := (mem_divisor_space_iff_2 has_matrix_derivative_at_ratio).1 hd Q
  rw [h_loc_1230] at hQ
  have h_loc_23654 : ((2 • m • (exists_monic_division_degree_bound k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← commuting_matrix_polynomial_relation.negative_part_specialization_eq_map_domain ht]
    simp [(negative_part_eq_zero_iff_valuation_le_one).2 h_loc_18107]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, h_loc_23654, add_zero] at hQ
  linarith

theorem specialization_place_condition.specialize_multiple_divisor (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.PointTransferHypotheses) (hz : R.SeparatingIntegralElement z)
    (n : ℕ) : power_span_1 analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z) n = galois_double_theta_translate (((n : ℤ) • relative_derivation_at k z).mapDomain sp) := by
  rw [power_span_1, commuting_matrix_polynomial_relation.specialize_principal_divisor h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
theorem genus_bound_le_derivation_degree (hz : valuation_tuple_condition k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k L) :
    2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) ≤ ((n : ℤ) • relative_derivation_at k z).degree := by
  rw [map_zsmul, (derivation_dimension_eq hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k L := by exact_mod_cast hg
  nlinarith

theorem specialization_place_condition.power_span_residue (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.PointTransferHypotheses) (hz : R.SeparatingIntegralElement z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k L) :
    R.arithmetic_submodule (power_span_1 k z n) = power_span_1 analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z) n := by
  rw [power_span_1, commuting_matrix_polynomial_relation.theta_translate_map_domain h ((genus_bound_le_derivation_degree hz.isSeparating hn hg).trans' (by omega)),
    ← commuting_matrix_polynomial_relation.specialize_multiple_divisor h hz n, power_span_1]

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
