module
public import P.ExistsSmallResidueLift_M62219
public import P.DegreeMapDomain_M53249

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

variable {sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
private theorem prod_with_zero_exp {ι : Type} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (x i) = WithZero.exp (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, WithZero.exp_add]

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
private theorem valuation_pow_le_exp_neg {P : PadicComplexValuation k L} {a : L} (ha : P.1 a < 1) (n : ℕ) :
    P.1 (a ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (ValuationExtension_1.valuation_comparison_of_uniformizer.1 ha) n

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
private theorem map_domain_eq_sum_fiber (D : Isr_100 k L) (Q : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility) [DecidableEq (PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility)] :
    D.mapDomain sp Q = ∑ P ∈ D.support, if sp P = Q then D P else 0 := by
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum]

theorem effective_divisor_specialization (hg : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility) (commuting_matrix_polynomial_relation : ∀ Q : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility, ∃ t : L,
      R.DegreePreservingParameter t ∧ Q.1 (R.exists_surjective_residue_map_1 t) ≤ 1 ∧ ∀ P, R.SquareCornerBounds t P Q → sp P = Q)
    {D : Isr_100 k L} (hD : 0 ≤ D) {f : L} (hf : f ∈ galois_double_theta_translate D) : R.exists_surjective_residue_map_1 f ∈ galois_double_theta_translate (D.mapDomain sp) := by
  classical
  by_cases h_mem_1994 : f ∈ R.W
  swap
  · rw [residue_eq_zero_of_not_mem h_mem_1994]
    exact zero_mem _
  refine mem_divisor_space_iff.2 fun Q => ?_
  obtain ⟨t, ht, hQ, h_loc_19040⟩ := commuting_matrix_polynomial_relation Q
  set S := D.support.filter fun P => P.1 t ≤ 1 with hS
  have hloc : ∀ P ∈ S, ∃ a ∈ valuation_subalgebra k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.exists_surjective_residue_map_1 a ≠ 0 ∧
      Q.valuation_pow_degree_le_of_total_degree_le (R.exists_surjective_residue_map_1 a) = if R.SquareCornerBounds t P Q then 1 else 0 := fun P hP =>
    ht.exists_small_residue_lift hg (Finset.mem_filter.1 hP).2 hQ
  choose! a h_le_6884 h_loc_11090 h_loc_18871 ha0 h_loc_11852 using hloc
  have log_height_nat_cast_le_finrank_mul : ∀ P, ((D P).toNat : ℤ) = D P := fun P => Int.toNat_of_nonneg (hD P)
  have hgA : f * ∏ P ∈ S, a P ^ (D P).toNat ∈ valuation_subalgebra k t := by
    refine local_profiles_le_one.2 fun P' hP' => ?_
    rw [map_mul, map_prod]
    by_cases h_arg_542 : P' ∈ S
    · rw [← Finset.mul_prod_erase S _ h_arg_542]
      have h2 : P'.1 (a P' ^ (D P').toNat) ≤ WithZero.exp (-(D P')) := by
        simpa [log_height_nat_cast_le_finrank_mul] using valuation_pow_le_exp_neg (h_loc_18871 P' h_arg_542) (D P').toNat
      have h3 : ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat) ≤ 1 := Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (local_profiles_le_one.1 (h_le_6884 P (Finset.mem_of_mem_erase hP)) P' hP') _
      calc P'.1 f * (P'.1 (a P' ^ (D P').toNat) * ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat))
          ≤ WithZero.exp (D P') * (WithZero.exp (-(D P')) * 1) :=
            mul_le_mul' (mem_divisor_space_iff.1 hf P') (mul_le_mul' h2 h3)
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · have h_loc_19178 : D P' = 0 := by
        by_contra h
        exact h_arg_542 (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP'⟩)
      have h1 : P'.1 f ≤ 1 := by simpa [h_loc_19178] using mem_divisor_space_iff.1 hf P'
      exact mul_le_one' h1 (Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (local_profiles_le_one.1 (h_le_6884 P hP) P' hP') _)
  have hpW : ∀ P ∈ S, a P ^ (D P).toNat ∈ R.W := fun P hP => pow_mem (h_loc_11090 P hP) _
  have h_loc_21465 := local_profiles_le_one.1 (ht.residue_mem_valuation_subalgebra hgA) Q hQ
  rw [reduction_mul_of_le_one h_mem_1994 (prod_mem hpW), residue_factorization_prod hpW, map_mul, map_prod] at h_loc_21465
  let c : PadicComplexValuation k L → ℤ := fun P => if R.SquareCornerBounds t P Q then D P else 0
  have hfac : ∀ P ∈ S, Q.1 (R.exists_surjective_residue_map_1 (a P ^ (D P).toNat)) = WithZero.exp (-c P) := by
    intro P hP
    rw [residue_map_pow, map_pow, Q.valuation_eq_exp_neg_valuation_exponent (ha0 P hP), h_loc_11852 P hP, ← WithZero.exp_nsmul]
    congr 1
    by_cases hN : R.SquareCornerBounds t P Q
    · simp [c, hN, log_height_nat_cast_le_finrank_mul]
    · simp [c, hN]
  rw [Finset.prod_congr rfl hfac, prod_with_zero_exp, Finset.sum_neg_distrib] at h_loc_21465
  have hc : ∑ P ∈ S, c P ≤ D.mapDomain sp Q := by
    rw [map_domain_eq_sum_fiber]
    calc ∑ P ∈ S, c P ≤ ∑ P ∈ S, if sp P = Q then D P else 0 := Finset.sum_le_sum fun P _ => by
          by_cases hN : R.SquareCornerBounds t P Q
          · simp [c, hN, h_loc_19040 P hN]
          · simp only [c, hN, ite_false]
            split_ifs
            · exact hD P
            · exact le_rfl
      _ ≤ ∑ P ∈ D.support, if sp P = Q then D P else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by
            split_ifs
            · exact hD P
            · exact le_rfl
  calc Q.1 (R.exists_surjective_residue_map_1 f)
      = Q.1 (R.exists_surjective_residue_map_1 f) * WithZero.exp (-∑ P ∈ S, c P) * WithZero.exp (∑ P ∈ S, c P) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (∑ P ∈ S, c P) := mul_le_mul' h_loc_21465 le_rfl
    _ ≤ WithZero.exp (D.mapDomain sp Q) := by rw [one_mul]; exact WithZero.exp_le_exp.2 hc

theorem PointTransferHypotheses.specialization_place_of_sections (h : R.PointTransferHypotheses)
    (commuting_matrix_polynomial_relation : ∀ D : Isr_100 k L, 0 ≤ D → ∀ f ∈ galois_double_theta_translate D, R.exists_surjective_residue_map_1 f ∈ galois_double_theta_translate (D.mapDomain sp)) : R.specialization_place_condition sp := by
  intro D f hf
  by_cases h_mem_1994 : f ∈ R.W
  swap
  · rw [residue_eq_zero_of_not_mem h_mem_1994]
    exact zero_mem _
  obtain ⟨t, ht⟩ := h.exists_dedekind_data
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (PadicComplexValuation k L))
  set E : Isr_100 k L := D⁻ + (2 * prime_matrix_condition_of_siegel_geometry k L) • field_range_le_of_ratios_generate P₀ with hE
  have exists_ad_nilpotent_eigenvector_of_row_pairings : 0 ≤ (2 * prime_matrix_condition_of_siegel_geometry k L) • field_range_le_of_ratios_generate P₀ := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have h_loc_1940 : 0 ≤ E := add_nonneg (negPart_nonneg D) exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_le_6634 : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) ≤ E.degree := by
    have := ValuationExtension_1.degree_nonneg_of_effective (negPart_nonneg D)
    rw [hE, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hDE : 0 ≤ D + E := by
    rw [hE, ← add_assoc]
    refine add_nonneg ?_ exists_ad_nilpotent_eigenvector_of_row_pairings
    have := neg_le_negPart D
    rwa [neg_le_iff_add_nonneg, add_comm] at this
  have h_loc_14459 : (E.mapDomain sp).degree = E.degree := degree_map_domain sp E
  have hres : R.arithmetic_submodule (galois_double_theta_translate E) = galois_double_theta_translate (E.mapDomain sp) := by
    refine ht.specialization_finrank_bound (commuting_matrix_polynomial_relation E h_loc_1940) ?_
    have h1 := riemann_roch_identity (k := k) (L := L) (D := E) (by omega)
    have h2 := riemann_roch_identity (k := analytic_growth_bound_of_local_estimates) (L := ArithmeticCompatibility) (D := E.mapDomain sp) (by rw [h_loc_14459, ← h.integral_basis_comparison]; omega)
    rw [← h.integral_basis_comparison, h_loc_14459] at h2
    unfold lie_residual_commutes at h1 h2
    omega
  refine mem_divisor_space_iff.2 fun Q => ?_
  obtain ⟨ub, valuation_polynomial_data, h_ne_zero_243, h_arg_3171⟩ := exists_prescribed_valuations_1 (k := analytic_growth_bound_of_local_estimates) (L := ArithmeticCompatibility) (D := E.mapDomain sp)
    (by rw [h_loc_14459, ← h.integral_basis_comparison]; exact h_le_6634) {Q}
  obtain ⟨u, h_mem_758, h_loc_18684, rfl⟩ := mem_specialized_subspace_iff.1 (hres ▸ valuation_polynomial_data)
  have hfu := commuting_matrix_polynomial_relation (D + E) hDE (f * u) (mul_mem_divisor_space_add hf h_mem_758)
  rw [reduction_mul_of_le_one h_mem_1994 h_loc_18684, Finsupp.mapDomain_add] at hfu
  have hQ := mem_divisor_space_iff.1 hfu Q
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add, Q.valuation_eq_exp_neg_valuation_exponent h_ne_zero_243, h_arg_3171 Q (Finset.mem_singleton_self Q),
    neg_neg] at hQ
  exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 hQ

theorem PointTransferHypotheses.exists_specialization_place (h : R.PointTransferHypotheses) : ∃ sp, R.specialization_place_condition sp := by
  obtain ⟨sp, commuting_matrix_polynomial_relation⟩ := h.exists_compatible_place_parameter
  exact ⟨sp, h.specialization_place_of_sections fun _ hD _ hf => effective_divisor_specialization h.integral_basis_comparison commuting_matrix_polynomial_relation hD hf⟩

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
