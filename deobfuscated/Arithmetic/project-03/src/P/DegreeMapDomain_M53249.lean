module
public import P.DerivationNeZeroOfTranscendental_M98546
import P.LocalFactorCongruence_M41472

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
theorem degree_map_domain (sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility) (D : Isr_100 k L) : (D.mapDomain sp).degree = D.degree :=
  Finsupp.degree_mapDomain sp D

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
theorem map_domain_nonneg_and_apply_le (sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility) {D : Isr_100 k L} (hD : 0 ≤ D) (P : PadicComplexValuation k L) :
    0 ≤ D.mapDomain sp ∧ D P ≤ D.mapDomain sp (sp P) := by
  classical
  refine ⟨Finsupp.mapDomain_nonneg hD, ?_⟩
  have h_mem_588 : 0 ≤ D - Finsupp.single P (D P) := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simpa [Finsupp.single_apply, hQ.symm] using hD Q
  have hsplit : D = Finsupp.single P (D P) + (D - Finsupp.single P (D P)) := by abel
  have e := congrArg (fun E => E.mapDomain sp (sp P)) hsplit
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
    Finsupp.single_eq_same] at e
  have := Finsupp.mapDomain_nonneg (f := sp) h_mem_588 (sp P)
  rw [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem specialization_place_condition.divisor_specialization_eq_map_domain (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) {f : L} (hf : R.induced_real_valuation f = 1) :
    exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 f) = (exists_monic_division_degree_bound k f).mapDomain sp := by
  have hfb : R.exists_surjective_residue_map_1 f ≠ 0 := residue_ne_zero_iff_valuation_one.2 hf
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hfb residue_mul_eq_zero
  have hmem : f ∈ galois_double_theta_translate (-exists_monic_division_degree_bound k f) := (mem_divisor_space_iff_1 eq_zero_of_rat_mul_integral).2 (by simp)
  have hle := (mem_divisor_space_iff_1 hfb).1 (commuting_matrix_polynomial_relation _ f hmem)
  have hn : Finsupp.mapDomain sp (-exists_monic_division_degree_bound k f) = -Finsupp.mapDomain sp (exists_monic_division_degree_bound k f) :=
    map_neg (Finsupp.mapDomain.addMonoidHom sp) _
  rw [hn] at hle
  have e := eq_of_le_of_degree_le (D := -exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 f)) (E := -(exists_monic_division_degree_bound k f).mapDomain sp)
    (by rw [← sub_nonneg, sub_neg_eq_add]; simpa [add_comm] using hle)
    (by rw [map_neg, map_neg, degree_map_domain, total_degree_pderiv_le_4, total_degree_pderiv_le_4])
  exact neg_inj.1 e

theorem specialization_place_condition.negative_part_specialization_eq_map_domain (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) {t : L} (ht : R.DegreePreservingParameter t) :
    (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻ = (exists_monic_division_degree_bound k t)⁻.mapDomain sp := by
  have denominator_mul_height_le_prod : R.exists_surjective_residue_map_1 t ≠ 0 := fun e => ht.transcendental (e ▸ isAlgebraic_zero)
  have hle := (mem_divisor_space_iff_1 denominator_mul_height_le_prod).1 (commuting_matrix_polynomial_relation _ t (mem_theta_space_of_pole_divisor t))
  refine eq_of_le_of_degree_le ?_ (by rw [degree_map_domain, ht.degree_residue_factorization])
  rw [negPart_def]
  refine sup_le ?_ (Finsupp.mapDomain_nonneg (negPart_nonneg _))
  rw [← sub_nonneg, sub_neg_eq_add]
  simpa [add_comm] using hle

theorem PointTransferHypotheses.residual_map_domain_eq (h : R.PointTransferHypotheses) {D : Isr_100 k L}
    (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ D.degree) : lie_residual_commutes (D.mapDomain sp) = lie_residual_commutes D := by
  have e₁ := riemann_roch_identity hD
  have e₂ := riemann_roch_identity (k := analytic_growth_bound_of_local_estimates) (L := ArithmeticCompatibility) (D := D.mapDomain sp)
    (by rw [degree_map_domain, ← h.integral_basis_comparison]; exact hD)
  rw [degree_map_domain, ← h.integral_basis_comparison] at e₂
  omega

theorem specialization_place_condition.theta_translate_map_domain (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (h : R.PointTransferHypotheses) {D : Isr_100 k L}
    (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ D.degree) : R.arithmetic_submodule (galois_double_theta_translate D) = galois_double_theta_translate (D.mapDomain sp) := by
  obtain ⟨t, ht⟩ := h.exists_dedekind_data
  exact ht.specialization_finrank_bound (fun f hf => commuting_matrix_polynomial_relation D f hf) (h.residual_map_domain_eq hD).le

theorem specialization_place_condition.ord_eq_neg_divisor (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) {D : Isr_100 k L} {s : L}
    (hs : s ∈ galois_double_theta_translate D) (h0 : R.exists_surjective_residue_map_1 s ≠ 0) {P : PadicComplexValuation k L}
    (hP : (sp P).valuation_pow_degree_le_of_total_degree_le (R.exists_surjective_residue_map_1 s) = -D.mapDomain sp (sp P)) : P.valuation_pow_degree_le_of_total_degree_le s = -D P := by
  have wed_100 : R.induced_real_valuation s = 1 := residue_ne_zero_iff_valuation_one.1 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 residue_mul_eq_zero
  have hE : 0 ≤ exists_monic_division_degree_bound k s + D := (mem_divisor_space_iff_1 hs0).1 hs
  have key := (map_domain_nonneg_and_apply_le sp hE P).2
  rw [Finsupp.mapDomain_add, ← commuting_matrix_polynomial_relation.divisor_specialization_eq_map_domain wed_100, Finsupp.add_apply, Finsupp.add_apply, local_order_eq_valuation_exponent,
    local_order_eq_valuation_exponent, hP] at key
  have lo := (mem_divisor_space_iff_2 hs0).1 hs P
  omega

theorem degree_preserving_of_pole_degree {x : L} (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) {D : Isr_100 k L} (hD : 0 ≤ D)
    (hm : x ∈ galois_double_theta_translate D) (hd : D.degree ≤ (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x))⁻.degree) : R.DegreePreservingParameter x := by
  have wed_100 := valuation_eq_one_of_residue hx
  have hxk : Transcendental k x := transcendental_of_growth hx
  have hx0 : x ≠ 0 := fun e => hxk (e ▸ isAlgebraic_zero)
  refine ⟨mem_iff_valuation_le_one.2 wed_100.le, hx, le_antisymm (finrank_specialization_le hx) ?_⟩
  have hle : (exists_monic_division_degree_bound k x)⁻ ≤ D := by
    rw [negPart_def]
    refine sup_le ?_ hD
    rw [← sub_nonneg, sub_neg_eq_add]
    simpa [add_comm] using (mem_divisor_space_iff_1 hx0).1 hm
  have exists_weighted_homogeneous_monic_relation : (exists_monic_division_degree_bound k x)⁻.degree ≤ D.degree := by
    have := ValuationExtension_1.degree_nonneg_of_effective (sub_nonneg.2 hle)
    rw [map_sub] at this
    omega
  have a := degree_eq_finrank hxk
  have b := degree_eq_finrank hx
  omega

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
