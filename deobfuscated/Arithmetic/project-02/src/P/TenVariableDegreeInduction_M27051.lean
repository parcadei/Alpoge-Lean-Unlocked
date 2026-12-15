import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace core_reduction_condition_holds

theorem is_unit_nat_cast_of_rat_mem {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem is_unit_nat_cast_to_subring {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem map_coefficient {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : FixedPairDecomposition R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [FixedPairDecomposition.c, FixedPairDecomposition.map, HahnSeries.map_coeff]

theorem ten_variable_degree_induction (cells : CoreHypotheses) {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g) (D : FixedPairDecomposition K g) (wed_100 : D.theta_value_entry_nonvanishing)
    (hn : D.RelatedMatrixImages) (height_bound_scaled_monomial : ∀ p ∈ bounded_standard_monomials g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : FixedPairDecomposition O g, D₀.theta_value_entry_nonvanishing ∧ D₀.RelatedMatrixImages ∧ D₀.map O.subtype = D := by
  have szp_100 := (cells.specializes_to_endomorphism_polynomial.generate K O.toSubring g D hg
    (is_unit_nat_cast_to_subring O hq _ (Nat.factorial_ne_zero _)) wed_100).2 hn height_bound_scaled_monomial
  obtain ⟨D₀, h1, h2, h3, -⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 K g D wed_100).2.2.2.2.2.2 O O.subtype
    O.subtype_injective (fun j w => ⟨⟨_, szp_100 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end core_reduction_condition_holds

theorem core_reduction_condition_holds : core_reduction_condition_1 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' complex_function_pairing exists_ad_nilpotent_eigenvector_of_row_pairings exists_bounded_automorphy_factor_1 O ev h_loc_5752 hlo_168
  obtain ⟨z, hz, h_mem_1253, l, hl⟩ := hlo_168
  obtain ⟨b, D, hme_100, co_mul_vec_eq_map_of_real_mul_vec⟩ := (hD.filtered_piece_le_homogeneous_image K C complex_function_pairing z).1 hz
  obtain ⟨⟨-, h_loc_17076, h_arg_12002, Φ, hΦ, -⟩, h_exists_127, -⟩ := hme_100
  have hq : ∀ c : ℚ, (c : K) ∈ O := h_loc_5752.2.1
  have height_bound_scaled_monomial : ∀ p ∈ bounded_standard_monomials g, D.c p.1 p.2 ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_mem_1253 q
    rw [← co_mul_vec_eq_map_of_real_mul_vec] at h
    exact h
  obtain ⟨D₀, height_cons_one_le_sum, form_nonneg_of_mem, is_unit_of_matrix_base_change⟩ := core_reduction_condition_holds.ten_variable_degree_induction cells O hq hg D h_loc_17076 h_exists_127 height_bound_scaled_monomial
  subst is_unit_of_matrix_base_change
  refine ⟨D₀, Φ, height_cons_one_le_sum, form_nonneg_of_mem, hΦ, ?_⟩
  have hdisc := hD.discr O D₀ z.1
    (core_reduction_condition_holds.is_unit_nat_cast_of_rat_mem O hq _ (Nat.factorial_ne_zero _)) height_cons_one_le_sum form_nonneg_of_mem h_arg_12002
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₀.exists_embedding_tensor_retraction co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₀.exists_embedding_tensor_retraction co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom (D₀.exists_embedding_tensor_retraction co i)) =
        (D₀.map O.subtype).exists_embedding_tensor_retraction co := by
      funext i
      simp [FixedPairDecomposition.exists_embedding_tensor_retraction, core_reduction_condition_holds.map_coefficient]
    rw [e] at h
    rw [← co_mul_vec_eq_map_of_real_mul_vec, ← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₀.exists_embedding_tensor_retraction co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
