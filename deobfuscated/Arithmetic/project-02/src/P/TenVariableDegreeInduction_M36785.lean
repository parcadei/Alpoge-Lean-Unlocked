import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M95348

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility

open Genus_1.PowerSeriesIntegralModel
open Genus_1.PowerSeriesIntegralModel Set Cone Genus_1
open scoped LaurentSeries

namespace core_property_of_polynomial_valuation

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

theorem coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (D : CyclicInvariantDivisor R g n)
    (ρ : R →+* R') (p : sta_100 n) : (D.map ρ).eval2_pderiv_sum_smul_map p = ρ (D.eval2_pderiv_sum_smul_map p) := by
  rcases p with p | p
  · exact map_coefficient D.toFixedPairDecomposition ρ p.1 p.2
  · rfl

theorem value_map_of_derivation_compatibility {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) (p : ℕ → R) (y : R⸨X⸩) :
    value_1 (ρ ∘ p) (y.map ρ) = ρ (value_1 p y) := by
  unfold value_1
  have e : (fun l : ℕ => (y.map ρ).coeff (-(l : ℤ)) * (ρ ∘ p) l) =
      fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l) := by
    funext l
    simp [HahnSeries.map_coeff]
  rw [e]
  by_cases hf : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite
  · exact (map_finsum ρ hf).symm
  · have hs : (Function.support fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l)) =
        Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      exact not_congr (map_eq_zero_iff ρ hρ)
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), map_zero]

theorem ten_variable_degree_induction (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {K : Type} [Field K] [CharZero K]
    (O : ValuationSubring K) (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g)
    (D : FixedPairDecomposition K g) (wed_100 : D.theta_value_entry_nonvanishing) (hn : D.RelatedMatrixImages)
    (height_bound_scaled_monomial : ∀ p ∈ Genus_1.bounded_standard_monomials g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : FixedPairDecomposition O g, D₀.theta_value_entry_nonvanishing ∧ D₀.RelatedMatrixImages ∧ D₀.map O.subtype = D := by
  have szp_100 := (cells.specializes_to_endomorphism_polynomial.generate K O.toSubring g D hg
    (is_unit_nat_cast_to_subring O hq _ (Nat.factorial_ne_zero _)) wed_100).2 hn height_bound_scaled_monomial
  obtain ⟨D₀, h1, h2, h3, -⟩ :=
    (cells.specializes_to_endomorphism_polynomial.core_identity_2 K g D wed_100).2.2.2.2.2.2 O O.subtype O.subtype_injective
    (fun j w => ⟨⟨_, szp_100 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end core_property_of_polynomial_valuation

theorem core_property_of_polynomial_valuation : finiteness_condition_1 := by
  intro algebraic_coordinates_of_basis g n S₀ Q co cell hg hD K _ _ r M M' complex_function_pairing exists_ad_nilpotent_eigenvector_of_row_pairings exists_bounded_automorphy_factor_1 O ev h_loc_5752 hlo_168
  obtain ⟨z, hz, h_mem_1253, l, hl⟩ := hlo_168
  obtain ⟨b, D, hme_100, co_mul_vec_eq_map_of_real_mul_vec⟩ := (hD.filtered_piece_le_homogeneous_image K M complex_function_pairing z).1 hz
  obtain ⟨⟨⟨-, -, h_arg_12002, -⟩, h_exists_127, -⟩, h_loc_17076, Φ, hΦ, -⟩ := hme_100
  have hq : ∀ c : ℚ, (c : K) ∈ O := h_loc_5752.2.1
  have h_loc_576 : ∀ p ∈ bounded_standard_monomials g n, D.eval2_pderiv_sum_smul_map p ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_mem_1253 q
    rw [← co_mul_vec_eq_map_of_real_mul_vec] at h
    exact h
  have height_bound_scaled_monomial : ∀ p ∈ Genus_1.bounded_standard_monomials g, D.c p.1 p.2 ∈ O := fun p hp =>
    h_loc_576 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
  obtain ⟨D₀, height_cons_one_le_sum, form_nonneg_of_mem, is_unit_of_matrix_base_change⟩ :=
    core_property_of_polynomial_valuation.ten_variable_degree_induction algebraic_coordinates_of_basis.cells O hq hg D.toFixedPairDecomposition h_loc_17076.1 h_exists_127 height_bound_scaled_monomial
  have szp_100 : ∀ j w, D.c j w ∈ O := by
    intro j w
    rw [← is_unit_of_matrix_base_change, core_property_of_polynomial_valuation.map_coefficient]
    exact (D₀.c j w).2
  have com_102 : ∀ i j, D.val i j ∈ O := by
    intro i j
    have mat_106 := algebraic_coordinates_of_basis.finite_valuation_data K g D.toFixedPairDecomposition h_loc_17076.1
    refine (mat_106.2 (D.val i) (h_loc_17076.2 i)).2.2.2.1 O.toSubring szp_100 ?_ j
    intro j' hj'
    exact h_loc_576 (Sum.inr (i, j')) (Finset.inr_mem_disjSum.2 (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj'⟩))
  obtain ⟨bounded_automorphy_condition, h_arg_3417⟩ := D
  simp only at is_unit_of_matrix_base_change com_102 h_arg_12002 h_exists_127 h_loc_17076 co_mul_vec_eq_map_of_real_mul_vec hΦ h_loc_576
  subst is_unit_of_matrix_base_change
  let D₁ : CyclicInvariantDivisor O g n := ⟨D₀, fun i j => ⟨h_arg_3417 i j, com_102 i j⟩⟩
  have hD1 : D₁.map O.subtype = ⟨D₀.map O.subtype, h_arg_3417⟩ := rfl
  have h_loc_4584 : ∀ i, DifferentialGenericPoint D₀ (D₁.val i) := by
    intro i
    obtain ⟨h0, weight_difference_bound, hmul⟩ := h_loc_17076.2 i
    refine ⟨Subtype.ext h0, fun j hj => Subtype.ext (weight_difference_bound j hj), fun a b => ?_⟩
    apply O.subtype_injective
    have e := core_property_of_polynomial_valuation.value_map_of_derivation_compatibility O.subtype O.subtype_injective (D₁.val i)
      (D₀.f a * D₀.f b)
    have hm : (D₀.f a * D₀.f b).map O.subtype =
        (D₀.map O.subtype).f a * (D₀.map O.subtype).f b := by
      exact HahnSeries.map_mul (O.subtype.toNonUnitalRingHom) (x := D₀.f a) (y := D₀.f b)
    rw [hm] at e
    rw [← e, map_mul]
    exact hmul a b
  have hv1 : D₁.theta_value_entry_nonvanishing := ⟨height_cons_one_le_sum, h_loc_4584⟩
  refine ⟨D₁, Φ, hv1, form_nonneg_of_mem, hΦ, ?_⟩
  have hdisc := hD.discr O D₁ z.1
    (core_property_of_polynomial_valuation.is_unit_nat_cast_of_rat_mem O hq _ (Nat.factorial_ne_zero _)) hv1 form_nonneg_of_mem h_arg_12002
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₁.eval2_pderiv_sum_smul_map ∘ co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₁.eval2_pderiv_sum_smul_map ∘ co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom ((D₁.eval2_pderiv_sum_smul_map ∘ co) i)) =
        (D₁.map O.subtype).eval2_pderiv_sum_smul_map ∘ co := by
      funext i
      simp [core_property_of_polynomial_valuation.coordinate_factor_map]
    rw [e, hD1, co_mul_vec_eq_map_of_real_mul_vec] at h
    rw [← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₁.eval2_pderiv_sum_smul_map ∘ co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
