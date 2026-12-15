module
public import P.ValuationUnitPolynomialFactorization_M09499
public import P.PlaceOrderMul_M45443

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition.ideal_class_bound_1
open NumberField IsDedekindDomain

theorem power_series_valuation : aeval_valuation_eq_max_coeff_valuation := by
  intro L K _ _ _ _ n u w O hG _ hrank P hP
  classical
  have hsupp : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w.valuation L (P.coeff d)) hsupp
  have hcd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hle : ∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  refine ⟨d, hcd, hle, ?_⟩
  set P' := MvPolynomial.C (P.coeff d)⁻¹ * P with hP'
  have h_loc_4824 : ∀ d', P'.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have height_cons_one_le_sum : 0 < w.valuation L (P.coeff d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcd)
  have h_le_1876 : ∀ d', w.valuation L (P'.coeff d') ≤ 1 := by
    intro d'
    rw [h_loc_4824, map_mul, map_inv₀, inv_mul_le_iff₀ height_cons_one_le_sum, mul_one]
    exact hle d'
  have h_loc_23956 : P'.coeff d = 1 := by rw [h_loc_4824, inv_mul_cancel₀ hcd]
  have hx : MvPolynomial.aeval u P' ∈ O := (hG P').2 h_le_1876
  obtain ⟨l, hl, h_loc_20566⟩ := prime_abs_value_condition.exists_prime_valuation_lt_one_1 w
  have tan_101 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_le_85 : 0 < w.valuation L (l : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 tan_101)
  have hunit : O.valuation (MvPolynomial.aeval u P') = 1 := by
    by_contra eva_108
    have hlt : O.valuation (MvPolynomial.aeval u P') < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hx) eva_108
    obtain ⟨k, hk⟩ : ∃ k : ℕ, MvPolynomial.aeval u P' ^ k * (algebraMap L K (l : L))⁻¹ ∈ O := by
      by_cases hx0 : MvPolynomial.aeval u P' = 0
      · exact ⟨1, by rw [hx0, pow_one, zero_mul]; exact O.zero_mem⟩
      · refine hrank (l : L) tan_101 h_loc_20566 _ hx fun hinv => ?_
        have h2 := (O.valuation_le_one_iff _).2 hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h2
        exact absurd hlt (not_lt.2 h2)
    have exists_mvpolynomial_of_bivariate : MvPolynomial.aeval u (MvPolynomial.C (l : L)⁻¹ * P' ^ k) ∈ O := by
      rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
    have h_loc_18716 : ∀ d', w.valuation L ((P' ^ k).coeff d') < 1 := by
      intro d'
      have h := (hG _).1 exists_mvpolynomial_of_bivariate d'
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ h_le_85, mul_one] at h
      exact lt_of_le_of_lt h h_loc_20566
    set A := (w.valuation L).valuationSubring with hA
    have h_iff_13 : ∀ d', P'.coeff d' ∈ A := fun d' => (Valuation.mem_valuationSubring_iff _ _).2 (h_le_1876 d')
    let local_section_family_1 : MvPolynomial (Fin n) A :=
      ∑ d' ∈ P'.support, MvPolynomial.monomial d' ⟨P'.coeff d', h_iff_13 d'⟩
    have h_loc_4065 : ∀ d', ((local_section_family_1.coeff d' : A) : L) = P'.coeff d' := by
      intro d'
      simp only [local_section_family_1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h]
        rfl
    have is_unit_of_matrix_base_change : MvPolynomial.map A.subtype local_section_family_1 = P' :=
      MvPolynomial.ext _ _ fun d' => by rw [MvPolynomial.coeff_map]; exact h_loc_4065 d'
    have h_loc_1745 : ∀ x : L, w.valuation L x < 1 ↔ A.valuation x < 1 := fun x => by
      rw [← not_le, ← not_le]
      exact not_congr (by simpa only [map_one] using
        Valuation.isEquiv_valuation_valuationSubring (w.valuation L) 1 x)
    have hres : MvPolynomial.map (IsLocalRing.residue A) (local_section_family_1 ^ k) = 0 := by
      refine MvPolynomial.ext _ _ fun d' => ?_
      rw [MvPolynomial.coeff_map]
      change IsLocalRing.residue A ((local_section_family_1 ^ k).coeff d') = 0
      rw [IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← h_loc_1745]
      have h := h_loc_18716 d'
      rwa [← is_unit_of_matrix_base_change, ← map_pow, MvPolynomial.coeff_map] at h
    have h_ne_zero_207 : MvPolynomial.map (IsLocalRing.residue A) local_section_family_1 ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff d) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h1
      have h2 : local_section_family_1.coeff d = 1 := Subtype.ext (by rw [h_loc_4065, h_loc_23956]; rfl)
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    exact h_ne_zero_207 (IsReduced.eq_zero _ ⟨k, (map_pow _ _ _).symm.trans hres⟩)
  have h_loc_19951 : P = MvPolynomial.C (P.coeff d) * P' := by
    rw [hP', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcd, map_one, one_mul]
  conv_lhs => rw [h_loc_19951]
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hunit, mul_one]

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition.ideal_class_bound_1
