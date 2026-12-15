module
public import P.TransformedParameterCompatibility_M22726
public import P.HomogeneousSystemOverAlgClosedField_M69502
public import P.SumLogNormLeLogHeight_M98190
public import P.SizedMono_M14006

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial transformed_parameter_compatibility subfield_comparison

theorem number_field_compatibility : transformed_parameter_compatibility := by
  intro h_loc_10705 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω nonvanishing_on_closed_ball_of_frequently hsize F E _ _ _ _ _ _ _ _ σ hσ hcard exists_weighted_homogeneous_monic_relation z P hP h_loc_9292
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have := hP.polynomial_window_estimate hρ i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.interior_of_base_change
  have h_ne_208 : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior_1 ω.Λ z := ⟨o, hΛ, h_ne_208⟩
  set c := weighted_pair_coefficient σ with h_arg_12545
  have hc0 : ∀ s, c s ≠ 0 := fun s => Finsupp.mem_support_iff.1 (Finset.mem_filter.1 s.2.2).1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (Finset.mem_filter.1 s.2.2).2
  set ω' := exists_algebraically_closed_lift (transport_coefficient_system (polynomial_family_space σ) ω) (theta_coordinate_products k σ) with h_loc_10146
  have hY : ∀ i, aeval (exists_homogeneous_tensor_poly z c) (Sum.elim (eqns ρ) (theta_coordinate_products k σ) i) = 0 := by
    rintro (i | p)
    · exact aeval_tensor_equations_eq_zero hρ hz hc0 hc1 i
    · simp only [Sum.elim_inr]
      rw [aeval_theta_coordinate_products_1]
      have h := (hP.affine_ratio_cover_compatibility hσ).1 h_loc_9292 p.2
      rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at h
      rw [(map_eq_zero_iff _ (algebraMap F E).injective).1 h, mul_zero]
  have h_loc_24746 : Interior_1 ω'.Λ (exists_homogeneous_tensor_poly z c) := tensor_point_induced_indices hint c
  by_cases hs : ω'.dyadic_derivation_condition fun j => algebraMap F (AlgebraicClosure F) (exists_homogeneous_tensor_poly z c j)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz i)
    obtain ⟨P', hP'⟩ : ∃ P' : G.FieldValuedPoint (AlgebraicClosure F), P'.BaseChangeCompatibility z' :=
      HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_ne_208⟩
    obtain ⟨H', h_arg_8888, h_arg_4709⟩ := homogeneous_system_over_alg_closed_field h_loc_10705 hρ G hω hσ hP' hs
    let f : AlgebraicClosure F →ₐ[F] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E)
    let coordinate_bound_of_growth : AlgebraicClosure F →ₐ[k] E := f.restrictScalars k
    have hPf : G.map hρ coordinate_bound_of_growth P' = P := by
      refine HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (G.base_change_compatibility_map hρ coordinate_bound_of_growth hP') ?_
      convert hP using 2 with l
      simp [coordinate_bound_of_growth, f, z']
    refine ⟨H'.map (G.map hρ coordinate_bound_of_growth), ?_, fun b hb => ?_⟩
    · haveI := h_arg_8888
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.map_injective_1 hρ coordinate_bound_of_growth))
        (AddSubgroup.equivMapOfInjective H' _ (G.map_injective_1 hρ coordinate_bound_of_growth)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      have hQ := HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (P' + b')
      refine ((G.base_change_compatibility_map hρ coordinate_bound_of_growth hQ).affine_ratio_cover_compatibility hσ).2 fun i => ?_
      have h0 := (hQ.affine_ratio_cover_compatibility hσ).1 (h_arg_4709 b' hb') i
      have := congrArg f h0
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      exact this
  · right
    have h1 := hoff (dimension_degree_bound g) k θ _ _ (Sum.elim (eqns ρ) (theta_coordinate_products k σ))
      (homogeneous_sum_elim (homogeneous_equations_1 hρ) (homogeneous_theta_coordinate_products hσ)) ω'
      (integral_subset_monomials_lift _ (integral_subset_monomials_restrict hω)) (closed_pullback_1 _ (closed_induced_coefficient_system nonvanishing_on_closed_ball_of_frequently))
      (effective_coset_of_degree_bound hsize hcard exists_weighted_homogeneous_monic_relation) F (exists_homogeneous_tensor_poly z c) hY h_loc_24746 hs
    have h2 := log_height_le_tensor_log_height z c
    have h3 := induced_tensor_coordinate_bound ω ω' rfl z c hc0 hc1
    set d := finrank ℚ F
    set fs := dimension_degree_bound g
    set L := 1 + Real.log |(discr F : ℝ)|
    set H := ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)
    have hsum : ∑ s, (3 * logHeight₁ (c s) + (d : ℝ) * Real.log 2) =
        3 * ∑ s, logHeight₁ (c s) + (Fintype.card (polynomial_family_space σ) : ℝ) * (d * Real.log 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ s, logHeight₁ (c s) ≤ H := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_coe_sort _ (fun α => logHeight₁ ((σ i).coeff α))).le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
    have hHs : 0 ≤ ∑ s, logHeight₁ (c s) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h5 : (Fintype.card (polynomial_family_space σ) : ℝ) ≤ fs := by exact_mod_cast card_polynomial_family_le_2 hcard hsize.2.2.2.1 exists_weighted_homogeneous_monic_relation
    have h_loc_20465 : 0 ≤ ω.filtered_finite_place_log_norm_sum z := finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have exc_100 : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have ha : (0 : ℝ) ≤ A fs := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B fs d := Nat.cast_nonneg _
    have e1 : (Fintype.card (polynomial_family_space σ) : ℝ) * (d * Real.log 2) ≤ fs * d * L := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hlo_200 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [mul_assoc]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left exc_100 hd) (mul_nonneg hd hlo_200) (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left h3 ha
    have spe_100 := mul_le_mul_of_nonneg_left e1 ha
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left h4 ha
    have integral_polynomial_hypothesis_of_aux_conditions := mul_nonneg ha h_loc_20465
    show logHeight z ≤ ((3 * A fs : ℕ) : ℝ) * (ω.filtered_finite_place_log_norm_sum z + H) + ((B fs d + A fs * fs * d : ℕ) : ℝ) * L
    push_cast
    rw [hsum] at e2
    linear_combination h2 + h1 + e2 + spe_100 + 3 * finite_prime_condition_of_max_valuation_diff + 2 * integral_polynomial_hypothesis_of_aux_conditions

end Corollaries_1.LogCotangent_1
