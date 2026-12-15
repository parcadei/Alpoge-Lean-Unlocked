module
public import P.PresentationGrowthBound_M92014
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M00009
public import P.LocalPresentationMonic_M16532

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : WeightedRingFiltration R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {σ : ValuativeRankOneBounds}

private theorem map_section_remainder {S : Type} [CommRing S] (f : R →+* S) (x : σ.ChartCoefficientIndex → R) (t : σ.FilteredRationalSection) :
    ValuativeRankOneBounds.section_polynomial (fun l => f (x l)) t %ₘ ValuativeRankOneBounds.padic_auxiliary_polynomial_1 (fun l => f (x l)) =
      (ValuativeRankOneBounds.section_polynomial x t %ₘ ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x).map (mapRingHom f) := by
  simp only [ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.padic_auxiliary_polynomial_1]
  rw [ValuativeRankOneBounds.map_auxiliary_transform, ValuativeRankOneBounds.hypersurface_map_eq, map_modByMonic _ (ValuativeRankOneBounds.local_presentation_monic x _)]

include hG

theorem indexed_coordinate_family_condition.theta_differentiability_estimate (h : indexed_coordinate_family_condition ν (G^[i + 30] b) π ρ) (hσ : σ.UniformBasisBound (G^[i] b)) {x : σ.ChartCoefficientIndex → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {α : Type} [DecidableEq α] {d : ℕ} (hd : d ≤ G^[i] b) {e : α → σ.FilteredRationalSection}
    {L : α → degree_polynomial_data d → R} (hL : ∀ a q, ν.size (L a q) ≤ G^[i] b)
    (H : ValuativeRankOneBounds.independent_embedding_ranges (fun l => ρ (x l)) e fun a q => ρ (L a q)) :
    ValuativeRankOneBounds.independent_embedding_ranges (fun l => π (x l)) e fun a q => π (L a q) := by
  have wed_100 : ∀ a, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.section_polynomial x (e a) %ₘ ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x) ≤ G^[i + 18] b := fun a =>
    ν.map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG (hσ.auxiliary_transform_iterate_bound hG hx _ _) (hσ.presentation_growth_bound hG hx _)
  have H' := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 18 + 6) (by omega)).linear_combination_size_bound hG (hG.up hd (by omega))
    (fun a q => hG.up (hL a q) (by omega)) wed_100 (by simpa only [ValuativeRankOneBounds.independent_embedding_ranges, map_section_remainder] using H)
  simpa only [ValuativeRankOneBounds.independent_embedding_ranges, map_section_remainder] using H'

theorem indexed_coordinate_family_condition.homogeneous_pullback_comparison (h : indexed_coordinate_family_condition ν (G^[i + 40] b) π ρ) (hσ : σ.UniformBasisBound (G^[i] b)) {β : PolynomialDegreeParameters σ}
    (hβ : β.UniformBasisBound (G^[i] b)) {x : σ.ChartCoefficientIndex → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {y : β.RootVariable → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) (H : PolynomialDegreeParameters.PolynomialIdentityWitness (fun l => ρ (y l)) fun l => ρ (x l)) :
    PolynomialDegreeParameters.PolynomialIdentityWitness (fun l => π (y l)) fun l => π (x l) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
  have hm := ValuativeRankOneBounds.local_presentation_monic x σ.subfield_degree_condition_holds_1
  have hP : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx _
  have hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.section_polynomial x t) ≤ G^[i + 10] b := hσ.auxiliary_transform_iterate_bound hG hx _
  have hp := hβ.finite_family_polynomial_size_le hG hy
  have hF : ∀ k, ν.energy_gap_le_perturbed_norm_sq.size (C (PolynomialDegreeParameters.finite_family_polynomial y - C (PolynomialDegreeParameters.fin_indexed_coefficient y k))) ≤ G^[i + 6] b :=
    fun k => ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG hp (ν.size_const_le_iterate hG (hG.up (hy _) (by omega))))
  have hr : (Finset.univ : Finset (Fin β.r)).card ≤ G^[i + 6] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up hβ.values (by omega)
  have hde : β.d ≤ G^[i + 3] b := hG.up hβ.degree (by omega)
  have hpd : σ.eight_times_genus_sub_one * β.d ≤ G^[i + 4] b := hG.mat_101 (hσ.genus_expression_le_iterate_add_three hG) hde
  refine ⟨⟨?_, fun k e => ?_, fun k => ?_⟩, fun k l exists_compatible_local_transform => ?_⟩
  · have hE : ν.energy_gap_le_perturbed_norm_sq.size ((∏ k, C (PolynomialDegreeParameters.finite_family_polynomial y - C (PolynomialDegreeParameters.fin_indexed_coefficient y k))) *
        ValuativeRankOneBounds.section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.m - ValuativeRankOneBounds.section_polynomial x β.eta *
        (C (derivative (PolynomialDegreeParameters.finite_family_polynomial y)) * derivative (ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x) ^ σ.eight_times_genus_sub_one)) ≤
        G^[i + 18] b := by
      refine ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.nonarchimedean_prod_bound hG hr fun k _ => hF k) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN _) (hG.up hβ.eta (by omega)))) (by omega)) (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG
        (hG.up (hN _) (by omega)) (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.derivative_size_le_iterate hG hp)) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hP) (hG.up (hσ.genus_expression_le_iterate_add_three hG) (by omega)))))
    have hd := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 18 + 10) (by omega)).map_dvd_of_size_bound hG hm (hG.up hP (by omega)) hE
      (by simpa only [ValuativeRankOneBounds.padic_auxiliary_polynomial_1, ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.hypersurface_map_eq, ValuativeRankOneBounds.map_auxiliary_transform,
        PolynomialDegreeParameters.finite_family_polynomial_map, PolynomialDegreeParameters.fin_indexed_coefficient, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h1)
    simpa only [ValuativeRankOneBounds.padic_auxiliary_polynomial_1, ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.hypersurface_map_eq, ValuativeRankOneBounds.map_auxiliary_transform,
        PolynomialDegreeParameters.finite_family_polynomial_map, PolynomialDegreeParameters.fin_indexed_coefficient, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have he : e.val + 1 ≤ G^[i + 4] b := by have := e.isLt; omega
    have hE : ν.energy_gap_le_perturbed_norm_sq.size (C (PolynomialDegreeParameters.finite_family_polynomial y - C (PolynomialDegreeParameters.fin_indexed_coefficient y k)) *
        ValuativeRankOneBounds.section_polynomial x (β.bot k e) - ValuativeRankOneBounds.section_polynomial x (β.top k e) * ValuativeRankOneBounds.section_polynomial x β.eta ^ (e.val + 1)) ≤
        G^[i + 13] b := by
      refine ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hN _) (by omega)) (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN _) (hG.up he (by omega))))
    have hd := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 13 + 10) (by omega)).map_dvd_of_size_bound hG hm (hG.up hP (by omega)) hE
      (by simpa only [ValuativeRankOneBounds.padic_auxiliary_polynomial_1, ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.hypersurface_map_eq, ValuativeRankOneBounds.map_auxiliary_transform,
        PolynomialDegreeParameters.finite_family_polynomial_map, PolynomialDegreeParameters.fin_indexed_coefficient,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h2 k e)
    simpa only [ValuativeRankOneBounds.padic_auxiliary_polynomial_1, ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.hypersurface_map_eq, ValuativeRankOneBounds.map_auxiliary_transform,
        PolynomialDegreeParameters.finite_family_polynomial_map, PolynomialDegreeParameters.fin_indexed_coefficient,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hc : (Finset.univ : Finset (Fin (σ.eight_times_genus_sub_one * β.d))).card ≤ G^[i + 12] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hG.up hpd (by omega)
    have hE : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.M -
        (C (PolynomialDegreeParameters.finite_family_polynomial y - C (PolynomialDegreeParameters.fin_indexed_coefficient y k)) * ValuativeRankOneBounds.section_polynomial x (β.fifth_inclusion k) +
          ∑ e, ValuativeRankOneBounds.section_polynomial x (β.exceptional_index_injection k e) * (ValuativeRankOneBounds.section_polynomial x (β.top k e) * ValuativeRankOneBounds.section_polynomial x (β.bot k e)))) ≤
        G^[i + 15] b := by
      refine ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN _) (hG.up hβ.exists_integer_of_power_basis_exists_root (by omega))) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.lev_100 hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.bound_of_disjoint_prime_supports hG hc fun e _ => ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hN _) (by omega))
          (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hN _) (hN _))))
    have hd := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 15 + 10) (by omega)).map_dvd_of_size_bound hG hm (hG.up hP (by omega)) hE
      (by simpa only [ValuativeRankOneBounds.padic_auxiliary_polynomial_1, ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.hypersurface_map_eq, ValuativeRankOneBounds.map_auxiliary_transform,
        PolynomialDegreeParameters.finite_family_polynomial_map, PolynomialDegreeParameters.fin_indexed_coefficient, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h3 k)
    simpa only [ValuativeRankOneBounds.padic_auxiliary_polynomial_1, ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.hypersurface_map_eq, ValuativeRankOneBounds.map_auxiliary_transform,
        PolynomialDegreeParameters.finite_family_polynomial_map, PolynomialDegreeParameters.fin_indexed_coefficient, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hz : ν.size ((y (.value k) - y (.value l)) * y (.inverse k l)) ≤ G^[i + 2] b :=
      ν.mat_101 hG (ν.functional_sub_le_of_replacement hG (hy _) (hy _)) (hG.up (hy _) (by omega))
    have hk := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 2 + 1) (by omega)).eq hG hz (ν.one_le_log_norm_discr_sum hG)
      (by rw [map_mul, map_sub, map_one]; exact h4 k l exists_compatible_local_transform)
    rw [map_mul, map_sub, map_one] at hk
    exact hk

end w_arith.scalar_extension_condition_1
