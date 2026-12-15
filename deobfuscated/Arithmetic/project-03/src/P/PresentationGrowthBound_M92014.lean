module
public import P.UniformBasisBound_M24525
public import P.SizeModByMonicLe_M31713

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R : Type} [CommRing R] {ν : WeightedRingFiltration R} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {σ : ValuativeRankOneBounds}
include hG

namespace ValuativeRankOneBounds.UniformBasisBound

section Point
variable (h : σ.UniformBasisBound (G^[i] b)) {x : σ.ChartCoefficientIndex → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b)
include h hx

theorem presentation_growth_bound (c : σ.Γ) : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c) ≤ G^[i + 10] b :=
  hG.up (ν.polynomial_size_le_of_family_bound hG (h.genus_expression_le_iterate_add_three hG) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem auxiliary_transform_iterate_bound (c : σ.Γ) (t : σ.FilteredRationalSection) : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.auxiliary_variable_polynomial_transform x c t) ≤ G^[i + 10] b :=
  hG.up (ν.size_reindexed_coordinates_le hG (h.section_weight_mul_genus_sq_le_iterate hG t) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem local_polynomial_size_le (c : σ.Γ) : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.chart_bivariate_polynomial x c) ≤ G^[i + 10] b :=
  hG.up (ν.size_reindexed_coordinates_le hG (hG.lev_100 (h.genus_expression_le_iterate_add_three hG) (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

theorem auxiliary_coefficient_size_le (k : Fin 2) (j : Fin 3) (k' : Fin 2) :
    ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.indexed_bivariate_entry x k j k') ≤ G^[i + 10] b :=
  hG.up (ν.size_reindexed_coordinates_le hG (hG.step_succ_le_step (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) (h.genus_expression_le_iterate_add_three hG)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

end Point

end ValuativeRankOneBounds.UniformBasisBound

theorem ValuativeRankOneBounds.coordinate_size_le_iterate {N : σ.FilteredRationalSection → R[X][Y]} (hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (N t) ≤ G^[i] b) (c : σ.Γ) {d : ℕ}
    (hd : d ≤ G^[i] b) {q : R[X][Y]} (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) :
    ν.energy_gap_le_perturbed_norm_sq.size (σ.polynomial_coordinate_value N c d q) ≤ G^[i + 8] b :=
  ν.polynomial_map_size_le hG hd hq (hN _) (hN _) (hN _)

theorem ValuativeRankOneBounds.UniformBasisBound.bivariate_size_le_iterate (h : σ.UniformBasisBound (G^[i] b)) {E : σ.Γ → R[X][Y]} {N : σ.FilteredRationalSection → R[X][Y]}
    (hE : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.energy_gap_le_perturbed_norm_sq.size (σ.bivariate_polynomial_1 E N c) ≤ G^[i + 14] b :=
  hG.up (ValuativeRankOneBounds.coordinate_size_le_iterate (i := i + 4) hG (fun t => hG.up (hN t) (by omega)) c
    (hG.functional_sub_le_of_replacement (hG.up (h.genus_expression_le_iterate_add_three hG) (by omega))) (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (hE c))) (by omega)

theorem ValuativeRankOneBounds.section_polynomial_size_le {E : σ.Γ → R[X][Y]} {N : σ.FilteredRationalSection → R[X][Y]}
    (hE : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.energy_gap_le_perturbed_norm_sq.size (σ.bivariate_relation_1 E N c) ≤ G^[i + 20] b :=
  ν.size_scalar_extension_ternary_le hG (hE _) (hN _) (hN _)

theorem PolynomialDegreeParameters.UniformBasisBound.finite_family_polynomial_size_le {β : PolynomialDegreeParameters σ} (h : β.UniformBasisBound (G^[i] b)) {y : β.RootVariable → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) : ν.map_pow_and_aeval_of_map_mul_right.size (PolynomialDegreeParameters.finite_family_polynomial y) ≤ G^[i + 5] b := by
  unfold PolynomialDegreeParameters.finite_family_polynomial
  have hd : (Finset.univ : Finset (Fin β.d)).card ≤ G^[i + 1] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up h.degree (by omega)
  have hs := ν.map_pow_and_aeval_of_map_mul_right.bound_of_disjoint_prime_supports hG hd fun j _ =>
    ν.abs_monomial_le_sup_pow hG (hG.up (i := i) (j.isLt.le.trans h.degree) le_rfl) (hy (.coeff j))
  have hp := ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG (ν.cubic_coordinate_le hG (i := i)) (hG.up h.degree (by omega))
  exact hG.up (ν.map_pow_and_aeval_of_map_mul_right.lev_100 hG hp (hG.up hs (by omega))) (by omega)

end w_arith.scalar_extension_condition_1
