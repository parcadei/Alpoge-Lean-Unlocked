module
public import P.HomogeneousMonomialEvaluation_M29678

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace ApproximateRootTranslations

variable {g d c : ℕ} {X : ApproximateRootTranslations g d} {J : ℝ} {e : Fin (dimension_degree_bound g d) → X.K}
  {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : Num_100 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.BoundedSectionGenerators J e)
  (hE : X.labelled_polynomial_condition e la E)
include hG hg hgb hd hc he hE

theorem labelled_polynomial_condition.power_window_endpoint_bound : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size E ≤ G^[i + 30] b := by
  have hP := hE.coordinate_data_of_field_condition
  have hs0 : monomial_triple e la 0 ≠ 0 := hE.local_factor_congruence.1
  have log_height_nat_cast_le_finrank_mul : E.natDegree = 8 * g - 8 := hE.nat_degree_eq hg
  have h_le_3987 : bivariate_total_degree_le_1 (8 * g - 8) E := hE.of_forall_coeff_eval hg
  have h_loc_9582 : 8 * g ≤ G^[i + 3] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.up ((Nat.sub_le _ _).trans h_loc_9582) le_rfl
  have h_loc_3709 : (E - Y ^ (8 * g - 8)).degree < ((8 * g - 8 : ℕ) : WithBot ℕ) := by
    have exists_weighted_homogeneous_monic_relation : E.degree = ((8 * g - 8 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP.monic.ne_zero, log_height_nat_cast_le_finrank_mul]
    rw [← exists_weighted_homogeneous_monic_relation]
    refine degree_sub_lt_left (by rw [exists_weighted_homogeneous_monic_relation, degree_X_pow]) hP.monic.ne_zero ?_
    rw [hP.monic.leadingCoeff, leadingCoeff_X_pow]
  have h_le_7266 : bivariate_total_degree_le_1 (8 * g - 8) (E - Y ^ (8 * g - 8)) := h_le_3987.fg_adjoin_and_is_transcendence_basis (((bivariate_degree_y (R := X.F)).pow _).mono (by simp))
  have heq : polynomial_map_of_coefficients (8 * g - 8) (E - Y ^ (8 * g - 8)) (monomial_triple e la 0) (monomial_triple e la 1) (monomial_triple e la 2) =
      (-1 : X.F) • monomial_triple e la 2 ^ (8 * g - 8) := by
    have h0 := hP.aeval_eq_zero
    simp only [triple_invariant, ternary_expression] at h0
    rw [h_le_7266.subset_polynomial_expansion hs0, map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero _ hs0), neg_one_smul]
  have coefficient_linear_map_3 : finite_family_approximation_condition X.F J e 1 (G^[i] b) (monomial_triple e la 2) := by
    have := finite_family_approximation_condition.exists_taylor_dominance (F := X.F) (J := J) (e := e) (l := fun a => (la 2 a : ℕ))
      (n := G^[i] b) fun a => (Nat.lt_succ_iff.mp (la 2 a).isLt).trans hc
    simpa only [monomial_triple, labelled_family_value] using this
  have ten_101 : (8 * g - 8) * G^[i] b ≤ G^[i + 4] b := hG.mat_101 hn (hG.up le_rfl (by omega))
  have bounded_field_representation_one : (field_weight_filtration X.F J).size (-1 : X.F) ≤ G^[i + 4] b :=
    (field_weight_filtration X.F J).neg_apply_neg_le hG ((field_weight_filtration X.F J).one_le_log_norm_discr_sum hG)
  have complex_function_pairing : finite_family_approximation_condition X.F J e (8 * g - 8) (G^[i + 5] b)
      (polynomial_map_of_coefficients (8 * g - 8) (E - Y ^ (8 * g - 8)) (monomial_triple e la 0) (monomial_triple e la 1) (monomial_triple e la 2)) := by
    rw [heq]
    exact ((coefficient_linear_map_3.pow _).smul bounded_field_representation_one).mono (hG.lev_100 le_rfl ten_101)
  have hq : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (E - Y ^ (8 * g - 8)) ≤ G^[i + 5 + 20] b :=
    labelled_polynomial_condition.monomial_weight_filtration (i := i + 5) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE h_loc_3709 h_le_7266 complex_function_pairing
  have hY : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size ((Y : X.F[X][Y]) ^ (8 * g - 8)) ≤ G^[i + 5] b :=
    (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG ((field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.cubic_coordinate_le hG (i := i + 3) (b := b))
      (hG.up hn (by omega))
  have hsum := (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.lev_100 hG hq (hG.up hY (show i + 5 ≤ i + 5 + 20 by omega))
  rw [sub_add_cancel] at hsum
  exact hG.up hsum (by omega)

end ApproximateRootTranslations

end w_arith.scalar_extension_condition_1
