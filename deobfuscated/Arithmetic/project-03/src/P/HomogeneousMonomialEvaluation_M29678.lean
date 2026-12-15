module
public import P.CoeffEqOfSumSmulEq_M20906
public import P.CoeffSwapCoeff_M35508
public import P.LocalFactorCongruence_M51870
public import P.PairedCoordinateIndices_M43223
import all P.PairedCoordinateIndices_M43223

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace ApproximateRootTranslations

variable {g d c : ℕ} {X : ApproximateRootTranslations g d} {J : ℝ} {e : Fin (dimension_degree_bound g d) → X.K}
  {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem homogeneous_monomial_evaluation (hG : Num_100 G) (hc : c ≤ G^[i] b) {n k l : ℕ} (hn : n ≤ G^[i] b)
    (exists_compatible_local_transform : k + l ≤ n) : finite_family_approximation_condition X.F J e n (G^[i + 3] b)
      (monomial_triple e la 1 ^ k * monomial_triple e la 2 ^ l * monomial_triple e la 0 ^ (n - k - l)) := by
  have coefficient_linear_map_3 : ∀ j : Fin 3, finite_family_approximation_condition X.F J e 1 c (monomial_triple e la j) := fun j =>
    finite_family_approximation_condition.exists_taylor_dominance (l := fun a => (la j a : ℕ)) fun a => Nat.lt_succ_iff.mp (la j a).isLt
  have h := (((coefficient_linear_map_3 1).pow k).mul ((coefficient_linear_map_3 2).pow l)).mul ((coefficient_linear_map_3 0).pow (n - k - l))
  rw [show k + l + (n - k - l) = n by omega] at h
  refine h.mono ?_
  have h1 : k * c ≤ G^[i + 1] b := hG.mat_101 ((show k ≤ n by omega).trans hn) hc
  have h2 : l * c ≤ G^[i + 1] b := hG.mat_101 ((show l ≤ n by omega).trans hn) hc
  have h3 : (n - k - l) * c ≤ G^[i + 1] b := hG.mat_101 ((show n - k - l ≤ n by omega).trans hn) hc
  exact hG.lev_100 (hG.lev_100 h1 h2) (hG.up h3 (by omega))

theorem monomial_substitution_size_bound (hG : Num_100 G) (hc : c ≤ G^[i] b) {n : ℕ} (hn : n ≤ G^[i] b) {q : X.F[X][Y]}
    (hq : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) :
    finite_family_approximation_condition X.F J e n (G^[i + 10] b) (polynomial_map_of_coefficients n q (monomial_triple e la 0) (monomial_triple e la 1) (monomial_triple e la 2)) := by
  unfold polynomial_map_of_coefficients
  have h_loc_5629 : ∀ l ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1 - l),
      finite_family_approximation_condition X.F J e n (G^[i + 4] b) (algebraMap X.F X.K ((q.coeff l).coeff k) * monomial_triple e la 1 ^ k *
        monomial_triple e la 2 ^ l * monomial_triple e la 0 ^ (n - k - l)) := by
    intro l hl k hk
    rw [Finset.mem_range] at hl hk
    have hm := homogeneous_monomial_evaluation (X := X) (J := J) (e := e) (la := la) hG hc hn (show k + l ≤ n by omega)
    have hcf : (field_weight_filtration X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 3] b :=
      hG.up ((field_weight_filtration X.F J).exp_bound_of_scale_separation hG ((field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hq l) k) (by omega)
    have h := (hm.smul hcf).mono (hG.lev_100 (i := i + 3) le_rfl le_rfl)
    convert h using 1
    rw [Algebra.smul_def]
    ring
  have hinner : ∀ l ∈ Finset.range (n + 1), finite_family_approximation_condition X.F J e n (G^[i + 6] b)
      (∑ k ∈ Finset.range (n + 1 - l), algebraMap X.F X.K ((q.coeff l).coeff k) * monomial_triple e la 1 ^ k *
        monomial_triple e la 2 ^ l * monomial_triple e la 0 ^ (n - k - l)) := by
    intro l hl
    refine (finite_family_approximation_condition.pol_100 (h_loc_5629 l hl)).mono ?_
    rw [Finset.card_range]
    exact hG.mat_101 (hG.up ((Nat.sub_le _ _).trans (hG.step_succ_le_step hn)) (by omega)) (hG.step_succ_le_step le_rfl)
  refine (finite_family_approximation_condition.pol_100 hinner).mono (hG.up ?_ (show i + 8 ≤ i + 10 by omega))
  rw [Finset.card_range]
  exact hG.mat_101 (hG.up (hG.step_succ_le_step hn) (by omega)) (hG.step_succ_le_step le_rfl)

variable (hG : Num_100 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.BoundedSectionGenerators J e)
  (hE : X.labelled_polynomial_condition e la E)
include hG hg hgb hd hc he hE

theorem labelled_polynomial_condition.monomial_weight_filtration {q : X.F[X][Y]} (hq : q.degree < (8 * g - 8 : ℕ))
    (h_le_7266 : bivariate_total_degree_le_1 (8 * g - 8) q)
    (h : finite_family_approximation_condition X.F J e (8 * g - 8) (G^[i] b)
      (polynomial_map_of_coefficients (8 * g - 8) q (monomial_triple e la 0) (monomial_triple e la 1) (monomial_triple e la 2))) :
    (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size q ≤ G^[i + 20] b := by
  classical
  have hs0 : monomial_triple e la 0 ≠ 0 := hE.local_factor_congruence.1
  have hnl : 8 * g - 8 ≤ G^[i + 3] b :=
    hG.functional_sub_le_of_replacement (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (by norm_num)) (hG.up hgb (by omega)))
  have extended_function_family : Nat.card (Fin (dimension_degree_bound g d)) ≤ G^[i + 6] b :=
    hG.card_fin_le_iterate (hG.up (hG.mat_101 (hG.up (hG.step_succ_le_step hd) (show i + 1 ≤ i + 3 by omega))
      (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (by norm_num)) (hG.up (hG.functional_sub_le_of_replacement hgb) (by omega)))) (by omega))
  have hcard : Nat.card (PairedCoordinateIndices (8 * g - 8)) ≤ G^[i + 6] b :=
    hG.card_subtype_le_iterate _ (hG.up (hG.card_prod_finset_le (hG.card_fin_le_iterate (hG.step_succ_le_step hnl))
      (hG.card_fin_le_iterate (hG.up hnl (by omega)))) (by omega))
  have hmono : ∀ p : PairedCoordinateIndices (8 * g - 8), finite_family_approximation_condition X.F J e (8 * g - 8) (G^[i + 6] b)
      (monomial_triple e la 1 ^ (p.1.1 : ℕ) * monomial_triple e la 2 ^ (p.1.2 : ℕ) *
        monomial_triple e la 0 ^ (8 * g - 8 - p.1.1 - p.1.2)) := fun p =>
    (homogeneous_monomial_evaluation hG (hG.up hc (show i ≤ i + 3 by omega)) hnl p.2).mono (hG.up le_rfl (by omega))
  have hmem := homogeneous_monomial_family q (coeff_eq_zero_of_degree_lt hq) (monomial_triple e la)
  obtain ⟨cf, hcf, hsum⟩ := integral_structure_matrices.approximation_mul hG he.matrix_condition_4 extended_function_family (hG.up hnl (by omega)) hcard hmono
    (h.mono (hG.up le_rfl (by omega))) hmem
  have hlo_102 := eval_paired_polynomial_1 cf (monomial_triple e la) hs0
  have hq' := h_le_7266.subset_polynomial_expansion hs0 (monomial_triple e la 1) (monomial_triple e la 2)
  have heq : q = paired_bivariate_polynomial cf := by
    rw [← sub_eq_zero]
    refine hE.coordinate_data_of_field_condition.eq_zero_of_degree_lt_and_eval_zero ?_ ?_
    · rw [hE.nat_degree_eq hg]
      exact (degree_sub_le _ _).trans_lt (max_lt hq (paired_polynomial_degree_lt cf))
    · rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ (pow_ne_zero (8 * g - 8) hs0) ?_
      simp only [triple_invariant, ternary_expression] at hlo_102 ⊢
      rw [hlo_102, ← hsum, hq']
  have h_loc_16179 : ∀ k l, (field_weight_filtration X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 17] b := by
    intro k l
    rw [heq, paired_bivariate_polynomial, finsetSum_coeff, finsetSum_coeff]
    refine (field_weight_filtration X.F J).bound_of_disjoint_prime_supports hG (hG.univ_card_le_iterate (hG.up hcard (by omega))) fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hG.up (hcf p) (by omega)
      · exact (field_weight_filtration X.F J).nonneg_of_filtration_level hG
    · rw [coeff_zero]
      exact (field_weight_filtration X.F J).nonneg_of_filtration_level hG
  exact hG.up ((field_weight_filtration X.F J).bivariate_size_le_iterate_of_coeff_bounds hG h_le_7266 (hG.up hnl (by omega)) h_loc_16179) (by omega)

end ApproximateRootTranslations

end w_arith.scalar_extension_condition_1
