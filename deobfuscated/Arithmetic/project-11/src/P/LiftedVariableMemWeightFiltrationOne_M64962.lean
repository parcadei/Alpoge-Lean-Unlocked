import P.PresentationBound_M80614
import P.MemBinaryPadicWeightFiltrationOfLe_M50092
import P.TruncateEqIffCoeffEq_M14500
import P.IntegerWeightMulLe_M93981

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d → ℝ)

private theorem lifted_variable_mem_weight_filtration_one (x : w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) :
    disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) K (X x) ∈ weight_filtration_1 p (presentation_multiindex d r m) K ω (ω x) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := presentation_multiindex d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, weight_filtration_1, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single _ _) ≤ ω x
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
  simp only [exists_monic_division_degree_bound, MultivariatePolynomialTheory.relation_term_of_lt, presentation_multiindex, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem presentation_polynomial_norm_bound {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i) ≤ M) (hc : ω
        (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ≤ M) :
    disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) K (indexed_bivariate_lift K d r h i) ∈
      weight_filtration_1 p (presentation_multiindex d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := mem_binary_padic_weight_filtration_of_le (lifted_variable_mem_weight_filtration_one (p := p) (K := K) (m := m) ω x) hx
  rw [indexed_bivariate_lift, ← AlgHom.comp_apply]
  refine map_homogeneous_mem_weight_filtration _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem presentation_sum_erase_eq (κ δ : ℕ) (i : Fin d) :
    disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) K (distinguished_coordinate_monomial K d r κ δ i) ∈
      weight_filtration_1 p (presentation_multiindex d r m) K ω (δ * ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) + coordinate_exponent d κ i *
        (ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i'))) :=
            by
  have hX (x) := lifted_variable_mem_weight_filtration_one (p := p) (K := K) (m := m) ω x
  simp only [distinguished_coordinate_monomial, map_mul, map_pow, map_prod]
  convert mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hX _) δ) (pow_mem_weight_filtration_4 (hX _) _))
    (pow_mem_weight_filtration_4 (fin_prod_mem_weight_filtration_mul _ _ _
        fun i' _ => hX (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i')) (coordinate_exponent d κ i)) using 2
  ring

private theorem homogeneous_weight_estimate {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (h_loc_2026 : j ≤ d) (ha : ∀ i, ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i) ≤ M)
    (hc : ∀ i, ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ≤ M)
    (hE : ∀ i, ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (w_arith.translated_modular_norm.IntegralLieBracketBasis.c,
        i') ≤ E) :
    disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) K (auxiliary_coefficient_polynomial_1 K d r h κ δ j) ∈
      weight_filtration_1 p (presentation_multiindex d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (k + 1) : ℝ)) := by
  rw [auxiliary_coefficient_polynomial_1, map_mul, map_prod, map_prod]
  refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2
    (fin_prod_mem_weight_filtration_mul _ _ (fun _ => δ * M) fun i _ => presentation_polynomial_norm_bound ω hh i (ha i) (hc i))
    (fin_prod_mem_weight_filtration_mul _ _ (fun i => δ * M + coordinate_exponent d κ i * E) fun i _ =>
      mem_binary_padic_weight_filtration_of_le (presentation_sum_erase_eq ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (coordinate_exponent d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h_loc_11165 : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * h_loc_11165

end Weights

private theorem prod_erase_pow_comm {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem nonnegative_weight_index_bound (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (h_loc_2026 : j ≤ d) :
    disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ j) ∈
            weight_filtration_1 p (presentation_multiindex d r m) _ 1 (w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ : ℝ) ∧
      disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ j) ∈
        weight_filtration_1 p (presentation_multiindex d r m) _ (fun x => τ x.1) (w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h_loc_14086 (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine mem_binary_padic_weight_filtration_of_le (homogeneous_weight_estimate (M := 1) (E := d) 1 hh κ (j + 1) h_loc_2026
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [h_loc_14086]) ?_
    have h1 := scaled_sum_le_configuration_bound_succ hd κ (j + 1)
    have h2 := configuration_bound_mono hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := scaled_parameter_le_configuration_bound_succ hd κ d
    have h4 : 2 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) ≤ 100 * d * r ^ 4 * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (k + 1) ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.a) (max (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.b) (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.c)) := (hτ
      _).trans (le_max_left _ _)
    refine mem_binary_padic_weight_filtration_of_le (homogeneous_weight_estimate (M := max (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.a) (max (τ
        w_arith.translated_modular_norm.IntegralLieBracketBasis.b) (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.c)))
      (E := (d - 1) * τ w_arith.translated_modular_norm.IntegralLieBracketBasis.c + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.m) (fun x => τ x.1) hh
      κ (j + 1) h_loc_2026 (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [h_loc_14086]; linarith) ?_
    rw [w_arith.translated_modular_norm.recursive_weight_bound]
    gcongr

theorem coordinate_power_expansion_1 (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    auxiliary_coefficient_polynomial_1 K d r h κ δ d =
      ∏ i, X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ shifted_exponent d κ δ i * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) ^
          base_exponent d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [auxiliary_coefficient_polynomial_1, h0, h1, Finset.prod_empty, one_mul, distinguished_coordinate_monomial, shifted_exponent,
    base_exponent, Finset.prod_mul_distrib, pow_add, prod_erase_pow_comm]
  ring

end ExplicitBounds_1.PolynomialDegree_4
