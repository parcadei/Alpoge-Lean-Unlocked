module
public import P.ExistsSubsetOfCardGeThree_M31239
public import P.LocalFamilyProfileEstimate_M63405
public import P.MeasurableWeightFamilyBound_M48181
public import P.BoundedProfileFamilyEstimate_M83284

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem local_profile_add (hW : pri_102) {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {ProductCoordinateModel TorsionUniformization_1 h_loc_6597 : ℝ} (hbf : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ ProductCoordinateModel) (hbg : ∀ μ ∈ ima_100 p, (g μ : ℝ) ≤ TorsionUniformization_1)
    (h_loc_13085 : ∀ μ, (h μ : ℝ) ≤ h_loc_6597) :
    pri_101 p (com_125.mat_100 p (f + g)) h = pri_101 p (com_125.mat_100 p f) h + pri_101 p (com_125.mat_100 p g) h := by
  have h_measurable_15 : MeasurableSet (ima_100 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hint : ∀ {u : ℝ → ℝ≥0} {rational_matrix_prime_condition : ℝ}, Measurable u → (∀ μ ∈ ima_100 p, (u μ : ℝ) ≤ rational_matrix_prime_condition) →
      Integrable (fun μ => (com_125.mat_100 p u μ : ℝ) * h μ) (rea_101 p) := by
    intro u rational_matrix_prime_condition hu hbu
    refine integrable_coe_of_bounded ((hu.indicator h_measurable_15).coe_nnreal_real.mul hh.coe_nnreal_real) (max rational_matrix_prime_condition 0 * h_loc_6597)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (com_125.mat_100 p u μ : ℝ) ≤ max rational_matrix_prime_condition 0 := by
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (h_loc_13085 μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have h_loc_11894 : com_125.mat_100 p (f + g) = com_125.mat_100 p f + com_125.mat_100 p g := Set.indicator_add' _ _ _
  unfold pri_101
  rw [h_loc_11894]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

theorem combined_family_estimate (hW : pri_102) (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {mem_top_of_mem_bot : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ mem_top_of_mem_bot)
    {J : Type} [Fintype J] {relation_idempotent_presentation : J → ℕ → ℝ → ℝ≥0} {h_ge_7 : ℝ≥0} (h_loc_13168 : ∀ j m μ, relation_idempotent_presentation j m μ ≤ h_ge_7)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (prime_measure_eq_3 : 0 ≤ δ') {U : ι → Set ℝ} (hU : local_family_condition p δ' (combined_weight_family p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n (relation_idempotent_presentation j)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1)
    (hlo_101 : δ' * (n * (h_ge_7 * p * (rea_101 p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) + (2 * n + 3) * mem_top_of_mem_bot * p ^ 2) * (rea_101 p).real Set.univ)) ≤ δ) :
    sum_100 p n (a + relation_idempotent_presentation j) C +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j m + ρ j m)) (com_125.mat_100 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) ≤
      sum_100 p n (a + relation_idempotent_presentation j) (combine_profiles n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (indexed_profile_mass n U A C q.1 q.2 : ℝ) *
          (sum_100 p n (a + relation_idempotent_presentation j) (pri_103 q.1 (recursive_weight_bound (U q.2))) + pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j q.1)) (recursive_weight_bound (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := family_bound_add_1 ha hc
  rw [local_family_profile_estimate hW hA hC hAC hU hb]
  have h_measurable_15 : MeasurableSet (ima_100 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hsplit : ∀ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j m + ρ j m)) (com_125.mat_100 p (A m - C m)) =
      pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j m)) (com_125.mat_100 p (A m - C m)) + pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) := by
    intro m _
    refine local_profile_add hW (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator h_measurable_15) (ProductCoordinateModel := h_ge_7) (TorsionUniformization_1 := p)
      (h_loc_6597 := mem_top_of_mem_bot) (fun μ _ => by exact_mod_cast h_loc_13168 j m μ)
      (fun μ hμ => by
        rw [hW.1 p] at hμ
        exact ((hρ j m).2 μ (by rw [hW.1 p]; exact hμ)).trans hμ.2.le) fun μ => ?_
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
      exact_mod_cast tsub_le_self.trans (hBA m μ)
    · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have weight_difference_bound : ∀ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j m)) (com_125.mat_100 p (A m - C m)) ≤
      ∑ i, (indexed_profile_mass n U A C m i : ℝ) * pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j m)) (recursive_weight_bound (U i)) +
        δ' * (h_ge_7 * p * (rea_101 p).real Set.univ) := fun m hm =>
    mea_100 hW hA hC hAC prime_measure_eq_3 hU (Finset.mem_range.1 hm) (hc.1 m) (h_loc_13168 j m)
  have hlo_150 : ∀ m ∈ Finset.range n, (1 - 4 * n * ε) * pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) ≤
      ∑ i, (indexed_profile_mass n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) + (2 * n + 3) * mem_top_of_mem_bot * p ^ 2) * (rea_101 p).real Set.univ) :=
    fun m hm => bounded_profile_family_estimate hW hA hC hAC hBA hρ prime_measure_eq_3 hU (Finset.mem_range.1 hm) j hε0 congruent_one_pow
  have s1 := Finset.sum_le_sum weight_difference_bound
  have s2 := Finset.sum_le_sum hlo_150
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (indexed_profile_mass n U A C q.1 q.2 : ℝ) *
        (sum_100 p n (a + relation_idempotent_presentation j) (pri_103 q.1 (recursive_weight_bound (U q.2))) + pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j q.1)) (recursive_weight_bound (U q.2)) +
          ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (indexed_profile_mass n U A C q.1 q.2 : ℝ) * sum_100 p n (a + relation_idempotent_presentation j) (pri_103 q.1 (recursive_weight_bound (U q.2))) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (indexed_profile_mass n U A C q.1 q.2 : ℝ) * pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j q.1)) (recursive_weight_bound (U q.2)) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (indexed_profile_mass n U A C q.1 q.2 : ℝ) *
          (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        (indexed_profile_mass n U A C q.1 q.2 : ℝ) * pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j q.1)) (recursive_weight_bound (U q.2)) =
      ∑ m ∈ Finset.range n, ∑ i, (indexed_profile_mass n U A C m i : ℝ) * pri_101 p (com_125.mat_100 p (relation_idempotent_presentation j m)) (recursive_weight_bound (U i)) :=
    Finset.sum_product _ _ _
  have spe_100 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (indexed_profile_mass n U A C q.1 q.2 : ℝ) *
        (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U q.2)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ m ∈ Finset.range n, ∑ i, (indexed_profile_mass n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) *
          prime_profile_value p (recursive_weight_bound (U i)) * (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) :=
    Finset.sum_product _ _ _
  have finite_prime_condition_of_max_valuation_diff : (1 - 4 * n * ε) * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) =
      ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (ρ j m)) (com_125.mat_100 p (A m - C m)) := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : (n : ℝ) * (δ' * (h_ge_7 * p * (rea_101 p).real Set.univ)) +
      n * (δ' * (((1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) + (2 * n + 3) * mem_top_of_mem_bot * p ^ 2) * (rea_101 p).real Set.univ)) =
      δ' * (n * (h_ge_7 * p * (rea_101 p).real Set.univ +
        ((1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) + (2 * n + 3) * mem_top_of_mem_bot * p ^ 2) * (rea_101 p).real Set.univ)) := by ring
  rw [e1, e2, spe_100]
  linarith

end com_125.Cone.PrimeIntegrals_2
