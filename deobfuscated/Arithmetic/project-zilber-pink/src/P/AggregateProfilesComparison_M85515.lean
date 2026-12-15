module
public import P.MapProductLeDegreeFiltration_M98476
public import P.GaloisScaleData_M64671
public import P.PrimeSupportCardEstimate_M64356
public import P.IntegralLiftEstimate_M38048
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExtendedPairNormBound_M31533
public import P.MulInvPowLeOfLogLe_M92685

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.MeasureExtension
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

open Classical in
theorem aggregate_profiles_comparison {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g)
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : weighted_atlas_transform.Data_1 w.W.M k} {R B : ℝ}
    (hI : GaloisScaleData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B integer_index_set.j integer_index_set.τ integer_index_set.b k integer_index_set.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * isi_100 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * integer_index_set.IsBoundedIndependentPresentation + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * integer_index_set.IsBoundedIndependentPresentation - 2 * k * integer_index_set.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ∧
    D.exi_107.coefficient_bound_of_algebraic_independence ≤ k * integer_index_set.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * isi_100 (D.exi_107.exi_113 (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt integer_index_set.IsBoundedIndependentPresentation ≤ g.β * sc.T ^ 3 ∧
    residue_count_bound (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := h_loc_2028
  have h_loc_22088 : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have adj_101 : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_le_5762 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_22088
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_le_5762
  have h_ne_zero_1056 : 0 < g.β := by linarith only [h_le_1699]
  have h_loc_24569 : 1 ≤ sc.T ^ 60 := one_le_pow₀ pol_110
  have h_loc_17120 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_loc_22281 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_loc_1954 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h_le_3122 : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [h_loc_17120, h_le_3122, hT, h_loc_24569]
  have matrix_comparison_of_local_data : (1 : ℝ) ≤ k := h_loc_24569.trans h_loc_22281
  have h_loc_19729 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), FlatUltrafilterModel.card_eq_finrank_1]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, h_loc_19729, Nat.cast_mul, mul_comm]
    exact integer_index_set.card
  obtain ⟨h_loc_451, -⟩ := ResidueWeight.residue_count_bound_of_small_error (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT h_le_5762 h_loc_1954 hcard (by positivity) le_rfl
  obtain ⟨h_loc_24159, h_arg_2701, hme_111⟩ := galois_family_size_bounds hI
  have hme_108 := residue_count_difference_le hI
  have h_le_3333 : integer_index_set.IsBoundedIndependentPresentation = family_scale sc.n integer_index_set.b := rfl
  have h_le_6526 : integer_index_set.D₁ = profile_comparison_1 sc.n (integer_index_set.b (none, integer_index_set.τ)) (integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ)) := rfl
  rw [h_le_3333, h_le_6526]
  have h_le_3145 : 0 ≤ residue_error_bound (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold residue_error_bound exists_uniform_approximation_exponent
    positivity
  have hlo_101 : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      residue_count_bound (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold residue_count_bound
    linarith only [h_le_3145]
  set E := residue_count_bound (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set IsBoundedIndependentPresentation := family_scale sc.n integer_index_set.b with h_arg_1139
  set D₁ := profile_comparison_1 sc.n (integer_index_set.b (none, integer_index_set.τ)) (integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ)) with h_arg_13776
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with h_arg_493
  set pair_indexed_matrix := g.β * sc.T ^ 2 with h_arg_2603
  set s := √IsBoundedIndependentPresentation with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = IsBoundedIndependentPresentation := Real.sq_sqrt h_loc_24159
  have h_le_3985 : 0 ≤ e₁ := by positivity
  have h_le_5462 : 1 ≤ sc.T ^ 190 := one_le_pow₀ pol_110
  have h_le_3416 : e₁ ≤ g.β := by
    rw [h_arg_493]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ h_le_5462
      _ = g.β := mul_one _
  have polynomial_relation_iff : 1 ≤ sc.T ^ 2 := one_le_pow₀ pol_110
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by positivity
  have h_le_2011 : e₁ ≤ pair_indexed_matrix := by
    rw [h_arg_2603]; nlinarith only [h_le_3416, polynomial_relation_iff, h_ne_zero_1056]
  have h_loc_8620 : 1 ≤ pair_indexed_matrix * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_1699 polynomial_relation_iff) pol_110
  have valuation_condition_of_analytic_hypotheses : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have h_le_515 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [matrix_comparison_of_local_data]
  have h_le_3505 : 0 ≤ (k : ℝ) ^ 2 * pair_indexed_matrix * sc.T := by positivity
  have h_le_3679 : (s + e₁) ^ 2 ≤ IsBoundedIndependentPresentation + 3 * pair_indexed_matrix * sc.T * e₁ := by
    have h3 : s * e₁ ≤ pair_indexed_matrix * sc.T * e₁ := mul_le_mul_of_nonneg_right h_arg_2701 h_le_3985
    have h4 : e₁ * e₁ ≤ pair_indexed_matrix * e₁ := mul_le_mul_of_nonneg_right h_le_2011 h_le_3985
    have h5 : pair_indexed_matrix * e₁ * 1 ≤ pair_indexed_matrix * e₁ * sc.T := mul_le_mul_of_nonneg_left pol_110 (mul_nonneg h_le_3142 h_le_3985)
    nlinarith only [hsq, h3, h4, h5]
  have prime_measure_eq_4 : (k : ℝ) ^ 2 * (3 * pair_indexed_matrix * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * pair_indexed_matrix * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * sc.T := by
      nlinarith only [h_le_3505, h_le_3985]
    have h2 : 0 ≤ 10 * pair_indexed_matrix ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, hlo_101]
  have h_loc_1940 : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * pair_indexed_matrix * sc.T * e₁) := by positivity
    linarith only [h1, prime_measure_eq_4]
  have h_le_4664 : E ≤ g.β ^ 2 * sc.T ^ 30 := h_loc_451
  have hz2 : ∀ v, isi_100 (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (matrix_norm_nonneg _) (hme_111 v) 2
  have con_105 := local_test_quadratic_bound D (ζ := s + e₁) hme_111 (p := (0, 1)) (by simp)
  have h_le_7742 : 0 ≤ D.exi_107.coefficient_bound_of_algebraic_independence := D.exi_107.algebraic_independence_coefficient_bound_nonneg
  have h_loc_1994 : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + E := by
    have := mul_le_mul_of_nonneg_left h_le_3679 valuation_condition_of_analytic_hypotheses
    linarith only [this, prime_measure_eq_4]
  have log_height_linear_family := matrix_norm_nonneg (D.exi_107.exi_113 (0, 1))
  have h_le_6140 : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have h_loc_89 : isi_100 (D.exi_107.exi_113 (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self h_le_6140 hc
    nlinarith only [h1, con_105, h_le_7742]
  have h_le_4298 : 3 * isi_100 (D.exi_107.exi_113 (0, 1)) ≤ E := by
    have h_loc_22125 : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (pair_indexed_matrix * sc.T + e₁) := by
      have : s + e₁ ≤ pair_indexed_matrix * sc.T + e₁ := by linarith only [h_arg_2701]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (pair_indexed_matrix * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * pair_indexed_matrix * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right h_le_515 (by positivity : (0 : ℝ) ≤ pair_indexed_matrix * sc.T), h_le_3505]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * pair_indexed_matrix * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right h_le_515 h_le_3985
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (pair_indexed_matrix * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_loc_8620]
      nlinarith only [h3, h4, h_le_3985, h_le_3505]
    have abv_100 : 100 * ((k : ℝ) ^ 2 * pair_indexed_matrix * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * pair_indexed_matrix * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * sc.T := by ring
    have h7 : 0 ≤ 10 * pair_indexed_matrix ^ 2 * sc.T + 1 := by positivity
    nlinarith only [h_loc_89, h_loc_22125, h1, h2, abv_100, h7, hlo_101]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) valuation_condition_of_analytic_hypotheses
    linarith only [this, h_loc_1994, h_le_4664]
  · linarith only [hme_108, h_le_4664]
  · linarith only [con_105, h_loc_1994, hme_108, h_le_4664, h_loc_1940]
  · linarith only [h_le_4298, h_le_4664]
  · have : pair_indexed_matrix * sc.T = g.β * sc.T ^ 3 := by rw [h_arg_2603]; ring
    linarith only [h_arg_2701, this]
  · exact h_le_4664

end com_125.Field.Quantitative_1.MeasureExtension
