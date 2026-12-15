module
public import P.ExistsBoundedProjectiveScaling_M61405
public import P.PairedIntegralsEqDiagonal_M44762
public import P.FgAdjoinAndIsTranscendenceBasis_M82163

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeSum
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 PrimeMeasureWeights Cone PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem pos_of_mem_prime_set (hw : pri_102) {μ : ℝ} (hμ : μ ∈ Ari_102.Pri_101.ima_100 p) : 0 < μ := by
  rw [hw.1 p] at hμ
  exact one_pos.trans hμ.1

omit [Fact p.Prime] in
theorem nat_degree_lt_of_mem_degree_lt (hw : pri_102) {μ : ℝ} (hμ : μ ∈ Ari_102.Pri_101.ima_100 p) : μ < p := by
  rw [hw.1 p] at hμ
  exact hμ.2


def admissible_weight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem admissible_weight.bounded_rename_monomial_mul_var {γ : ℝ → ℝ≥0} (h : admissible_weight γ) : entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p γ μ : ℝ)) :=
  local_mean_of_bounded_measurable h.1 fun μ _ => h.2.choose_spec μ

theorem admissible_weight.add {f g : ℝ → ℝ≥0} (hf : admissible_weight f) (hg : admissible_weight g) : admissible_weight (fun μ => f μ + g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨hg, C, hC⟩ := hg
  exact ⟨hf.add hg, B + C, fun μ => add_le_add (hB μ) (hC μ)⟩

theorem admissible_weight.fg_adjoin_and_is_transcendence_basis {f g : ℝ → ℝ≥0} (hf : admissible_weight f) (hg : admissible_weight g) : admissible_weight (fun μ => f μ - g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨hf.sub hg.1, B, fun μ => tsub_le_self.trans (hB μ)⟩

theorem admissible_weight.expansion_const_mul {f : ℝ → ℝ≥0} (hf : admissible_weight f) (c : ℝ≥0) : admissible_weight (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by have := hB μ; dsimp only; gcongr⟩

theorem admissible_weight.concatenate_intervals {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : nonnegative_function_family_bound m a) (i : ℕ) : admissible_weight (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem admissible_weight.lie_representation_of_adjoint_generation (t : ℝ) : admissible_weight (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem matrix_condition_identity_profile (hw : pri_102) : entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (fun μ => μ.toNNReal) μ : ℝ)) :=
  local_mean_of_bounded_measurable measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (nat_degree_lt_of_mem_degree_lt hw hμ).le

theorem sum_prime_profile_pairings {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (f i) μ : ℝ)))
    (hg : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (g i) μ : ℝ))) :
    ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (f i)) (com_125.mat_100 p (g i)) =
      ∫ μ, ∑ i ∈ Finset.range n, (com_125.mat_100 p (f i) μ : ℝ) * com_125.mat_100 p (g i) μ ∂Ari_102.PrimeLocalAnalysis.rea_101 p :=
  sum_integrals_eq_integral_sum _ fun i _ => (hf i).mul (hg i)

theorem weight_integral_eq_double_sum {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (f i) μ : ℝ))) :
    paired_integrals_eq_diagonal p n f = ∫ μ, ∑ i ∈ Finset.range n, (com_125.mat_100 p (f i) μ : ℝ) ∂Ari_102.PrimeLocalAnalysis.rea_101 p :=
  sum_integrals_eq_integral_sum _ fun i _ => hf i

theorem integral_sum_local_transforms {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (f i) μ : ℝ)))
    (hg : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (g i) μ : ℝ))) :
    subspace_comparison p n f g = ∫ μ, ∑ i ∈ Finset.range n, ((com_125.mat_100 p (f i) μ : ℝ) - com_125.mat_100 p (g i) μ) ^ 2
      ∂Ari_102.PrimeLocalAnalysis.rea_101 p :=
  sum_integrals_eq_integral_sum _ fun i _ => by have := (hf i).fg_adjoin_and_is_transcendence_basis (hg i); simpa only [sq] using this.mul this

theorem cubic_index_add_three_le (h : PositiveScaleParameters t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.measure_eq_of_bound
  have h2 : 0 < 1 / (2 * e) := by have := h.ramification_index_pos; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem eventually_lambda_pos (h : PositiveScaleParameters t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.prime_measure_estimate_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.log_node_product_eq_sum]
  positivity

theorem mul_projective_scaling_eq_min (h : PositiveScaleParameters t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * PrimeMeasureWeights.exists_bounded_projective_scaling t μ = min μ t := by
  have ht := h.prime_measure_estimate_pos
  unfold PrimeMeasureWeights.exists_bounded_projective_scaling real_weight_2
  rw [max_eq_left hμ.le]
  rcases le_total μ t with hle | hle
  · rw [min_eq_right ((div_le_one ht).2 hle), min_eq_left hle, mul_div_cancel₀ _ ht.ne']
  · rw [min_eq_left ((one_le_div ht).2 hle), min_eq_right hle, mul_one]

theorem mul_normalized_ratio (h : PositiveScaleParameters t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * PrimeMeasureWeights.normalized_coordinate_ratio lam μ = μ := by
  unfold PrimeMeasureWeights.normalized_coordinate_ratio positive_part_div_scale
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (eventually_lambda_pos h).ne']


omit [Fact p.Prime] in
theorem integrable_finite_sum {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (f i) μ : ℝ)))
    (hg : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (g i) μ : ℝ))) :
    entries_mem_product_coordinate_model (fun μ => ∑ i ∈ Finset.range n, (com_125.mat_100 p (f i) μ : ℝ) * com_125.mat_100 p (g i) μ) :=
  entries_mem_product_coordinate_model.pol_100 _ fun i _ => (hf i).mul (hg i)

omit [Fact p.Prime] in
theorem local_mean_sum_condition {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (f i) μ : ℝ))) :
    entries_mem_product_coordinate_model (fun μ => ∑ i ∈ Finset.range n, (com_125.mat_100 p (f i) μ : ℝ)) :=
  entries_mem_product_coordinate_model.pol_100 _ fun i _ => hf i

end com_125.PrimeSum
