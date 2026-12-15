module

public import P.IntegralBlockFormInjective_M84051
public import P.ExistsBoundedIndexSpanningFamily_M49599
import P.ExistsDiscriminantLogBound_M87647

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem normalized_moment_sum_bound (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η x ≤ l) :
    IndependentSumAdditivity (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) l :=
  ResidueIntegration_1.moment_bounds_of_normalization 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem exists_uniform_prime_constant {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (eva_108 : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (η : ℝ) (Λ : Finset ℝ) (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ),
      𝒥.normalized_moment_condition_1 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η x ≤ l) → 2 * k + 8 ≤ p →
      independent_sum_pair_condition (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) α γ a k
        (η * (n * ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, h_loc_18941, parts⟩ := ResidueIntegration_1.exists_equalized_weight_vectors eva_108 ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη complex_coordinates hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, norm_kronecker_eq_mul (fun j => ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a (α, l, j)) (m + 1) ≤
      norm_kronecker_eq_mul (fun j => ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a (γ, l, j)) m := fun l m => by
    rw [ResidueIntegration_1.kronecker_norm_low_eq_mul, ResidueIntegration_1.kronecker_norm_low_eq_mul]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tendsto_centered_value_log 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (ResidueIntegration_1.exists_branched_fibers_and_pullback E α γ (reduce_mod_prime (N v))) (ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := ResidueIntegration_1.exists_residue_digit_decomposition_1 (N v)
    simpa only [one_mul, ResidueIntegration_1.exp_indicator_eq_sub_shift] using ResidueIntegration_1.combination_update_unit hE eva_108 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := ResidueIntegration_1.exists_common_number_field hs
  simp only [label]
  rw [ResidueIntegration_1.exp_indicator_eq_sub_shift, ResidueIntegration_1.exp_indicator_eq_sub_shift, ResidueIntegration_1.combination_update_unit hE eva_108 𝒥 hβ hχ dep, ResidueIntegration_1.square_comb_eq_gram 𝒥 hE, h_loc_18941,
    ResidueIntegration_1.second_coordinate_reindex hN fun t => 𝒥.comb (ResidueIntegration_1.exists_branched_fibers_and_pullback E α γ t) (ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := ResidueIntegration_1.moment_bound_of_distinct 𝒥 hE eva_108 hK hη complex_coordinates hl (b := ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ b)
    (fun l m => by simp only [ResidueIntegration_1.field_tower_derivation_property_of_uniformity, ResidueIntegration_1.kronecker_norm_low_eq_mul, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (ResidueIntegration_1.coordinate_cost_le_sum (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    ResidueIntegration_1.weighted_transfer_sum_bound 𝒥 (ResidueIntegration_1.uniformization_projective_transform hE eva_108 t) hη complex_coordinates hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (ResidueIntegration_1.linear_coeff_bound_nonneg hη complex_coordinates)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := ResidueIntegration_1.exists_discriminant_log_bound (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (ResidueIntegration_1.card_mul_bound_nonneg hη complex_coordinates hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end Ari_102.number_field_zeta_condition
