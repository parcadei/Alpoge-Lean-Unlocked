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
theorem normalized_moment_sum_bound (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4)
    (hl : ∀ x ∈ Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η x ≤ l) :
    IndependentSumAdditivity (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η)
      (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) l :=
  ResidueIntegration_1.moment_bounds_of_normalization 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem exists_uniform_prime_constant {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (eva_108 : α ≠ γ)
    (a : σ × Fin n → ℝ≥0)
    (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (η : ℝ) (Λ : Finset ℝ)
      (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ),
      𝒥.normalized_moment_condition_1 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η x ≤ l) →
      2 * k + 8 ≤ p →
      independent_sum_pair_condition (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) α γ a k
        (η * (n * ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) +
          c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := open ResidueIntegration_1 in by
  obtain ⟨b, c, hc, hb, hm, hs⟩ := exists_equalized_weight_vectors eva_108 ha
  refine ⟨2 * n * k * (2 + 2 * n + n * (∑ q, a q : ℝ)), ?_⟩
  intro p _ _ W η Λ 𝒥 l hK hη complex_coordinates hl hk E N β χ s hE hN hβ h_loc_4270
  have h_loc_9611 : ∀ x m, norm_kronecker_eq_mul (fun j => eventually_transfer_to_alg_closed_fields η Λ a (α, x, j)) (m + 1) ≤
      norm_kronecker_eq_mul (fun j => eventually_transfer_to_alg_closed_fields η Λ a (γ, x, j)) m := fun x m => by
    simp only [kronecker_norm_low_eq_mul]
    exact mul_le_mul_of_nonneg_right (ha m).2.2 (by positivity)
  have key v : 𝒥.comb (Function.update E α fun ω => E α ω + N v * E γ ω) (eventually_transfer_to_alg_closed_fields η Λ a) =
      𝒥.comb (exists_branched_fibers_and_pullback E α γ (reduce_mod_prime (N v))) (eventually_transfer_to_alg_closed_fields η Λ a) := by
    obtain ⟨χ', h'⟩ := exists_residue_digit_decomposition_1 (N v)
    simpa using combination_update_unit hE eva_108 𝒥 isUnit_one h' h_loc_9611
  obtain ⟨χ', h'⟩ := exists_common_number_field h_loc_4270
  set T := Finset.univ.map ⟨fun v => reduce_mod_prime (N v), hN⟩
  have hT : T.card = k := by simp [T]
  have matrix_action_bound := moment_bound_of_distinct 𝒥 hE eva_108 hK hη complex_coordinates hl
    (fun x m => by simp only [field_tower_derivation_property_of_uniformity, kronecker_norm_low_eq_mul, hb, sub_self]) hc (hs η Λ) (T := T) (hT ▸ hk) s
  simp only [hT] at matrix_action_bound
  have := exists_discriminant_log_bound (n := n) (k := k) (p := p) (by positivity : (0 : ℝ) ≤ ∑ q, (a q : ℝ))
    (card_mul_bound_nonneg hη complex_coordinates hl) ((coordinate_cost_le_sum T _ s).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      weighted_transfer_sum_bound 𝒥 (uniformization_projective_transform hE eva_108 t) hη complex_coordinates hl a).trans_eq (by rw [nsmul_eq_mul, hT])))
  have uniform_point_valuation_bound : ∑ j, (c j : ℝ) ≤ n :=
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by exact_mod_cast hc j).trans_eq (by simp)
  have := mul_le_mul_of_nonneg_right uniform_point_valuation_bound (mul_nonneg hη.le
    (Finset.sum_nonneg (s := Λ) fun x _ =>
      mul_nonneg (sq_nonneg (PrimeLocalAnalysis.lo η x)) (linear_coeff_bound_nonneg hη complex_coordinates)))
  simp only [exp_indicator_eq_sub_shift, key]
  refine le_of_le_of_eq ?_ (congrArg₂ MetricCone.matrix_family_bilinear_form (second_coordinate_reindex hN
    (fun t => 𝒥.comb (exists_branched_fibers_and_pullback E α γ t) (eventually_transfer_to_alg_closed_fields η Λ a)) s) (combination_update_unit hE eva_108 𝒥 hβ h' h_loc_9611)).symm
  rw [square_comb_eq_gram 𝒥 hE, hm]
  linarith
end Ari_102.number_field_zeta_condition
