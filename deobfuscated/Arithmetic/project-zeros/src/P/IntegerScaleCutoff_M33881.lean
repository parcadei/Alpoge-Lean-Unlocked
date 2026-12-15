module

public import P.AffineRelationSystem_M78906
public import P.ResidueDerivationData_M92805
public import P.ScaledMeasureBound_M81092
public import P.PairedIntegralsEqDiagonal_M45704
public import P.GaloisPrimeWeight_M29208

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def integer_scale_cutoff (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉

def integer_count_condition (β₀ η : ℝ) (n : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ k, f k ≤ n) ∧ ∀ k, f k ≠ 0 → 0 ≤ k ∧ (k + 1) * η ≤ β₀

def weighted_multiplicity_sum_1 {N : ℕ} (β₀ η : ℝ) (f : Fin N → ℤ → ℕ) : ℝ :=
  η * ∑ k ∈ Finset.Ico 0 (integer_scale_cutoff β₀ η), (∑ t, (f t k : ℝ)) / N

def uniform_measure_condition : Prop :=
  ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N ∧ 1 ≤ M ∧ ((N * n * M : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, integer_count_condition β₀ η n (f t)) ∧ c₁ * n ≤ weighted_multiplicity_sum_1 β₀ η f ∧
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
      ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h : ℝ), ResidueDerivationData c B x sc h →
      ∀ J : ∀ α : Fin N × Fin n × Fin M,
          w.InvariantPairApproximation sc ((fun _ => q) α) (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) h η),
        w.uniform_pair_approximation J (x ^ a')
          (h * (∑ α : Fin N × Fin n × Fin M,
              RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) η n 0 (integer_scale_cutoff β₀ η)) * Real.log q +
            (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def extend_galois_weights {K B : ℕ} (g : Fin K → ℤ → ℕ) (g' : Fin B → Bool → ℤ → ℕ) (τ : L ≃ₐ[ℚ] L) :
    Fin K ⊕ Fin B → (L ≃ₐ[ℚ] L) → ℤ → ℕ
  | .inl t, τ' => if τ' = τ then g t else fun _ => 0
  | .inr t, τ' => g' t (decide (τ' = τ))

def number_field_measure_condition_5 : Prop :=
  ∀ w₀ : com_125.Field.Quantitative_1.FlatUltrafilterModel L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∃ (K polar_bilinear_form : ℕ) (g : Fin K → ℤ → ℕ) (g' : Fin polar_bilinear_form → Bool → ℤ → ℕ), 1 ≤ K ∧ (polar_bilinear_form : ℝ) ≤ C * K ∧
      ((K + polar_bilinear_form : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t, integer_count_condition β₀ η n (g t)) ∧ (∀ t b, integer_count_condition β₀ η n (g' t b)) ∧
      c₁ * n ≤ weighted_multiplicity_sum_1 β₀ η g ∧
      ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L), w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds →
      ∀ (sc : RationalUltrascale) (h : ℝ), GaloisScaleEstimate w c B x sc h → ∀ τ : L ≃ₐ[ℚ] L,
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
      ∀ J : ∀ ν : Fin K ⊕ Fin polar_bilinear_form,
          w.scaled_measure_family sc ((fun _ => q) ν) fun τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L g g' τ ν τ')) h η,
        scaled_measure_bound w J (x ^ a')
          (h * (∑ ν : Fin K ⊕ Fin polar_bilinear_form, ∑ τ' : L ≃ₐ[ℚ] L,
              RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L g g' τ ν τ')) η n 0 (integer_scale_cutoff β₀ η)) * Real.log q +
            K * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

end Field

section h_arg_2264

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

def integer_index_bound_3 (K s : ℕ) (ψ : ℕ → ℕ) : ℤ → ℕ := fun i =>
  if 0 ≤ i ∧ i + s + 1 ≤ K then ψ ((K : ℤ) - 1 - s - i).toNat else 0

open Classical in
def galois_block_weight {N I : ℕ} (η : ℝ) (eval_sum_elim_eq_algebra_map_mul : Fin N → Fin I) (start : Fin N → ℕ)
    (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : Fin I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ ν ∈ Finset.univ.filter (fun ν => eval_sum_elim_eq_algebra_map_mul ν = b), distance_sq_extrapolation_bound η (fun j => (ψ ν τ j : ℝ)) (start ν) u

open Classical in
def galois_block_weight_integral_estimate : Prop :=
  ∀ w₀ : com_125.Field.Quantitative_1.FlatUltrafilterModel L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 10 →
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L), w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds → ∀ (sc : RationalUltrascale) (h : ℝ), GaloisScaleEstimate w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (N I : ℕ) (eval_sum_elim_eq_algebra_map_mul : Fin N → Fin I), (N : ℝ) ≤ x ^ a → (I : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun ν => eval_sum_elim_eq_algebra_map_mul ν = b).card : ℝ) ≤ x) →
    ∀ (start num : Fin N → ℕ) (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ ν τ j, ψ ν τ j ≤ num ν) → (∀ ν, (num ν : ℝ) ≤ x) →
      (∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0) →
      (∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ ν ν', ν ≠ ν' → eval_sum_elim_eq_algebra_map_mul ν = eval_sum_elim_eq_algebra_map_mul ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
        (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η) →
    ∀ D : ℝ, ∀ J : ∀ ν : Fin N, w.scaled_measure_family sc ((fun _ => q) ν) fun τ' =>
        RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 K (start ν) (ψ ν τ'))) h η,
      scaled_measure_bound w J (x ^ a) D (x ^ (-A)) →
      ∑ b, shifted_function_average (galois_prime_weight L) K₀ (Real.log x) (galois_block_weight L η eval_sum_elim_eq_algebra_map_mul start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, interval_log_integral (Real.log x) (galois_block_weight L η eval_sum_elim_eq_algebra_map_mul start ψ b) +
          ∑ b, (interval_log_integral (Real.log x) (galois_block_weight L η eval_sum_elim_eq_algebra_map_mul start ψ b) *
              paired_integrals_eq_diagonal (Real.log x) (galois_block_weight L η eval_sum_elim_eq_algebra_map_mul start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * interval_log_integral (Real.log x) (galois_block_weight L η eval_sum_elim_eq_algebra_map_mul start ψ b)) +
          C * ∑ ν, (num ν : ℝ) ^ 2 * Real.exp (-((start ν : ℝ) * η)) + I / Real.sqrt x

end h_arg_2264

end ExtendedRiemannHypothesis_1
