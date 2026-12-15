import P.ResidueMetricCompatibility_M43251

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

def prime_field_constant (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def projective_interpolant {A : MaskedCoefficientBounds} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z)
    (s : A.Pol_101) (Q : ℕ) : A.M.F :=
  C.E.exi_113 ((s : A.F), (Q : A.F))

structure MaskedPairFiniteness (A : MaskedCoefficientBounds) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.type_a_weight_parity_condition (projective_interpolant C s Q) ∧ weighted_atlas_transform.is_bounded_integral_filtration (projective_interpolant C s Q) (k * R)
  local_exponent_sum_sub_correction : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.Pol_101) (y : A.M.F),
      A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.Pol_101) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.prime_local_weight_1 q ((A.exi_101 q).exists_fixed_tripotent_of_idempotent y) (projective_interpolant C s (q ^ m)) ≤ ∑ v, A.prime_local_weight_1 q ((A.exi_101 q).exists_fixed_tripotent_of_idempotent y) (z v) +
      m * Real.log (q : ℕ) * (isi_100 (projective_interpolant C s (q ^ m)).exists_maximal_ideal_of_valuation *
          (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 (projective_interpolant C s (q ^ m)).exists_maximal_ideal_of_valuation)) +
      (k + 1) * prime_measure_bound c k R H + (k * R : ℝ) ^ 2 * prime_field_constant A.F
  red : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z), ∃ (f : A.IntegralFieldRealization → ℝ) (g : Nat.Primes → ℝ), A.rooted_direction_relation f g ∧
    prime_weight_threshold_condition g (2 * (k * R) * (∑ v, A.D (z v) + prime_counting_scale c k R H)) ∧
        ∀ (P : A.IntegralFieldRealization) (s : A.Pol_101) (Q : ℕ) (σ : witt_vector_ring P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : witt_vector_ring P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : witt_vector_ring P.1))) →
      dist (A.map_105 P (projective_interpolant C s Q))
        (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v)) (witt_to_projective_point σ)) ^ 2 ≤
                 4 * (k * R) * f P

def exists_local_models_with_masked_pair_finiteness : Prop := ∀ (A₀ : DenseRationalPlaceSystem) (d₀ : SubspaceDegree A₀) (F : Type) [Field F] [NumberField F],
    dense_rational_place_system_condition A₀ →
  ∃ (B : PrimeLocalModels A₀ F) (dg : LocalModelDegree d₀ B), MaskedPairFiniteness ⟨F, A₀, d₀, B, dg⟩ 2000

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
