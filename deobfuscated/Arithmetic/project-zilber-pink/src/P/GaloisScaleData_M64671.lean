module
public import P.PeriodUniformization_M74610
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.FiniteResidueFamilyBound_M07498

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def galois_weight_sum {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (scaled_pair_sum : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) (t : ℝ) : ℝ :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, weight_family_integral n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, weight_family_integral n (b (some γ, τ'))

open Classical in
structure GaloisScaleData (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (n : ℕ) (T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (scaled_pair_sum : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L)
    (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k) : Prop where
  hT : 100 ≤ T
  hn : ∀ P ∈ ω.S, n * Real.log P ≤ T
  hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T
  hb : ∀ i, nonnegative_function_family_bound n (b i)
  hundred_le_matrix_index : 100 ≤ pair_indexed_matrix
  weight_le : ∀ i m μ, (b i m μ : ℝ) ≤ pair_indexed_matrix
  he₁ : e₁ ≤ pair_indexed_matrix
  quadratic_scale_le_radius : pair_indexed_matrix ^ 2 * T ^ 2 + 1 ≤ R
  hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469
  prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ)
  hint : ∀ m μ, b (some (.inr j), scaled_pair_sum) m μ ≤ b (none, scaled_pair_sum) m μ ∧
    b (none, scaled_pair_sum) (m + 1) μ ≤ b (some (.inr j), scaled_pair_sum) m μ
  hk : 3 ≤ k
  weight_difference_bound : ∀ m μ, (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≠ 0 → μ ≤ pair_indexed_matrix ∧
    2 * μ / k ≤ (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ∧
    (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≤ μ
  heq : ∀ τ', τ' ≠ scaled_pair_sum → b (none, τ') = b (some (.inr j), τ')
  hV : ∀ α, Loc (V α)
  hω : w.GeneratedFunctionAlgebra ω
  extension_size_le : w.extension_set_of_finset ≤ T
  exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_approximation_1 P n τ E V
  hτ : 0 ≤ τ
  tau_le : τ ≤ h_arg_6757
  galois_error_le_half : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * h_arg_6757 ≤ 1 / 2
  hc : Function.Injective cN
  hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  exh_100 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2
  residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective fun v => (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)
  hD : ∀ v, w.height_1 (D.z v) ≤ B
  outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
    w.prime_power_approximation_1 P n τ E V →
    dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
      (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end com_125.Field.Quantitative_1
