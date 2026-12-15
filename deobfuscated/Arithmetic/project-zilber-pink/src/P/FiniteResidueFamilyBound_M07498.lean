module

public import P.PeriodUniformization_M53389
public import P.ProjectiveWeightedValue_M69870
public import P.GaloisRowUpdate_M42384
import P.SupportedFamilyUniformEstimate_M57054
import P.SiegelUniformizationRowAdd_M28541
import P.CastIntMatrixApply_M99552

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix lo hi h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.A.M k)

def residue_count_bound (pair_indexed_matrix T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  residue_error_bound pair_indexed_matrix T τ card k + 100 * k ^ 2 * (e₁ + 3) * pair_indexed_matrix * T + 10 * pair_indexed_matrix ^ 2 * T + 1

def ceil_sq_mul_sq (pair_indexed_matrix T : ℝ) : ℕ := ⌈pair_indexed_matrix ^ 2 * T ^ 2⌉₊

theorem finite_residue_family_bound_1 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (he₁ : e₁ ≤ pair_indexed_matrix)
    (quadratic_scale_le_radius : pair_indexed_matrix ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469)
    (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) (hV : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (hτ : 0 ≤ τ) (tau_le : τ ≤ h_arg_6757) (galois_error_le_half : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_arg_6757 ≤ 1 / 2)
    (hc : Function.Injective c) (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = gal_200 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ family_scale n b ∧ √(family_scale n b) ≤ pair_indexed_matrix * T ∧ (∀ v, isi_100 (D.z v) ≤ √(family_scale n b) + e₁) ∧
    (k : ℝ) ^ 2 * family_scale n b - 2 * k * profile_comparison_1 n (b none) (b (some (.inr j))) -
        residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤ isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ∧
    ∀ matrix_reindex_condition : FilteredNilpotentGenerators, isi_100 (matrix_reindex_condition.top w.A.toNormalizedMeasureAction) ^ 2 ≤ 3 * T → ∀ v,
      -(sum_weight_family_integrals n (fun b' : σ₁ => b (some (.inr b'))) + (weight_family_integral n (b none) +
        sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        matrix_family_bilinear_form (D.z v) (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := by
  have h1 := ResidueClassTopology.continuous_weight_family_bound w j b V c D hT hn hcard hb hundred_le_matrix_index weight_le he₁ quadratic_scale_le_radius hsupp prime_lower_bound hint hk weight_difference_bound hlo hlh hhi hV exists_residue_coordinates hτ tau_le galois_error_le_half hc exh_100 residue_injective_outside_exception hg hR hfin hD outside_exceptional_primes hε hΛ
  exact ⟨h1.1, h1.2.1, h1.2.2, ResidueClassTopology.prime_weight_family_bound_1 w j b V c D hT hn hcard hb hundred_le_matrix_index weight_le he₁ quadratic_scale_le_radius hsupp prime_lower_bound hint hk weight_difference_bound hlo hlh hhi hV exists_residue_coordinates hτ tau_le galois_error_le_half hc exh_100 residue_injective_outside_exception hg hR hfin hD outside_exceptional_primes hε hΛ,
    ResidueClassTopology.modular_weight_family_bound w j b V c D hT hn hcard hb hundred_le_matrix_index weight_le he₁ quadratic_scale_le_radius hsupp prime_lower_bound hint hk weight_difference_bound hlo hlh hhi hV exists_residue_coordinates hτ tau_le galois_error_le_half hc exh_100 residue_injective_outside_exception hg hR hfin hD outside_exceptional_primes hε hΛ⟩

end com_125
