module
public import P.InvariantPairApproximation_M30483
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def UltrafilterScale (ω : indexed_polynomial_family_parameter_condition) (S G : ℝ) : Prop := com_125.UltrafilterScale ω S G ∧ w.GeneratedFunctionAlgebra ω ∧ w.extension_set_of_finset ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def EncodingSizeBounds (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def prime_power_residue_condition_1 (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (V : σ → characteristic_locus → 𝓞 L) : Prop :=
  siegel_uniformization_1 (fun o α => E α o) ∧ ∀ α, thi_100 (fun o => E α o ≠ w.pow_100 P n (V α o)) ≤ τ

def SublatticeShiftAndTailConditions (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, nonnegative_function_family_bound n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V

def prime_weight_estimate (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V →
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ f P

def prime_weight_estimate_1 (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.prime_weight_estimate ω S n a V (S ^ 3) B e

def BaseChangeCompatibility (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → characteristic_locus → mem_of_coordinate_extension w.D (q α), siegel_uniformization_1 (fun o α => X α o) →
    w.prime_weight_estimate_1 ω S n a (fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o)) B e

end Family

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
