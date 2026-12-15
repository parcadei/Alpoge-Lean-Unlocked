module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def int_to_lex_product (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def local_component_lifting (S : ℝ) : ℝ := S⁻¹ ^ 20

def UltrafilterScale (ω : indexed_polynomial_family_parameter_condition) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def prime_power_residue_condition_1 {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → characteristic_locus → ZMod m) (V : σ → characteristic_locus → ℤ) : Prop :=
  siegel_uniformization_1 (fun o α => E α o) ∧ ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set m (V α) o) ≤ τ

def SublatticeShiftAndTailConditions (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → ℤ) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, nonnegative_function_family_bound n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 (local_component_lifting S) E V

def EncodingSizeBounds (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

def homogeneous_mem_span_of_degree_gt (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (a α) (E α)

def prime_weight_estimate (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → ℤ) (R B e : ℝ) : Prop :=
  ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 (local_component_lifting S) E V →
        dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ f P

def prime_weight_estimate_1 (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → ℤ) (B e : ℝ) : Prop :=
  w.prime_weight_estimate ω S n a V (S ^ 3) B e

def BaseChangeCompatibility (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) :
    Prop :=
  ∀ X : (α : σ) → characteristic_locus → ZMod (q α), siegel_uniformization_1 (fun o α => X α o) → w.prime_weight_estimate_1 ω S n a (fun α => exists_uniform_adjoint_residual_bound (X α)) B e

end FlatUltrafilterModel
end Family

end com_125
