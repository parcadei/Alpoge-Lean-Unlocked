module
public import P.FlatUltrafilterModel_M04735
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

def weighted_residue_function (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : characteristic_locus → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).exi_102 ((w.digits P).indicator_transform_at_six γ e)

def residue_approximation_condition_1 (ω : indexed_polynomial_family_parameter_condition) (f : ℝ → ℝ≥0) {q : ℕ} (X : characteristic_locus → ZMod q) (y : w.A.M.F) (δ τ ε : ℝ) : Prop :=
  ω.hol_101 ε fun P => ∀ e : characteristic_locus → ZMod (P : ℕ), modular_event_bound τ e (exists_uniform_adjoint_residual_bound X) → dist (w.A.map_105 P y) (w.weighted_residue_function P f e) ≤ δ

def period_derivation_condition (ω : indexed_polynomial_family_parameter_condition) (f : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (R B δ τ ε : ℝ) : Prop :=
  ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → ∃ y, IsRat w.d y R B ∧ w.residue_approximation_condition_1 ω f X y δ τ ε

end FlatUltrafilterModel

def weight_profile_condition (k : ℕ) (f : ℝ → ℝ≥0) : Prop := ∀ μ : ℝ, f μ = 0 ∨ (2 * μ / k ≤ (f μ : ℝ) ∧ (f μ : ℝ) ≤ μ)

def restrict_series_degree (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => if f μ = 0 then 0 else Real.toNNReal μ / k


def error_bound_transform (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

def galois_profile_base_change_bound : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L l : ℝ) (Y q : ℕ) [NeZero q],
    UltrafilterScale ω S G → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → ω.BoundedFiltration (l ^ c) (Real.exp L) →
    ω.complex_realization_condition Y (S ^ c)⁻¹ → 100 * L ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G → l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y →
    EncodingSizeBounds ω S 1 (fun _ : Unit => q) → Real.log q ≤ L →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) (fun _ => q) (l * L ^ c) (200 / S)

end com_125
