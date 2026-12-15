import P.EventFunctionalMono_M43777
import P.PairedFrameCondition_M19073
import P.ExistsBoundedCounterexampleCondition_M60024

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition

abbrev augmented_index_sum := characteristic_locus → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def exists_computable_theta_level (Z : σ → augmented_index_sum) : Measure (σ → ℤ) := IntegralFieldRealization.map fun ω α => Z α ω
def CharZeroCoordinateData (Z : σ → augmented_index_sum) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ valuation_bound_weighted_family (exists_computable_theta_level Z) (Measure.pi fun α => exists_threshold_for_log_bound (z α)) ≤ π
def Sized_1 (X : augmented_index_sum) (x π : ℝ) : Prop := Loc X ∧ valuation_bound_weighted_family (IntegralFieldRealization.map X) (exists_threshold_for_log_bound x) ≤ π
def uniform_polynomial_criterion (Z Z' : σ → augmented_index_sum) (π : ℝ) : Prop := thi_100 (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def BasedComparisonFamily (Z : σ → augmented_index_sum) (Q : σ → ℕ) (π : ℝ) : Prop :=
  valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => integer_measure (Q α : ℤ)) ≤ π
def permute_configuration (g : configuration_permutation_subgroup) (Z : σ → augmented_index_sum) : σ → augmented_index_sum := fun α => prime_power_lift_condition_reindex g (Z α)
def update_index_pair [DecidableEq σ] (Z : σ → augmented_index_sum) (α γ : σ) (β χ : ℤ) : σ → augmented_index_sum :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def DisjointConjugateSupports (V : τ → augmented_index_sum) (w : τ → ℝ) (I' : Finset prime_measure_index) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set prime_measure_index)) ∧ exists_computable_theta_level V = Measure.pi fun β => exists_threshold_for_log_bound (w β)
def real_measure_error (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def modular_observable_condition [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → augmented_index_sum) (E : σ → characteristic_locus → ZMod q) (p : ℝ) : Prop :=
  siegel_uniformization_1 (fun ω α => E α ω) ∧ thi_100 (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end w_arith.E
