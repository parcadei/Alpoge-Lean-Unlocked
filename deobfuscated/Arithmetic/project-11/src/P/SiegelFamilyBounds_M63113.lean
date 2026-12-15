import P.EventFunctionalMono_M43777
import P.PairedFrameCondition_M19073
import P.ExistsBoundedCounterexampleCondition_M60024
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition

abbrev residue_measure := characteristic_locus → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def integer_tuple_measure (Z : σ → residue_measure) : Measure (σ → ℤ) := IntegralFieldRealization.map fun ω α => Z α ω

def modular_profile_condition (Z : σ → residue_measure) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ valuation_bound_weighted_family (integer_tuple_measure Z) (Measure.pi fun α => exists_threshold_for_log_bound (z α)) ≤ π

def SiegelFamilyBounds (X : residue_measure) (x π : ℝ) : Prop := Loc X ∧ valuation_bound_weighted_family (IntegralFieldRealization.map X) (exists_threshold_for_log_bound x) ≤ π

def residue_family_comparison_1 (Z Z' : σ → residue_measure) (π : ℝ) : Prop :=
  thi_100 (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def residue_packing_condition (Z : σ → residue_measure) (Q : σ → ℕ) (π : ℝ) : Prop :=
  valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => integer_measure (Q α : ℤ)) ≤ π

def permute_configuration_1 (g : configuration_permutation_subgroup) (Z : σ → residue_measure) : σ → residue_measure := fun α => prime_power_lift_condition_reindex g (Z α)

def residue_pair_transform [DecidableEq σ] (Z : σ → residue_measure) (α γ : σ) (β χ : ℤ) : σ → residue_measure :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def weighted_residue_measure_family_condition (V : τ → residue_measure) (w : τ → ℝ) (I' : Finset prime_measure_index) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set prime_measure_index)) ∧ integer_tuple_measure V = Measure.pi fun β => exists_threshold_for_log_bound (w β)

def modular_event_bound [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → residue_measure) (E : σ → characteristic_locus → ZMod q) (p : ℝ) :
    Prop :=
  siegel_uniformization_1 (fun ω α => E α ω) ∧ thi_100 (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end ExplicitBounds_1
