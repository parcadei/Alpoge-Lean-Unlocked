import P.AffineRelationSystem_M66254

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)
open w_arith.E.RationalUltrascale (weighted_monomial_index is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

class exponent_vector_bound (σ : Type) where
  int : σ → Bool

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : exponent_vector_bound (NormalizedWeightCoordinates dep) := ⟨Prod.snd⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
