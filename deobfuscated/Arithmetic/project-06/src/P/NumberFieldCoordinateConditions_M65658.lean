import P.PrimeNormCondition_M71003
import P.MeasureBoundCondition_M98351
import P.AlgebraicIndependentOfAdjoinEqTop_M33949

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

abbrev threshold_vanishing_and_translation (A : MaskedCoefficientBounds) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.exi_101 ℓ).T.toint_102.Sub Unit

instance (A : MaskedCoefficientBounds) : IsModularLattice (threshold_vanishing_and_translation A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : MaskedCoefficientBounds}

def transfer_coordinates (S : A.M.Sub Unit) : threshold_vanishing_and_translation A := (S, fun ℓ => A.B.disjoint_average_norm_dist_bounds ℓ S)

namespace threshold_vanishing_and_translation

def index (a : threshold_vanishing_and_translation A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ a.1) (a.2 ℓ)

structure Num_100 (a : threshold_vanishing_and_translation A) : Prop where
  word : A.GeneratedSublattice a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.disjoint_average_norm_dist_bounds ℓ a.1
  fin : is_admissible_prime_weight (index a)

end threshold_vanishing_and_translation

def indexed_subobject_measure (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : threshold_vanishing_and_translation A :=
  arithmetic_coordinate_condition.conv r (fun j => transfer_coordinates (Y j)) (fun j => transfer_coordinates (Z j)) i

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
