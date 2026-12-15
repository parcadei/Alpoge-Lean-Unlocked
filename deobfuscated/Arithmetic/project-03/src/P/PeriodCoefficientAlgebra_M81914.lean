module
public import P.PeriodDerivationEqZero_M19136
public import P.TorusApproximationOfLinearMaps_M92482
public import P.ExistsDerivationLocalization_M69065
public import P.PolynomialQuotient_M21537
public import P.ExistsChartForParameterFiber_M65254

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

abbrev period_scalar_algebra (g : ℕ) : Type := polynomial_quotient (matrix_index_family_3 g)

instance : Algebra ℂ (period_scalar_algebra g) := polynomial_quotient.polynomial_quotient_algebra ℂ (matrix_index_family_3 g)

instance : IsScalarTower ℂ (matrix_index_family_3 g) (period_scalar_algebra g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (period_scalar_algebra g) := charZero_of_injective_algebraMap (algebraMap ℂ (period_scalar_algebra g)).injective

def period_algebra_map (g : ℕ) : polynomial_index_space_1 g →ₐ[ℂ] period_scalar_algebra g :=
  (IsScalarTower.toAlgHom ℂ (matrix_index_family_3 g) (period_scalar_algebra g)).comp (polynomial_algebra_map g)

theorem period_algebra_map_injective : Function.Injective (period_algebra_map g) :=
  (IsFractionRing.injective (matrix_index_family_3 g) (period_scalar_algebra g)).comp polynomial_algebra_map_injective_1

def period_fraction_map (g : ℕ) : FractionRing (polynomial_index_space_1 g) →+* period_scalar_algebra g :=
  IsFractionRing.lift (g := (period_algebra_map g).toRingHom) period_algebra_map_injective

def period_scalar_of_rank_data_1 (M : ℕ) (c : Der_100 g M) : period_scalar_algebra g :=
  algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (theta_period_value M c)

theorem characteristic_ideal_ne_zero (M : ℕ) (c : Der_100 g M) : period_scalar_of_rank_data_1 M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (theta_period_ne_zero M c)

def period_coord_derivation (j : Fin g) : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g) :=
  (exists_derivation_localization_1 (nonZeroDivisors (matrix_index_family_3 g)) (matrix_family_coordinate_derivation j)).choose

@[simp]
theorem period_derivation_base_scalar (j : Fin g) (F : matrix_index_family_3 g) :
    period_coord_derivation j (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F) =
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (matrix_family_coordinate_derivation j F) :=
  (exists_derivation_localization_1 (nonZeroDivisors (matrix_index_family_3 g)) (matrix_family_coordinate_derivation j)).choose_spec F

def period_generator (M : ℕ) (e : Der_100 g M) (j : Fin g) : period_scalar_algebra g :=
  period_algebra_map g (distinguished_polynomial_index g * polynomial_index_of_multiset {j} M e)

def period_scalar_1 (g c : ℕ) : period_scalar_algebra g := c * period_algebra_map g (distinguished_polynomial_index g ^ 2)

structure PeriodCoefficientAlgebra (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (period_scalar_algebra g)] where
  injective : Function.Injective (algebraMap B (period_scalar_algebra g))
  mem_range : ∀ b : B, algebraMap B (period_scalar_algebra g) b ∈ (period_fraction_map g).range
  is_unit_two_of_odd_char : IsUnit (2 : B)
  root : B
  polynomial_parameter_eq : algebraMap B (period_scalar_algebra g) root = algebraMap ℂ (period_scalar_algebra g) (residue_character_component M)
  null : Der_100 g M → B
  local_polynomial_eq : ∀ a, algebraMap B (period_scalar_algebra g) (null a) = period_algebra_map g (theta_constant M a)
  minor : (Fin g → Der_100 g M) → B
  matrix_strict_bound : ∀ E, algebraMap B (period_scalar_algebra g) (minor E) = c * period_algebra_map g (rank_index_polynomial M E)
  ideal_matrix_eq : Ideal.span (Set.range minor) = ⊤
  polynomial_data_eq_1 : ∀ s, Ideal.span (null '' {a | rank_data_compatible a s}) = ⊤

end w_arith.AbelianHeights_1
