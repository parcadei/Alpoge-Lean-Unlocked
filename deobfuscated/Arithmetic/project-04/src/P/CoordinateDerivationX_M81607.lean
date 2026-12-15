module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

namespace w_arith.V.PolynomialFieldExtensions

open MvPolynomial

variable (k : ℕ)

def rational_function_field_over_rat : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (rational_function_field_over_rat k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (rational_function_field_over_rat k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (rational_function_field_over_rat k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def differential_basis_of_transcendence_basis : Module.Basis (Fin k) (rational_function_field_over_rat k) Ω[rational_function_field_over_rat k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def coordinate_derivation_basis :
    Module.Basis (Fin k) (rational_function_field_over_rat k) (Derivation ℚ (rational_function_field_over_rat k) (rational_function_field_over_rat k)) :=
  (differential_basis_of_transcendence_basis k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (rational_function_field_over_rat k))

theorem coordinate_derivation_x (i j : Fin k) :
    coordinate_derivation_basis k j (algebraMap (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, coordinate_derivation_basis k j y = (differential_basis_of_transcendence_basis k).dualBasis j (KaehlerDifferential.D ℚ (rational_function_field_over_rat k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (rational_function_field_over_rat k) (algebraMap (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) (X i)) =
      differential_basis_of_transcendence_basis k i := by
    rw [differential_basis_of_transcendence_basis, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end w_arith.V.PolynomialFieldExtensions
