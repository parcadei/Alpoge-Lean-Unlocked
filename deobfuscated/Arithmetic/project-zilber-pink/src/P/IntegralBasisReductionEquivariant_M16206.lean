module
public import P.NumberFieldScalarExtension_M03944
public import P.DomainMul_M02695

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P)

theorem integral_basis_reduction_equivariant (g : configuration_permutation_subgroup prime_measure_index) (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    chart_linear_comp_eq_transition.integral_basis_reduction ω ι ((chart_linear_comp_eq_transition.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S) := by
  simp only [NumberFieldScalarExtension.integral_basis_reduction]
  rw [chart_linear_comp_eq_transition.eqv_mul_vec, A.specialize_action, ((A.res P).act.hom g).map_polynomial_action]

end NumberFieldScalarExtension

end com_125.Field
