module
public import P.IntegralBasisReductionEquivariant_M16206
public import P.ExtrapolationLeUniformBound_M70239
public import P.MapReductionLeReductionMap_M74832
public import P.CastIntSelectionMatrix_M19475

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

theorem basis_reduction_equivariant (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* prime_field_alg_closure P) :
    (∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] [DecidableEq κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ),
      chart_linear_comp_eq_transition.integral_basis_reduction ω ι ((chart_linear_comp_eq_transition.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : chart_linear_comp_eq_transition.W.M.Sub κ)
      (S' : chart_linear_comp_eq_transition.W.M.Sub κ'), chart_linear_comp_eq_transition.integral_basis_reduction ω ι (S.sum_index_submodule S') = (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S).sum_index_submodule (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : chart_linear_comp_eq_transition.W.M.Sub κ), (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S).map (t.map ι) ≤ chart_linear_comp_eq_transition.integral_basis_reduction ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, chart_linear_comp_eq_transition.integral_basis_reduction ω ι (chart_linear_comp_eq_transition.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact chart_linear_comp_eq_transition.integral_basis_reduction_equivariant ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact chart_linear_comp_eq_transition.integral_basis_reduction_sum ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact chart_linear_comp_eq_transition.map_reduction_le_reduction_map ω ι hb t S
  · intro U
    exact chart_linear_comp_eq_transition.reduce_ext_unit ω ι U

end NumberFieldScalarExtension

end com_125.Field
