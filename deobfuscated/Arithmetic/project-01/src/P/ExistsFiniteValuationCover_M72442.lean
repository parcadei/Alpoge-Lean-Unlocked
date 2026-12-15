import P.SquareCornerBounds_M87876
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.UniformBoundOfProjectiveGenerators_M81094

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace.FiniteGroupOrbits

theorem exists_finite_valuation_cover_2 : root_coordinate_subspace.ultrafilter_weight_splitting_principle := by
  intro Ω R _ _ _ _
  refine ⟨fun A q hY h => exists_finite_valuation_cover A q hY h, fun ι _ y f h => ?_⟩
  obtain ⟨T, hT⟩ := finite_monomial_family_bound (Ω := Ω) y f fun hf O hO hlt => by
    have pos : (⊥ : O.ValueGroup) < O.valuation f :=
      lt_of_le_of_lt bot_le (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf))
    exact absurd (h O hO) (not_le.2 ((Finset.sup_lt_iff pos).2 fun i _ => hlt i))
  exact ⟨T, fun O => hT O _ _ (UniformBounds_1.one_le_height _ O) (fun c m => UniformBounds_1.log_height_le_of_comparison (fun c : T => algebraMap Ω R c) O ⟨c, m⟩)
    (UniformBounds_1.valuation_le_sup_1 O y)⟩

end root_coordinate_subspace.FiniteGroupOrbits
