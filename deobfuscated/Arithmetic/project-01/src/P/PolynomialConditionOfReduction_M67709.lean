import P.EquivariantRadialContraction_M02876
import P.LieWordBoundOfInjectiveSumElim_M02171

open SmoothHypersurfaces_1.EffectiveForm_1
namespace ProjectiveVarieties_1.W

theorem polynomial_condition_of_reduction : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → exists_bounded_annihilator_of_affine_eval := fun _ e =>
  ⟨fun σ => (σ * σ + 1) ^ σ, ((e _ _).2 ((e _ _).2 ((e _ _).2 Computable.id Computable.id).2.1 (Computable.const 1)).1 Computable.id).2.2.1,
    fun σ c h _ _ _ _ _ _ G x t => singleton_height_bound_iff.prime_specialization_of_uniformizer σ ((Fintype.card_fin c).trans_le h) G x t⟩
end ProjectiveVarieties_1.W
