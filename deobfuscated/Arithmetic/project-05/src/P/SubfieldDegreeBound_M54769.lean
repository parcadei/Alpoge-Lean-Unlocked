module
public import P.AevalSumElimConstants_M84244

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.AmpleCotangent_1

theorem subfield_degree_bound : intermediate_degree_of_valuation_and_extension := by
  intro hC _ S hΛ K _ _ o ζ hgen ι ρ₁ _ h_loc_20176 L _ _ x y b hxy hxb hyb c hc
  let Ω := AlgebraicClosure L
  let h_loc_12919 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_loc_12919.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_loc_12919.commutes c).symm
  have hm : ∀ (u : Fin (S.r + 1) → L) (p : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun m => algebraMap L Ω (u m)) p = algebraMap L Ω (aeval u p) := fun u p =>
    intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.k L Ω) u p
  have hxy' : Tangent_1 ρ₁ (fun m => algebraMap L Ω (x m)) (fun m => algebraMap L Ω (y m)) := by
    refine ⟨fun h => hxy.1 (funext fun m => (algebraMap L Ω).injective (by simpa using congrFun h m)),
      fun i => ⟨by rw [hm, (hxy.2 i).1, map_zero], ?_⟩⟩
    simp only [hm, ← map_mul, ← map_sum, (hxy.2 i).2, map_zero]
  have key := intermediate_degree_of_valuation_and_extension.homogeneous_presentation_bound S hC hgen h_loc_20176 (hΛ b) c hc hxy'
    (by simp [hxb]) (by simp [hyb])
  apply (algebraMap L Ω).injective
  rw [map_zero, ← key, map_sum]
  simp only [map_mul, hm]

end Corollaries_1.LogCotangent_1
