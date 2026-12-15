module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

theorem weierstrass_field_reduction : weierstrass_ramification_condition := by
  classical
  intro is_unit_of_matrix_base_change h_loc_2456 F _ _ W p T hp hT hstab
  have : IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F (AlgebraicClosure F)
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T) =
        torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T := by
    intro σ
    have h_loc_11950 : addOrderOf (galois_action_on_points W σ T) = p := by
      rw [addOrderOf_injective _ (Affine.Point.map_injective _) T, hT]
    exact (is_unit_of_matrix_base_change F _ _ W σ.toAlgHom p T).symm.trans (h_loc_2456 _ _ p _ _ hp hT h_loc_11950 (hstab σ))
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)

end Corollaries_1
