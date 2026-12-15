module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open WeierstrassCurve

theorem weierstrass_model_criterion_1 : modular_reduction_condition := by
  classical
  intro is_unit_of_matrix_base_change C hC F _ _ W p T ρ hΔ hp hp3 hT hρ σ
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have h_loc_21985 : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have h_loc_12721 : torsion_point_invariant (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [is_unit_of_matrix_base_change F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (jInv_1 W) := by
    rw [baseChange, map_c₄, map_Δ, jInv_1, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ h_loc_21985 hp hp3 hT'
  rwa [hj, h_loc_12721] at this

end Corollaries_1.WeierstrassArithmetic_3
