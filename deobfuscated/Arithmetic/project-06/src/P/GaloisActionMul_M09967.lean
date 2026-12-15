module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F}

open Classical in
private theorem galois_action_one (T : weierstrass_representation_space W) : galois_action_on_points W 1 T = T := by
  cases T <;> rfl

open Classical in
private theorem galois_action_mul_2 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : weierstrass_representation_space W) : galois_action_on_points W (σ * τ) T = galois_action_on_points W σ (galois_action_on_points W τ T) := by
  cases T <;> rfl

open Classical in
private theorem galois_action_mem_range {p : ℕ} {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    (he : torsion_basis_condition_1 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : galois_action_on_points W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have wed_100 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, wed_100, map_zero, map_zero]

theorem dedekind_curve_hypothesis_holds : dedekind_curve_hypothesis_2 := by
  classical
  intro F _ _ W p _ e he
  choose a ha using galois_action_mem_range he
  have hmul (σ τ) (v) : a (σ * τ) v = a σ (a τ v) :=
    he.1 (by rw [ha, galois_action_mul_2, ← ha τ, ← ha σ])
  have bounded_field_representation_one (v) : a 1 v = v := he.1 (by rw [ha, galois_action_one])
  have log_height_add_le_of_finrank_le (σ) (v w) : a σ (v + w) = a σ v + a σ w :=
    he.1 (by rw [map_add, ha, ha, ha, map_add, map_add])
  let l σ : (Fin 2 → ZMod p) →ₗ[ZMod p] Fin 2 → ZMod p :=
    (AddMonoidHom.mk' (a σ) (log_height_add_le_of_finrank_le σ)).toZModLinearMap p
  let m : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun σ := LinearMap.toMatrix' (l σ)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext bounded_field_representation_one)
      map_mul' σ τ := by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (hmul σ τ)) }
  refine ⟨m.toHomUnits, fun σ v => ?_⟩
  change _ = e ((LinearMap.toMatrix' (l σ)).mulVec v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (ha σ v).symm

end Corollaries_1
