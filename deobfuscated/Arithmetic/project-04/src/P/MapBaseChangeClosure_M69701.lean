module
public import P.IsScalarMatrix_M39924
public import P.MapAffinePointsSome_M50243

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem map_base_change_closure {F : Type} [Field F]
    (F' : IntermediateField F (AlgebraicClosure F)) (W : WeierstrassCurve F)
    (φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F') :
    (W.baseChange (AlgebraicClosure F)).map (φ : AlgebraicClosure F →+* AlgebraicClosure F') =
      (W.baseChange F').baseChange (AlgebraicClosure F') := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [IsScalarTower.algebraMap_apply F F' (AlgebraicClosure F) x]
  exact φ.commutes _

theorem torsion_point_field_descent {B : ℕ → ℕ} (hB : elliptic_bound_condition B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : weierstrass_curve_condition_1 W)
    (F' : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F F'] (T : weierstrass_representation_space W)
    (hT : ∀ σ ∈ F'.fixingSubgroup, galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) {m : ℕ}
    (hm : finrank ℚ F * finrank F F' ≤ m) : addOrderOf T ≤ B m := by
  let : NumberField F' := NumberField.of_module_finite F F'
  have : IsAlgClosure F' (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F' :=
    IsAlgClosure.equiv F' (AlgebraicClosure F) (AlgebraicClosure F')
  let W' : WeierstrassCurve F' := W.baseChange F'
  let P : weierstrass_representation_space W →+ weierstrass_representation_space W' :=
    map_affine_points_1 (φ : AlgebraicClosure F →+* AlgebraicClosure F') (map_base_change_closure F' W φ)
  have h_loc_21985 : W'.Δ ≠ 0 := by
    simp only [W', WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hW' : weierstrass_curve_condition_1 W' := by
    change weierstrass_curve_condition_1 (W.map (algebraMap F F'))
    intro τ L hL α hα
    rw [WeierstrassCurve.map_map] at hL
    exact hW (τ.comp (algebraMap F F')) L hL α hα
  have exists_weighted_homogeneous_monic_relation : finrank ℚ F' ≤ m := by
    rwa [Module.finrank_mul_finrank ℚ F F'] at hm
  have hact : ∀ τ, galois_action_on_points W' τ (P T) ∈ AddSubgroup.zmultiples (P T) := by
    intro τ
    let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      (φ.trans (τ.trans φ.symm)).restrictScalars F
    have hσ : σ ∈ F'.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change φ.symm (τ (φ (algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩))) =
        algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩
      rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    have hcomm : ∀ Q, galois_action_on_points W' τ (P Q) = P (galois_action_on_points W σ Q) := by
      rintro (_ | ⟨x, y, h⟩)
      · change galois_action_on_points W' τ (P 0) = P (galois_action_on_points W σ 0)
        simp only [map_zero]
      · obtain ⟨h₁, e₁⟩ := map_affine_points_some_1 (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (map_base_change_closure F' W φ) h
        simp only [P, galois_action_on_points, WeierstrassCurve.Affine.Point.map_some, e₁]
        generalize_proofs _ _ _ _ _ h₂
        obtain ⟨_, e₂⟩ := map_affine_points_some_1 (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (map_base_change_closure F' W φ) h₂
        rw [e₂, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨(φ.apply_symm_apply _).symm, (φ.apply_symm_apply _).symm⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hT σ hσ)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [hcomm, ← hk, map_zsmul]⟩
  have hP := hB F' W' (P T) m h_loc_21985 hW' exists_weighted_homogeneous_monic_relation hact
  rwa [addOrderOf_injective P (map_affine_points_injective _ _) T] at hP

end Corollaries_1.SubspaceDegree
