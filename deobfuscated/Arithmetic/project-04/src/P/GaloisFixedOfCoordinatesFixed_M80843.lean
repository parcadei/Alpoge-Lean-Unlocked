module
public import P.GaloisActionMemRange_M20275

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

private noncomputable def point_x_coord {F : Type} [Field F] {W : WeierstrassCurve F} :
    weierstrass_representation_space W → AlgebraicClosure F
  | .zero => 0
  | .some x _ _ => x

private noncomputable def point_y {F : Type} [Field F] {W : WeierstrassCurve F} :
    weierstrass_representation_space W → AlgebraicClosure F
  | .zero => 0
  | .some _ y _ => y

private theorem galois_fixed_of_coordinates_fixed {F : Type} [Field F] {W : WeierstrassCurve F}
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W)
    (hx : σ (point_x_coord P) = point_x_coord P) (hy : σ (point_y P) = point_y P) : galois_action_on_points W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [point_x_coord, point_y] at hx hy
    simp only [galois_action_on_points, WeierstrassCurve.Affine.Point.map_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem exists_finite_torsion_fixing_field {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W} (he : torsion_basis_condition_1 W p e) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      E.fixingSubgroup ≤ (torsion_galois_representation_2 he).ker := by
  set S : Set (AlgebraicClosure F) :=
    Set.range (fun v => point_x_coord (e v)) ∪ Set.range (fun v => point_y (e v))
  have hS : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  intro σ hσ
  have hfix : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (IntermediateField.subset_adjoin F S hx)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, galois_action_on_points W σ (e v) = e v := fun v =>
    galois_fixed_of_coordinates_fixed σ (e v) (hfix _ (Or.inl ⟨v, rfl⟩)) (hfix _ (Or.inr ⟨v, rfl⟩))
  have h1 : torsion_galois_representation_2 he σ = 1 := torsion_galois_representation_eq_of_action he fun v => by simpa using exists_ad_nilpotent_eigenvector_of_row_pairings v
  exact h1

end Corollaries_1.SubspaceDegree
