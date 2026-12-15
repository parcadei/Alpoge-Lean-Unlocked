module
public import P.WeierstrassUniformizationPoint_M37826

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K}

theorem map_affine_point_add (P Q : W.toAffine.Point) :
    map_affine_weierstrass_point f (P + Q) = map_affine_weierstrass_point f P + map_affine_weierstrass_point f Q := by
  rcases P, Q with ⟨_ | ⟨x₁, y₁, h₁⟩, _ | ⟨x₂, y₂, h₂⟩⟩
  any_goals rfl
  have hneg : (W.map f).toAffine.negY (f x₂) (f y₂) = f (W.toAffine.negY x₂ y₂) :=
    map_negY f x₂ y₂
  simp only [map_affine_weierstrass_point]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.left hxy.right,
      Point.add_of_Y_eq (congr_arg f hxy.left) (by rw [hneg, hxy.right])]
  · have hxy' : ¬(f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := fun h ↦
      hxy ⟨f.injective h.1, f.injective (h.2.trans hneg)⟩
    rw [Point.add_some hxy, Point.add_some hxy']
    simp only [← map_addX, ← map_addY, ← map_slope]

omit [DecidableEq K] [DecidableEq K'] in
theorem injective_map_affine_point : Function.Injective (map_affine_weierstrass_point f (W := W)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals cases h
  · rfl
  · obtain ⟨hx, hy⟩ := Point.some.inj h
    simp only [Point.some.injEq]
    exact ⟨f.injective hx, f.injective hy⟩

noncomputable def map_affine_points_2 : W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun := map_affine_weierstrass_point f
  map_zero' := rfl
  map_add' := map_affine_point_add f

end Corollaries_1
