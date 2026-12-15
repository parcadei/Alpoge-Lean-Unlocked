module
public import P.PointsGaloisRelated_M48646

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open scoped Classical

namespace galois_related_points_add

variable {W : WeierstrassCurve Algebraic_1} {σ : Algebraic_1 ≃ₐ[ℚ] Algebraic_1}

theorem neg_y_map (hW : W.map (σ : Algebraic_1 →+* Algebraic_1) = W) (x y : Algebraic_1) :
    W.toAffine.negY (σ x) (σ y) = σ (W.toAffine.negY x y) := by
  have h := WeierstrassCurve.Affine.map_negY (W' := W.toAffine) (σ : Algebraic_1 →+* Algebraic_1) x y
  rw [show W.toAffine.map (σ : Algebraic_1 →+* Algebraic_1) = W.toAffine from hW] at h
  exact h

theorem slope_map (hW : W.map (σ : Algebraic_1 →+* Algebraic_1) = W) (x₁ x₂ y₁ y₂ : Algebraic_1) :
    W.toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h := WeierstrassCurve.Affine.map_slope (W := W.toAffine) (σ : Algebraic_1 →+* Algebraic_1) x₁ x₂ y₁ y₂
  rw [show W.toAffine.map (σ : Algebraic_1 →+* Algebraic_1) = W.toAffine from hW] at h
  exact h

theorem add_x_map (hW : W.map (σ : Algebraic_1 →+* Algebraic_1) = W) (x₁ x₂ ℓ : Algebraic_1) :
    W.toAffine.addX (σ x₁) (σ x₂) (σ ℓ) = σ (W.toAffine.addX x₁ x₂ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addX (W' := W.toAffine) (σ : Algebraic_1 →+* Algebraic_1) x₁ x₂ ℓ
  rw [show W.toAffine.map (σ : Algebraic_1 →+* Algebraic_1) = W.toAffine from hW] at h
  exact h

theorem add_y_map (hW : W.map (σ : Algebraic_1 →+* Algebraic_1) = W) (x₁ x₂ y₁ ℓ : Algebraic_1) :
    W.toAffine.addY (σ x₁) (σ x₂) (σ y₁) (σ ℓ) = σ (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addY (W' := W.toAffine) (σ : Algebraic_1 →+* Algebraic_1) x₁ y₁ x₂ ℓ
  rw [show W.toAffine.map (σ : Algebraic_1 →+* Algebraic_1) = W.toAffine from hW] at h
  exact h

end galois_related_points_add

open galois_related_points_add WeierstrassCurve.Affine in
theorem weierstrass_discriminant_condition_6 : galois_related_points_add := by
  intro W σ hW P Q P' Q' hP hQ
  rcases hP with ⟨rfl, rfl⟩ | ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  · simpa only [zero_add] using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨x₂, y₂, h₂, h₂', rfl, rfl⟩
  · simp only [add_zero]
    exact Or.inr ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · refine Or.inl ⟨Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (by rw [hxy.1]) ?_⟩
    rw [hxy.2, neg_y_map hW]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = W.toAffine.negY (σ x₂) (σ y₂)) := by
      rintro ⟨hx, hy⟩
      rw [neg_y_map hW] at hy
      exact hxy ⟨σ.injective hx, σ.injective hy⟩
    have hN : W.toAffine.Nonsingular (σ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
        (σ (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
      rw [← add_x_map hW, ← add_y_map hW, ← slope_map hW]
      exact nonsingular_add h₁' h₂' hxy'
    refine Or.inr ⟨_, _, _, hN, Point.add_some hxy, ?_⟩
    rw [Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [slope_map hW, add_x_map hW, add_y_map hW]
    exact ⟨rfl, rfl⟩

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
