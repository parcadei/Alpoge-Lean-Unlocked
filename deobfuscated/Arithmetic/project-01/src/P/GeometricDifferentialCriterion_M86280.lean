module
public import P.PeriodPointOpenSetCondition_M48316

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry

namespace AbelianVariety_1

variable {F : Type} [Field F]

private def scaled_matrix_linear_map (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (N.mulVecLin ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))

private theorem uniformization_matrix_compatibility (hD : period_point_open_set_condition) (A : AbelianVariety_1 F)
    (σ : F →+* ℂ) {U₀ : A.toOver.left.Opens} (t : Fin A.dim → Γ(A.toOver.left, U₀))
    (u : (Fin A.dim → ℂ) →+ A.poi_100 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ)
    (hM : 0 < M) (hu : AbelianExponentialMap t u) (hN : N.det ≠ 0) (f : A.coordinate_field_of_two_families)
    (V₀ : Set (Fin A.dim → ℂ)) (h_ne_zero_1096 : IsOpen V₀) (eva_108 : V₀.Nonempty) :
    ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      DifferentiableOn ℂ h V ∧ A.is_coordinate_pullback (A.matrix_period_point u N M) f h V := by
  obtain ⟨W, hxW, s, hs⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  set L := scaled_matrix_linear_map A.dim N M
  refine ⟨fun z ↦ sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W s,
    V₀ ∩ {z | ⊤ ≤ (Additive.toMul (A.matrix_period_point u N M z)).left ⁻¹ᵁ W}, Set.inter_subset_left,
    h_ne_zero_1096.inter ((hu.analytic_ball_subalgebra W s).1.preimage L.continuous), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, h_mem_2367⟩ := hD F A σ U₀ t u N M hM hu hN W this V₀ h_ne_zero_1096 eva_108
    exact ⟨z, hz, h_mem_2367⟩
  · exact ((hu.analytic_ball_subalgebra W s).2.comp L.differentiableOn (fun z hz ↦ hz)).mono
      Set.inter_subset_right
  · exact ⟨W, inferInstance, s, hs, fun z hz ↦ ⟨hz.2, rfl⟩⟩

end AbelianVariety_1

theorem geometric_differential_criterion : exists_coordinate_pullback_of_density := by
  intro hD F _ A σ U t u N M hM hu hN f V₀ h_ne_zero_1096 eva_108
  exact A.uniformization_matrix_compatibility hD σ t u N M hM hu hN f V₀ h_ne_zero_1096 eva_108

end w_arith.AbelianHeights_1
