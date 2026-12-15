import P.ArithmeticGeometryCondition_M74193
import P.LocalFactorCongruence_M15162

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1

namespace arithmetic_geometry_condition_11

variable {K : Ground_1} {G : SemiAbelianExtension K} {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K}

theorem coordinate_height_eq_affine_ratio_height {ω : HomogeneousCoefficientSystem ρ} {c : G.AffineRatioCover (r + 1)} (h : ∀ o, ω.Λ o = ∅ ↔ c.AnalyticGroupCoordinatesAtOne o)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ω.filtered_finite_place_log_norm_sum z = c.affine_ratio_height z := by
  simp only [HomogeneousCoefficientSystem.filtered_finite_place_log_norm_sum, AffineRatioCover.affine_ratio_height, h]

end arithmetic_geometry_condition_11

open arithmetic_geometry_condition_11 AbelianSetting_1.arithmetic_geometry_condition_11 in
theorem arithmetic_geometry_criterion_2 : arithmetic_geometry_condition_11 := by
  intro dedekind_field_condition_holds_10 exists_edge_representatives K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_loc_11894⟩ := dedekind_field_condition_holds_10 K G
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_le_7544, hσ⟩ := h_loc_11894 X hX
  obtain ⟨A₀, B₀, h⟩ := exists_edge_representatives K r (Fin n) (Fin n') ρ hρ ω H span closed σ h_le_7544
  refine ⟨A₀, B₀, fun F _ h_loc_8778 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic_1 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP) with ⟨H', hH, hb⟩ | hz'
  · refine .inl ⟨torus_approximation_of_linear_maps e H', ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H') (fun h => ⟨(e.symm h.1).toMul, by simp [mem_boundary_preimage_iff, h.2]⟩)
        fun h h' e' => Subtype.ext (e.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e'))
    · rw [hσ, ofMul_mul, map_add]
      exact hb _ ((mem_boundary_preimage_iff e H' b).1 hb')
  · exact .inr (by rwa [coordinate_height_eq_affine_ratio_height hΛ] at hz')

end AbelianSetting_1.SemiAbelianExtension
