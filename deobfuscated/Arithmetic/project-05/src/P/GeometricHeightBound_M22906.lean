import P.ArithmeticGeometryCondition_M74193
import P.MemTorusApproximationIff_M49170

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries_1.LogCotangent_1
  AbelianSetting_1.arithmetic_geometry_condition_11 AbelianSetting_1.geometric_height_condition_1

theorem geometric_height_bound : geometric_height_condition_1 := by
  intro dedekind_field_condition_holds_10 scaled_det_eq_of_mem_span K _ G X hX Γ hΓ
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, -, -, h_loc_11894⟩ := dedekind_field_condition_holds_10 K G
  obtain ⟨n', σ, h_le_7544, hσ⟩ := h_loc_11894 X hX
  haveI : IsAlgClosure K Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := scaled_det_eq_of_mem_span K r (Fin n) (Fin n') ρ hρ ω H span closed trivial Algebraic_1
    (fun i => map (algebraMap K Algebraic_1) (σ i)) (fun i => (h_le_7544 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map e.toAddMonoidHom) (fg_map_additive_equiv e hΓ)
  classical
  refine ⟨s.image fun a => ((e.symm a.1).toMul, torus_approximation_of_linear_maps e a.2), fun P => ?_⟩
  have on : (e (.ofMul P)).power_series_evaluation_condition (fun i => map (algebraMap K Algebraic_1) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [hσ P]
    simp only [HomogeneousCoefficientSystem.FieldValuedPoint.power_series_evaluation_condition, aeval_map_algebraMap]
  have mem : e (.ofMul P) ∈ Γ.toAddSubgroup.map e.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (mem_torus_approximation_iff e a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (mem_torus_approximation_iff e a P).1 h⟩

end AbelianSetting_1.SemiAbelianExtension
