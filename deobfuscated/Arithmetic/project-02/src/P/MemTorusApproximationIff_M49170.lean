import P.LocalFactorCongruence_M15162

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries_1.LogCotangent_1 arithmetic_geometry_condition_11

namespace geometric_height_condition_1

theorem mem_torus_approximation_iff {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (a : N × AddSubgroup N)
    (P : M) : (f.symm a.1).toMul⁻¹ * P ∈ torus_approximation_of_linear_maps f a.2 ↔ f (.ofMul P) - a.1 ∈ a.2 := by
  rw [mem_boundary_preimage_iff, ofMul_mul, ofMul_inv, ofMul_toMul, map_add, map_neg, f.apply_symm_apply, neg_add_eq_sub]

theorem fg_map_additive_equiv {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ : Subgroup M} (hΓ : Γ.FG) :
    (Γ.toAddSubgroup.map f.toAddMonoidHom).FG := by
  obtain ⟨S, hS⟩ := (Subgroup.fg_iff_add_fg Γ).1 hΓ
  classical
  exact ⟨S.image f, by rw [Finset.coe_image, ← hS, AddMonoidHom.map_closure]; rfl⟩

end geometric_height_condition_1

open geometric_height_condition_1 in
theorem geometric_height_bound : geometric_height_condition_1 := by
  intro exists_curve_derivation_bound uniform_basis_bound cut presentation projective K _ A X hX Γ hΓ
  obtain ⟨m, ⟨c⟩⟩ := exists_curve_derivation_bound K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (local_factor_congruence c)
  obtain ⟨n', σ, h_le_7544, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := homogeneous_empty_support_case uniform_basis_bound presentation c
  haveI : IsAlgClosure K Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := projective K r (Fin n) (Fin n') ρ hρ ω G span closed hΛ Algebraic_1
    (fun i => map (algebraMap K Algebraic_1) (σ i)) (fun i => (h_le_7544 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (fg_map_additive_equiv f hΓ)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, torus_approximation_of_linear_maps f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).power_series_evaluation_condition (fun i => map (algebraMap K Algebraic_1) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← affine_ratio_cover_compatibility hf hσ P]
    simp only [HomogeneousCoefficientSystem.FieldValuedPoint.power_series_evaluation_condition, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (mem_torus_approximation_iff f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (mem_torus_approximation_iff f a P).1 h⟩

end AbelianSetting_1
