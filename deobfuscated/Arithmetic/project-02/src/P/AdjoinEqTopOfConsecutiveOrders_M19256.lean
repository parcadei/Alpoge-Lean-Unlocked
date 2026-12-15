import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace uniform_comparison_condition_holds

open IntermediateField in
theorem adjoin_eq_top_of_consecutive_orders {F E K L : Type} [Field F] [Field E] [Field K] [Field L] [Algebra F E]
    [Algebra F K] [Algebra E L] (i : K →+* L)
    (hi : ∀ a, i (algebraMap F K a) = algebraMap E L (algebraMap F E a))
    (htop : adjoin E (Set.range i) = ⊤) (z : Fin 2 → K) (hz : adjoin F (Set.range z) = ⊤) :
    adjoin E (Set.range (i ∘ z)) = ⊤ := by
  set T := adjoin E (Set.range (i ∘ z))
  let S : IntermediateField F K := (T.toSubfield.comap i).toIntermediateField fun a => by
    change i (algebraMap F K a) ∈ T
    rw [hi]
    exact T.algebraMap_mem _
  have hS : adjoin F (Set.range z) ≤ S := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact subset_adjoin E _ ⟨j, rfl⟩
  rw [hz] at hS
  refine eq_top_iff.2 ?_
  rw [← htop, adjoin_le_iff]
  rintro _ ⟨f, rfl⟩
  exact hS (Set.mem_univ f)

theorem log_height_algebra_map_2 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (hE : PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.log_height_comp_algebra_map_eq_finrank_mul) (c : F) :
    Height.logHeight₁ (algebraMap F E c) = Module.finrank F E * Height.logHeight₁ c := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight,
    ← hE F E (Fin 2) ![c, 1]]
  congr 1
  ext j
  fin_cases j <;> simp

end uniform_comparison_condition_holds

theorem uniform_comparison_condition_holds : uniform_comparison_condition_2 := by
  intro g F E _ _ _ _ _ C C' p n z G hp hG
  obtain ⟨i, hi, htop, -⟩ := g.integral_subfield_condition F E C C' p hp
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  obtain ⟨hz, hne_106, exi_115, exists_weighted_homogeneous_monic_relation⟩ := hG
  refine ⟨i ∘ z, MvPolynomial.map (algebraMap F E) G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact uniform_comparison_condition_holds.adjoin_eq_top_of_consecutive_orders i hi htop z hz
  · exact fun h => hne_106 (MvPolynomial.map_injective _ hinj (by simpa using h))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have : (algebraMap E C'.field).comp (algebraMap F E) = i.comp (algebraMap F C.field) := by
      ext a; exact (hi a).symm
    rw [this, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, exi_115, map_zero]
  · rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ hinj]
    exact exists_weighted_homogeneous_monic_relation
  · simp only [bivariate_height_1, MvPolynomial.support_map_of_injective _ hinj, MvPolynomial.coeff_map,
      uniform_comparison_condition_holds.log_height_algebra_map_2 g.rational_place_condition_3, Finset.mul_sum]

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
