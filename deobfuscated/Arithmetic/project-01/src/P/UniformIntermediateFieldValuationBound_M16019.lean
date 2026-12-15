import P.ProjectiveSpecializationBound_M89480
import P.ExistsNonzeroCoeffExpansion_M84149
import P.ExistsFiniteCoefficientsOfMemAdjoin_M65272

set_option autoImplicit false
namespace UniformBounds_1.IndependentFieldGenerators
open IntermediateField GT Set AlgebraicSubextensions
open DynamicalSetting_1 (base_field)

theorem uniform_intermediate_field_valuation_bound : UniformBounds_1.independent_triple_descent_of_elimination := by
  intro _ down r k F L _ _ _ _ _ _ _ _ K _ _ j _ f fr W gt
  let _ : Algebra base_field k := (IsAlgClosed.lift (R := ℚ) (S := base_field) (M := k)).toRingHom.toAlgebra
  obtain ⟨s, G, fs, evaluate_relation_family, -, polynomial_atlas_data, bounded_relation_complexity_comp⟩ := IntermediateFieldBases_1.bounded_generated_family_transfer f finite_empty
  obtain ⟨s', g, exists_uniform_analytic_curve, fg, -, tg, dg⟩ := IntermediateFieldBases_1.bounded_generated_family_transfer gt.1 finite_empty
  have h_loc_24011 : adjoin F (j '' G) = ⊤ := by rw [← adjoin_image_adjoin_eq_1, polynomial_atlas_data, coe_top, image_univ, fr.1]
  choose t exists_common_period_mod_ideal ht using fun w : W => exists_finite_coefficients_of_mem_adjoin (h_loc_24011.ge (mem_top (x := w.1)))
  obtain ⟨S, complexity_functional_splitting, a, b⟩ : ∃ S : Set F, S.Finite ∧ s' ⊆ S ∧ ∀ w ∈ g, t w ⊆ S :=
    ⟨s' ∪ ⋃ w ∈ g, t w, exists_uniform_analytic_curve.union (fg.biUnion fun w _ => exists_common_period_mod_ideal w), subset_union_left, fun w m => (subset_biUnion_of_mem (u := t) m).trans subset_union_right⟩
  obtain ⟨M, k₀, hM, f₀, h₀⟩ := derivation_zero_of_coefficients_zero (k := k) base_field (((fs.image (algebraMap k L)).union (complexity_functional_splitting.image (algebraMap F L))).union (evaluate_relation_family.image j))
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k₀
  obtain ⟨j', hj⟩ : ∃ j' : adjoin k₀ G →ₐ[k₀] L, ∀ a, j' a = j a := ⟨(j.restrictScalars k₀).comp (adjoin k₀ G).val, fun _ => rfl⟩
  have product_coordinate_model_of_automorphic_norm : j '' G ⊆ range j' := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨⟨x, subset_adjoin _ _ m⟩, hj _⟩
  have fr' : IndependentTriple F j' := ⟨top_unique (h_loc_24011.ge.trans (adjoin.mono _ _ _ product_coordinate_model_of_automorphic_norm)), fr.2.trans (bounded_relation_complexity_comp k₀ fun x m => ⟨⟨x, (h₀ x).2 (hM (.inl (.inl ⟨x, m, rfl⟩)))⟩, rfl⟩)⟩
  have pol_113 : GeometricReductionHypotheses k₀ (adjoin k₀ S) := geometric_reduction_adjoin (IsScalarTower.toAlgHom k F L) h₀ fun x m => hM (.inl (.inr ⟨x, m, rfl⟩))
  have preserves_sum_symplectic_forms : GeometricReductionHypotheses k₀ (adjoin k₀ G) := geometric_reduction_adjoin j h₀ fun x m => hM (.inr ⟨x, m, rfl⟩)
  obtain ⟨C, hC⟩ := general_type_descent_1 down j' (IntermediateFieldBases_1.fg_top_adjoin_finite evaluate_relation_family) fr' (adjoin k₀ S) W gt fg tg (dg _ fun x m => ⟨⟨x, subset_adjoin _ _ (a m)⟩, rfl⟩)
    (fun w m => ht w (adjoin (adjoin k₀ S) (range j')).toSubfield
      (fun c n => IntermediateField.algebraMap_mem (adjoin (adjoin k₀ S) (range j')) (⟨c, subset_adjoin _ _ (b w m n)⟩ : adjoin k₀ S)) (product_coordinate_model_of_automorphic_norm.trans (subset_adjoin _ _)))
    fun L₀ j₀ h => r k₀ (adjoin k₀ S) L₀ (adjoin k₀ G) j₀ f₀ (IntermediateFieldBases_1.fg_top_adjoin_finite complexity_functional_splitting) pol_113 (IntermediateFieldBases_1.fg_top_adjoin_finite evaluate_relation_family) preserves_sum_symplectic_forms h
  refine ⟨adjoin k (Subtype.val '' (C : Set (adjoin k₀ G))), ?_⟩
  rw [adjoin_image_adjoin_eq_1, image_image, hC]
  exact congrArg _ (image_congr fun x _ => hj x)
end UniformBounds_1.IndependentFieldGenerators
