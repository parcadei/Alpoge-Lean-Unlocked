import P.BlockNormalForm_M16881
import P.LieWordBoundOfInjectiveSumElim_M47501
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces_1.EffectiveForm_1

theorem height_bound_of_finite_set_estimate : primrec_computable_arithmetic_closure → substitution_and_coefficient_derivation_laws → BlockNormalForm → bounded_log_height_finset_cover → shafarevich_finiteness_condition_2 → complex_matrix_condition_4 := by
  classical
  rintro arithmetic_analytic_parametrization_base_change exists_subst_hom_preserving_constant ex no ⟨G, cG, H⟩
  refine ⟨fun σ => G σ + σ * σ + 4, ((arithmetic_analytic_parametrization_base_change _ _).2 ((arithmetic_analytic_parametrization_base_change _ _).2 cG ((arithmetic_analytic_parametrization_base_change (fun σ => σ) fun σ => σ).2 Computable.id
    Computable.id).2.1).1 (Computable.const 4)).1, fun n d d3 K _ _ S => ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ cond_1 S := paired_coordinate_map_2.one_le_log_norm_discr_sum S
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by omega : 1 ≤ 2 * finrank ℚ K)
  obtain ⟨T₀, t1, t2⟩ := no K ((2 * finrank ℚ K) ^ G (n + d) * cond_1 S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  choose! g hg using H n d d3 K S
  obtain ⟨T, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := paired_coordinate_map_2.exists_theta_addition_numerator (fun F => F.IsHomogeneous d ∧ IsSmoothForm_1 F)
    (fun F => paired_coordinate_map_2.addition_formula_derivatives d (subst (g F).val (map (algebraMap _ K) F))) (Fintype.piFinset fun _ => T₀)
    fun F hF => Fintype.mem_piFinset.2 fun w => t2 _ (hg F hF.1 hF.2 _)
  refine ⟨T, le_trans ?_ (paired_coordinate_map_2.lie_102 n d _ _ _ _ r1 (zero_le_one.trans c1) t1), fun F h1 h2 => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at matrix_submodule_bound_combined
    exact Nat.cast_le.2 matrix_submodule_bound_combined
  obtain ⟨F₀, m, ⟨h3, h4⟩, e⟩ := integral_base_of_positive_level F ⟨h1, h2⟩
  have e1 := paired_coordinate_map_2.addition_formula_derivatives_injective ((exists_subst_hom_preserving_constant n K _).2.2.1 _ d (h3.map _)) ((exists_subst_hom_preserving_constant n K _).2.2.1 _ d (h1.map _)) e
  have e2 : subst (g F₀ * (g F)⁻¹).val (map (algebraMap _ K) F₀) = map (algebraMap _ K) F := by
    rw [Units.val_mul, ← (exists_subst_hom_preserving_constant n K _).2.1, e1, (exists_subst_hom_preserving_constant n K _).2.1, (g F).mul_inv, (exists_subst_hom_preserving_constant n K _).1]
  have g_of_lefschetz_and_symmetric_operators : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      ∀ P : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), IsSmoothForm_1 P →
        iterated_derivative_bound (v.valuation K).valuationSubring (map (algebraMap _ K) P) := fun v wed_100 P hP => by
    obtain ⟨f, hf⟩ := paired_coordinate_map_2.exists_s_integer_to_valuation_subring _ v wed_100
    exact ⟨map f P, by rw [map_map, hf], ((exists_subst_hom_preserving_constant n _ P).2.2.2.2.2.1 _ f).2.2.2.2 hP⟩
  have en := fun v wed_100 => ex n d K _ _ (g F₀ * (g F)⁻¹) d3 (h3.map _) (g_of_lefschetz_and_symmetric_operators v wed_100 F₀ h4) (by
    rw [e2]
    exact g_of_lefschetz_and_symmetric_operators v wed_100 F h2)
  have inj : Function.Injective (algebraMap ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) K) := Subtype.val_injective
  obtain ⟨γ, hγ⟩ := paired_coordinate_map_2.exists_general_linear_lift _ inj (g F₀ * (g F)⁻¹) fun i j =>
    ⟨paired_coordinate_map_2.dual_pairing_dimension_bound _ _ fun v wed_100 => (en v wed_100 i j).1, paired_coordinate_map_2.dual_pairing_dimension_bound _ _ fun v wed_100 => (en v wed_100 i j).2⟩
  refine ⟨F₀, m, γ, map_injective _ inj ?_⟩
  rw [((exists_subst_hom_preserving_constant n _ F₀).2.2.2.2.2.1 K _).1, hγ, e2]

end SmoothHypersurfaces_1.EffectiveForm_1
