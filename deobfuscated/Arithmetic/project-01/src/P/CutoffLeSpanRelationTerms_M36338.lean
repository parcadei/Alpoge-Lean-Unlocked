module
public import P.PolynomialConditionOfDivisorSpaces_M11396

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem cutoff_le_span_relation_terms {ι : Type} (y : ι → K) (m : ℕ) :
    local_sq_error_cutoff_estimate B y m ≤ Submodule.span B (Set.range fun γ : Fin m → ι => relation_term_combination y γ) := by
  induction m with
  | zero =>
    rw [local_sq_error_cutoff_estimate, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [relation_term_combination]⟩
  | succ m ih =>
    rw [local_sq_error_cutoff_estimate, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [relation_term_combination, Fin.prod_univ_castSucc]⟩

private theorem monomial_span_expansion {ι : Type} (y : ι → K) (m : ℕ) (p : local_sq_error_cutoff_estimate B y m) :
    p ∈ Submodule.span B (Set.range fun γ : Fin m → ι =>
      (⟨relation_term_combination y γ, monomial_mem_span_1 B y γ⟩ : local_sq_error_cutoff_estimate B y m)) := by
  have key := cutoff_le_span_relation_terms y m p.2
  rw [show (Set.range fun γ : Fin m → ι => relation_term_combination y γ) = (local_sq_error_cutoff_estimate B y m).subtype ''
    Set.range fun γ : Fin m → ι => (⟨relation_term_combination y γ, monomial_mem_span_1 B y γ⟩ : local_sq_error_cutoff_estimate B y m)
    by rw [← Set.range_comp]; rfl, ← Submodule.map_span] at key
  obtain ⟨q, hq, hqp⟩ := key
  rwa [← Subtype.ext hqp]

omit [Algebra R B] in
private theorem semilinear_map_smul {𝒟 : approximate_root_translation_type F B T} (φ : 𝒟.RootTranslationMorphism_1 𝒟) (r : T)
    (z : T ⊗[B] witt_transform_of_linear_independent B F.coord) : φ.onFun (r • z) = φ.map_additive_coeffs r • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.on_fun_algebra_map, ← Algebra.smul_def]

omit [Algebra R B] in
private theorem map_coordinate_polynomial {𝒟 : approximate_root_translation_type F B T} {t : Tˣ} {φ : 𝒟.RootTranslationMorphism_1 𝒟}
    (hφ : root_translation_condition_1 t φ) (a : F.index_type) :
    φ.onFun (tensor_coordinate_unit F B T a) = tensor_coordinate_unit F B T a := by
  have h := hφ.1 0 1 (coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a)
    (by simp [coordinate_ratio_unit, map_div₀, F.local_condition_eq])
  simpa [tensor_coordinate_unit, tensor_coordinate_unit_1] using h

private theorem map_coefficients_of_scaled_equality [IsScalarTower R B K] {𝒟 : approximate_root_translation_type F B T} {t : Tˣ}
    {φ : 𝒟.RootTranslationMorphism_1 𝒟} (hφ : root_translation_condition_1 t φ)
    (hR : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.map_additive_coeffs (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r))
    (π : CompatibleCoordinateModel F B) (l : F.CommonFormallyEtaleHypersurfaceChart) (s : T ⊗[B] local_sq_error_cutoff_estimate B F.coord (F.order + 2)) :
    ∃ s', φ.onFun (base_change_coordinate_map F B T _ s) = base_change_coordinate_map F B T _ s' ∧
      φ.map_additive_coeffs (base_change_functional B T (π.form l) s) =
        (t : T) ^ F.degree_growth_parameter_bound * base_change_functional B T (π.form l) s' := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨s₁', e₁, f₁⟩ := h₁
    obtain ⟨s₂', e₂, f₂⟩ := h₂
    exact ⟨s₁' + s₂', by rw [map_add, map_add, e₁, e₂, map_add],
      by rw [map_add, map_add, f₁, f₂, map_add, mul_add]⟩
  | tmul r p =>
    refine Submodule.span_induction (p := fun p _ => ∀ r : T, ∃ s',
      φ.onFun (base_change_coordinate_map F B T _ (r ⊗ₜ p)) = base_change_coordinate_map F B T _ s' ∧
      φ.map_additive_coeffs (base_change_functional B T (π.form l) (r ⊗ₜ p)) =
        (t : T) ^ F.degree_growth_parameter_bound * base_change_functional B T (π.form l) s') ?_ ?_ ?_ ?_
      (monomial_span_expansion F.coord _ p) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.map_additive_coeffs r ⊗ₜ ⟨relation_term_combination F.coord γ, monomial_mem_span_1 B F.coord γ⟩, ?_,
        ?_⟩
      · have h := hφ.1 0 r (coordinate_estimate_map B F.coord F.origin _
          ⟨relation_term_combination F.coord γ, monomial_mem_span_1 B F.coord γ⟩)
          (by simp [coordinate_estimate_map, relation_term_combination, map_div₀, map_prod, F.local_condition_eq])
        simpa using h
      · simp only [base_change_functional, LinearMap.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, AlgebraTensorModule.rid_tmul, π.coefficient_bound_5, Algebra.smul_def,
          map_mul, hR _ _ (F.local_eq_of_bound l γ)]
        ring
    · intro r
      exact ⟨0, by simp⟩
    · intro p q _ _ hp hq r
      obtain ⟨p', e₁, f₁⟩ := hp r
      obtain ⟨q', e₂, f₂⟩ := hq r
      exact ⟨p' + q', by rw [tmul_add, map_add, map_add, e₁, e₂, map_add],
        by rw [tmul_add, map_add, map_add, f₁, f₂, map_add, mul_add]⟩
    · intro b p _ hp r
      rw [← smul_tmul]
      exact hp _

private theorem base_change_coordinate_surjective {π : CompatibleCoordinateModel F B} {𝒟 : approximate_root_translation_type F B T} (hs : π.LargeParameterHypotheses 𝒟)
    (hg : filtration_condition F B T) {z : T ⊗[B] witt_transform_of_linear_independent B F.coord} (hz : z ∈ 𝒟.exists_polynomial_of_independent_ratios (F.order + 2)) :
    ∃ s, base_change_coordinate_map F B T (F.order + 2) s = z := by
  refine LinearMap.mem_range.1 (((hg.2.2.2.2 _ (Nat.le_add_right _ 2)).2 z).1 fun c => ?_)
  have h := hz c
  rwa [hs.2.2.2.1, hs.2.2.2.2.1] at h

theorem matrix_polynomial_condition_holds : polynomial_growth_hypothesis_3 := by
  intro hL R K _ _ _ g F B T _ _ _ _ _ _ π 𝒟 μ t φ hg hlo_168 hs hμ hR hφ
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = F.zero_value + (g - 1 : ℤ) * F.unit_value_1 := ⟨_, rfl⟩
  obtain ⟨dyadic_quadratic_valuation_bound, h_le_3771⟩ : ∃ dyadic_quadratic_valuation_bound : ℕ, dyadic_quadratic_valuation_bound = F.zero_value + g * F.unit_value_1 := ⟨_, rfl⟩
  refine ⟨⟨fun β => ?_, fun x ω => ?_⟩, ?_⟩
  · rw [hμ.1 β, one_smul, map_prod]
    exact Finset.prod_congr rfl fun i _ => map_coordinate_polynomial hφ (β i)
  · obtain ⟨E, j, l⟩ := x
    have hu : IsUnit (algebraMap B T (π.polynomial_eq_1.minor π.base)) := π.polynomial_compatibility_7.map _
    have h_loc_8800 : ∀ E', φ.map_additive_coeffs (algebraMap B T (π.polynomial_eq_1.minor E')) =
        ((t ^ (dyadic_quadratic_valuation_bound : ℤ) : Tˣ) : T) * algebraMap B T (π.polynomial_eq_1.minor E') := fun E' => by
      rw [π.scaled_minor_formula, hR dyadic_quadratic_valuation_bound _ (h_le_3771 ▸ (hL R K g F B π).1 E'), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have h_loc_12400 : ∀ i, φ.onFun ((ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i) =
        ((t ^ relative_module_height F i : Tˣ) : T) • (φ.push ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i := by
      intro i
      simp only [ApproximateRootTranslations.RootTranslationMorphism_1.push, hφ.2, Matrix.diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have h_loc_5629 : ∀ i, φ.map_additive_coeffs (algebraMap B T (π.exists_nonzero_coeff_expansion E j i)) •
        φ.onFun ((ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i) = ((t ^ ((dyadic_quadratic_valuation_bound : ℤ) + f) : Tˣ) : T) •
          (algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (φ.push ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i) := by
      intro i
      rw [h_loc_12400, smul_smul, smul_smul]
      congr 1
      simp only [CompatibleCoordinateModel.exists_nonzero_coeff_expansion, CompatibleCoordinateModel.weighted_norm_mul_le, coordinate_factor_2, relative_module_height]
      split_ifs <;> simp only [map_mul, mul_one, h_loc_8800]
      · rw [← hf, zpow_add, Units.val_mul]
        ring
      · rw [show (dyadic_quadratic_valuation_bound : ℤ) + f = dyadic_quadratic_valuation_bound + dyadic_quadratic_valuation_bound + -F.unit_value_1 by rw [hf, h_le_3771]; push_cast; ring,
          zpow_add, zpow_add, Units.val_mul, Units.val_mul]
        ring
    obtain ⟨s, hs₀⟩ := base_change_coordinate_surjective hs hlo_168 (Submodule.smul_mem _ (↑hu.unit⁻¹ : T)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (algebraMap B T (π.exists_nonzero_coeff_expansion E j i))
        (ω.2 i trivial)))
    have h_loc_20862 : algebraMap B T (π.polynomial_eq_1.minor π.base) • base_change_coordinate_map F B T _ s =
        ∑ i, algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i := by
      rw [hs₀, smul_smul, IsUnit.mul_val_inv, one_smul]
    obtain ⟨s', h_loc_843, h_loc_16030⟩ := map_coefficients_of_scaled_equality hφ hR π l s
    have h₁ := congrArg φ.onFun h_loc_20862
    rw [semilinear_map_smul, h_loc_843, h_loc_8800, map_sum] at h₁
    simp only [semilinear_map_smul, h_loc_5629, ← Finset.smul_sum] at h₁
    have h_loc_17462 : algebraMap B T (π.polynomial_eq_1.minor π.base) •
        base_change_coordinate_map F B T _ (((t ^ (-f) : Tˣ) : T) • s') =
          ∑ i, algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (φ.push ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i := by
      calc _ = ((t ^ (-((dyadic_quadratic_valuation_bound : ℤ) + f)) : Tˣ) : T) • ((((t ^ (dyadic_quadratic_valuation_bound : ℤ) : Tˣ) : T) *
            algebraMap B T (π.polynomial_eq_1.minor π.base)) • base_change_coordinate_map F B T _ s') := by
            rw [map_smul, smul_smul, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
              show -((dyadic_quadratic_valuation_bound : ℤ) + f) + dyadic_quadratic_valuation_bound = -f by ring, mul_comm]
        _ = _ := by
            rw [h₁, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
    rw [hμ.2 E j l ω s h_loc_20862, hμ.2 E j l (φ.push ω) _ h_loc_17462, h_loc_16030, map_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hf]
    congr 2
    ring
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hφ.2, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [relative_module_height, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
