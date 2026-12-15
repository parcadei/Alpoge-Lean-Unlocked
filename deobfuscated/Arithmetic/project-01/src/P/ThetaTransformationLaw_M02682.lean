module
public import P.PolynomialConditionOfDivisorSpaces_M11396

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

private theorem cutoff_le_span_relation_terms {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (m : ℕ) :
    local_sq_error_cutoff_estimate B y m ≤ Submodule.span B (Set.range (relation_term_combination y : (Fin m → ι) → K)) := by
  induction m with
  | zero =>
    rw [local_sq_error_cutoff_estimate, pow_zero, Submodule.one_eq_span]
    exact Submodule.span_mono (by rintro _ rfl; exact ⟨Fin.elim0, by simp [relation_term_combination]⟩)
  | succ m ih =>
    rw [local_sq_error_cutoff_estimate, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨Fin.snoc β a, by simp [relation_term_combination, Fin.prod_univ_castSucc]⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
  {π : CompatibleCoordinateModel F B} {π' : CompatibleCoordinateModel F B'} {𝒟 : approximate_root_translation_type F B T} {h_arg_11444 : approximate_root_translation_type F B' T'}
  {φ : 𝒟.RootTranslationMorphism h_arg_11444}

private theorem map_coordinate_polynomial (hφ : root_translation_compatible π π' φ) (a : F.index_type) :
    φ.onFun (tensor_coordinate_unit F B T a) = tensor_coordinate_unit F B' T' a := by
  change φ.onFun ((1 : T) ⊗ₜ (coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a : witt_transform_of_linear_independent B F.coord)) =
    (1 : T') ⊗ₜ (coordinate_ratio_unit B' F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a : witt_transform_of_linear_independent B' F.coord)
  rw [hφ.2.1, map_one]
  exact congrArg _ (Subtype.ext (hφ.1 _))

private theorem map_additive_coeffs_algebra_map (hs : π.LargeParameterHypotheses 𝒟) (hs' : π'.LargeParameterHypotheses h_arg_11444) (b : B) :
    φ.map_additive_coeffs (algebraMap B T b) = algebraMap B' T' (φ.onBase b) := by
  have h := φ.root_translation_base b
  rw [hs.1, hs'.1] at h
  exact h.symm

omit [Algebra R B] [Algebra R B'] in
private theorem semilinear_map_smul (t : T) (z : T ⊗[B] witt_transform_of_linear_independent B F.coord) :
    φ.onFun (t • z) = φ.map_additive_coeffs t • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.on_fun_algebra_map, ← Algebra.smul_def]

variable (π π' φ) in
private def ThetaTransformationLaw_1 (t : T ⊗[B] local_sq_error_cutoff_estimate B F.coord (F.order + 2)) : Prop :=
  ∃ t' : T' ⊗[B'] local_sq_error_cutoff_estimate B' F.coord (F.order + 2),
    base_change_coordinate_map F B' T' _ t' = φ.onFun (base_change_coordinate_map F B T _ t) ∧
      ∀ l, base_change_functional B' T' (π'.form l) t' = φ.map_additive_coeffs (base_change_functional B T (π.form l) t)

private theorem ThetaTransformationLaw_1.add {t s : T ⊗[B] local_sq_error_cutoff_estimate B F.coord (F.order + 2)}
    (ht : ThetaTransformationLaw_1 π π' φ t) (hs : ThetaTransformationLaw_1 π π' φ s) : ThetaTransformationLaw_1 π π' φ (t + s) := by
  obtain ⟨t', ht₁, ht₂⟩ := ht
  obtain ⟨s', hs₁, hs₂⟩ := hs
  exact ⟨t' + s', by simp [ht₁, hs₁], fun l => by simp [ht₂, hs₂]⟩

private theorem theta_transformation_of_cutoff (hφ : root_translation_compatible π π' φ) (hs : π.LargeParameterHypotheses 𝒟)
    (hs' : π'.LargeParameterHypotheses h_arg_11444) (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r)
    (t : T ⊗[B] local_sq_error_cutoff_estimate B F.coord (F.order + 2)) : ThetaTransformationLaw_1 π π' φ t := by
  have hle : Submodule.span B (Set.range (relation_term_combination F.coord : (Fin (F.order + 2) → _) → K)) ≤
      local_sq_error_cutoff_estimate B F.coord (F.order + 2) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (monomial_mem_span_1 B F.coord))
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => exact ht.add hs
  | tmul r s =>
    obtain ⟨s, eval2_smul_of_is_homogeneous⟩ := s
    refine Submodule.span_induction
      (p := fun x hx => ∀ r, ThetaTransformationLaw_1 π π' φ (r ⊗ₜ ⟨x, hle hx⟩)) ?_ ?_ ?_ ?_
      (cutoff_le_span_relation_terms F.coord _ eval2_smul_of_is_homogeneous) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.map_additive_coeffs r ⊗ₜ ⟨relation_term_combination F.coord γ, monomial_mem_span_1 _ _ _⟩, ?_, fun l => ?_⟩
      · simp only [LinearMap.baseChange_tmul, hφ.2.1]
        exact congrArg _ (Subtype.ext (by rw [hφ.1]; rfl))
      · simp [base_change_functional, π.coefficient_bound_5, π'.coefficient_bound_5, Algebra.smul_def,
          map_additive_coeffs_algebra_map hs hs', hR]
    · intro r
      have h0 : (⟨0, hle (zero_mem _)⟩ : local_sq_error_cutoff_estimate B F.coord (F.order + 2)) = 0 := rfl
      rw [h0, tmul_zero]
      exact ⟨0, by simp, fun l => by simp⟩
    · intro x y hx hy ihx ihy r
      have h := (ihx r).add (ihy r)
      rwa [← tmul_add] at h
    · intro b x hx ih r
      have h := ih (b • r)
      rwa [smul_tmul] at h

private theorem coordinate_map_expansion (hlo_168 : filtration_condition F B T) (hs : π.LargeParameterHypotheses 𝒟) (ω : 𝒟.filtered_piece_le_homogeneous_image)
    (E : Fin g → F.rank_condition_eq) (j : Fin g) :
    ∃ t, algebraMap B T (π.polynomial_eq_1.minor π.base) • base_change_coordinate_map F B T (F.order + 2) t =
      ∑ i, algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i := by
  have hz : ∑ i, algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i ∈
      𝒟.exists_polynomial_of_independent_ratios (F.order + 2) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ω.2 i trivial)
  obtain ⟨s, hs'⟩ := ((hlo_168.2.2.2.2 (F.order + 2) (by omega)).2 _).1 fun c => by
    simpa only [hs.2.2.2.1, hs.2.2.2.2.1] using hz c
  obtain ⟨u, hu⟩ := π.polynomial_compatibility_7.map (algebraMap B T)
  refine ⟨(↑u⁻¹ : T) • s, ?_⟩
  rw [map_smul, smul_smul, ← hu, Units.mul_inv, one_smul, hs']

private theorem tensor_coordinate_cutoff (hF : minor_update_and_determinant_identities) (hφ : root_translation_compatible π π' φ)
    (hs : π.LargeParameterHypotheses 𝒟) (hs' : π'.LargeParameterHypotheses h_arg_11444)
    (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) (ω : 𝒟.filtered_piece_le_homogeneous_image)
    (E : Fin g → F.rank_condition_eq) (j : Fin g) {t : T ⊗[B] local_sq_error_cutoff_estimate B F.coord (F.order + 2)}
    {t' : T' ⊗[B'] local_sq_error_cutoff_estimate B' F.coord (F.order + 2)}
    (ht : algebraMap B T (π.polynomial_eq_1.minor π.base) • base_change_coordinate_map F B T _ t =
      ∑ i, algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i)
    (ht' : base_change_coordinate_map F B' T' _ t' = φ.onFun (base_change_coordinate_map F B T _ t)) :
    algebraMap B' T' (π'.polynomial_eq_1.minor π'.base) • base_change_coordinate_map F B' T' _ t' =
      ∑ b, algebraMap B' T' (π'.exists_nonzero_coeff_expansion E j b) •
        (φ.push ω : Fin g → T' ⊗[B'] witt_transform_of_linear_independent B' F.coord) b := by
  have stable_subspace_of_commuting_span : ∀ E, φ.onBase (π.polynomial_eq_1.minor E) = π'.polynomial_eq_1.minor E := fun E => by
    rw [π.scaled_minor_formula, hR, π'.scaled_minor_formula]
  have hw : ∀ i, φ.onBase (π.weighted_norm_mul_le i) = coordinate_factor_2 (π'.polynomial_eq_1.minor π.base) i := by
    intro i
    simp only [CompatibleCoordinateModel.weighted_norm_mul_le, coordinate_factor_2]
    split_ifs <;> simp [stable_subspace_of_commuting_span]
  have h_loc_21243 := fun b i => hφ.2.2 b i
  simp only [CompatibleCoordinateModel.exists_nonzero_coeff_expansion, map_mul, stable_subspace_of_commuting_span, hw] at h_loc_21243
  have h := congrArg φ.onFun ht
  simp only [semilinear_map_smul, map_sum, ← ht', map_additive_coeffs_algebra_map hs hs', CompatibleCoordinateModel.exists_nonzero_coeff_expansion, map_mul, stable_subspace_of_commuting_span,
    hw] at h
  have hunit : IsUnit (algebraMap B' T' (π'.polynomial_eq_1.minor π.base)) := by
    simpa [stable_subspace_of_commuting_span] using (π.polynomial_compatibility_7.map φ.onBase).map (algebraMap B' T')
  refine (hunit.smul_left_cancel).1 ?_
  rw [smul_comm, h]
  simp only [ApproximateRootTranslations.RootTranslationMorphism_1.push, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have group_action_of_lie_data := (hF B' K F.index_type F.rank_condition_eq g F.coord π'.polynomial_eq_1 π'.injective).2.1
    π'.base E j (π.base a)
  rw [← mul_assoc, ← map_mul, group_action_of_lie_data, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [CompatibleCoordinateModel.exists_nonzero_coeff_expansion, map_mul]
  linear_combination (-algebraMap B' T' (π'.polynomial_eq_1.minor (Function.update E j (π'.base b))))
    * h_loc_21243 b a

theorem submodule_polynomial_condition : coordinate_polynomial_condition_4 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_arg_11444 μ μ' φ hlo_168 hs hs' hμ hμ' hR hφ
  refine ⟨fun β => ?_, ?_⟩
  · rw [one_smul, hμ.1, hμ'.1, map_prod]
    exact Finset.prod_congr rfl fun i _ => map_coordinate_polynomial hφ (β i)
  · rintro ⟨E, j, l⟩ ω
    obtain ⟨t, ht⟩ := coordinate_map_expansion hlo_168 hs ω E j
    obtain ⟨t', ht'₁, ht'₂⟩ := theta_transformation_of_cutoff hφ hs hs' hR t
    rw [one_mul, hμ.2 E j l ω t ht, ← ht'₂,
      hμ'.2 E j l _ t' (tensor_coordinate_cutoff hF hφ hs hs' hR ω E j ht ht'₁)]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
