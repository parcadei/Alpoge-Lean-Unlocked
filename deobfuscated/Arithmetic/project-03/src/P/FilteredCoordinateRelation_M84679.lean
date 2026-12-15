module
public import P.RootTranslationCondition_M64109

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

variable {p g n n' : ℕ} {ι B S R K J L σ A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : ApproximateRootTranslations g n n' ι B S R K}

namespace ApproximateRootTranslations.TranslationTestFamily

variable (μ : 𝒟.TranslationTestFamily J L) (y : R →+* A)

private theorem specialization_add (ω ω' : 𝒟.filtered_piece_le_homogeneous_image) :
    μ.specialization_at_marked_point y (ω + ω') = μ.specialization_at_marked_point y ω + μ.specialization_at_marked_point y ω' := by
  ext l; simp [specialization_at_marked_point]

private theorem specialization_smul_1 (t : R) (ω : 𝒟.filtered_piece_le_homogeneous_image) : μ.specialization_at_marked_point y (t • ω) = y t • μ.specialization_at_marked_point y ω := by
  ext l; simp [specialization_at_marked_point]

private theorem specialization_sum_1 {κ : Type} (s : Finset κ) (ω : κ → 𝒟.filtered_piece_le_homogeneous_image) :
    μ.specialization_at_marked_point y (∑ i ∈ s, ω i) = ∑ i ∈ s, μ.specialization_at_marked_point y (ω i) := by
  ext l; simp [specialization_at_marked_point]

end ApproximateRootTranslations.TranslationTestFamily

private theorem filtered_coordinate_relation [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (h_loc_18529 : scaled_derivation_expansion) (hT : matrix_family_continuity_condition) {f' : σ → B} {W' : B}
    (F' : ScaledCoordinateDerivations ℤ f' W') {δ : B → R} {h_arg_3325 : Fin g → 𝒟.filtered_piece_le_homogeneous_image} {h_loc_19683 : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image}
    (hδ : FrobeniusDerivation p 𝒟.base 1 δ) (hF' : 𝒟.scaled_translation_derivation p F' δ h_arg_3325 h_loc_19683) {ε : R} {j : B → R}
    {h_arg_6752 : Fin g → 𝒟.filtered_piece_le_homogeneous_image} (hj : FrobeniusDerivation p 𝒟.base ε j) (h_arg_12518 : 𝒟.lift_compatibility p ε j h_arg_6752) (a : Fin g) :
    ∃ z : 𝒟.exists_polynomial_of_independent_ratios n, 𝒟.base W' ^ p • h_arg_6752 a =
      ε • h_arg_3325 a + ∑ s, j (f' s) • h_loc_19683 s a + 𝒟.translation_linear_map z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, h_mem_1416⟩ := h_loc_18529 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.exists_root_reflection_matrix 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.scaled_derivation_value_1 p 𝒟.base δ) (F'.scaled_derivation_value p 𝒟.base))
    (Option.elim · h_arg_3325 h_loc_19683) ε j h_arg_6752 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) h_arg_12518.exists_root_reflection_matrix
    (by simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, Fintype.sum_option] using
        h_mem_1416 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [ApproximateRootTranslations.RootTranslationMorphism_1.push_eq_self] at hz
  simpa [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

theorem polynomial_specialization_property_6 : polynomial_coefficient_condition_43 := by
  intro h_loc_18529 hT hML hMI p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ _ 𝒟 μ f f' W W' F F' δ
    h_arg_4253 h_arg_3325 ϖ h_loc_19683 y η β γ hr hδ hF hF' hη
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero])
  obtain ⟨hb, shear_error_le_max, -, -, h_mem_1416⟩ := h_loc_18529 p B R σ f W F 𝒟.base δ hδ
  have hd := h_mem_1416 A y 1 η hη
  have hdiag (t : A) (v : Fin g → L → A) :
      μ.principal_minor_matrix y β γ (fun a => t • v a) = t ^ g * μ.principal_minor_matrix y β γ v := by
    simpa [Matrix.diagonal_apply, ite_smul] using
      hML g n n' r ι B S R K J L A 𝒟 μ y β γ v (Matrix.diagonal fun _ => t)
  rw [ApproximateRootTranslations.TranslationTestFamily.principal_minor_matrix_substitution, ApproximateRootTranslations.TranslationTestFamily.principal_minor_matrix_substitution, pow_mul, pow_mul, ← hdiag,
    ← hdiag]
  refine hMI g n n' r ι B S R K J L A 𝒟 μ y β γ _ _ hr fun a => ?_
  obtain ⟨z₀, hz₀⟩ := filtered_coordinate_relation h_loc_18529 hT F' hδ hF' hb hF.1 a
  choose z hz using fun i => filtered_coordinate_relation h_loc_18529 hT F' hδ hF' (shear_error_le_max i) (hF.2 i) a
  have hv₀ := congrArg (μ.specialization_at_marked_point y) hz₀
  have wed_100 := fun i => congrArg (μ.specialization_at_marked_point y) (hz i)
  simp only [ApproximateRootTranslations.TranslationTestFamily.specialization_add, ApproximateRootTranslations.TranslationTestFamily.specialization_smul_1, ApproximateRootTranslations.TranslationTestFamily.specialization_sum_1,
    map_pow, zero_smul, zero_add] at hv₀ wed_100
  have hsum : y (𝒟.base W) ^ p • ∑ s, η (f' s) • μ.specialization_at_marked_point y (h_loc_19683 s a) =
      ∑ s, y (F.scaled_derivation_value_1 p 𝒟.base δ (f' s)) • μ.specialization_at_marked_point y (h_loc_19683 s a) +
        ∑ i, η (f i) • ∑ s, y (F.scaled_derivation_value p 𝒟.base i (f' s)) • μ.specialization_at_marked_point y (h_loc_19683 s a) := by
    simp_rw [Finset.smul_sum, smul_smul, hd, one_mul, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  have key : y (𝒟.base W') ^ p • (μ.specialization_at_marked_point y (h_arg_4253 a) + ∑ s, η (f s) • μ.specialization_at_marked_point y (ϖ s a)) -
      y (𝒟.base W) ^ p • (μ.specialization_at_marked_point y (h_arg_3325 a) + ∑ s, η (f' s) • μ.specialization_at_marked_point y (h_loc_19683 s a)) =
      μ.specialization_at_marked_point y (𝒟.translation_linear_map z₀) + ∑ i, η (f i) • μ.specialization_at_marked_point y (𝒟.translation_linear_map (z i)) := by
    rw [smul_add, smul_add, hsum, Finset.smul_sum, hv₀]
    simp_rw [smul_comm (y (𝒟.base W') ^ p) (η _), wed_100, smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  exact add_mem (Submodule.subset_span ⟨z₀, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i, rfl⟩))

end w_arith.AbelianHeights_1.valuation_level_condition
