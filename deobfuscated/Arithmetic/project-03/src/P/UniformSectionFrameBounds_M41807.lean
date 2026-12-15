import P.ExplicitNumberFieldMatrixBound_M83392
import P.ModelLiftingPrinciples_M12042

namespace w_arith.NatBounds.ArithmeticEstimates
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.GradedOperatorExpansion w_arith.AbelianHeights_1.PolynomialRelations_11 w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds NumberFieldEmbeddings_1 Finset NumberField Height Module

def degree_bound_7 : ℕ → ℕ → ℕ → ℕ :=
  recursive_majorant_1 E.constantZero_1 number_field_absolute_value_condition_33.projective_image_extension_degree_bound (jump_1 (jump_1 number_field_absolute_value_condition_33.projective_image_extension_degree_bound)) number_field_absolute_value_condition_33.projective_image_extension_degree_bound

structure UniformSectionFrameBounds (B : ℕ → ℕ) : Prop where
  good : Num_100 B
  pow_dvd_of_mem_sup_span : StableLiftFamily B nat_function_growth_condition_1
  integral_parameter_le : ∀ b, number_field_absolute_value_condition_33.projective_image_extension_degree_bound b ≤ B b
  sections : ∀ i j k, degree_bound_7 i j k ≤ B (i + j + k)
  frames : ∀ g n M, level_bound_2 g M (n + 1) ≤ B (g + n + M)
  relations : ∀ i j k, RankOneRootRelations.height_slope_bound matrix_differential_bound i ≤ B (i + j + k)

theorem jump_lift_of_prime_power_window {G : ℕ → ℕ} (h : Num_100 G) : Lift G (jump_1 G) :=
  ⟨h, fun b => by simpa using h.iterate_pow_le_jump (i := 1) (by norm_num) b⟩

theorem stable_lift_resolution_of_section_frames {B : ℕ → ℕ} (hB : UniformSectionFrameBounds B) {M₃ : ℕ → ℕ → ℕ} (hA : theta_locus_degree_and_height_conditions M₃) : StableLiftFamily (jump_1^[3] B)
    (SmoothCenterResolutionWithNormalizedGap genus_bound_4 (fun g n => 4 * signed_level_realization g (n + 1)) M₃) := by
  intro G hG
  have h₀ := hB.good
  have up : ∀ i ≤ 3, ∀ b, jump_1^[i] B b ≤ G b := fun i hi b => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    exact (h₀.iterate_jump_le_add i j b).trans (hj ▸ hG b)
  have tendsto_coeff_sum_smul : StableLiftFamily B polynomial_growth_condition_2 := fun G' h =>
    BasicResults.growth_duality_hypotheses_of_size_bounds.2.2.2.2 G' fun b => (hB.integral_parameter_le b).trans (h b)
  have J : theta_locus_at 1 B G := ⟨h₀, up 1 (by norm_num)⟩
  have L : Lift B G := ((polynomial_presentation_property _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ J).1
  have t₀ := tendsto_coeff_sum_smul _ fun _ => le_rfl
  have polynomial_atlas_data := tendsto_coeff_sum_smul G (up 0 (by norm_num))
  have l := (BasicResults.growth_duality_hypotheses_of_size_bounds.2.2.2.2 _ fun _ => le_rfl).2.1
  refine ⟨⟨polynomial_atlas_data.1, polynomial_atlas_data.2.1, polynomial_atlas_data.2.2, number_field_absolute_value_condition_33.integral_extension_of_theta_locus _ _ J t₀.1.1.1 t₀.1.1.2.2.2.1,
    number_field_absolute_value_condition_33.intermediate_field_integrality_holds_4 _ _ L t₀.1.1.2.1 t₀.1.1.2.2.2.1, number_field_absolute_value_condition_33.integral_lifting_condition_holds _ _ L⟩, graded_polynomial_condition_holds _ _ J t₀, ?_,
    hB.pow_dvd_of_mem_sup_span G (up 0 (by norm_num)), ?_, ?_, hA.1, (hA.2 _ _ J).1, (hA.2 _ _ J).2⟩
  · intro 𝒞 g e b N p₀ hs hg h_loc_11898 he hb h_loc_2874 d n hp K K' _ _ _ _ _ hd t y hI hΔ ht
    refine (computable_field_extension_bound zero_family_admissible l.2.2.2.2.1 l.2.2.1
      (BasicResults.stable_lift_of_double_jump BasicResults.growth_duality_hypotheses_of_size_bounds.2.1 _ fun _ => le_rfl)
        𝒞 g e b N p₀ hs hg h_loc_11898 he hb h_loc_2874 d n hp K K' hd t y hI hΔ ht).trans ?_
    beta_reduce
    gcongr
    exact (hB.sections N d n).trans (up 0 (by norm_num) _)
  · intro g hg
    have hL := exists_positive_divisor_level g hg
    have hR := RankOneRootRelations.polynomial_bound_of_level_slope dual_differentiation_matrix_bound g
    refine ⟨Nat.mul_pos hL.1 hR.1, fun M hM hd => ?_⟩
    have h_loc_9611 := hL.2 M hM ((Dvd.intro _ rfl).trans hd)
    refine ⟨h_loc_9611, fun s₀ => ?_⟩
    have h₁ := h₀.jump_1
    have h₂ := h₁.jump_1
    have L₀ := jump_lift_of_prime_power_window h₀
    have L₁ := jump_lift_of_prime_power_window h₁
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hG
    have t₁ := tendsto_coeff_sum_smul _ h₀.le_jump_of_two_iterate_bounds
    have le : ∀ b, B b ≤ jump_1 (jump_1 B) b := fun b => (h₀.le_jump_of_two_iterate_bounds b).trans (h₁.le_jump_of_two_iterate_bounds b)
    generalize jump_1 (jump_1 B) = H at h₂ L₁ le hG
    have lt := h₂.weight_lt_of_boundary_bound (g + M + s₀)
    have hrel : bombieri_lang_height_condition g M (H (g + M + s₀)) := ideal_condition_mono_1 ((hB.relations (g + M) s₀ 0).trans (le _))
      (hR.2 M hM ((Dvd.intro_left _ rfl).trans hd))
    have lt₁ := h₂.weight_lt_of_boundary_bound (H (g + M + s₀))
    have lt₂ := h₂.weight_lt_of_boundary_bound (H (H (g + M + s₀)))
    have h_loc_11342 := h₂.weight_lt_of_boundary_bound (H (H (H (g + M + s₀))))
    obtain ⟨P, hP⟩ := polynomial_derivation_rank polynomial_factor_condition_holds_2 _ _ L₁ t₁ g M _ h_loc_9611 (by omega)
      (polynomial_family_condition_holds _ _ L₁ g M _ h_loc_9611 (by omega) hrel)
    refine ⟨_, by omega, ?_, framed_cone_of_polynomial_bounds _ _ L₁ t₁ (pair_of_derivation_basis _ _ L₀ t₀) g M _ P h_loc_9611 hP⟩
    refine le_trans (h₂.iterate_le_size_add_mul (i := 4) (j := 99 ^ 1) (by norm_num) le_rfl)
      ((h₂.iterate_pow_le_jump (by norm_num) _).trans (hG _))
  · intro g hg n
    refine ⟨(signed_level_bound g hg n).1, fun M hM hd τ hτ K K' _ _ _ _ _ i y w hy hw => ?_⟩
    refine ((signed_level_bound g hg n).2 M hM hd τ hτ K K' i y w hy hw).trans ?_
    beta_reduce
    gcongr
    exact (hB.frames g n M).trans (up 0 (by norm_num) _)

def derived_family_bound (M₃ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := generator_index genus_bound_4 (fun g n => 4 * signed_level_realization g (n + 1)) M₃

theorem matrix_bound_of_iterated_jump {B : ℕ → ℕ} (hB : UniformSectionFrameBounds B) (S : ModelLiftingPrinciples) {M₃ : ℕ → ℕ → ℕ} (hA : theta_locus_degree_and_height_conditions M₃) :
    uniform_matrix_bound (derived_family_bound M₃) fun g n M d => jump_1^[6] (jump_1^[3] B) (g + n + M + d) :=
  generator_index_bound_of_prime_power_window S (hB.good.prime_power_window_iterate_jump_1 3) (stable_lift_resolution_of_section_frames hB hA)

end w_arith.NatBounds.ArithmeticEstimates
