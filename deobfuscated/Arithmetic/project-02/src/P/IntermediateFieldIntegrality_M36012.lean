import P.AdmissibleSubobjectAction_M14858
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem intermediate_field_integrality_37 : intermediate_field_integrality_27 := by
  intro hA hB hM hP hS hc hpo blo_104 hL hK L Ω F _ _ _ _ _ _ t hb hg C h_loc_15676 r d₀ d a₀ a hs
  have left_mul_linear_map := hA.mean L Ω t hb
  have inst_normalized_inverse_data_linear := hA.degree L Ω t hb F F F
  have hI := left_mul_linear_map.valuation_extension_condition_77
  obtain ⟨hν, hh, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨h_arg_2203, -, -⟩ := hM L Ω F t hb hg C
  obtain ⟨hka, hde, -, -⟩ := hP L Ω F t hb hg C
  obtain ⟨sc, com_124⟩ := hc L Ω t hb C.N
  obtain ⟨wed_100, -, ⟨f, hf, hft⟩, ⟨e, he⟩, hj⟩ := blo_104 L Ω F t hb hg C r d₀ d a₀ a hs
  obtain ⟨hi, hj0, -⟩ := hj e he
  have hl := hL L Ω F t hb hg C r d₀ d a₀ a hs h_loc_15676 e he
  obtain ⟨sum_mul_map_sub_sum, mv, -, -⟩ := inst_normalized_inverse_data_linear.basis (C.ν 2) _ e (he ▸ hν) hi
  rw [he] at mv
  obtain ⟨sj, exists_uniform_theta_exponent⟩ := left_mul_linear_map.product _ hj0
  have lin : ∀ (x y : ℝ) (φ ψ : AbsoluteValueExtensionPoint L t → ℝ), Isn_100 φ → Isn_100 ψ →
      Isn_100 (fun b => x * φ b + y * ψ b) ∧ mul_volume_ball_le_lintegral_of_circle_average (fun b => x * φ b + y * ψ b) = x * mul_volume_ball_le_lintegral_of_circle_average φ + y * mul_volume_ball_le_lintegral_of_circle_average ψ := by
    intro x y φ ψ h1 h2
    refine ⟨left_mul_linear_map.map₂ (fun u v => x * u + y * v) φ ψ (by simp) h1 h2, ?_⟩
    rw [← hI.smul x φ h1, ← hI.smul y ψ h2]
    exact hI.add (x • φ) (y • ψ) (left_mul_linear_map.map₂ (fun u _ => x * u) φ φ (by simp) h1 h1)
      (left_mul_linear_map.map₂ (fun u _ => y * u) ψ ψ (by simp) h2 h2)
  obtain ⟨s1, m1⟩ := lin 1 (-1) _ _ sum_mul_map_sub_sum sj
  obtain ⟨s2, dot_product_singleton_words⟩ := lin 1 (-1) _ _ s1 sc
  have e2 : (fun b => 1 * (1 * eta_100 (compact_chart_density_gluing Ω (C.ν 2 b) e) + -1 * eta_100 (b.1 (exists_section_derivative_matrix C.X a₀ a e))) + -1 * iff_exists_bounded_block_data C.N b) =
      local_derivation_defect C a₀ a e := by
    funext b
    simp only [local_derivation_defect]
    ring
  rw [e2] at s2 dot_product_singleton_words
  rw [m1, ← mv, exists_uniform_theta_exponent, com_124] at dot_product_singleton_words
  have slope := hS L Ω F t hb hg C (le_trans (by norm_num) h_loc_15676) wed_100 _ s2 fun b => (hl b).1
  have hk : C.mem_level_three_of_related = 12 * ((weighted_subspace_height (C.ν 2) (C.X.R 2 0) + C.differential_anticommutes_with_action) / 13) - C.differential_anticommutes_with_action := rfl
  have hd : mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => delta L C.X b.1) = C.differential_anticommutes_with_action := rfl
  obtain ⟨sd, dyadic_quadratic_valuation_bound⟩ := inst_normalized_inverse_data_linear.drop_eq _ _ _ hν hh
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, ad_cube_apply_eq_ad_apply⟩ := lin (2000 * 10 ^ 12) (-4000) _ _ h_arg_2203 s2
  have h3 := hI.mono left_mul_linear_map.both sd mul_vec_eq_zero_of_det_ne_zero fun b => ((hl b).2.1).trans (le_of_eq (by ring))
  obtain ⟨determinant_product_equations_of_pos, number_field_polynomial_data_2⟩ := lin (10 ^ 12) (-1) _ _ h_arg_2203 s2
  obtain ⟨det_102, core_condition_22⟩ := lin 1 1 _ _ sc determinant_product_equations_of_pos
  have h5 := hK L Ω F t hb (C.hat 2) _ f _ hh hft det_102 fun b v wed_100 => by
    rw [hf v wed_100]
    refine ((hl b).2.2 v wed_100).trans (mul_le_mul (le_of_eq ?_) (by exact_mod_cast (hle b v wed_100).1) (by positivity)
      (by positivity))
    congr 1
    ring
  have hW : Submodule.span Ω {q | q ∈ C.X.R 2 0 ∧ translated_coordinate_estimate C.X a₀ q = 0} = C.X.R 2 0 ⊓ LinearMap.ker f := by
    rw [← Submodule.span_eq (C.X.R 2 0 ⊓ LinearMap.ker f)]
    congr 1
    ext q
    exact and_congr_right fun hq => by simp [hf q hq]
  rw [ad_cube_apply_eq_ad_apply, hd, ← dyadic_quadratic_valuation_bound] at h3
  rw [core_condition_22, number_field_polynomial_data_2, com_124, hd] at h5
  rw [hW]
  refine ⟨by linarith, by linarith, by linarith, fun b i q hq h0 => ?_⟩
  obtain ⟨-, ⟨w, hw, hwu⟩, -⟩ := left_mul_linear_map.eventually_norm_sub_fderiv_le_second_variable C.N b
  simpa [h0] using (hpo L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu q hq).2 i

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
