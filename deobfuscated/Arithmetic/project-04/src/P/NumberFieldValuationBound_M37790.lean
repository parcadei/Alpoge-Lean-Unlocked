import P.EffectiveFormBoundMono_M43362
import P.ExistsUniformTraceBound_M18476

namespace w_arith.HeightTransfer_1

open MvPolynomial NumberField Height Module AbcStatement_1 V.EffectiveForm_1

theorem number_field_valuation_bound_22 : number_field_valuation_condition_82 := by
  intro G₀ G G' le hL exists_bihomogeneous_coordinates height_bound_of_error_estimate g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_of_growth i g
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have hM := hd.1
  have hn := X.independent_germ_family_bound
  let P := complex_coordinate_relation_1.exi_114 X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), complex_coordinate_relation_1.filtration_polynomial_data X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => complex_coordinate_relation_1.filtration_coordinate_of_ne_zero w (X.parameter_coordinate_ne_zero i)
  have size : ∀ b, Alg_102 g (X.x ∘ X.T) (complex_coordinate_relation_1.filtration_polynomial_data X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := complex_coordinate_relation_1.filtration_polynomial_data_eq_coordinate X.one b
    rw [hc _ _ X.one]
    exact hX c
  have analytic_growth_bound_of_local_estimates : ∀ {s}, Bounded_1 g s → Bounded_1 (G^[5] g) (complex_coordinate_relation_1.map_coefficients_of_algebra_compatibility X.x s) := fun h =>
    effective_form_bound_mono (hG.up (hG.lev_100 (up 0) (by simp)) (by norm_num)) (complex_coordinate_relation_1.exists_uniform_eval_bound h)
  have quot : ∀ i, Quo_100 (G^[5] g) (complex_coordinate_relation_1.filtration_polynomial_data X.x X.x) (aeval X.x (p i) * q / X.hilbert_growth_and_card_bound (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : Alg_102 (G (G^[3] g)) X.reconstruction_field.y (aeval X.x (p i) * q / X.hilbert_growth_and_card_bound (X.x ∘ X.T) ^ m) := by
      refine (exists_bihomogeneous_coordinates.2.1 X.reconstruction_field _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, bounded_of_variable_or_constant,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [alg_111 (up 3) hs, alg_111 (up 3) (hX b)]
      · refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_rename_of_le (hd.2.2 i) _) (degree_coeff_bound_variable _)) (bounded_pow_1
          ((bombieri_lang_height_conjecture_holds_1 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => degree_coeff_bound_variable _).2 m))
        refine hG.lev_100 (hG.up (le_trans (by omega) two) (by norm_num)) (hG.mat_101 (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.growth_factor_eq_inv_prod]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have exi_138 : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.weight_lt_of_boundary_bound _).le
    rw [← h₅]
    exact exists_bihomogeneous_coordinates.2.2.2.2.1 X.reconstruction_field _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) exi_138),
      (Fintype.card_fin _).trans_le (le_trans (by omega) exi_138), fun b => alg_111 (le_trans (by omega) exi_138) (size b)⟩
      h₄ (P.integral_comparison_eq.ge trivial)
  have h₀ := complex_coordinate_relation_1.jacobian_power_relation_specialization hy
  have h₁ := complex_coordinate_relation_1.period_jacobian_relation hy X.one
  have key := height_bound_of_error_estimate (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => complex_coordinate_relation_1.map_coefficients_of_algebra_compatibility X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact alg_111 (up 5) (size b),
      fun j => analytic_growth_bound_of_local_estimates (hd.2.1 j).2⟩, hG.up (hG.lev_100 (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := complex_coordinate_relation_1.exists_chart_for_parameter_fiber X.one O b hb
      obtain ⟨u, u₁, finite_index_system_data, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at finite_index_system_data, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => analytic_growth_bound_of_local_estimates (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (complex_coordinate_relation_1.map_coefficients_of_algebra_compatibility X.x (p i)) = _ from complex_coordinate_relation_1.aeval_map_coefficients (fun _ h => h) _]
      field_simp)
    F (complex_coordinate_relation_1.filtration_polynomial_data X.x y) (complex_coordinate_relation_1.derivation_minor_specialises hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.apply_le_iterate_succ (hG.lev_100
    (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 5 _))))
  refine key.imp (fun h => exceptional_mono_1 (hL.le hb (by norm_num)) (by rwa [comp] at h)) fun h => ?_
  have hc : P.projective_height_1 (complex_coordinate_relation_1.filtration_polynomial_data X.x y) = count_1 B e y / d := by
    simp only [Pair.projective_height_1, count_1, P, complex_coordinate_relation_1.aeval_map_coefficients h₀, complex_coordinate_relation_1.exists_lt_filtration_valuation_iff _ X.one h₀ h₁]
    rfl
  simp only [complex_coordinate_relation_1.aeval_map_coefficients h₀] at h
  rw [hc, complex_coordinate_relation_1.log_height_filtration_data h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.mat_101 ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * (count_1 B e y + Real.log |(discr F : ℝ)|) +
    (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y + d * G₀ (G^[5] g + d) ≤ _ by linarith))
  field_simp
  ring

end w_arith.HeightTransfer_1
