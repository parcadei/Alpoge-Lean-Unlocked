import P.GradedCoefficientSystem_M40050

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

theorem integral_matrix_condition_19 : integral_matrix_uniform_bound := by
  intro ad cont_diff_at_smul_fderiv_apply bu bifiltration_and_deriv_compatibility_of_over re L Ω F _ _ _ _ _ _ t ht hg C
  have scaled_det_eq_of_mem_span := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨a2, -, ⟨r', e', s2, ite_101, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) ite_101
  choose S M hM hB _ using cont_diff_at_smul_fderiv_apply L Ω F t ht hg C
  have key : ∀ n ≥ (2 : ℤ), ∃ ψ : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 ψ ∧
      mul_volume_ball_le_lintegral_of_circle_average ψ = integer_index_transform n * weighted_subspace_height (C.ν 2) (C.X.R 2 0) - 13 * weighted_subspace_height (C.ν n) (C.X.R n 0) ∧
      ∀ (b : AbsoluteValueExtensionPoint L t) (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), IntegralProjectiveFamily C.X b.1 M' → S'.valuative_submodule_condition →
        ψ b = (13 * (n * (n - 1) / 2 : ℝ) - integer_index_transform n) * M'.lie_word_functional_of_graph_condition := by
    intro n hn
    obtain ⟨ana_103, -, ⟨r, e, exists_unit_intertwiner_2, li, -⟩, -⟩ := bu L Ω F t ht hg C n hn
    obtain ⟨valuation_nat_cast_eq_one_of_ne_zero, exi_145, -⟩ := dl.basis (C.ν n) r e (exists_unit_intertwiner_2 ▸ ana_103) li
    obtain ⟨τ, hτ⟩ := re L Ω F t ht hg C n hn r r' e e' ⟨li, exists_unit_intertwiner_2⟩ ⟨ite_101, s2⟩
    choose φ hφ _ using fun b => hτ b (S b) (M b) (hM b) (hB b)
    obtain ⟨un, is_term_sum, mul_idempotent_both⟩ := bifiltration_and_deriv_compatibility_of_over L Ω t ht τ φ hφ
    have sc : ∀ (c : ℝ) (χ : AbsoluteValueExtensionPoint L t → ℝ), Isn_100 χ → Isn_100 (c • χ) := fun c χ h =>
      scaled_det_eq_of_mem_span.map₂ (fun x _ => c * x) χ χ (by simp) h h
    have uniform_bound_self_adjoint_integral_matrix : ∀ χ χ' : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 χ → Isn_100 χ' → Isn_100 (χ + χ') := fun χ χ' h h' =>
      scaled_det_eq_of_mem_span.map₂ (fun x y => x + y) χ χ' (by simp) h h'
    refine ⟨(fun b => (φ b : ℝ)) + ((-13 : ℝ) • (fun b => eta_100 (compact_chart_density_gluing Ω (C.ν n b) e)) +
      (integer_index_transform n : ℝ) • fun b => eta_100 (compact_chart_density_gluing Ω (C.ν 2 b) e')), uniform_bound_self_adjoint_integral_matrix _ _ is_term_sum (uniform_bound_self_adjoint_integral_matrix _ _ (sc _ _ valuation_nat_cast_eq_one_of_ne_zero) (sc _ _ v2)), ?_, ?_⟩
    · rw [scaled_det_eq_of_mem_span.valuation_extension_condition_77.add _ _ is_term_sum (uniform_bound_self_adjoint_integral_matrix _ _ (sc _ _ valuation_nat_cast_eq_one_of_ne_zero) (sc _ _ v2)), scaled_det_eq_of_mem_span.valuation_extension_condition_77.add _ _ (sc _ _ valuation_nat_cast_eq_one_of_ne_zero) (sc _ _ v2),
        scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul _ _ valuation_nat_cast_eq_one_of_ne_zero, scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul _ _ v2, mul_idempotent_both, ← exi_145, ← d2, exists_unit_intertwiner_2, s2]
      ring
    · intro b S' M' h h'
      obtain ⟨ρ, h1, h2⟩ := hτ b S' M' h h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← un b ρ h1, h2]
      ring
  obtain ⟨ψ, mul_vec_eq_zero_of_det_ne_zero, -, h3⟩ := key 3 (by norm_num)
  have tot : ∀ (b : AbsoluteValueExtensionPoint L t) (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), IntegralProjectiveFamily C.X b.1 M' → S'.valuative_submodule_condition →
      M'.lie_word_functional_of_graph_condition = ψ b / 2 := fun b S' M' h h' => by
    rw [h3 b S' M' h h']
    norm_num [integer_index_transform]
  have del : ∀ b : AbsoluteValueExtensionPoint L t, delta L C.X b.1 = ψ b / 2 := fun b => by
    have : {s | ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M ∧ S.valuative_submodule_condition ∧ s = M.lie_word_functional_of_graph_condition} = {ψ b / 2} := by
      ext s
      refine ⟨fun ⟨S', M', h, h', hs⟩ => hs.trans (tot b S' M' h h'), fun hs => ⟨S b, M b, hM b, hB b, ?_⟩⟩
      rw [tot b _ _ (hM b) (hB b)]
      exact hs
    rw [delta, this, csInf_singleton]
  have sd : Isn_100 fun b : AbsoluteValueExtensionPoint L t => delta L C.X b.1 := by
    simpa only [del] using scaled_det_eq_of_mem_span.map₂ (fun x _ => x / 2) ψ ψ (by simp) mul_vec_eq_zero_of_det_ne_zero mul_vec_eq_zero_of_det_ne_zero
  refine ⟨sd, fun b S' M' h h' => (del b).trans (tot b S' M' h h').symm, fun n hn => ?_⟩
  obtain ⟨χ, -, m1, h1⟩ := key n hn
  have : χ = (13 * (n * (n - 1) / 2 : ℝ) - integer_index_transform n) • fun b : AbsoluteValueExtensionPoint L t => delta L C.X b.1 := by
    funext b
    rw [h1 b _ _ (hM b) (hB b), tot b _ _ (hM b) (hB b), Pi.smul_apply, del, smul_eq_mul]
  rw [this, scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul _ _ sd] at m1
  simp only [witt_homogeneous_certificate.mem_level_three_of_related, witt_homogeneous_certificate.la, witt_homogeneous_certificate.differential_anticommutes_with_action, integer_index_transform] at m1 ⊢
  push_cast at m1
  linear_combination m1 / 13

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
