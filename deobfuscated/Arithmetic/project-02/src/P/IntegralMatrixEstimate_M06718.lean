import P.IntegralMatrixBound_M31025

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem integral_matrix_estimate_2 : integral_matrix_criterion_7 := by
  intro cl co la definable_eq is_semisimple_ad_of_commuting sg L ι _ S f π D z N hD hp
  have := (S.has_100 S.pos.some).field_identity_eq
  let α : (∀ i, S.K i) → S.monodromy_comparison_condition → ℤ → L := fun g β i => β.2.exists_nonzero_coeff_expansion (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(automorphy_factor_action (α 1) (α (x * f)) + automorphy_factor_action (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := is_semisimple_ad_of_commuting L S n z fun β => (hp β).1
  choose T hT auxiliary_polynomial_substitution_1 using hT
  obtain ⟨Γ, admissible_polynomial_family_estimate⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
  have := definable_eq L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ admissible_polynomial_family_estimate (auxiliary_polynomial_substitution_1 f) (auxiliary_polynomial_substitution_1 1) (auxiliary_polynomial_substitution_1 x) (auxiliary_polynomial_substitution_1 (x * f))
    (LinearMap.ext fun g => funext fun i => by
      simpa [hT, coordinate_power_transform] using h_arg_3240.split la (S.X i) n (f i) (g i))
    (fun β i hi => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2 i (by convert hi)) (by
      convert hτ using 1
      simp only [monodromy_family_condition, finite_expansion_condition, hY, hT, comparison_value])
  simp only [comparison_value]
  push_cast at this ⊢
  linear_combination this / 6

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
