import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem global_height_condition_holds : global_height_condition_4 := by
  intro cartan_sum_bracket_generators S K _ A z ν ω ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility⟩ hω
  have al := cartan_sum_bracket_generators.alg K A
  have local_congruence_of_intertwining := cartan_sum_bracket_generators.mon K A
  have a0 : NaturalScalarFamilyCondition A fun _ => 0 := by simpa using al.nat 0
  have a1 : NaturalScalarFamilyCondition A fun _ => 1 := by simpa using al.nat 1
  have h1 (i t) : NaturalScalarFamilyCondition A fun τ => (z.map τ.φ).exists_finite_bihomogeneous_relations ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (ad_cube_apply_eq_ad_apply _ _).1) (al.atom _ (ad_cube_apply_eq_ad_apply _ _).2))
        (al.mul _ _ (al.atom _ (ad_cube_apply_eq_ad_apply _ _).1) (al.atom _ (ad_cube_apply_eq_ad_apply _ _).2))) (al.atom _ (number_field_polynomial_data_2 _ _))
    · simp only [OppositeUnipotentFactorization.exists_finite_bihomogeneous_relations, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (dot_product_singleton_words _ _)) (al.atom _ (core_condition_22 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (linear_independence_eq _ _))
  have h2 (i t) : NaturalScalarFamilyCondition A fun τ => (z.map τ.φ).enumerate_value_tests ν i t := by
    rcases t with t | t
    · simp only [OppositeUnipotentFactorization.enumerate_value_tests, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      exacts [a1, a0]
    · refine al.det _ _ fun j l => ?_
      simp only [Matrix.updateCol_apply]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (dot_product_singleton_words _ _)) (al.atom _ (core_condition_22 _ _)), h1 _ _]
  have h3 (t) : Mat_100 A fun τ => (z.map τ.φ).polynomial_parameter_weight τ.v ν t := by
    rcases t with t | t
    exacts [local_congruence_of_intertwining.one, local_congruence_of_intertwining.inv _ (cartan_sum_bracket_generators.mat K _ A _ _ (fun _ => 1) h1 fun _ => local_congruence_of_intertwining.one).1]
  have h4 {r} (M : Matrix (Fin r) (Fin S.M) K) (h : ∀ i j, M i j ∈ (A : Set K)) (w) :
      Mat_100 A fun τ => valuation_scale τ.v (M.map τ.φ) (ω τ w) :=
    (cartan_sum_bracket_generators.mat K _ A _ (fun τ => M.map τ.φ) (fun τ => ω τ w) (fun i j => al.atom _ (h i j)) (hω w)).2.1
  exact ⟨(cartan_sum_bracket_generators.trop K A).log _ (local_congruence_of_intertwining.max _ _ local_congruence_of_intertwining.one (local_congruence_of_intertwining.sup _ _ fun a =>
      (cartan_sum_bracket_generators.mat K _ A _ _ _ h2 h3).2.2 (fun τ => (z.map τ.φ).p a) fun i => al.atom _ (analytic_compatibility a i))),
    (cartan_sum_bracket_generators.trop K A).log _ (local_congruence_of_intertwining.mul _ _ (local_congruence_of_intertwining.mul _ _ (local_congruence_of_intertwining.mul _ _ (local_congruence_of_intertwining.mul _ _ (h4 _ dot_product_singleton_words _) (h4 _ (fun i j => (ad_cube_apply_eq_ad_apply i j).1) _))
      (h4 _ number_field_polynomial_data_2 _)) (h4 _ core_condition_22 _)) (h4 _ linear_independence_eq _))⟩

end w_arith.ValuedFieldExtensions_5.Data_1
