import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem nonnegative_absolute_value_estimate : absolute_value_extension_condition_23 := by
  intro cartan_sum_bracket_generators ce K _ A
  have al := cartan_sum_bracket_generators.alg K A
  have local_congruence_of_intertwining := cartan_sum_bracket_generators.mon K A
  have tr := cartan_sum_bracket_generators.trop K A
  have h1 (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K) (hb : ∀ i, b i ∈ A) (hξ : ∀ j, ξ j ∈ A) (j) :
      Mat_100 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j :=
    local_congruence_of_intertwining.pow _ w (local_congruence_of_intertwining.inf _ _ fun l => local_congruence_of_intertwining.atom _ (al.sub _ _ (al.atom _ (hξ j)) (al.atom _ (hb l))))
  refine ⟨h1, fun S z ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility, number_field_eq⟩ => ?_⟩
  have sub (f g) (hf : EvenFourPointInequality A f) (hg : EvenFourPointInequality A g) : EvenFourPointInequality A fun τ => f τ - g τ := by
    simpa [sub_eq_add_neg] using tr.add _ _ hf (tr.neg _ hg)
  have mul (f) (c : ℝ) (n : ℤ) (h : c = n) (hf : EvenFourPointInequality A f) : EvenFourPointInequality A fun τ => c * f τ := h ▸ tr.int f n hf
  have h2 (n) : EvenFourPointInequality A fun τ => coordinate_pow_mem_of_homogeneous_system τ.v (z.map τ.φ).b (z.map τ.φ).u n :=
    tr.log _ (local_congruence_of_intertwining.sup _ _ fun q => local_congruence_of_intertwining.sup _ _ fun σ => local_congruence_of_intertwining.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (dot_product_singleton_words _ _)) (al.atom _ (dot_product_singleton_words _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (ν) : EvenFourPointInequality A fun τ => (z.map τ.φ).prime_ideal_extension_step τ.v ν := by
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (number_field_eq ν)
      fun w j => h1 _ _ w _ _ m1 ad_cube_apply_eq_ad_apply j
    exact tr.add _ _ (tr.add _ _ (mul _ _ (2 * S.g - 2) (by simp) (sub _ _ (tr.add _ _ c1 (h2 _)) (h2 _)))
      (mul _ _ (3 * (ν : ℕ)) (by simp) (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (local_congruence_of_intertwining.atom _ (al.atom _ (number_field_eq ν).1)))))))
      (mul _ _ S.A (by simp) c2)
  have h4 : EvenFourPointInequality A fun τ => (z.map τ.φ).submodule_dimension_bound_of_span τ.v :=
    tr.min _ _ (mul _ _ (2 * S.g - 2) (by simp) (h2 _)) (tr.inf _ _ h3)
  exact ⟨h4, sub _ _ (tr.add _ _ (mul _ _ (S.m.choose 2) (by simp [Nat.cast_choose_two]) h4)
    (tr.log _ (cartan_sum_bracket_generators.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (linear_independence_eq i j)) (h1 _ _ _ _ _ m1 number_field_polynomial_data_2)).1))
    (tr.log _ (cartan_sum_bracket_generators.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (analytic_compatibility i j)) (h1 _ _ _ _ _ m1 core_condition_22)).1)⟩

end w_arith.ValuedFieldExtensions_5.Data_1
