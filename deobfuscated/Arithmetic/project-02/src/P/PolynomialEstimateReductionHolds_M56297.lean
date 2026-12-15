import P.PolynomialConditionOfAbsoluteCompatibi_M98970
import P.NumberFieldExtensionConditionHolds_M46365

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height
open w_arith.dyadic_derivation_condition.FinitePlaces_1 w_arith.dyadic_derivation_condition.AlgebraicPoint

namespace w_arith.ValuedFieldExtensions_1

theorem polynomial_estimate_reduction_holds : polynomial_estimate_reduction := by
  classical
  intro h_arg_6134 valued_field_algebra_criterion smooth h_arg_9910 complex_coordinate_domain h_arg_5569 L K _ _ _ _ _ X Δ n E Y commuting_matrix_polynomial_relation hgt
  have h_loc_1637 : projective_image_condition X := commuting_matrix_polynomial_relation.2.1
  obtain ⟨h_ne_zero_726, p, -, h_loc_16582, -⟩ := id hgt
  obtain ⟨m, τ, f, htf⟩ := ((h_arg_6134 L K X Δ n commuting_matrix_polynomial_relation).2 E p h_ne_zero_726 h_loc_16582).1 hgt
  have hlo_133 : Δ.projective_tuple_condition_1 m (fun a => (τ a : K)) fun i => (f i : K) := (valued_field_algebra_criterion L K X Δ n p m _ _ commuting_matrix_polynomial_relation).1 htf
  obtain ⟨r, t, BoundedCentralizerWitness, G₀, hti, hT₀, hbound⟩ :=
    polynomial_condition_of_absolute_compatibility h_arg_9910 L K X Δ p m E τ f (Finset.univ.image fun i => Y.x i / Y.x 0) h_loc_16582 hlo_133
  haveI hr : IsEmpty (Fin r) := ⟨fun i => hti.transcendental i (Algebra.IsAlgebraic.isAlgebraic (t i))⟩
  obtain ⟨G, g, hG, h_loc_18931, hbo⟩ := complex_coordinate_domain L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X h_loc_1637
  let aeval_congruence_differentiability_condition : Finset K := BoundedCentralizerWitness ∪ G₀.image (fun a : E => (a : K)) ∪ Finset.univ.image (fun i => (Y.x i : K)) ∪
    Finset.univ.image (fun symmetric_lift_of_box : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn symmetric_lift_of_box.1 symmetric_lift_of_box.2))
  obtain ⟨A₁, hA₁⟩ := h_arg_9910 L K (Set.range X.x) aeval_congruence_differentiability_condition
  refine ⟨G, g, A₀ ∪ A₁, hG, h_loc_18931, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hbound d
  refine ⟨(Y.M + 1) * |C| * (1 + d), fun F _ _ _ hd hA S y Q hcp hmaps h_loc_4582 => ?_⟩
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_4892 := hA₁ F fun a ha => hA a (Finset.mem_union_right _ ha)
  have h_loc_20176 : ∀ a ∈ aeval_congruence_differentiability_condition, a ∈ projective_image_subfield X F := fun a ha =>
    mem_coordinate_field_of_mem_adjoin ((h_loc_4892 a ha).1 (by rw [X.integral_comparison_eq]; trivial))
  obtain ⟨B, φ, center_eq_comap_1⟩ := hA₀ F (fun a ha => hA a (Finset.mem_union_left _ ha)) y hcp.1
  set s : FieldValuedPoint K F := ⟨B, φ⟩ with hs
  have h_loc_23425 : projective_image_specialization_condition X s.A s.φ y := center_eq_comap_1
  obtain ⟨T, h_loc_14135, hme_102⟩ := h_arg_5569 F S
  have co_mul_vec_eq_map_of_real_mul_vec : admissible_value_vector Δ T y := hme_102 L K X Δ y hcp
  set z := comp (canonical_field_point_1 F) s with hz
  have h_analytic_18 : ∀ a ∈ s.A, a ∈ z.A := fun a ha => mem_composite_valuation_iff.2 ⟨ha, Subring.mem_top _⟩
  have bounded_specialize_integer_variables : ∀ a, z.val a = s.val a := fun a => by rw [hz, comp_val_apply, base_field_val_apply]
  have hlo_168 : ∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.transform_graded_equations.PointTransferHypotheses z w := fun w hw =>
    number_field_extension_condition_holds_1 L K X Δ F F s (canonical_field_point_1 F) y T w h_loc_23425 co_mul_vec_eq_map_of_real_mul_vec (locally_scaled_valuation F)
      (fun j l => h_loc_20176 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
      (fun c hc => ⟨Subring.mem_top c, by rw [base_field_val_apply]; exact hw c hc⟩)
  have h_mem_1416 : dyadic_derivation_condition.finite_point_condition z BoundedCentralizerWitness := fun a ha => by
    rcases h_loc_23425.1 a (h_loc_20176 a (by simp [aeval_congruence_differentiability_condition, ha])) with h | ⟨h, h0⟩
    · exact Or.inl (h_analytic_18 a h)
    · exact Or.inr ⟨h_analytic_18 _ h, by rw [bounded_specialize_integer_variables, val_eq_hom_of_mem s h]; exact h0⟩
  obtain ⟨h_ne_zero_368, h_arg_12486, h_loc_2708⟩ := hbo F B φ y (algebraMap F L ∘ Q) hcp.1 center_eq_comap_1 hmaps h_loc_4582
  have h_mem_1605 : ∀ a ∈ G₀, (a : K) ∈ z.A := fun a ha => h_analytic_18 _ (h_arg_12486 a ha (h_loc_20176 _ (by simp [aeval_congruence_differentiability_condition, ha])))
  have hq : ∀ q : ℚ, (q : K) ∈ z.A := fun q => by
    have e : (q : K) = algebraMap L K (algebraMap F L (q : F)) := by rw [map_ratCast, map_ratCast]
    rw [e]
    exact h_analytic_18 _ (h_loc_23425.constant_mem_and_eval (q : F)).1
  have h_ne_zero_1011 : Q 0 ≠ 0 := fun h => h_ne_zero_368 (by simp [h])
  have wed_100 : ∀ i, z.val ((Y.x i / Y.x 0 : E) : K) = Q i / Q 0 := fun i => by
    have e1 : ((Y.x i / Y.x 0 : E) : K) = (Y.x i : K) := by rw [Y.x_zero, div_one]
    obtain ⟨h, hQi⟩ := h_loc_2708 i (h_loc_20176 _ (by simp [aeval_congruence_differentiability_condition]))
    have e2 : Q i = Q 0 * s.val (Y.x i : K) :=
      (algebraMap F L).injective (by rw [map_mul, val_eq_hom_of_mem s h]; exact hQi)
    rw [e1, bounded_specialize_integer_variables, e2, mul_div_cancel_left₀ _ h_ne_zero_1011]
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := log_abs_number_field_discr_nonneg_1 F
  have hW : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun w _ => Real.log_nonneg (one_lt_abs_norm_height_one w).le
  have h_le_7770 : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hT : ∑ c ∈ T, logHeight₁ c ≤ d * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [← hd]
    exact h_loc_14135
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_loc_5629 : ∀ i, logHeight₁ (Q i / Q 0) ≤ |C| * (1 + d) *
      (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := fun i => by
    have h1 := hC F z T hd h_mem_1416 h_mem_1605 hq hlo_168 (Y.x i / Y.x 0)
      (hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [wed_100] at h1
    have h_loc_24386 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c := by positivity
    have h_le_8419 : 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c ≤ (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := by
      nlinarith
    calc logHeight₁ (Q i / Q 0) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) := h1
      _ ≤ |C| * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_loc_24386
      _ ≤ |C| * ((1 + d) * (1 + Real.log |(discr F : ℝ)| +
          ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul_of_nonneg_left h_le_8419 (abs_nonneg _)
      _ = _ := by ring
  have h_loc_18077 : Q = Q 0 • fun i => Q i / Q 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc logHeight Q = logHeight (fun i => Q i / Q 0) := by
        conv_lhs => rw [h_loc_18077]
        exact logHeight_smul_eq_logHeight _ h_ne_zero_1011
    _ ≤ ∑ i, logHeight₁ (Q i / Q 0) := dyadic_derivation_condition.ArithmeticPolynomial_3.log_height_le_sum_log_height _
    _ ≤ ∑ _i : Fin (Y.M + 1), |C| * (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) :=
        Finset.sum_le_sum fun i _ => h_loc_5629 i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end w_arith.ValuedFieldExtensions_1
