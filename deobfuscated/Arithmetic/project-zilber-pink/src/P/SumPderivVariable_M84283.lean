import P.ExistsGeometricBoundOfGenerators_M51020

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialFamilies
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1.PolynomialDegree_2
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem sum_pderiv_variable {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem eval_direction_variable_right {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    eval_with_direction c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [eval_with_direction, pderiv_X, Pi.single_apply]

theorem generic_point_directional_derivative (c : 𝓛.γ → k) (w : uniform_derivation_property 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    eval_with_direction c (exi_109 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, eval_nested_mv_polynomial c a (pderiv (.inr m) P) * ∑ l, aeval (exi_109 𝓛 a ξ) (pderiv l (exists_geometric_bound_of_generators 𝓛 a ξ m)) * w l := by
  classical
  have wed_100 : (fun n => eval_nested_mv_polynomial c (exi_109 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (exists_geometric_bound_of_generators 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [eval_nested_clear_denominators]
    exact aeval_generator_substitution 𝓛 a ξ c
  rw [lift, directional_eval_chain_rule, wed_100, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, directional_eval_left_variable, mul_zero, Finset.sum_const_zero, zero_add,
    directional_eval_rename_right, eval_nested_clear_denominators]

theorem tangent_recovers_coordinate {v : Matrix (Fin 𝓛.s) (Fin d) k} (wed_100 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (exi_109 𝓛 a ξ) (pderiv l (exists_geometric_bound_of_generators 𝓛 a ξ m)) * tangent_1 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [generator_image_eq_variable, sum_pderiv_variable, wed_100]
    rfl
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, variant_polynomial, sum_pderiv_variable, tangent_1, Sum.elim_inr,
      Equiv.apply_symm_apply, directional_derivative_coordinates]

theorem aeval_pderiv_rename_right (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    eval_nested_mv_polynomial c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, eval_nested_clear_denominators, aeval_rename]
  rfl

theorem tangent_annihilates_presentation_relation (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (wed_100 : coordinate_frame_condition 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : Variants_1 𝓛 a ξ) : eval_with_direction c (exi_109 𝓛 a ξ) (tangent_1 𝓛 a ξ v i) (presentation_relation 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [presentation_relation, generic_point_directional_derivative]
    simp only [tangent_recovers_coordinate ξ wed_100.1]
    exact wed_100.2 i u.1 u.2
  · rw [presentation_relation, eval_with_direction_sub, directional_eval_one_2, variant_polynomial, rename_X, eval_direction_variable_right]
    simp [tangent_1, directional_derivative_coordinates]
  · rw [presentation_relation, eval_with_direction_sub, generic_point_directional_derivative, variant_polynomial, rename_X, eval_direction_variable_right]
    simp only [tangent_recovers_coordinate ξ wed_100.1, aeval_pderiv_rename_right]
    simp [tangent_1, directional_derivative_coordinates]

end w_arith.RelativeForm_1.PolynomialFamilies
