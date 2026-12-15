module
public import P.IntegerIntegralCondition_M85453
public import P.IdealElementCondition_M95163
public import P.RegularElementInSpanModPrincipal_M11189
public import P.PrimeHeightGeTwoOfDimensionGap_M97562
public import P.FieldIdealCondition_M70346

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

open TensorProduct

theorem integral_integer_condition_of_field (h₁ : integral_estimate_condition_1)
    (h₂ : integral_bound_condition_1) : integer_integral_condition := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem ideal_ring_condition_of_pair (h₁ : mem_radical_of_ideal_element_condition)
    (h₂ : localized_span_eq_top_of_radical_powers) : ideal_polynomial_condition_1 := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem integral_ideal_condition_of_pair (h₁ : integral_ideal_condition)
    (h₂ : associated_prime_principal_height_one_reduction) : height_eq_one_of_associated_prime_principal :=
  h₂ h₁

theorem integral_ideal_of_submodule_bounds (h₁ : height_eq_one_of_associated_prime_principal)
    (h₂ : ideal_integrality_bound) (h₃ : integral_ideal_comparison) : regular_element_in_span_mod_principal := by
  intro k A _ _ _ _ _ _ _ σ χ h_mem_2244 h_arg_1575 hch₁ eva_108
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {h_arg_1575}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP h_loc_17346
    have hP1 : P.height = 1 := h₁ A h_arg_1575 P eva_108 hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => h_loc_17346 (Submodule.subset_span hx)
    have h2 := h_mem_2244 P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {h_arg_1575}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    eva_108 ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, h_mem_256, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, h_mem_256, hc0, hreg c h_mem_256 hcF⟩

theorem matrix_ideal_condition_of_ring (h₁ : ideal_integral_relation)
    (h₂ : integral_ideal_compatibility) : integral_ideal_extension_condition := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem integral_ideal_of_polynomial_conditions (h₁ : polynomial_order_hypothesis)
    (h₂ : polynomial_integral_condition) (h₃ : height_one_dimension_formula_of_integrality)
    (h₄ : two_le_height_of_integral_dimension_drop) : prime_height_ge_two_of_dimension_gap :=
  h₄ (h₃ h₁ h₂) h₂

theorem ideal_field_of_scalar_algebra (h₁ : ideal_height_condition_2) (h₂ : ideal_norm_condition_32)
    (h₃ : ideal_transfer_condition) (h : field_ideal_condition_1) : field_ideal_condition_2 :=
  h h₁ h₂ h₃

theorem ideal_field_of_ideal_ring (h₁ : field_ideal_condition_2) (h₂ : integral_ideal_extension_condition) :
    tensor_algebra_descent_of_denominators := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end w_arith.AbelianHeights_1.dedekind_fiber
