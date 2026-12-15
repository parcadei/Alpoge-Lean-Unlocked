import P.WeightedIrreducibilityBounds_M10298
import P.ProjectionOfGeneralPosition_M11732
set_option autoImplicit false

theorem CanonicalHeights_1.P.exists_nontrivial_integral_dependence : CanonicalHeights_1.prime_ramification_condition := by
  intro ι Z _ y S k₀ m N J hy hS
  have : Infinite CanonicalHeights_1.Q := Infinite.of_injective (Nat.cast : ℕ → CanonicalHeights_1.Q) Nat.cast_injective
  have : Nonempty S := hS.to_subtype
  have hy' : ∀ z : S, (fun z : S => y z) z ≠ 0 := fun z => hy z
  have hr : ∀ e, CanonicalHeights_1.exi_111 e y S = Module.finrank CanonicalHeights_1.Q (CanonicalHeights_1.P.PolynomialExpansion_12.polynomial_evaluation_span e fun z : S => y z) := fun e => rfl
  have scaled_corrections_mem_valuation_subring := fun e => CanonicalHeights_1.P.PolynomialExpansion_12.hilbert_function_bounds (fun z : S => y z) hy' e
  refine ⟨fun e => ?_, fun hN blo_104 => ?_⟩
  · simp only [hr]
    exact scaled_corrections_mem_valuation_subring e
  · obtain ⟨i, hi, h⟩ := CanonicalHeights_1.P.PolynomialExpansion_12.dual_tangent_relation (fun i => CanonicalHeights_1.exi_111 (k₀ + i * m) y S) N J hN
      (by simp only [hr]; exact (scaled_corrections_mem_valuation_subring _).1)
      (lt_of_le_of_lt (by simp only [hr]; exact (scaled_corrections_mem_valuation_subring _).2.2) blo_104)
    refine ⟨i, hi, ?_⟩
    have h' : N * CanonicalHeights_1.exi_111 (k₀ + (i + 1) * m) y S ≤ (N + 1) * CanonicalHeights_1.exi_111 (k₀ + i * m) y S := h
    have e1 : k₀ + (i + 1) * m = k₀ + i * m + m := by ring
    rw [e1] at h'
    exact h'
