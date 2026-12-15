module
public import P.MapPolynomialFamilyComp_M57794

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.GaloisResidues

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem truncation_bounded (y : h.W.M.F) {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (b : ℕ) : weighted_atlas_transform.is_bounded_integral_filtration (y.prime_weight_bound_of_uniform_estimate (b : ℝ≥0)) b := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [Mri_100.truncated_filtration_step, NNReal.coe_natCast]
    have hca : a ≤ ((⌈a⌉ : ℤ) : ℝ) := Int.le_ceil a
    by_cases h1 : a ≤ -(b : ℝ)
    · have h2 : ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := by
        have : ⌈a⌉ ≤ -(b : ℤ) := Int.ceil_le.2 (by push_cast; exact h1)
        exact_mod_cast this
      simp [h1, h2]
    · have h4 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := not_le.2 (by have := not_le.1 h1; linarith)
      by_cases h3 : a ≤ (b : ℝ)
      · have h5 : ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := by
          have : ⌈a⌉ ≤ (b : ℤ) := Int.ceil_le.2 (by push_cast; exact h3)
          exact_mod_cast this
        simp [h1, h3, h4, h5, hy.1 a]
      · have h5 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := not_le.2 (by have := not_le.1 h3; linarith)
        simp [h1, h3, h4, h5]
  · simp [Mri_100.truncated_filtration_step]
  · rw [Mri_100.truncated_filtration_step]
    simp only [NNReal.coe_natCast]
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 (by linarith))]

theorem weight_parity_of_scaling (y : h.W.M.F) (hy : h.type_a_weight_parity_condition y) (c : ℝ≥0) : h.type_a_weight_parity_condition (y.prime_weight_bound_of_uniform_estimate c) := by
  refine ⟨?_, fun a => ?_⟩
  · refine ((hy.1.insert ⊤).insert ⊥).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [Mri_100.truncated_filtration_step]
    split_ifs
    · simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · simp
  · rw [Mri_100.truncated_filtration_step]
    split_ifs
    · exact int_102.GeneratedSublattice.gen h.W.top_mem_place_system
    · exact hy.2 a
    · exact int_102.GeneratedSublattice.bot Unit

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.GaloisResidues
