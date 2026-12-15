import P.NormalizedWeightCoordinates_M44318

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t

variable {C : BlockMatrixModel K t} {μ φ a δ : complex_function_subalgebra K t}
namespace NormalizedWeightCoordinates

theorem normalized_fourth_power_expansion (N : NormalizedWeightCoordinates C μ φ a δ) : C.z ^ 4 - 1 =
    μ ^ 4 * (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4 : complex_function_subalgebra K t) := by
  rw [N.hz]
  linear_combination (μ * a * (2 + μ ^ 4 * φ ^ 8) + 3 * μ ^ 2 * a ^ 2 + μ ^ 3 * a ^ 3 * (2 + μ ^ 4 * φ ^ 8)) * N.two

theorem matrix_transform_bound_mono_1 (N : NormalizedWeightCoordinates C μ φ a δ) : ∃ r, C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 = μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) := by
  obtain ⟨r, hr⟩ := quartic_sum_identity μ (φ ^ 8) a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  exact ⟨r, by linear_combination hr + μ ^ 2 * r * N.two⟩

theorem shear_error_le_max (N : NormalizedWeightCoordinates C μ φ a δ) (k₀ : A) :
    o153732 (symmetric_shear_conjugation C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p)) ≤
      max (o153732 (μ ^ 8 * φ ^ 4)) (o153732 (C.p - k₀ * C.x * C.z)) := by
  obtain ⟨r, he⟩ := N.matrix_transform_bound_mono_1
  have hP := N.normalized_fourth_power_expansion
  have e1 : symmetric_shear_conjugation C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p) =
      μ ^ 8 * φ ^ 4 * ((δ ^ 4 + φ ^ 4 * μ ^ 2 * r) *
        (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4) * C.p) +
      (C.x ^ 4 * T ^ 4 - C.z ^ 4) * (C.p - k₀ * C.x * C.z) := by
    unfold symmetric_shear_conjugation
    linear_combination (C.z ^ 4 - 1) * C.p * he + μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) * C.p * hP
  rw [e1]
  exact prime_linear_presentation_add ((mul_le_left_1 _ _).trans (le_max_left _ _)) ((mul_measure_le_right _ _).trans (le_max_right _ _))
end NormalizedWeightCoordinates

end w_arith.ValueGroupArithmetic
