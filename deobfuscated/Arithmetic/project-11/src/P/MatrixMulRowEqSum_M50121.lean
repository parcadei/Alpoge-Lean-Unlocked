import P.AbsoluteValueOfGaloisModel_M25305

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open Polynomial NumberField IsDedekindDomain NumberFieldPolynomials_7.dedekind_domain_field_condition_2

private theorem fiber_sum_zero (coefficient_linear_map_3 : galois_model_extension_condition) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F) :
    dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ (0 : Fin d → ℚ) = 0 := by
  have h := coefficient_linear_map_3 F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem fiber_sum_linear_combination (coefficient_linear_map_3 : galois_model_extension_condition) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using fiber_sum_zero coefficient_linear_map_3 x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coefficient_linear_map_3 F d x₀ (c a) (u a), ih]

private theorem matrix_mul_row_eq_sum {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem embedding_matrix_identity (coefficient_linear_map_3 : galois_model_extension_condition) {F L : Type} [Field F] [NumberField F]
    [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) :
    embedding_evaluation_matrix x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * embedding_evaluation_matrix x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [embedding_evaluation_matrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Rat.coe_castHom]
  rw [matrix_mul_row_eq_sum, fiber_sum_linear_combination coefficient_linear_map_3 x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem dedekind_global_hypothesis_holds : dedekind_global_hypothesis_1 := by
  intro coefficient_linear_map_3 F L _ _ _ _ d s x₀ ψ C v
  rw [embedding_matrix_identity coefficient_linear_map_3, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
