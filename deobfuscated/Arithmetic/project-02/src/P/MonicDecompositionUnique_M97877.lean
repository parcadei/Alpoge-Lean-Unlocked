import P.PolynomialSpanOfDetNeZero_M80652
import P.EventuallySubalgebraLinearBound_M69476

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : GaloisEquivariantPlaneData k d}

theorem monic_decomposition_unique (hG : differential_field_hypothesis) (hF : differential_field_condition) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B)
    (hA : laurent_subalgebra_condition A γ) (hB : laurent_subalgebra_condition B γ') (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) {D D' : ℂ[X]}
    (hm : D.Monic) (hm' : D'.Monic) (hD : pair_decomposition_condition k φ D) (hD' : pair_decomposition_condition k (Subalgebra.inclusion i φ) D') :
    ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨b, c, hb, hc, h_loc_15673⟩ := hD
  obtain ⟨b', c', hb', hc', h_le_8275⟩ := hD'
  obtain ⟨M, hM⟩ := hb'.projective_matrix_descent fun a => Subalgebra.inclusion i (b a)
  have hfin := (hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).2.2.1
  have exists_mvpolynomial_of_bivariate : C c * D = C c' * D' * M.det ^ 2 := eq_of_cofinite_eval_eq <| by
    filter_upwards [h_loc_15673, h_le_8275, eventually_subalgebra_linear_bound hF i hA hB hk hφ hf b] with T h₁ h₂ h₃
    rw [eval_mul, eval_C, ← h₁, ← h₃, inner_product_change_basis (hfin T) hM, h₂, eval_mul, eval_mul, eval_C, eval_pow,
      mul_comm]
  have dif_105 : M.det ≠ 0 := fun h => mul_ne_zero (C_ne_zero.2 hc) hm.ne_zero (by simp [exists_mvpolynomial_of_bivariate, h])
  have hl := leadingCoeff_ne_zero.2 dif_105
  have h_loc_16179 : c = c' * M.det.leadingCoeff ^ 2 := by
    simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff exists_mvpolynomial_of_bivariate
  have hsum : ∀ q : Fin k → ℂ[X], ∑ a, aeval (Subalgebra.inclusion i φ) (q a) * Subalgebra.inclusion i (b a) =
      Subalgebra.inclusion i (∑ a, aeval φ (q a) * b a) := fun q => by
    simp only [map_sum, map_mul, aeval_algHom_apply]
  have hrank := hb'.polynomial_span_of_det_ne_zero hM dif_105 (Subalgebra.toSubmodule (A.comap B.val)) fun y =>
    ⟨fun hy => let ⟨q, hq⟩ := (hb ⟨y.1, hy⟩).exists; ⟨q, by rw [hsum, ← hq]; rfl⟩,
      fun ⟨q, hq⟩ => by rw [hq, hsum]; exact (∑ a, aeval φ (q a) * b a).2⟩
  refine ⟨M.det * C M.det.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv dif_105, ?_, ?_, fun y hy => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hc) ?_
    have h₁ : C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hl, C_1]
    rw [exists_mvpolynomial_of_bivariate, h_loc_16179, C_mul, C_pow]
    linear_combination (-(C c' * D' * M.det ^ 2) * (C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ + 1)) * h₁
  · rw [natDegree_mul_leadingCoeff_inv _ dif_105]
    exact (((hG.2 B γ' hB).2.2.1 A i _ hrank).1).plane_interpolation_bound hA
  · obtain ⟨q, hq⟩ := (hb' ⟨y, hy⟩).exists
    have h₁ := congrArg Subtype.val ((aeval_det_mul_eq_sum_update_row hM hq).trans (hsum _))
    rw [Subalgebra.coe_mul, coe_aeval_intermediate_field] at h₁
    rw [map_mul, aeval_C, mul_right_comm]
    exact A.mul_mem (h₁ ▸ (∑ a, aeval φ (M.updateRow a q).det * b a).2) (A.algebraMap_mem _)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
