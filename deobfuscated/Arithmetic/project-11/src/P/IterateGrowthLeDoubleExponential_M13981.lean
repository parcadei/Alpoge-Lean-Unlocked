import P.ModelLiftingPrinciples_M62208
import P.EffectiveFormBoundMono_M28820
import P.ScaledSpanPowMulMem_M60619

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open Fintype (card)

namespace abs_value_comparison_at_odd_genus_bound

theorem iterate_growth_le_double_exponential (h : ℕ) :
    ∀ k : ℕ, 16 * (CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.scaled_span_pow_mul_mem^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := iterate_growth_le_double_exponential h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.scaled_span_pow_mul_mem^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.scaled_span_pow_mul_mem
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem iterated_span_bound {d g : ℕ} (hd : d ≤ g) :
    CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.scaled_span_pow_mul_mem^[d] (2 * g + 1) ≤ iterated_square_genus_bound (2 * g + 1) := by
  have h₁ := iterate_growth_le_double_exponential (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold iterated_square_genus_bound
  calc CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.scaled_span_pow_mul_mem^[d] (2 * g + 1) ≤
        16 * (CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.scaled_span_pow_mul_mem^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end abs_value_comparison_at_odd_genus_bound

theorem nonarchimedean_estimate : abs_value_comparison_at_odd_genus_bound := by
  intro exists_bihomogeneous_coordinates roots g d σ _ x hd hx
  have hH : Bounded_1 (2 * g + 1) (CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.auxiliary_graph_polynomial x) :=
    CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.effective_form_bound_mono exists_bihomogeneous_coordinates
        (by omega) (CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.auxiliary_graph_polynomial_bounded exists_bihomogeneous_coordinates x hx)
  obtain ⟨R, hR, com_102⟩ := CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.exists_bounded_representative_of_iteration exists_bihomogeneous_coordinates roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.auxiliary_graph_polynomial x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, co_mul_vec_eq_map_of_real_mul_vec, -⟩ :=
      exists_bihomogeneous_coordinates σ (Fin d) (CountingFieldsBounds_1.PolynomialNorms.absolute_value_lift_3.scaled_span_pow_mul_mem^[d] (2 * g + 1)) 0 0 0
    exact CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.effective_form_bound_mono exists_bihomogeneous_coordinates (abs_value_comparison_at_odd_genus_bound.iterated_span_bound
        (by omega))
        (co_mul_vec_eq_map_of_real_mul_vec R hR α)
  · have hy : (Sum.elim X (C ∘ exists_sum_mul_of_mem_gen z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        exists_sum_mul_of_mem_gen (C ∘ z) := by
      rw [CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.generator_coordinates_comp_hom]; rfl
    have h := com_102 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ exists_sum_mul_of_mem_gen z)) hy
    rw [CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.aeval_sum_elim_eq_map_sum_alg_equiv] at h
    simp only [CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_lift.aeval_reindexed_sum_variables] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
