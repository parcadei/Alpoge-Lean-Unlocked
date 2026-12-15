import Mathlib
import P.ExistsUniformIntegralSpanBound_M83926

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index finite_scale_index.BoundedIntegralSolution Matrix

theorem dependent_over_set_mono {K : Type} [CommRing K] {R R' : ℕ} {x : K} (h : is_dependent_over_set R x) (l : R ≤ R') : is_dependent_over_set R' x := by
  obtain ⟨P, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), projection_eq_of_bracket_eq_zero⟩

theorem twice_add_three_le_growth (R : ℕ) : 2 * R + 3 ≤ A 1 R := by
  show 2 * R + 3 ≤ ack 6 R
  rw [← ack_two]
  exact ack_le_ack (by norm_num) le_rfl

theorem finite_index_estimate : matrix_ring_condition := by
  intro D D' R ⟨b, ⟨n1, c1⟩, a1⟩ ⟨_, ⟨power_growth_estimate_of_le_pow, c2⟩, a2⟩
  have l := twice_add_three_le_growth R
  unfold ContainsSpecialLinear_1 at b
  have hR : ((R : ℤ)) ≤ ((A 1 R : ℕ) : ℤ) := by exact_mod_cast (by omega : R ≤ A 1 R)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show 65536 ≤ A 1 R
    omega
  · show D.n + D'.n ≤ A 1 R
    omega
  · intro i j k
    show |(local_property_of_uniform_presentations D.L D'.L).c i j k| ≤ ((A 1 R : ℕ) : ℤ)
    obtain ⟨i, rfl⟩ := (eval_product_coeff_relation D.n D'.n).surjective i
    obtain ⟨j, rfl⟩ := (eval_product_coeff_relation D.n D'.n).surjective j
    obtain ⟨k, rfl⟩ := (eval_product_coeff_relation D.n D'.n).surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [local_property_of_uniform_presentations, transfer_eval_product_index, Sum.elim_inl, Sum.elim_inr, block_diagonal_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero] <;>
      first | exact (c1 _ _ _).trans hR | exact (c2 _ _ _).trans hR | positivity
  · rintro ⟨p, u⟩
    obtain ⟨i, rfl⟩ := (eval_product_coeff_relation D.n D'.n).surjective (p : Fin (D.n + D'.n))
    rcases i with i | i
    · have e : WeightedAutomorphyFactor.e (K := ℝ) (map_polynomial_coefficients_2 D D').y₀ (eval_product_coeff_relation D.n D'.n (.inl i), u) = WeightedAutomorphyFactor.e (K := ℝ) D.y₀ (i, u) := by
        show bound_succ_of_transfer D.y₀ D'.y₀ (eval_product_coeff_relation D.n D'.n (.inl i)) = D.y₀ i
        rw [transfer_eval_product_index]; rfl
      rw [e]
      exact dependent_over_set_mono (a1 (i, u)) (by omega)
    · have e : WeightedAutomorphyFactor.e (K := ℝ) (map_polynomial_coefficients_2 D D').y₀ (eval_product_coeff_relation D.n D'.n (.inr i), u) = WeightedAutomorphyFactor.e (K := ℝ) D'.y₀ (i, u) := by
        show bound_succ_of_transfer D.y₀ D'.y₀ (eval_product_coeff_relation D.n D'.n (.inr i)) = D'.y₀ i
        rw [transfer_eval_product_index]; rfl
      rw [e]
      exact dependent_over_set_mono (a2 (i, u)) (by omega)

end PolynomialMethods.PolynomialGrowth
