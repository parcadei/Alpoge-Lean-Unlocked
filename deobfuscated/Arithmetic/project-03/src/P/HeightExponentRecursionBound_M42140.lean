import P.ScaledCoeffDegreeLe_M08281
import P.NormRootLeOfHeight_M54981
import P.NumberFieldHeightMulLe_M90348

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

def height_exponent_recursion_scale (s D₀ E : ℕ) : ℕ :=
  (2 * positivity_threshold s D₀) ^ s * ((positivity_cutoff s D₀ + 1) * E)

def polynomial_parameter_bound_2 (s m D₀ E h : ℕ) : ℕ :=
  polynomial_height_cutoff_1 (height_exponent_recursion_scale s D₀ E) (positivity_height_bound ((2 * positivity_threshold s D₀) ^ s)
    (positivity_cutoff s D₀) (skolem_positivity_bound s m D₀ (affine_height_degree_product_bound E h (height_exponent_recursion_scale s D₀ E))))

def effective_height_bound (d s m D₀ E h : ℕ) : ℕ :=
  (height_exponent_recursion_scale s D₀ E + 1) * 3 ^ (2 * d * polynomial_parameter_bound_2 s m D₀ E h)

theorem height_exponent_recursion_bound {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (exists_weighted_homogeneous_monic_relation : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, number_field_height ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (effective_height_bound (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (exponent_sum_polynomial D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (exponent_sum_polynomial D₀ c e).natDegree ≤ height_exponent_recursion_scale s D₀ E :=
    threshold_det_degree_le D₀ E c e exists_weighted_homogeneous_monic_relation
  have com_102 : ∀ j ≤ height_exponent_recursion_scale s D₀ E, number_field_height ((exponent_sum_polynomial D₀ c e).eval (j : K)) ≤
      (positivity_height_bound ((2 * positivity_threshold s D₀) ^ s) (positivity_cutoff s D₀)
        (skolem_positivity_bound s m D₀ (affine_height_degree_product_bound E h (height_exponent_recursion_scale s D₀ E))) : ℕ) := fun j hj =>
    height_exponent_eval_le D₀ _ c e he (j : K) fun i =>
      height_eval_nat_le (exists_weighted_homogeneous_monic_relation i) (hh i) hj
  have hcoeff : ∀ t, number_field_height ((exponent_sum_polynomial D₀ c e).coeff t) ≤
      (polynomial_parameter_bound_2 s m D₀ E h : ℕ) := fun t => height_coeff_le_of_eval hn com_102 t
  refine eval_embedding_ne_zero_of_large σ (laurent_eliminant_ne_zero D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold effective_height_bound
  push_cast
  gcongr

end w_arith.Roth_1.Positivity_1
