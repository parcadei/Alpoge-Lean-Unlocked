module
public import P.TorusFourierSum_M54818
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
open UnitAddTorus MeasureTheory w_arith.PolynomialMeasure_10.admissible_support_index

namespace torus_fourier_condition_1

theorem continuous_torus_fourier_sum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : Continuous (torus_fourier_sum d n a) := by
  unfold torus_fourier_sum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier x).continuous

theorem norm_fourier_sum_sq_le (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖torus_fourier_sum d n a t‖ ^ 2 ≤ (integer_box d n).card * lattice_coefficient_functional d n a := by
  have h1 : ‖torus_fourier_sum d n a t‖ ≤ ∑ x ∈ integer_box d n, ‖a x‖ := by
    unfold torus_fourier_sum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier x).norm_coe_le_norm t).trans_eq mFourier_norm)
  have h2 := sq_sum_le_card_mul_sum_sq (s := integer_box d n) (f := fun x => ‖a x‖)
  calc ‖torus_fourier_sum d n a t‖ ^ 2 ≤ (∑ x ∈ integer_box d n, ‖a x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [lattice_coefficient_functional] using h2

theorem fourier_power_le_scaled_fourth_power (p : ℝ) (hp : 4 ≤ p) (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖torus_fourier_sum d n a t‖ ^ p ≤
      ((integer_box d n).card * lattice_coefficient_functional d n a) ^ ((p - 4) / 2) * ‖torus_fourier_sum d n a t‖ ^ (4 : ℝ) := by
  set r := ‖torus_fourier_sum d n a t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq : 0 ≤ (p - 4) / 2 := by linarith
  have hsplit : r ^ p = (r ^ (2 : ℝ)) ^ ((p - 4) / 2) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hr0, ← Real.rpow_add' hr0 (by linarith)]
    congr 1
    ring
  rw [hsplit]
  gcongr
  rw [Real.rpow_two]
  exact norm_fourier_sum_sq_le d n a t

end torus_fourier_condition_1

open torus_fourier_condition_1 in
theorem torus_fourier_condition_2 : torus_fourier_condition_1 := by
  intro p hp d n a
  have hc := continuous_torus_fourier_sum d n a
  have hint : Integrable fun t => ‖torus_fourier_sum d n a t‖ ^ (4 : ℝ) :=
    (hc.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun t => fourier_power_le_scaled_fourth_power p hp d n a t)

end w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
