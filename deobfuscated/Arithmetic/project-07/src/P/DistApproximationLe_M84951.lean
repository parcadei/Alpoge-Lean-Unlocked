module

public import P.Core_M84332

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeIntegrals_4

private theorem quartic_le_majorant (z : ℝ) : z ^ 4 ≤ 3 / 2 * (Real.exp (2 * z) + Real.exp (-2 * z)) := by
  have specializes_to_endomorphism_polynomial := Real.pow_div_factorial_le_exp (2 * |z|) (by positivity) 4
  have even : (2 * |z|) ^ 4 = 16 * z ^ 4 := by rw [mul_pow, Even.pow_abs (by norm_num)]; norm_num
  have side : Real.exp (2 * |z|) ≤ Real.exp (2 * z) + Real.exp (-2 * z) := by
    rcases abs_cases z with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-2 * z)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (2 * z)]
  rw [even] at specializes_to_endomorphism_polynomial
  norm_num [Nat.factorial] at specializes_to_endomorphism_polynomial
  linarith

private theorem gaussian_fourth_power_integrable : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  simpa [Even.pow_abs (show Even 4 by norm_num)] using this

private theorem gaussian_fourth_moment_le : ∫ z, z ^ 4 ∂gaussianReal 0 1 ≤ 64 := by
  have int := fun t : ℝ => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have mgf : ∀ t : ℝ, ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := fun t => by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  refine (integral_mono gaussian_fourth_power_integrable (((int 2).add (int (-2))).const_mul (3 / 2)) quartic_le_majorant).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (int 2) (int (-2)), mgf, mgf]
  have two : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private theorem positive_tail_square_le_fourth_power {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) : max (|a| - ρ) 0 ^ 2 ≤ a ^ 4 / (16 * ρ ^ 2) := by
  have lin : max (|a| - ρ) 0 ≤ a ^ 2 / (4 * ρ) := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs a]
    nlinarith [sq_nonneg (|a| - 2 * ρ)]
  refine (pow_le_pow_left₀ (le_max_right _ _) lin 2).trans_eq ?_
  field_simp
  norm_num

theorem dist_approximation_le_1 {L : Type*} [CompleteValuedLattice L] {x : Mri_100 L} {σ : ℝ} (law : x.exists_computable_theta_level = (gaussianReal 0 1).map fun z => σ * z)
    {ρ : ℝ≥0} (hρ : 0 < ρ) : dist x (x.prime_weight_bound_of_uniform_estimate ρ) ≤ 2 * σ ^ 2 / ρ := by
  have pos : (0 : ℝ) < ρ := hρ
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [Mri_100.dist_truncate_sq, law, integral_map (by fun_prop) (by fun_prop)]
  calc ∫ z, max (|σ * z| - ρ) 0 ^ 2 ∂gaussianReal 0 1
      ≤ ∫ z, σ ^ 4 / (16 * ρ ^ 2) * z ^ 4 ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (gaussian_fourth_power_integrable.const_mul _)
          (.of_forall fun z => (positive_tail_square_le_fourth_power pos _).trans_eq (by ring))
    _ ≤ σ ^ 4 / (16 * ρ ^ 2) * 64 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left gaussian_fourth_moment_le (by positivity)
    _ = (2 * σ ^ 2 / ρ) ^ 2 := by ring

end Ari_102.number_field_zeta_condition.PrimeIntegrals_4
