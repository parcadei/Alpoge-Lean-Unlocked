module

public import P.TendstoCenteredValueLog_M46990

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.ResidueIntegration_1
open MetricCone PrimeLocalAnalysis

section Windows
variable {η x : ℝ}

theorem lo_pos_and_le (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem lo_le_specialization (hη : 0 < η) (hx : 0 < x) : lo η x ≤ specialize_at_vanishing_parameter η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem linear_coeff_bound_nonneg (hη : 0 < η) (complex_coordinates : η < 1 / 4) : 0 ≤ det_scaled_evaluations_eq_smul η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_step_le_one_add (hη : 0 < η) (complex_coordinates : η < 1 / 4) : Real.exp (det_scaled_evaluations_eq_smul η) ≤ 1 + η := by
  rw [det_scaled_evaluations_eq_smul, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem linear_coefficient_le_one (hη : 0 < η) (complex_coordinates : η < 1 / 4) : det_scaled_evaluations_eq_smul η ≤ 1 := by
  linarith [Real.add_one_le_exp (det_scaled_evaluations_eq_smul η), exp_step_le_one_add hη complex_coordinates]

theorem interval_width_le (hη : 0 < η) (complex_coordinates : η < 1 / 4) (hx : 0 < x) :
    specialize_at_vanishing_parameter η x - lo η x ≤ (1 + η) * lo η x * det_scaled_evaluations_eq_smul η := by
  have hl := lo_pos_and_le complex_coordinates hx
  have hw := linear_coeff_bound_nonneg hη complex_coordinates
  have ratio : specialize_at_vanishing_parameter η x = lo η x * Real.exp (det_scaled_evaluations_eq_smul η) := by
    rw [det_scaled_evaluations_eq_smul, Real.exp_log (div_pos (by linarith) (by linarith)), lo, specialize_at_vanishing_parameter, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (det_scaled_evaluations_eq_smul η) - 1 ≤ Real.exp (det_scaled_evaluations_eq_smul η) * det_scaled_evaluations_eq_smul η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-det_scaled_evaluations_eq_smul η)) (Real.exp_pos (det_scaled_evaluations_eq_smul η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_step_le_one_add hη complex_coordinates) hw
  rw [ratio]
  nlinarith
end Windows

theorem second_moment_sq_le_fourth {L : Type*} [CompleteValuedLattice L] (x : Mri_100 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.exists_computable_theta_level) :
    (A * dist x (x.prime_weight_bound_of_uniform_estimate A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.exists_computable_theta_level := by
  rw [mul_pow, Mri_100.dist_truncate_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def eventually_transfer_to_alg_closed_fields (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem transfer_add (a b : σ × Fin n → ℝ≥0) : eventually_transfer_to_alg_closed_fields η Λ (a + b) = eventually_transfer_to_alg_closed_fields η Λ a + eventually_transfer_to_alg_closed_fields η Λ b :=
  funext fun _ => add_mul _ _ _

theorem transfer_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : eventually_transfer_to_alg_closed_fields η Λ (t • a) = t • eventually_transfer_to_alg_closed_fields η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem kronecker_norm_low_eq_mul (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    norm_kronecker_eq_mul (fun j => eventually_transfer_to_alg_closed_fields η Λ a (α, l, j)) m = norm_kronecker_eq_mul (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [norm_kronecker_eq_mul, eventually_transfer_to_alg_closed_fields, Finset.sum_mul, ite_mul, zero_mul]

theorem coe_to_nnreal_lo (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (lo_pos_and_le hη (hl l l.2)).le

theorem sum_transfer_le {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, eventually_transfer_to_alg_closed_fields η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((lo_le_specialization hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [eventually_transfer_to_alg_closed_fields, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem weighted_min_index_bound [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (eventually_transfer_to_alg_closed_fields η Λ a (α, l, j) * eventually_transfer_to_alg_closed_fields η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η =
    ∑ x, ∑ y, (a x : ℝ) * sum_100 σ n (∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) x y * b y := by
  simp only [Fintype.sum_prod_type, sum_100, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [eventually_transfer_to_alg_closed_fields, NNReal.coe_mul, coe_to_nnreal_lo hη hl]
  ring

theorem diagonal_integral_sum (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (eventually_transfer_to_alg_closed_fields η Λ a ((), l, j) : ℝ) * (j + 1) * det_scaled_evaluations_eq_smul η =
      paired_integrals_eq_diagonal n (∑ x ∈ Λ, lo η x * det_scaled_evaluations_eq_smul η) fun j => a ((), j) := by
  rw [Finset.sum_comm, paired_integrals_eq_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [eventually_transfer_to_alg_closed_fields, NNReal.coe_mul, coe_to_nnreal_lo hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p}

theorem exp_indicator_eq_sub_shift [Fintype σ] (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    tendsto_centered_value_log 𝒥 E a = 𝒥.comb E (eventually_transfer_to_alg_closed_fields η Λ a) := rfl

theorem moment_bounds_of_normalization (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ l) :
    IndependentSumAdditivity (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) (∑ x ∈ Λ, lo η x * det_scaled_evaluations_eq_smul η) l where
  add E a b hE := by rw [exp_indicator_eq_sub_shift, transfer_add, 𝒥.weierstrass_operator_add E _ _ hE]; rfl
  smul E t a hE := by rw [exp_indicator_eq_sub_shift, transfer_smul, 𝒥.valuation_witness_smul E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (weighted_min_index_bound hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  modular_action_equivariance E a g hE := 𝒥.modular_action_equivariance E _ g hE
  finite_polynomial_system_estimate E a α γ β χ eva_108 hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.finite_polynomial_system_estimate E (eventually_transfer_to_alg_closed_fields η Λ a) α γ β χ 0 eva_108 hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← kronecker_norm_low_eq_mul, ← kronecker_norm_low_eq_mul] at this
    simpa [exp_indicator_eq_sub_shift] using this
  independent_residue_law E Z f a hE int_109 h := 𝒥.independent_residue_law E Z f _ l hE int_109 fun x =>
    (sum_transfer_le hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE hle_121 := 𝒥.exists_coprime_common_cube_multiple E E' (eventually_transfer_to_alg_closed_fields η Λ a) _ hE hle_121 (sum_transfer_le hη.1 hl a ())
  independent_residue_estimate E Z a hE int_109 := by
    rw [scaled_pair_sum, one_smul]
    exact (𝒥.independent_uniform_condition E Z _ hE int_109).trans (diagonal_integral_sum hη.2 (fun x hx => (hl x hx).1) a)
  target_mem_of_evaluation E a hE := 𝒥.target_mem_of_evaluation E _ hE
  prod E Z a b y y' hE int_109 hy hy' := 𝒥.prod E Z _ _ y y' hE int_109 hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (eventually_transfer_to_alg_closed_fields η Λ a) 2 hE
    refine (second_moment_sq_le_fourth _ A int).trans (bound.trans_eq ?_)
    norm_num [exp_indicator_eq_sub_shift, Nat.doubleFactorial]

end Ari_102.number_field_zeta_condition.ResidueIntegration_1
