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

theorem lo_pos_and_le (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := by unfold lo; nlinarith

theorem lo_le_specialization (hη : 0 < η) (hx : 0 < x) : lo η x ≤ specialize_at_vanishing_parameter η x := by unfold lo specialize_at_vanishing_parameter; nlinarith

theorem linear_coeff_bound_nonneg (hη : 0 < η) (complex_coordinates : η < 1 / 4) : 0 ≤ det_scaled_evaluations_eq_smul η := by unfold det_scaled_evaluations_eq_smul; exact Real.log_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem exp_step_le_one_add (hη : 0 < η) (complex_coordinates : η < 1 / 4) : Real.exp (det_scaled_evaluations_eq_smul η) ≤ 1 + η := by
  unfold det_scaled_evaluations_eq_smul; rw [Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; nlinarith

theorem linear_coefficient_le_one (hη : 0 < η) (complex_coordinates : η < 1 / 4) : det_scaled_evaluations_eq_smul η ≤ 1 := by linarith [Real.add_one_le_exp (det_scaled_evaluations_eq_smul η), exp_step_le_one_add hη complex_coordinates]

theorem interval_width_le (hη : 0 < η) (complex_coordinates : η < 1 / 4) (hx : 0 < x) :
    specialize_at_vanishing_parameter η x - lo η x ≤ (1 + η) * lo η x * det_scaled_evaluations_eq_smul η := by
  have hlo := lo_pos_and_le complex_coordinates hx
  have hw := linear_coeff_bound_nonneg hη complex_coordinates
  have hr : specialize_at_vanishing_parameter η x = lo η x * Real.exp (det_scaled_evaluations_eq_smul η) := by
    unfold lo specialize_at_vanishing_parameter det_scaled_evaluations_eq_smul
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    exact (div_self (show (0 : ℝ) < 4 - η by linarith).ne').symm
  have he := Real.exp_pos (det_scaled_evaluations_eq_smul η)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-det_scaled_evaluations_eq_smul η)) he.le
  rw [Real.exp_neg, mul_inv_cancel₀ he.ne'] at h
  have key : Real.exp (det_scaled_evaluations_eq_smul η) - 1 ≤ Real.exp (det_scaled_evaluations_eq_smul η) * det_scaled_evaluations_eq_smul η := by nlinarith
  rw [hr]; nlinarith [mul_le_mul_of_nonneg_left key hlo.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_step_le_one_add hη complex_coordinates) hw) hlo.le]
end Windows

theorem second_moment_sq_le_fourth {L : Type*} [CompleteValuedLattice L] (x : Mri_100 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.exists_computable_theta_level) :
    (A * dist x (x.prime_weight_bound_of_uniform_estimate A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.exists_computable_theta_level := by
  rw [mul_pow, Mri_100.dist_truncate_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  show (A : ℝ) ^ 2 * max (|t| - A) 0 ^ 2 ≤ t ^ (2 * 2)
  have key : (A : ℝ) * max (|t| - A) 0 ≤ |t| ^ 2 := by
    rcases le_total (|t| - (A : ℝ)) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have := pow_le_pow_left₀ (mul_nonneg A.2 (le_max_right _ _)) key 2
  rw [show t ^ (2 * 2) = (|t| ^ 2) ^ 2 by rw [sq_abs]; ring, ← mul_pow]; exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def eventually_transfer_to_alg_closed_fields (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem transfer_add (a b : σ × Fin n → ℝ≥0) : eventually_transfer_to_alg_closed_fields η Λ (a + b) = eventually_transfer_to_alg_closed_fields η Λ a + eventually_transfer_to_alg_closed_fields η Λ b := by
  funext q; simp only [eventually_transfer_to_alg_closed_fields, Pi.add_apply, add_mul]

theorem transfer_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : eventually_transfer_to_alg_closed_fields η Λ (t • a) = t • eventually_transfer_to_alg_closed_fields η Λ a := by
  funext q; simp only [eventually_transfer_to_alg_closed_fields, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem kronecker_norm_low_eq_mul (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    norm_kronecker_eq_mul (fun j => eventually_transfer_to_alg_closed_fields η Λ a (α, l, j)) m = norm_kronecker_eq_mul (fun j => a (α, j)) m * (lo η l).toNNReal := by
  unfold norm_kronecker_eq_mul eventually_transfer_to_alg_closed_fields; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem coe_to_nnreal_lo (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l := by
  rw [Real.coe_toNNReal]; exact (lo_pos_and_le hη (hl _ l.2)).le

theorem sum_transfer_le {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, eventually_transfer_to_alg_closed_fields η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have hlo : (lo η x).toNNReal ≤ l :=
    Real.toNNReal_le_iff_le_coe.2 ((lo_le_specialization hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [eventually_transfer_to_alg_closed_fields, ← Finset.sum_mul, mul_comm l]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

theorem weighted_min_index_bound [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (eventually_transfer_to_alg_closed_fields η Λ a (α, l, j) * eventually_transfer_to_alg_closed_fields η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η =
    ∑ x, ∑ y, (a x : ℝ) * sum_100 σ n (∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) x y * b y := by
  conv_rhs =>
    simp only [Fintype.sum_prod_type, sum_100, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [eventually_transfer_to_alg_closed_fields, NNReal.coe_mul, coe_to_nnreal_lo hη hl]; push_cast; ring

theorem diagonal_integral_sum (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (eventually_transfer_to_alg_closed_fields η Λ a ((), l, j) : ℝ) * (j + 1) * det_scaled_evaluations_eq_smul η =
      paired_integrals_eq_diagonal n (∑ x ∈ Λ, lo η x * det_scaled_evaluations_eq_smul η) fun j => a ((), j) := by
  unfold paired_integrals_eq_diagonal; rw [← Finset.sum_coe_sort Λ]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [eventually_transfer_to_alg_closed_fields, NNReal.coe_mul, coe_to_nnreal_lo hη hl]; ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p}

theorem exp_indicator_eq_sub_shift [Fintype σ] (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    tendsto_centered_value_log 𝒥 E a = 𝒥.comb E (eventually_transfer_to_alg_closed_fields η Λ a) := rfl

theorem moment_bounds_of_normalization (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ l) :
    IndependentSumAdditivity (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) (∑ x ∈ Λ, lo η x * det_scaled_evaluations_eq_smul η) l where
  add E a b hE := by simp only [exp_indicator_eq_sub_shift, transfer_add]; exact 𝒥.weierstrass_operator_add E _ _ hE
  smul E t a hE := by simp only [exp_indicator_eq_sub_shift, transfer_smul]; exact 𝒥.valuation_witness_smul E t _ hE
  gram E a b hE := (𝒥.gram E (eventually_transfer_to_alg_closed_fields η Λ a) (eventually_transfer_to_alg_closed_fields η Λ b) hE).trans
    (weighted_min_index_bound hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := by
    rw [exp_indicator_eq_sub_shift, exp_indicator_eq_sub_shift]
    exact 𝒥.sub E i (eventually_transfer_to_alg_closed_fields η Λ a) hE fun q hq => by simp [eventually_transfer_to_alg_closed_fields, h (q.1, q.2.2) hq]
  modular_action_equivariance E a g hE := 𝒥.modular_action_equivariance E (eventually_transfer_to_alg_closed_fields η Λ a) g hE
  finite_polynomial_system_estimate E a α γ β χ eva_108 hβ hE h := by
    rcases hβ with ⟨u, rfl⟩
    have key : ∀ (x : Λ) (m : ℕ),
        norm_kronecker_eq_mul (fun j => eventually_transfer_to_alg_closed_fields η Λ a (α, x, j)) m ≤ norm_kronecker_eq_mul (fun j => eventually_transfer_to_alg_closed_fields η Λ a (γ, x, j)) m := fun x m => by
      rw [kronecker_norm_low_eq_mul, kronecker_norm_low_eq_mul]; exact mul_le_mul_of_nonneg_right (h m) (by positivity)
    simpa [exp_indicator_eq_sub_shift] using 𝒥.finite_polynomial_system_estimate E (eventually_transfer_to_alg_closed_fields η Λ a) α γ u χ 0 eva_108 hE key
  independent_residue_law E Z f a hE int_109 h := by
    refine 𝒥.independent_residue_law E Z f (eventually_transfer_to_alg_closed_fields η Λ a) l hE int_109 fun x => ?_
    exact (sum_transfer_le hη.1 hl a () x).trans (by simpa using mul_le_mul_of_nonneg_left h (by positivity))
  mod E E' a hE hle_121 := 𝒥.exists_coprime_common_cube_multiple E E' (eventually_transfer_to_alg_closed_fields η Λ a) (l * ∑ j, a ((), j)) hE hle_121 (sum_transfer_le hη.1 hl a ())
  independent_residue_estimate E Z a hE int_109 := by
    simp only [scaled_pair_sum, one_smul]
    exact (𝒥.independent_uniform_condition E Z (eventually_transfer_to_alg_closed_fields η Λ a) hE int_109).trans (diagonal_integral_sum hη.2 (fun x hx => (hl x hx).1) a)
  target_mem_of_evaluation E a hE := 𝒥.target_mem_of_evaluation E (eventually_transfer_to_alg_closed_fields η Λ a) hE
  prod E Z a b y y' hE int_109 hy hy' := 𝒥.prod E Z (eventually_transfer_to_alg_closed_fields η Λ a) (eventually_transfer_to_alg_closed_fields η Λ b) y y' hE int_109 hy hy'
  mean E a hE := 𝒥.mean E (eventually_transfer_to_alg_closed_fields η Λ a) hE
  tail E a A hE := by
    obtain ⟨hint, hle⟩ := 𝒥.moment E (eventually_transfer_to_alg_closed_fields η Λ a) 2 hE
    refine (second_moment_sq_le_fourth _ A hint).trans (hle.trans (le_of_eq ?_))
    norm_num [exp_indicator_eq_sub_shift, Nat.doubleFactorial]

end Ari_102.number_field_zeta_condition.ResidueIntegration_1
