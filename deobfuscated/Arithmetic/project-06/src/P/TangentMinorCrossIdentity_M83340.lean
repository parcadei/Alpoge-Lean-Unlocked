module

public import P.HomogeneousEliminationData_M68397

@[expose] public section

open scoped BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

theorem geometric_log_sum_bounds {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

def tangent_minor_cross_identity (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count_1 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η⌋₊
def exists_balanced_affine_rescaling (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * tangent_minor_cross_identity η ^ k / (1 - η / 4)
def finite_evaluation_bound (θ η L : ℝ) : Finset ℝ := (Finset.range (count_1 θ η)).image (exists_balanced_affine_rescaling θ η L)

variable {θ η L : ℝ}

theorem small_parameter_bounds (hη : 0 < η) (complex_coordinates : η < 1 / 4) : 1 < tangent_minor_cross_identity η ∧ tangent_minor_cross_identity η ≤ 1 + η ∧ η / 2 ≤ PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem lo_balanced_rescaling (complex_coordinates : η < 1 / 4) (k : ℕ) : PrimeLocalAnalysis.lo η (exists_balanced_affine_rescaling θ η L k) = θ * L * tangent_minor_cross_identity η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem balanced_rescaling_succ (k : ℕ) : PrimeLocalAnalysis.specialize_at_vanishing_parameter η (exists_balanced_affine_rescaling θ η L k) = θ * L * tangent_minor_cross_identity η ^ (k + 1) := by
  rw [PrimeLocalAnalysis.specialize_at_vanishing_parameter, exists_balanced_affine_rescaling, pow_succ, ← mul_assoc, tangent_minor_cross_identity]
  ring

theorem balanced_rescaling_strict_mono (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (complex_coordinates : η < 1 / 4) (hL : 0 < L) :
    StrictMono (exists_balanced_affine_rescaling θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (small_parameter_bounds hη complex_coordinates).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem geometric_iteration_bounds (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) :
    θ * tangent_minor_cross_identity η ^ count_1 θ η ≤ 1 ∧ 1 - η ≤ θ * tangent_minor_cross_identity η ^ count_1 θ η ∧ (count_1 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := small_parameter_bounds hη complex_coordinates
  have hθ : 0 < θ := by linarith
  have hw : 0 < PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := by linarith
  have h_le_2900 : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have h_le_1853 : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (count_1 θ η : ℝ) ≤ Real.log θ⁻¹ / PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := Nat.floor_le (div_nonneg h_le_2900 hw.le)
  have above : Real.log θ⁻¹ / PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η < (count_1 θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (tangent_minor_cross_identity η ^ k) = k * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * tangent_minor_cross_identity η ^ count_1 θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * tangent_minor_cross_identity η ^ count_1 θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (count_1 θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη complex_coordinates hL

theorem evaluation_index_bounds : ∀ l ∈ finite_evaluation_bound θ η L, L / 2 ≤ l ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (small_parameter_bounds hη complex_coordinates).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [exists_balanced_affine_rescaling, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [balanced_rescaling_succ]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (geometric_iteration_bounds h0 h1 hη complex_coordinates).1 hL.le]

omit h1 in
theorem specialization_le_lower_endpoint : ∀ l ∈ finite_evaluation_bound θ η L, ∀ l' ∈ finite_evaluation_bound θ η L, l < l' → PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ PrimeLocalAnalysis.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [balanced_rescaling_succ, lo_balanced_rescaling complex_coordinates]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (small_parameter_bounds hη complex_coordinates).1.le
    ((balanced_rescaling_strict_mono h0 hη complex_coordinates hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem evaluation_card_le : ((finite_evaluation_bound θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (geometric_iteration_bounds h0 h1 hη complex_coordinates).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem sum_reindex_geometric_grid (f : ℝ → ℝ) :
    ∑ l ∈ finite_evaluation_bound θ η L, f (PrimeLocalAnalysis.lo η l) = ∑ k ∈ Finset.range (count_1 θ η), f (θ * L * tangent_minor_cross_identity η ^ k) := by
  rw [finite_evaluation_bound, Finset.sum_image (balanced_rescaling_strict_mono h0 hη complex_coordinates hL).injective.injOn]
  simp only [lo_balanced_rescaling complex_coordinates]

theorem abs_weighted_sum_error_le : |∑ l ∈ finite_evaluation_bound θ η L, PrimeLocalAnalysis.lo η l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := small_parameter_bounds hη complex_coordinates
  obtain ⟨c₁, c₂, -⟩ := geometric_iteration_bounds h0 h1 hη complex_coordinates
  obtain ⟨s₁, s₂⟩ := geometric_log_sum_bounds (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (count_1 θ η)
  rw [sum_reindex_geometric_grid h0 hη complex_coordinates hL (· * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η)]
  change |∑ k ∈ _, _ * Real.log (tangent_minor_cross_identity η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (count_1 θ η), θ * L * tangent_minor_cross_identity η ^ k * Real.log (tangent_minor_cross_identity η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have h_le_4040 : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem weighted_sum_error_le :
    |∑ l ∈ finite_evaluation_bound θ η L, PrimeLocalAnalysis.lo η l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := small_parameter_bounds hη complex_coordinates
  obtain ⟨c₁, c₂, -⟩ := geometric_iteration_bounds h0 h1 hη complex_coordinates
  obtain ⟨s₁, s₂⟩ := geometric_log_sum_bounds (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (count_1 θ η)
  rw [sum_reindex_geometric_grid h0 hη complex_coordinates hL (· ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η)]
  set S := ∑ k ∈ Finset.range (count_1 θ η), (θ * L * tangent_minor_cross_identity η ^ k) ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η
  have exists_equal_valuation_of_sum_eq_zero : ∑ k ∈ Finset.range (count_1 θ η), (θ * L) ^ 2 * (tangent_minor_cross_identity η ^ 2) ^ k * Real.log (tangent_minor_cross_identity η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (tangent_minor_cross_identity η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (tangent_minor_cross_identity η ^ 2) ^ count_1 θ η = (θ * tangent_minor_cross_identity η ^ count_1 θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [exists_equal_valuation_of_sum_eq_zero, last] at s₁ s₂
  set u := θ * tangent_minor_cross_identity η ^ count_1 θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : tangent_minor_cross_identity η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h_le_4040 : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have h_loc_18788 : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
