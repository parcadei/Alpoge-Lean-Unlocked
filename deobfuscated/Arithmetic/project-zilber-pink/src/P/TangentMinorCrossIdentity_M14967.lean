module

public import P.HomogeneousEliminationData_M89851

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
open _root_.Ari_102

theorem geometric_log_sum_bounds {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have hl : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hu : ρ - 1 ≤ ρ * Real.log ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le, mul_inv_cancel₀ hρ.ne']
  induction K with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a * ρ ^ n := mul_nonneg ha (pow_nonneg hρ.le n)
    simp only [Finset.sum_range_succ, show a * ρ ^ (n + 1) = a * ρ ^ n * ρ by ring]
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left hl hp], by linarith [ih.2, mul_le_mul_of_nonneg_left hu hp]⟩

def tangent_minor_cross_identity (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count_1 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η⌋₊
def exists_balanced_affine_rescaling (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * tangent_minor_cross_identity η ^ k / (1 - η / 4)
def finite_evaluation_bound (θ η L : ℝ) : Finset ℝ := (Finset.range (count_1 θ η)).image (exists_balanced_affine_rescaling θ η L)

variable {θ η L : ℝ}

theorem small_parameter_bounds (hη : 0 < η) (complex_coordinates : η < 1 / 4) : 1 < tangent_minor_cross_identity η ∧ tangent_minor_cross_identity η ≤ 1 + η ∧ η / 2 ≤ PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < tangent_minor_cross_identity η := by rw [tangent_minor_cross_identity, lt_div_iff₀ hd]; linarith
  have r₃ : (tangent_minor_cross_identity η)⁻¹ ≤ 1 - η / 2 := by rw [tangent_minor_cross_identity, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [tangent_minor_cross_identity, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (tangent_minor_cross_identity η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < tangent_minor_cross_identity η))⟩

theorem lo_balanced_rescaling (complex_coordinates : η < 1 / 4) (k : ℕ) : PrimeLocalAnalysis.lo η (exists_balanced_affine_rescaling θ η L k) = θ * L * tangent_minor_cross_identity η ^ k := by
  unfold PrimeLocalAnalysis.lo exists_balanced_affine_rescaling; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem balanced_rescaling_succ (k : ℕ) : PrimeLocalAnalysis.specialize_at_vanishing_parameter η (exists_balanced_affine_rescaling θ η L k) = θ * L * tangent_minor_cross_identity η ^ (k + 1) := by
  rw [PrimeLocalAnalysis.specialize_at_vanishing_parameter, exists_balanced_affine_rescaling, pow_succ]
  generalize tangent_minor_cross_identity η ^ k = p; rw [tangent_minor_cross_identity]; ring

theorem balanced_rescaling_strict_mono (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (complex_coordinates : η < 1 / 4) (hL : 0 < L) :
    StrictMono (exists_balanced_affine_rescaling θ η L) := by
  intro a b hab
  unfold exists_balanced_affine_rescaling
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (small_parameter_bounds hη complex_coordinates).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem geometric_iteration_bounds (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) :
    θ * tangent_minor_cross_identity η ^ count_1 θ η ≤ 1 ∧ 1 - η ≤ θ * tangent_minor_cross_identity η ^ count_1 θ η ∧ (count_1 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := small_parameter_bounds hη complex_coordinates
  have hθ : 0 < θ := by linarith
  have hρ : 0 < tangent_minor_cross_identity η := by linarith
  have wpos : 0 < PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (count_1 θ η : ℝ) * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have transform_polynomial_pair : Real.log θ⁻¹ < ((count_1 θ η : ℝ) + 1) * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have eta_100 : ∀ k : ℕ, Real.log (θ * tangent_minor_cross_identity η ^ k) = Real.log θ + k * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := fun k => by rw [show PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η = Real.log (tangent_minor_cross_identity η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * tangent_minor_cross_identity η ^ count_1 θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * tangent_minor_cross_identity η ^ count_1 θ η) ≤ 0 by rw [eta_100]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * tangent_minor_cross_identity η ^ (count_1 θ η + 1)) := by rw [eta_100]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * tangent_minor_cross_identity η ^ count_1 θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (count_1 θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη complex_coordinates hL

theorem evaluation_index_bounds : ∀ l ∈ finite_evaluation_bound θ η L, L / 2 ≤ l ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := small_parameter_bounds hη complex_coordinates
  have h_mem_679 : 0 < θ * L := mul_pos (by linarith) hL
  have mono : tangent_minor_cross_identity η ^ (k + 1) ≤ tangent_minor_cross_identity η ^ count_1 θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [exists_balanced_affine_rescaling, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right h_mem_679.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [balanced_rescaling_succ]
    nlinarith [mul_le_mul_of_nonneg_left mono h_mem_679.le, mul_le_mul_of_nonneg_left (geometric_iteration_bounds h0 h1 hη complex_coordinates).1 hL.le]

omit h1 in
theorem specialization_le_lower_endpoint : ∀ l ∈ finite_evaluation_bound θ η L, ∀ l' ∈ finite_evaluation_bound θ η L, l < l' → PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ PrimeLocalAnalysis.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : tangent_minor_cross_identity η ^ (k + 1) ≤ tangent_minor_cross_identity η ^ k' :=
    pow_le_pow_right₀ (small_parameter_bounds hη complex_coordinates).1.le ((balanced_rescaling_strict_mono h0 hη complex_coordinates hL).lt_iff_lt.1 hlt)
  rw [balanced_rescaling_succ, lo_balanced_rescaling complex_coordinates]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem evaluation_card_le : ((finite_evaluation_bound θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (finite_evaluation_bound θ η L).card ≤ count_1 θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (geometric_iteration_bounds h0 h1 hη complex_coordinates).2.2

omit h1 in
theorem sum_reindex_geometric_grid (f : ℝ → ℝ) :
    ∑ l ∈ finite_evaluation_bound θ η L, f (PrimeLocalAnalysis.lo η l) = ∑ k ∈ Finset.range (count_1 θ η), f (θ * L * tangent_minor_cross_identity η ^ k) := by
  unfold finite_evaluation_bound
  rw [Finset.sum_image (Set.injOn_of_injective (balanced_rescaling_strict_mono h0 hη complex_coordinates hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [lo_balanced_rescaling complex_coordinates]

theorem abs_weighted_sum_error_le : |∑ l ∈ finite_evaluation_bound θ η L, PrimeLocalAnalysis.lo η l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := small_parameter_bounds hη complex_coordinates
  obtain ⟨u₁, finite_index_system_data, -⟩ := geometric_iteration_bounds h0 h1 hη complex_coordinates
  have h_mem_679 : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [sum_reindex_geometric_grid h0 hη complex_coordinates hL (· * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η)]
  change |∑ k ∈ Finset.range (count_1 θ η), θ * L * tangent_minor_cross_identity η ^ k * Real.log (tangent_minor_cross_identity η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := geometric_log_sum_bounds h_mem_679 (by linarith : 0 < tangent_minor_cross_identity η) (count_1 θ η)
  set S := ∑ k ∈ Finset.range (count_1 θ η), θ * L * tangent_minor_cross_identity η ^ k * Real.log (tangent_minor_cross_identity η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg h_mem_679 (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right finite_index_system_data hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem weighted_sum_error_le :
    |∑ l ∈ finite_evaluation_bound θ η L, PrimeLocalAnalysis.lo η l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := small_parameter_bounds hη complex_coordinates
  obtain ⟨u₁, finite_index_system_data, -⟩ := geometric_iteration_bounds h0 h1 hη complex_coordinates
  rw [sum_reindex_geometric_grid h0 hη complex_coordinates hL (· ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η)]
  obtain ⟨g₁, g₂⟩ := geometric_log_sum_bounds (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < tangent_minor_cross_identity η) 2) (count_1 θ η)
  have two : ∑ k ∈ Finset.range (count_1 θ η), (θ * L) ^ 2 * (tangent_minor_cross_identity η ^ 2) ^ k * Real.log (tangent_minor_cross_identity η ^ 2) =
      2 * ∑ k ∈ Finset.range (count_1 θ η), (θ * L * tangent_minor_cross_identity η ^ k) ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η = Real.log (tangent_minor_cross_identity η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (tangent_minor_cross_identity η ^ 2) ^ count_1 θ η = (θ * tangent_minor_cross_identity η ^ count_1 θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (count_1 θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (count_1 θ η), (θ * L * tangent_minor_cross_identity η ^ k) ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η
  set u := θ * tangent_minor_cross_identity η ^ count_1 θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) finite_index_system_data]
  have q₃ : tangent_minor_cross_identity η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ tangent_minor_cross_identity η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
