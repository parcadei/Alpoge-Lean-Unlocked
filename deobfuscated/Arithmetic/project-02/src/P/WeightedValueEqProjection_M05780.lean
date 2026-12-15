module

public import P.RatioMultiplierMono_M85829
public import P.IntegrableStepSubIndicator_M80717

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone SubspaceMeasure
universe u

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem complete_filtration_of_finset_sup_eq_top (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) :
    IsCompleteFiltration fun b => matrix_subspace v fun i => (y i).step (b - β i) :=
  Mri_100.filtration_value_difference_bound (monotone_matrix_subspace v) (matrix_subspace_of_integer_condition wed_100) (integer_matrix_subspace v) (relative_measure_difference_bound v)
    fun i => (y i).represents_ultralimit_scalar_action (β i)

def weighted_vector_filtration (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) : Mri_100 (M.Sub ρ) :=
  Mri_100.reindex_bounded_family (fun b => matrix_subspace v fun i => (y i).step (b - β i)) (complete_filtration_of_finset_sup_eq_top wed_100 y β)

theorem weighted_filtration_shift (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (weighted_vector_filtration wed_100 y β).step b = matrix_subspace v fun i => (y i).step (b - β i) := rfl

theorem pullback_step_le_iff (wed_100 : integer_matrix_condition_4 v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (weighted_vector_filtration wed_100 y β).step b ≤ S ↔ ∀ i, int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem paired_diagonal_sub_eq (hm : M.paired_integrals_eq_diagonal = 1) : paired_integrals_eq_diagonal (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact Fin_101.rank_top_eq_card

theorem filtration_step_difference (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) :
    weighted_matrix_bound_1 v y β = fun b => val ((weighted_vector_filtration wed_100 y β).step b) - if b < 0 then paired_integrals_eq_diagonal (M.Sub ρ) else 0 := by
  rw [paired_diagonal_sub_eq hm]
  rfl

theorem weighted_value_eq_projection (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v y β = (weighted_vector_filtration wed_100 y β).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [differentiable_at_jacobian_det, filtration_step_difference hm wed_100, Mri_100.filtration_invariant_eq_integral]

theorem weight_add_const (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    weighted_vector_filtration wed_100 y (fun i => β i + c) = (weighted_vector_filtration wed_100 y β).represents_ultralimit_scalar_action c := by
  ext1
  funext b
  simp only [weighted_filtration_shift, Mri_100.shift_step, sub_sub, add_comm c]

theorem weight_smul (wed_100 : integer_matrix_condition_4 v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    weighted_vector_filtration wed_100 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • weighted_vector_filtration wed_100 y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [weighted_filtration_shift, MetricCone.nnreal_zero_smul, NNReal.coe_zero, zero_mul, sub_zero, Mri_100.zero_step]
    split_ifs
    exacts [matrix_subspace_of_integer_condition wed_100, integer_matrix_subspace v]
  · simp only [weighted_filtration_shift, Mri_100.smul_step_bounds h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem weight_convex_le (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (weighted_vector_filtration wed_100 y fun i => s * β i + t * β' i).step c ≤
      (s • weighted_vector_filtration wed_100 y β ⊞₂ t • weighted_vector_filtration wed_100 y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [Mri_100.sum_step_eq_finset_sup]
  refine le_iInf₂ fun c' hc' => (pullback_step_le_iff wed_100).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [Mri_100.smul_step_bounds hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (pullback_step_le_iff wed_100 (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [Mri_100.smul_step_bounds ht]
    refine le_trans (int_102.Sub.gradient_estimate_mono _ ((y i).anti ?_)) ((pullback_step_le_iff wed_100).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end Ari_102
