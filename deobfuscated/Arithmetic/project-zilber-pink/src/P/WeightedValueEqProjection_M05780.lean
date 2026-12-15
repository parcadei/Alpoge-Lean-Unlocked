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
    IsCompleteFiltration fun b => matrix_subspace v fun i => (y i).step (b - β i) := by
  simpa only [Mri_100.shift_step] using
    Mri_100.filtration_value_difference_bound (monotone_matrix_subspace (M := M) v) (matrix_subspace_of_integer_condition wed_100) (integer_matrix_subspace v)
    (fun U V h => relative_measure_difference_bound v U V h) fun i => (y i).represents_ultralimit_scalar_action (β i)

def weighted_vector_filtration (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) : Mri_100 (M.Sub ρ) :=
  Mri_100.reindex_bounded_family (fun b => matrix_subspace v fun i => (y i).step (b - β i)) (complete_filtration_of_finset_sup_eq_top wed_100 y β)

theorem weighted_filtration_shift (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (weighted_vector_filtration wed_100 y β).step b = matrix_subspace v fun i => (y i).step (b - β i) := rfl

theorem pullback_step_le_iff (wed_100 : integer_matrix_condition_4 v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (weighted_vector_filtration wed_100 y β).step b ≤ S ↔ ∀ i, int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [weighted_filtration_shift]
  exact ⟨fun h i => (column_subspace_le_matrix_subspace v _ i).trans h, matrix_subspace_le⟩

omit [DecidableEq ρ] in
theorem paired_diagonal_sub_eq (hm : M.paired_integrals_eq_diagonal = 1) : paired_integrals_eq_diagonal (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : matrix_subspace (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    matrix_subspace_top_of_basis_columns fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change Fin_101.eta_100 (⊤ : M.Sub ρ) = _
  rw [← top, identity_matrix_bound_eq_sum, show Fin_101.eta_100 (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem filtration_step_difference (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) :
    weighted_matrix_bound_1 v y β = fun b => val ((weighted_vector_filtration wed_100 y β).step b) - if b < 0 then paired_integrals_eq_diagonal (M.Sub ρ) else 0 := by
  funext b
  rw [weighted_matrix_bound_1, weighted_filtration_shift, paired_diagonal_sub_eq hm]
  rfl

theorem weighted_value_eq_projection (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v y β = (weighted_vector_filtration wed_100 y β).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [differentiable_at_jacobian_det, Mri_100.filtration_invariant_eq_integral, filtration_step_difference hm wed_100]

theorem weight_add_const (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    weighted_vector_filtration wed_100 y (fun i => β i + c) = (weighted_vector_filtration wed_100 y β).represents_ultralimit_scalar_action c := by
  refine Mri_100.ext (funext fun b => ?_)
  rw [Mri_100.shift_step, weighted_filtration_shift, weighted_filtration_shift]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem weight_smul (wed_100 : integer_matrix_condition_4 v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    weighted_vector_filtration wed_100 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • weighted_vector_filtration wed_100 y β := by
  refine Mri_100.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [MetricCone.nnreal_zero_smul, weighted_filtration_shift, Mri_100.zero_step, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact matrix_subspace_of_integer_condition (M := M) wed_100
    · exact integer_matrix_subspace (M := M) v
  · rw [Mri_100.smul_step_bounds hξ, weighted_filtration_shift, weighted_filtration_shift]
    congr 1
    funext i
    rw [Mri_100.smul_step_bounds hξ]
    congr 1
    field_simp

theorem weight_convex_le (wed_100 : integer_matrix_condition_4 v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (weighted_vector_filtration wed_100 y fun i => s * β i + t * β' i).step c ≤
      (s • weighted_vector_filtration wed_100 y β ⊞₂ t • weighted_vector_filtration wed_100 y β').step c := by
  rw [Mri_100.sum_step_eq_finset_sup]
  refine le_iInf₂ fun c' hc' =>
    ((weighted_vector_filtration wed_100 y _).anti (le_of_lt hc')).trans ((pullback_step_le_iff wed_100).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : K)) ((y i).step w) ≤ (weighted_vector_filtration wed_100 y γ).step b :=
    fun γ b e => e ▸ (pullback_step_le_iff wed_100).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [Mri_100.smul_step_bounds hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [Mri_100.smul_step_bounds ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end Ari_102
