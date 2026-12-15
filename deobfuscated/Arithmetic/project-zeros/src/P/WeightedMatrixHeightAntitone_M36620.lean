module
public import P.WeightedValueEqProjection_M05780

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.SubspaceMeasure
universe u

theorem tendsto_of_antitone_integrals {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  refine tendsto_order.2 ⟨fun w hw => ?_, fun u hu => ?_⟩
  ·
    obtain ⟨δ, hGδ, hδ : 0 < δ⟩ := ((cont.eventually (lt_mem_nhds hw)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    have lo := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const hG.intervalIntegrable
      fun t ht => hG ht.2
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hGδ hδ).trans_le (by simpa using lo)))]
      with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hg i).intervalIntegrable intervalIntegrable_const
      fun t ht => hg i ht.1
    exact lt_of_mul_lt_mul_left (hi.trans_le (by simpa using this)) hδ.le
  ·
    obtain ⟨δ, hGδ, hδ : δ < 0⟩ := ((cont.eventually (gt_mem_nhds hu)).filter_mono
      (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin |>.exists
    have up := intervalIntegral.integral_mono_on (μ := volume) hδ.le hG.intervalIntegrable intervalIntegrable_const
      fun t ht => hG ht.1
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((by simpa using up : _ ≤ -δ * G δ).trans_lt
      (mul_lt_mul_of_pos_left hGδ (neg_pos.2 hδ))))] with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const (hg i).intervalIntegrable
      fun t ht => hg i ht.2
    exact lt_of_mul_lt_mul_left ((by simpa using this : -δ * g i 0 ≤ _).trans_lt hi) (neg_pos.2 hδ).le

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def weighted_matrix_height (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  Fin_101.eta_100 (matrix_subspace v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem weighted_matrix_height_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (weighted_matrix_height v y β) := fun _ _ h =>
  ratio_multiplier_mono (monotone_matrix_subspace v fun i => (y i).anti (sub_le_sub_right h _))

theorem continuous_at_weighted_sum (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (weighted_matrix_height v y β) b := by
  have key : ∀ c, |weighted_matrix_height v y β c - weighted_matrix_height v y β b| ≤ ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (b - β i))| := by
    intro c
    rcases le_total c b with hc | hc
    · rw [abs_of_nonneg (sub_nonneg.2 (weighted_matrix_height_antitone v y β hc))]
      exact (relative_measure_difference_bound v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 (weighted_matrix_height_antitone v y β hc)), neg_sub]
      exact (relative_measure_difference_bound v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub_comm _ _).le)
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    (((h i).tendsto.comp ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun c => (Real.norm_eq_abs _).trans_le (key c)) lim

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem integer_matrix_condition_from_cols_one (v : Matrix ρ κ ℤ) : integer_matrix_condition_4 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j =>
  ⟨.inr j, fun j' => by rw [Matrix.fromCols_apply_inr, Matrix.one_apply]⟩

omit [Fintype κ] in
theorem identity_block_threshold_formula (hm : M.paired_integrals_eq_diagonal = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : weighted_matrix_height (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else weighted_matrix_height v (fun i => y (.inl i)) β b := by
  simp only [weighted_matrix_height, matrix_subspace_sum_eq_sup, Sum.elim_inl, Sum.elim_inr, hy, Mri_100.zero_step, sub_nonpos]
  split_ifs with h
  · rw [matrix_subspace_top_of_basis_columns (U := fun _ => ⊤) fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩, sup_top_eq,
      Fin_101.rank_top_eq_card, hm, mul_one]
  · rw [show matrix_subspace (M := M) (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from integer_matrix_subspace _, sup_bot_eq]

theorem integral_weighted_matrix (hm : M.paired_integrals_eq_diagonal = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, weighted_matrix_height v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (differentiable_at_jacobian_det (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        differentiable_at_jacobian_det (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab)]; ring
  have int : ∀ φ, Integrable (weighted_matrix_bound_1 (Matrix.fromCols v 1) y (Sum.elim β fun _ => φ)) := fun φ => by
    rw [filtration_step_difference hm (integer_matrix_condition_from_cols_one v)]; exact Mri_100.integrable_step_sub_indicator _
  have e : ∀ t, weighted_matrix_bound_1 (Matrix.fromCols v 1) y (Sum.elim β fun _ => b) t - weighted_matrix_bound_1 (Matrix.fromCols v 1) y
      (Sum.elim β fun _ => a) t = (Ioc a b).indicator (fun t => Fintype.card ρ - weighted_matrix_height v (fun i => y (.inl i)) β t) t := by
    intro t
    show weighted_matrix_height _ y _ t - _ - (weighted_matrix_height _ y _ t - _) = _
    rw [identity_block_threshold_formula hm v hy, identity_block_threshold_formula hm v hy]
    rcases le_or_gt t a with global_bound_of_local_estimates | global_bound_of_local_estimates
    · rw [ite_eq_left global_bound_of_local_estimates, ite_eq_left (global_bound_of_local_estimates.trans hab), indicator_of_notMem fun h => h.1.not_ge global_bound_of_local_estimates]; ring
    rcases le_or_gt t b with denominator_mul_height_le_prod | denominator_mul_height_le_prod
    · rw [ite_eq_right global_bound_of_local_estimates.not_ge, ite_eq_left denominator_mul_height_le_prod, indicator_of_mem (show t ∈ Ioc a b from ⟨global_bound_of_local_estimates, denominator_mul_height_le_prod⟩)]; ring
    · rw [ite_eq_right global_bound_of_local_estimates.not_ge, ite_eq_right denominator_mul_height_le_prod.not_ge, indicator_of_notMem fun h => h.2.not_gt denominator_mul_height_le_prod]; ring
  rw [differentiable_at_jacobian_det, differentiable_at_jacobian_det, ← integral_sub (int b) (int a), integral_congr_ae (.of_forall e), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub intervalIntegrable_const
    (weighted_matrix_height_antitone _ _ _).intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul]
  ring

end Ari_102.SubspaceMeasure
