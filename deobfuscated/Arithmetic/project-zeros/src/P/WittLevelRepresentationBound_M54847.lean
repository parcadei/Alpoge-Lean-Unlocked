module

public import P.IntegralLieMatrixRealization_M45919
public import P.LogPowMono_M01312
public import P.MatrixSequenceEntryZero_M01872
public import P.CompactChartDensityGluing_M52287

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

private def real_integral_kernel (a x : ℝ) : ℝ := (max 0 (min x |a|)) ^ 2

private theorem truncated_square_mono (a : ℝ) {x y : ℝ} (h : x ≤ y) : real_integral_kernel a x ≤ real_integral_kernel a y := by
  unfold real_integral_kernel
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_min h le_rfl)) 2

private theorem truncated_square_le_square (a x : ℝ) : real_integral_kernel a x ≤ a ^ 2 := by
  unfold real_integral_kernel
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg a) (min_le_right _ _)) 2

private theorem truncated_square_zero (a : ℝ) : real_integral_kernel a 0 = 0 := by
  unfold real_integral_kernel
  rw [min_eq_left (abs_nonneg a)]
  simp

private theorem witt_level_representation_bound (a : ℝ) (t i : ℕ) (hi : 2 ^ t < i) :
    (2 : ℝ) ^ t * ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤
      real_integral_kernel a ((i : ℝ) - 1) - real_integral_kernel a ((i : ℝ) - 2) := by
  have h1t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2t : (2 : ℝ) ^ t + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
  have hmono := truncated_square_mono a (show (i : ℝ) - 2 ≤ (i : ℝ) - 1 by linarith)
  have exi_138 : (i : ℝ) - 1 ≤ |a| → (2 : ℝ) ^ t ≤ real_integral_kernel a ((i : ℝ) - 1) - real_integral_kernel a ((i : ℝ) - 2) := by
    intro ha
    unfold real_integral_kernel
    rw [min_eq_left ha, min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs with ha hb hb
  · linarith
  · have := exi_138 (by rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · have := exi_138 (by rw [abs_of_neg (by linarith)]; linarith)
    linarith
  · linarith

private theorem sum_shifted_differences (f : ℝ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, (f ((i : ℝ) - 1) - f ((i : ℝ) - 2)) = f ((n : ℝ) - 1) - f ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih]
    push_cast
    ring_nf

private theorem dyadic_tail_sum_le_sq (a : ℝ) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤ a ^ 2 := by
  calc _ ≤ ∑ t ∈ Finset.range ν, ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          (real_integral_kernel a ((i : ℝ) - 1) - real_integral_kernel a ((i : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => witt_level_representation_bound a t i (Finset.mem_Ioc.1 hi).1
    _ = ∑ t ∈ Finset.range ν, (real_integral_kernel a ((2 : ℝ) ^ (t + 1) - 1) - real_integral_kernel a ((2 : ℝ) ^ t - 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sum_shifted_differences _ _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))]
        push_cast
        rfl
    _ = real_integral_kernel a ((2 : ℝ) ^ ν - 1) - real_integral_kernel a ((2 : ℝ) ^ 0 - 1) :=
        Finset.sum_range_sub (fun t => real_integral_kernel a ((2 : ℝ) ^ t - 1)) ν
    _ ≤ a ^ 2 := by
        rw [pow_zero, sub_self, truncated_square_zero, sub_zero]
        exact truncated_square_le_square a _

private theorem period_endomorphism_descent (F : ℝ → ℝ) (b : ℕ) :
    ∑ m : Fin (2 * (2 * b)), (if (m : ℕ) < b then F (2 * (b : ℝ) - m) else
      if (m : ℕ) < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) := by
  have hfin := Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) (2 * (2 * b))
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive _ (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have h1 : ∑ m ∈ Finset.range b, (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = ∑ m ∈ Finset.range b, F (2 * (b : ℝ) - m) :=
    Finset.sum_congr rfl fun m hm => by simp only [Finset.mem_range.1 hm, ↓reduceIte]
  have h2 : ∑ m ∈ Finset.Ico b (3 * b), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, h', ↓reduceIte]
  have h3 : ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (1 - F (2 * (b : ℝ) - m)) :=
    Finset.sum_congr rfl fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, show ¬ m < 3 * b by omega, ↓reduceIte]
  rw [h1, h2, h3, zero_add]
  have hsplit : ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) =
      ∑ i ∈ Finset.Ioc b (2 * b), F i + ∑ i ∈ Finset.Ioc b (2 * b), (1 - F (1 - i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun m => 2 * b - m) (fun i => 2 * b - i) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      rw [Nat.cast_sub (by omega : a ≤ 2 * b)]
      push_cast
      ring_nf
  · refine Finset.sum_nbij' (fun m => m + 1 - 2 * b) (fun i => i + 2 * b - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega : 2 * b ≤ a + 1)]
      push_cast
      ring_nf

theorem subspace_weight_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (z : Fin k → A.M.F),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b → (∀ v, A.type_a_weight_parity_condition (z v)) →
      subspace_weight node d (2 * b) (paired_block_subspace z (2 * b)) ≤ subspace_weight node d b (paired_block_subspace z b) +
        C * k * b * Real.log (2 * H) * ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
          (Fin_101.eta_100 ((z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((z v).step (1 - (i : ℝ)))) +
        C * scaled_observable_preserves_invariant_tensors (12 * k * b) := by
  classical
  obtain ⟨C, hC⟩ := weighted_fibre_sum_difference
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro A d k node H b z hinj hH ind_103 hb hz
  let matrix_inv_and_det_derivative_formulas : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => (z v).step (2 * (b : ℝ) - m)
  let dedekind_valuation_condition_1 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤
  let threshold_subspace_1 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => matrix_inv_and_det_derivative_formulas v m ⊓ dedekind_valuation_condition_1 v m
  have e2 : paired_block_subspace z (2 * b) = assemble_coordinate_subspaces matrix_inv_and_det_derivative_formulas := by
    simp only [paired_block_subspace, assemble_coordinate_subspaces, matrix_inv_and_det_derivative_formulas, Nat.cast_mul, Nat.cast_ofNat]
  have e1 : polynomial_block_subspace z b = assemble_coordinate_subspaces dedekind_valuation_condition_1 := rfl
  have par_101 : ∀ v, Monotone (matrix_inv_and_det_derivative_formulas v) := fun v m m' h => (z v).anti (by
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith)
  have hm1 : ∀ v, Monotone (dedekind_valuation_condition_1 v) := by
    intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    have hr : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h'
    simp only [dedekind_valuation_condition_1]
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact (z v).anti (by linarith) | omega
  have hm0 : ∀ v, Monotone (threshold_subspace_1 v) := fun v => (par_101 v).inf (hm1 v)
  have exists_norm_reduction : ∀ v m, A.GeneratedSublattice (matrix_inv_and_det_derivative_formulas v m) := fun v m => (hz v).2 _
  have hw1 : ∀ v m, A.GeneratedSublattice (dedekind_valuation_condition_1 v m) := by
    intro v m
    simp only [dedekind_valuation_condition_1]
    split_ifs
    exacts [generated_sublattice_bot_1, (hz v).2 _, generated_sublattice_top_1]
  have hw0 : ∀ v m, A.GeneratedSublattice (threshold_subspace_1 v m) := fun v m => generated_sublattice_inf (exists_norm_reduction v m) (hw1 v m)
  have hb2 : 1 ≤ 2 * b := by omega
  have l1 := hC A d k node H (2 * b) matrix_inv_and_det_derivative_formulas threshold_subspace_1 hinj hH ind_103 hb2 par_101 hm0 (fun v m => inf_le_left) exists_norm_reduction hw0
  have exists_square_decomposition_of_quartic := hC A d k node H (2 * b) dedekind_valuation_condition_1 threshold_subspace_1 hinj hH ind_103 hb2 hm1 hm0 (fun v m => inf_le_right) hw1 hw0
  obtain ⟨h_arg_10343, matrix_eq_zero_of_commute⟩ := pull_degree_identity node d hinj hb hz
  have h_loc_17218 : subspace_weight node d (2 * b) (assemble_coordinate_subspaces dedekind_valuation_condition_1) = subspace_weight node d b (paired_block_subspace z b) := by
    rw [← e1]
    unfold subspace_weight
    rw [h_arg_10343, matrix_eq_zero_of_commute]
  have hlg : ∀ U : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit,
      Fin_101.eta_100 (assemble_coordinate_subspaces U) = ∑ v, ∑ m, Fin_101.eta_100 (U v m) := by
    intro U
    unfold assemble_coordinate_subspaces
    rw [Fin_101.product_dimension_eq_sum]
    simp only [weighted_atlas_transform.rank_direct_sum_eq_sum]
  have h_loc_24986 : ∀ v, ∑ m, Fin_101.eta_100 (matrix_inv_and_det_derivative_formulas v m) - ∑ m, Fin_101.eta_100 (threshold_subspace_1 v m) +
      (∑ m, Fin_101.eta_100 (dedekind_valuation_condition_1 v m) - ∑ m, Fin_101.eta_100 (threshold_subspace_1 v m)) = ∑ i ∈ Finset.Ioc b (2 * b),
        (Fin_101.eta_100 ((z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((z v).step (1 - (i : ℝ)))) := by
    intro v
    rw [← period_endomorphism_descent (fun x => Fin_101.eta_100 ((z v).step x)) b, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [threshold_subspace_1, dedekind_valuation_condition_1, matrix_inv_and_det_derivative_formulas]
    split_ifs
    · rw [inf_bot_eq, Fin_101.bottom_weight_eq_zero]
      ring
    · rw [inf_idem]
      ring
    · rw [inf_top_eq, MatrixMeasures.rank_top_eq_card A Unit]
      simp
  have hS : Fin_101.eta_100 (assemble_coordinate_subspaces matrix_inv_and_det_derivative_formulas) - Fin_101.eta_100 (assemble_coordinate_subspaces threshold_subspace_1) + (Fin_101.eta_100 (assemble_coordinate_subspaces dedekind_valuation_condition_1) - Fin_101.eta_100 (assemble_coordinate_subspaces threshold_subspace_1)) =
      ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
        (Fin_101.eta_100 ((z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((z v).step (1 - (i : ℝ)))) := by
    rw [hlg, hlg, hlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => h_loc_24986 v
  have hS0 : 0 ≤ ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (Fin_101.eta_100 ((z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((z v).step (1 - (i : ℝ)))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => ?_
    have h0 := Fin_101.subspace_measure_nonneg_1 ((z v).step (i : ℝ))
    have h1 : Fin_101.eta_100 ((z v).step (1 - (i : ℝ))) ≤ 1 := by
      have := Fin_101.ratio_multiplier_mono (le_top : (z v).step (1 - (i : ℝ)) ≤ ⊤)
      rw [MatrixMeasures.rank_top_eq_card A Unit] at this
      simpa using this
    linarith
  rw [e2, ← h_loc_17218]
  rw [show 6 * k * (2 * b) = 12 * k * b by ring] at l1 exists_square_decomposition_of_quartic
  push_cast at l1 exists_square_decomposition_of_quartic
  set S := ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (Fin_101.eta_100 ((z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((z v).step (1 - (i : ℝ)))) with h_loc_17124
  have exh_100 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  have hL : 0 ≤ (k : ℝ) * b * Real.log (2 * (H : ℝ)) * S := by positivity
  have exists_homogeneous_specialization : 0 ≤ scaled_observable_preserves_invariant_tensors (12 * k * b) := reciprocal_integral_bound_nonneg _
  have h_mem_1968 := le_abs_self C
  have a1 := le_trans (le_abs_self _) l1
  have a2 := le_trans (neg_le_abs _) exists_square_decomposition_of_quartic
  have p1 : 0 ≤ (|C| - C) * ((k : ℝ) * b * Real.log (2 * (H : ℝ)) * S) := mul_nonneg (by linarith) hL
  have p2 : 0 ≤ (|C| - C) * scaled_observable_preserves_invariant_tensors (12 * k * b) := mul_nonneg (by linarith) exists_homogeneous_specialization
  have key : (Fin_101.eta_100 (assemble_coordinate_subspaces matrix_inv_and_det_derivative_formulas) - Fin_101.eta_100 (assemble_coordinate_subspaces threshold_subspace_1)) * (C * k * (2 * b) * Real.log (2 * H)) +
      (Fin_101.eta_100 (assemble_coordinate_subspaces dedekind_valuation_condition_1) - Fin_101.eta_100 (assemble_coordinate_subspaces threshold_subspace_1)) * (C * k * (2 * b) * Real.log (2 * H)) =
      2 * C * k * b * Real.log (2 * H) * S := by
    rw [← hS]
    ring
  nlinarith

theorem step_mass_comparison {A : DenseRationalPlaceSystem} {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      (Fin_101.eta_100 (z.step (i : ℝ)) + 1 - Fin_101.eta_100 (z.step (1 - (i : ℝ)))) ≤ isi_100 z ^ 2 := by
  classical
  have com_102 : ∀ S : A.M.Sub Unit, Ari_102.val S = Fin_101.eta_100 S := fun S => Fin_101.val_eq_ratio_multiplier S
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := by
    rw [Ari_102.paired_integrals_eq_diagonal, com_102, MatrixMeasures.rank_top_eq_card A Unit]
    simp
  have hT : ∀ i : ℕ, Fin_101.eta_100 (z.step (i : ℝ)) + 1 - Fin_101.eta_100 (z.step (1 - (i : ℝ))) =
      ∫ a, ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.exists_computable_theta_level := by
    intro i
    have hI1 : MeasureTheory.Integrable ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ)) z.exists_computable_theta_level :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (1 - (i : ℝ))).indicator (1 : ℝ → ℝ)) z.exists_computable_theta_level :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_indicator_one measurableSet_Ici,
      MeasureTheory.integral_indicator_one measurableSet_Iio, Mri_100.measure_ici_eq_step, Mri_100.measure_below_eq_total_sub_step, h_loc_18941, com_102, com_102]
    ring
  have hint : ∀ t i : ℕ, MeasureTheory.Integrable
      (fun a => (Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) z.exists_computable_theta_level :=
    fun t i => ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.exists_computable_theta_level := (Mri_100.mem_lp_two_id z).integrable_sq
  rw [Mri_100.norm_sq_eq_integral_sq]
  calc _ = ∫ a, ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.exists_computable_theta_level := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hint t i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => hT i)
    _ ≤ ∫ a, a ^ 2 ∂z.exists_computable_theta_level :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _) hsq fun a => dyadic_tail_sum_le_sq a ν

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
