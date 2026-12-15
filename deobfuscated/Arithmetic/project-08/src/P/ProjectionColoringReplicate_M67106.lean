module

public import P.WeightedValueEqProjection_M05780

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.MatrixMeasure_3
open MetricCone SubspaceMeasure int_102.Sub Fin_101
universe u

variable {K : Type} [Field K] {M M' : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem gradient_inf_le (w : ρ → K) (Z U : M.Sub Unit) : homogeneous_gradient_estimate w (Z ⊓ U) ≤ Z.pow ρ ⊓ homogeneous_gradient_estimate w U := by
  refine le_inf ?_ (gradient_estimate_mono w inf_le_right)
  have h := map_pow_le_pow_1 (Matrix.of fun j (_ : Unit) => w j) Z
  rw [pow_unit_1] at h
  exact (gradient_estimate_mono w inf_le_left).trans h

theorem projection_coloring_replicate (z : M.F) : (submodule_filtration ρ z).mul_volume_ball_le_lintegral_of_circle_average = Fintype.card ρ * z.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.filtration_invariant_eq_integral, Mri_100.filtration_invariant_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [pow_step, val_eq_ratio_multiplier, matrix_bounds_of_pow, Fin_101.paired_diagonal_sub_eq, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem weighted_vector_step [DecidableEq ρ] (wed_100 : integer_matrix_condition_4 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (weighted_vector_filtration wed_100 (fun i => z ⊞₂ y i) β).step b ≤ (submodule_filtration ρ z ⊞₂ weighted_vector_filtration wed_100 y β).step b := by
  rw [Mri_100.sum_step_eq_finset_sup]
  refine le_iInf₂ fun c hc => (pullback_step_le_iff wed_100).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [Mri_100.sum_step_eq_finset_sup]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (gradient_estimate_mono _ split).trans ((Fin_101.map_isup _ _).trans_le (iSup_mono fun a => ?_))
  refine (gradient_inf_le _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (pullback_step_le_iff wed_100).1 le_rfl i

omit [Fintype κ] in
theorem matrix_subspace_transfer_le (d : MeasurePreservingSubmoduleMap M M') (U : κ → M.Sub Unit) :
    matrix_subspace v (fun i => d.transfer_invariant_valuation_predicate Unit (U i)) ≤ d.transfer_invariant_valuation_predicate ρ (matrix_subspace v U) :=
  matrix_subspace_le fun i => (d.map_le _ (U i)).trans ((d.transfer_invariant_valuation_predicate ρ).mono (column_subspace_le_matrix_subspace v U i))

omit [Fintype κ] in
theorem matrix_subspace_measure_lower_bound (d : MeasurePreservingSubmoduleMap M M') (U : κ → M.Sub Unit) :
    eta_100 (matrix_subspace v fun i => d.transfer_invariant_valuation_predicate Unit (U i)) ≤ eta_100 (matrix_subspace v U) :=
  (ratio_multiplier_mono (matrix_subspace_transfer_le d U)).trans_eq (d.rank_transport_eq ρ _)

theorem descending_filtration_map_bound {ι : Type} [Fintype ι] (C : M.DescendingFiltration) {t : Matrix ρ ι K}
    (exists_theta_mem_mul_with_smul_identity : ∀ N : Fin_101.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.filtration_subspace_map ρ (S.map t) ≤ (C.filtration_subspace_map ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.interval_product_eq_filtration
  rw [← hφ, ← hφ]
  refine (φ.mono ((int_102.product_subobject_le_iff.2 fun j => ?_).trans_eq (int_102.product_subobject_commutes_with_map t _))).trans_eq (φ.map_polynomial_action t _)
  rcases h j.castSucc with hj | hj
  · have top : interval_subspace_map (C.witt_level_representation_bound j) ι S = ⊤ := by
      rw [← top_le_iff, ← interval_subspace_map_top (C.witt_level_representation_bound j) ι, interval_subspace_map_le_iff_1, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((exists_theta_mem_mul_with_smul_identity _).symm.trans (by rw [top]))
  · exact (interval_map_commutes _ t hj).le

theorem matrix_subspace_mass_eq [DecidableEq ρ] (wed_100 : integer_matrix_condition_4 v) (C : M.DescendingFiltration) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    eta_100 (matrix_subspace v fun i => C.filtration_subspace_map Unit (U i)) = eta_100 (matrix_subspace v U) := by
  refine le_antisymm (matrix_subspace_measure_lower_bound C.siegel_value_le_of_polynomial_map U) ((C.siegel_value_le_of_polynomial_map.rank_transport_eq ρ _).ge.trans (ratio_multiplier_mono ?_))
  have image : ∀ {N : Fin_101.{u} K} (V : κ → N.Sub Unit),
      matrix_subspace v V = (int_102.Sub.wei_100 V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => isup_column_images_eq_product_map (cast_int_matrix K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = int_102.Sub.wei_100 fun _ => c := fun c =>
    int_102.Sub.ext fun x => by
      rw [aeval_mem_submodule_pow, mem_weighted_product_iff]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (descending_filtration_map_bound C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.siegel_value_le_of_polynomial_map.transfer_weighted_product U))
  · rw [← weighted_product_top, ← image]
    exact matrix_subspace_of_integer_condition wed_100
  · rw [pow]
    exact (h j).imp weighted_product_mono weighted_product_mono

theorem matrix_subspace_measure_difference [DecidableEq ρ] (wed_100 : integer_matrix_condition_4 v) (C : M.DescendingFiltration) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    eta_100 (matrix_subspace v U) - eta_100 (matrix_subspace v fun i => C.filtration_subspace_map Unit (U i)) ≤ Fintype.card κ * (eta_100 A - eta_100 B) := by
  have up : eta_100 (matrix_subspace v U) - eta_100 (matrix_subspace v fun _ => B) ≤ Fintype.card κ * (eta_100 A - eta_100 B) := by
    refine (relative_measure_difference_bound v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (ratio_multiplier_mono (hA i)) _
  have keep := matrix_subspace_mass_eq wed_100 C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : eta_100 (matrix_subspace v fun _ => C.filtration_subspace_map Unit B) ≤ eta_100 (matrix_subspace v fun i => C.filtration_subspace_map Unit (U i)) :=
    ratio_multiplier_mono (monotone_matrix_subspace v fun i => (C.filtration_subspace_map Unit).mono (hB i))
  linarith

end Ari_102.MatrixMeasure_3
