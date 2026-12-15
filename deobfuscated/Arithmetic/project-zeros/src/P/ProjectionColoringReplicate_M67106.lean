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
  have int_109 : homogeneous_gradient_estimate w Z ≤ Z.pow ρ := by
    have := int_102.Sub.map_pow_le_pow_1 (M := M.toint_102) (Matrix.of fun i (_ : Unit) => w i) Z
    rwa [int_102.Sub.pow_unit_1] at this
  exact le_inf ((gradient_estimate_mono w inf_le_left).trans int_109) (gradient_estimate_mono w inf_le_right)

theorem projection_coloring_replicate (z : M.F) : (submodule_filtration ρ z).mul_volume_ball_le_lintegral_of_circle_average = Fintype.card ρ * z.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.filtration_invariant_eq_integral, Mri_100.filtration_invariant_eq_integral, ← integral_const_mul]
  congr 1 with a
  simp only [pow_step, val_eq_ratio_multiplier, matrix_bounds_of_pow, Fin_101.paired_diagonal_sub_eq, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem weighted_vector_step [DecidableEq ρ] (wed_100 : integer_matrix_condition_4 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (weighted_vector_filtration wed_100 (fun i => z ⊞₂ y i) β).step b ≤ (submodule_filtration ρ z ⊞₂ weighted_vector_filtration wed_100 y β).step b := by
  rw [weighted_filtration_shift]
  refine matrix_subspace_le fun i => ?_
  rw [Mri_100.sum_step_eq_finset_sup, Mri_100.sum_step_eq_finset_sup]
  refine le_iInf₂ fun b' hb' => ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (gradient_estimate_mono _ (iInf₂_le _ hc)).trans ?_
  show int_102.Sub.map _ (⨆ a, _) ≤ _
  rw [Fin_101.map_isup]
  refine iSup_le fun a => le_iSup_of_le a ((gradient_inf_le _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [weighted_filtration_shift]
  convert column_subspace_le_matrix_subspace v (fun k => (y k).step (b' - a - β k)) i using 3
  ring

private theorem filtration_subspace_map_sup_le {ι : Type} [Fintype ι] (C : M.DescendingFiltration) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) (T : M.Sub ι) :
    C.filtration_subspace_map ι (S ⊔ T) ≤ C.filtration_subspace_map ι S ⊔ C.filtration_subspace_map ι T := by
  have local_sq_error_cutoff_estimate : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine CompleteStrictRank.power_growth_estimate.1 ?_
  refine le_of_le_of_eq ?_ (CompleteStrictRank.lift_sup_1 _ _).symm
  refine int_102.Sub.le_iff_pointwise.2 fun x hx => ?_
  have := fun j => Submodule.mem_sup.1 (int_102.Sub.le_iff_pointwise.1 (local_sq_error_cutoff_estimate j) ((C.mem_filtration_layer_iff _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, (C.mem_filtration_layer_iff S _).2 ha,
    fun p => b p.2.2 p.1, (C.mem_filtration_layer_iff T _).2 hb, funext fun p => ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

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
  have h_loc_8710 : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), eta_100 (C.filtration_subspace_map μ
      A) = eta_100 A := fun A => C.siegel_value_le_of_polynomial_map.rank_transport_eq _ A
  have eq_limit_of_normalized_gap : ∀ {N : Fin_101.{u} K} {A B : N.Sub ρ}, A ≤ B → eta_100 B ≤ eta_100 A → A = B :=
    fun l e => eq_of_le_of_not_lt l fun hlt => (subspace_measure_strict_mono hlt).not_ge e
  have ker : ∀ N : Fin_101.{u} K,
      eta_100 ((⊥ : N.Sub ρ).exi_108 t) = Fintype.card ι * N.paired_integrals_eq_diagonal - Fintype.card ρ * N.paired_integrals_eq_diagonal := by
    intro N
    have := Fin_101.weight_eq_map_add_inf_ker t (⊤ : N.Sub ι)
    rw [exists_theta_mem_mul_with_smul_identity N, top_inf_eq, rank_top_eq_card, rank_top_eq_card] at this
    linarith
  have hbot : C.filtration_subspace_map ρ ⊥ = ⊥ := (eq_limit_of_normalized_gap bot_le (by rw [h_loc_8710, bottom_weight_eq_zero, bottom_weight_eq_zero])).symm
  have h_loc_18941 : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal := by rw [Fin_101.paired_integrals_eq_diagonal, ← C.siegel_value_le_of_polynomial_map.top_valuation_decomposition Unit]; exact h_loc_8710 _
  have hY := int_102.Sub.inf_comap_map_eq_sup t S
  have h_loc_3746 : ((S.map t).exi_108 t).map t = S.map t := by rw [int_102.Sub.map_inf_preimage_eq, exists_theta_mem_mul_with_smul_identity M, top_inf_eq]
  have h_lt_135 := Fin_101.weight_eq_map_add_inf_ker t ((S.map t).exi_108 t)
  rw [h_loc_3746, inf_eq_right.2 (le_sup_right.trans hY.ge)] at h_lt_135
  have h_loc_2516 := Fin_101.weight_eq_map_add_inf_ker t (C.filtration_subspace_map ι ((S.map t).exi_108 t))
  have hi : eta_100 (C.filtration_subspace_map ι ((S.map t).exi_108 t) ⊓ int_102.Sub.exi_108 t ⊥) ≤ eta_100 ((⊥ : C.transfer_invariant_valuation_predicate.Sub ρ).exi_108 t) :=
    ratio_multiplier_mono inf_le_right
  rw [ker, h_loc_18941, ← ker M] at hi
  have hle : (C.filtration_subspace_map ι ((S.map t).exi_108 t)).map t ≤ C.filtration_subspace_map ρ (S.map t) :=
    (C.map_filtration_subspace_le t _).trans_eq (by rw [h_loc_3746])
  rw [← eq_limit_of_normalized_gap hle (by rw [h_loc_8710] at h_loc_2516 ⊢; linarith), hY]
  have hK : C.filtration_subspace_map ι ((⊥ : M.Sub ρ).exi_108 t) ≤ (⊥ : C.transfer_invariant_valuation_predicate.Sub ρ).exi_108 t := by
    simpa [hbot] using C.filtration_matrix_map_le t (⊥ : M.Sub ρ)
  refine (int_102.Sub.map_monomial_1 t (filtration_subspace_map_sup_le C h _)).trans ?_
  rw [int_102.Sub.subspace_correspondence_map_sup]
  exact sup_le le_rfl ((int_102.Sub.map_monomial_1 t hK).trans ((int_102.Sub.map_comap_le_1 t ⊥).trans bot_le))

theorem matrix_subspace_mass_eq [DecidableEq ρ] (wed_100 : integer_matrix_condition_4 v) (C : M.DescendingFiltration) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    eta_100 (matrix_subspace v fun i => C.filtration_subspace_map Unit (U i)) = eta_100 (matrix_subspace v U) := by
  refine le_antisymm (matrix_subspace_measure_lower_bound C.siegel_value_le_of_polynomial_map U) ?_
  have hlo_136 : ∀ {N : Fin_101.{u} K} (W : κ → N.Sub Unit),
      matrix_subspace v W = (int_102.Sub.wei_100 W).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
    fun W => isup_column_images_eq_product_map (Matrix.of fun k i => (v k i : K)) W
  have exists_theta_mem_mul_with_smul_identity : ∀ N : Fin_101.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 :
          K)) = ⊤ := fun N => by
    convert matrix_subspace_of_integer_condition (M := N) wed_100 using 1
    rw [hlo_136]
    exact congrArg _ int_102.Sub.weighted_product_top.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ int_102.Sub.wei_100 U ∨ int_102.Sub.wei_100 U ≤ (C.c j).pow (Unit ×
      κ) := fun j =>
    (h j).imp (fun hj x hx => int_102.Sub.mem_weighted_product_iff.2 fun i => hj i (int_102.Sub.aeval_mem_submodule_pow.1 hx ((), i)))
      (fun hj x hx => int_102.Sub.aeval_mem_submodule_pow.2 fun p => hj p.2 (int_102.Sub.mem_weighted_product_iff.1 hx p.2))
  have hpi : C.filtration_subspace_map (Unit × κ) (int_102.Sub.wei_100 U) ≤ int_102.Sub.wei_100 fun i => C.filtration_subspace_map Unit (U i) := by
    rw [int_102.Sub.coordinate_product_eq_inf (fun i => C.filtration_subspace_map Unit (U i))]
    refine Finset.le_inf fun i _ => ((C.filtration_subspace_map _).mono ?_).trans (C.filtration_matrix_map_le _ _)
    exact (int_102.Sub.coordinate_product_eq_inf U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [hlo_136, hlo_136]
  exact (C.siegel_value_le_of_polynomial_map.rank_transport_eq ρ _).symm.le.trans
    ((ratio_multiplier_mono (descending_filtration_map_bound C exists_theta_mem_mul_with_smul_identity hcomp)).trans (ratio_multiplier_mono (int_102.Sub.map_monomial_1 _ hpi)))

theorem matrix_subspace_measure_difference [DecidableEq ρ] (wed_100 : integer_matrix_condition_4 v) (C : M.DescendingFiltration) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    eta_100 (matrix_subspace v U) - eta_100 (matrix_subspace v fun i => C.filtration_subspace_map Unit (U i)) ≤ Fintype.card κ * (eta_100 A - eta_100 B) := by
  have hconst := matrix_subspace_mass_eq (v := v) wed_100 C (U := fun _ : κ => B)
    fun j => (h j).imp (fun l _ => l) (fun l _ => l)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => eta_100 (U i) - eta_100 B) _
    fun i _ => sub_le_sub_right (ratio_multiplier_mono (hA i)) _
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [relative_measure_difference_bound v U (fun _ => B) hB,
    ratio_multiplier_mono (monotone_matrix_subspace v fun i => (C.filtration_subspace_map Unit).mono (hB i))]

end Ari_102.MatrixMeasure_3
