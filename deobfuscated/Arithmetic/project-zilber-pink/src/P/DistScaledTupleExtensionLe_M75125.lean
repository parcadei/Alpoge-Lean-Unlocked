module
public import P.TupleExtensionNormIndicator_M33898
public import P.PolynomialNormApproximation_M48122
public import P.LogarithmicParameterEstimate_M23247
public import P.MatrixSplittingEstimate_M21884

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D} {n : ℕ}
  {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset prime_measure_index}
  {G : Subgroup residue_coordinate_space} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_loc_230 ζ : ℝ}

theorem dist_scaled_tuple_extension_le (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ)
    (x : Fin k → (Bool × Fin H') × G) (hx : projective_tuple_condition (residue_projective_point p Y H' G) (padic_residue_locus p H' k) x) :
    dist (lam.toNNReal⁻¹ • (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113
        ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (isi_100 (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have prime_measure_eq_4 := F.prime_measure_eq_4
  let c : Fin k → OnePoint (ZMod p) := fun j => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, residue_projective_point p Y H' G (x j) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (c j) := fun j => rfl
  have h_inj_175 : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have h_loc_13677 : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact h_inj_175 h.choose_spec
  have h_mem_1770 : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [h_loc_13677]
  let z : OnePoint (ZMod p) → W.M.F := fun u => theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G (x (jx u))
  let L : OnePoint (ZMod p) → characteristic_locus → ZMod (p ^ n) :=
    fun u o => h_arg_9710 o + ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x (jx u)).1 : ℤ) : ZMod (p ^ n)) * h_arg_7136 o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (matrix_splitting_estimate F (x (jx u))).choose
  let B : OnePoint (ZMod p) → FilteredNilpotentGenerators := fun u => ⟨((x (jx u)).2 : residue_coordinate_space), I₀⟩
  have hlo_133 : ∀ s, (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113 s =
      (projective_scalar_extension N z).exi_113 s := by
    intro s
    unfold tuple_scalar_extension projective_scalar_extension
    rw [finite_fiber_map_eq_modification, finite_fiber_map_eq_modification]
    have h_loc_4948 : N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) = Finset.univ.image (residue_projective_point p Y H' G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [h_loc_4948]
    apply finite_point_modification_congr
    intro v wed_100
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp wed_100
    have h : ∃ j', residue_projective_point p Y H' G (x j') = (residue_projective_point p Y H' G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective (c j), z, h_loc_13677]
  have h_loc_6445 : isi_100 (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x) = isi_100 (projective_scalar_extension N z) := by
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 _ ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ← TranscendentalParameter.integrality_invariant_under_modification_1 (projective_scalar_extension N z) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
      hlo_133]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ h_inj_175]
    simp
  have h_loc_12330 : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.measure_bound_1]
    exact_mod_cast h1
  have hNN : Disjoint N (projective_residue_set p H' k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have h_loc_18397 : b = ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact coprime_plane_polynomial_conditions.prime_extension_not_balanced F.prime_measure_eq_2 h_loc_12330 F.prime_measure_eq (x j).1 (h_loc_18397 ▸ hb)
  have hF : ∀ u ∈ N, projective_direction_relation h_arg_9710 h_arg_7136 u (L u) ((fun _ => h_arg_7136) u) := by
    intro u hu
    have := characteristic_locus_translate h_arg_9710 h_arg_7136 (coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x (jx u)).1)
    rwa [show (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x (jx u)).1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from h_mem_1770 u hu] at this
  have hy : ∀ u ∈ N, admissible_parameter (y u) := fun u _ => (matrix_splitting_estimate F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂
      sum_filtration_increments OrthogonalMatrixSplitting n om ((fun _ => h_arg_7136) u)) ⊞₂ y u) ⊞₂ (analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e).toNNReal • (B u).exi_106 W)) ≤ t * η :=
    fun u _ => (matrix_splitting_estimate F (x (jx u))).choose_spec.2
  have h_le_3447 : η ≤ 1 := by linarith [F.prime_measure_bound_7, F.hδ1, F.hη, F.parameter_pos_1, F.parameter_le, F.prime_measure_eq_3]
  have hε₀ : 0 ≤ ε₁ := F.parameter_le.trans F.prime_measure_eq_3
  have hε₁ : ε₁ ≤ 1 := by linarith [F.prime_measure_bound_7, F.hδ1, F.hη, F.parameter_pos_1]
  have h_le_5598 : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := logarithmic_parameter_estimate_1 OrthogonalMatrixSplitting F.hyps F.eventually_norm_sub_fderiv_le_second_variable F.T hN hNN L (fun _ => h_arg_7136) hF y hy B z F.hη h_le_3447 hz (M := 36 * M ^ 4) h_le_5598
    (perturbed_relation_bound_le F) hε₀ hε₁ F.parameter_le F.prime_measure_eq_3
  rw [exists_fixed_frame_representative_1, sum_filtration_increments_add, ← hlo_133, ← h_loc_6445] at hl
  have homogeneous_pred : 0 < lam := by
    rw [F.hyps.log_node_product_eq_sum]
    have := F.hyps.prime_measure_estimate_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have hlo_200 : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr homogeneous_pred).ne'
  have hP : sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136 =
      lam.toNNReal⁻¹ • (lam.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136)) := by
    rw [smul_smul, inv_mul_cancel₀ hlo_200, one_smul]
  rw [hP, MetricCone.dist_smul_smul, NNReal.coe_inv, Real.coe_toNNReal _ homogeneous_pred.le]
  have exc_100 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((tuple_scalar_extension p (residue_projective_point p Y H' G)
        (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
        (lam.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (isi_100 (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * exc_100

open Classical in
theorem residue_locus_scaled_distance [NeZero H'] (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if projective_tuple_condition (residue_projective_point p Y H' G) (padic_residue_locus p H' k) x then
        dist (lam.toNNReal⁻¹ • (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
          (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') := by
  have prime_measure_eq_4 := F.prime_measure_eq_4
  have homogeneous_pred : 0 < lam := by
    rw [F.hyps.log_node_product_eq_sum]
    have := F.hyps.prime_measure_estimate_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have tan_101 : 0 ≤ η + ε₁ := by linarith [F.hη, F.parameter_le, F.prime_measure_eq_3]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : Fin k → (Bool × Fin H') × G,
      (if projective_tuple_condition (residue_projective_point p Y H' G) (padic_residue_locus p H' k) x then
        dist (lam.toNNReal⁻¹ • (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113
          ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if projective_tuple_condition (residue_projective_point p Y H' G) (padic_residue_locus p H' k) x then
        isi_100 (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x) ^ 2 -
          lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact dist_scaled_tuple_extension_le F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) tan_101
  refine (Finset.expect_le_expect fun x _ => exists_ad_nilpotent_eigenvector_of_row_pairings x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (tuple_extension_norm_indicator F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have exc_100 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.prime_bound_le]
  have h_le_4019 : η + ε₁ ≤ δ := by nlinarith [F.prime_measure_bound_7, F.hη, F.parameter_pos_1, F.prime_bound_le]
  have hX : δ ≤ δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H' := by
    have h1 := F.prime_measure_eq_1
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 / H' := by positivity
    linarith
  have h_le_5598 : 0 ≤ M ^ 4 := by positivity
  have analytic_differentiability_14 : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_nonneg h_le_5598 (F.prime_bound_le.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H'))) * exc_100
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_le_mul_of_nonneg_left (h_le_4019.trans hX) h_le_5598
  nlinarith

theorem theta_level_point_estimate (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ)
    (x : Fin k → (Bool × Fin H') × G) :
    dist (lam.toNNReal⁻¹ • (tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
      (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136) ≤ 20 * M ^ 2 := by
  classical
  have homogeneous_pred : 0 < lam := by
    rw [F.hyps.log_node_product_eq_sum]
    have := F.hyps.prime_measure_estimate_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.prime_measure_estimate_pos
  have hM := F.hM
  have hlo_133 : isi_100 ((tuple_scalar_extension p (residue_projective_point p Y H' G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113
      ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) ≤ k * (8 * t * M ^ 2) := by
    unfold tuple_scalar_extension
    rw [finite_fiber_map_eq_modification]
    refine (finite_modification_le_sum p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact theta_residue_bound F _
      · rw [prime_local_map_zero]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h_loc_16003 := dist_triangle (lam.toNNReal⁻¹ • (tuple_scalar_extension p (residue_projective_point p Y H' G)
    (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) 0
    (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136)
  rw [dist_comm 0] at h_loc_16003
  have h1 : dist (lam.toNNReal⁻¹ • (tuple_scalar_extension p (residue_projective_point p Y H' G)
      (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G) x).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) 0 ≤ 8 * M ^ 2 := by
    change isi_100 _ ≤ _
    rw [gauss_valuation_smul, NNReal.coe_inv, Real.coe_toNNReal _ homogeneous_pred.le]
    have h_loc_9582 : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.log_node_product_eq_sum]
      have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * isi_100 _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := h_loc_9582
  have h2 : dist (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136) 0 ≤ 6 * M ^ 2 := perturbed_increment_bound F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end com_125
