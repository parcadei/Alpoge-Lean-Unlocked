module
public import P.PolynomialPairCoefficientBound_M21684
public import P.BoundedThetaMeasureWitness_M80052
public import P.PairingResidueWeights_M05742
public import P.HomogeneousIdealVanishesSmul_M26364
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {r n : ℕ}
variable (S : DerivationEmbeddingInvariance D) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} {σ : SignOrderData r}

theorem projective_polynomial_pair_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) (hσ : sign_order_condition_1 n σ)
    (h_loc_2414 : prime_sign_condition p σ) (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g)
    (N : Finset (OnePoint (ZMod p))) (e : OnePoint (ZMod p) → ℕ)
    (he : ∀ v ∈ N, e v ≠ 0 → factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators p v) = exists_intermediate_field_with_indep_generators p v ∧ e v ≤ local_polynomial_order f g (exists_intermediate_field_with_indep_generators p v))
    (y y₀ : OnePoint (ZMod p) → SignOrderData r) (hy : ∀ v, sign_order_condition_1 n (y v)) (hy0 : ∀ v, e v = 0 → y v = 0)
    (hy₀ : ∀ v, sign_order_condition_1 n (y₀ v)) (h_loc_13143 : ∀ v, denominator_growth_condition p (y₀ v))
    (weight_difference_bound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + ((e v : ℝ) * μ).toNNReal)
    (ℓ h_loc_1138 : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) (h_ne_zero_938 : ∀ v, (h_loc_1138 v).exists_multiple_of_eigenvalue_mem p = v)
    (h_loc_16416 : ∀ v, ℓ v = none → denominator_growth_condition p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, admissible_parameter (u v))
    (s t : marked_geometric_fiber) (ht : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (t.exists_multiple_of_eigenvalue_mem p) = factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators p (s.exists_multiple_of_eigenvalue_mem p))) :
    ∑ v ∈ N, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - polynomial_pair_index f g * sign_order_measure p n σ ≤
      matrix_family_bilinear_form (real_place_factor p N (fun v => optional_residue_weight S n (y v) Z (ℓ v) ⊞₂ optional_residue_weight S n (y₀ v) Z (h_loc_1138 v) ⊞₂ u v) (s.exists_multiple_of_eigenvalue_mem p))
        (optional_residue_weight S n σ Z t) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => optional_residue_weight S n (y v) Z (ℓ v) ⊞₂ optional_residue_weight S n (y₀ v) Z (h_loc_1138 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - (polynomial_pair_index f g : ℝ) * sign_order_measure p n σ with hL
  set hh : W.M.F := real_place_factor p N z (s.exists_multiple_of_eigenvalue_mem p) with h_loc_12741
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E : ℝ := ∑ v ∈ N, ((e v : ℝ) + 1) with hE
  have h_loc_1940 : 0 ≤ E := Finset.sum_nonneg fun v _ => by positivity
  have hlo_200 : (0 : ℝ) ≤ (polynomial_pair_index f g : ℝ) := by positivity
  have hK : 0 < E + (polynomial_pair_index f g : ℝ) + isi_100 hh + 1 := by
    have := matrix_norm_nonneg hh; linarith
  set δ : ℝ := ε / (E + (polynomial_pair_index f g : ℝ) + isi_100 hh + 1) with h_arg_13908
  have prime_measure_eq_3 : 0 < δ := div_pos hε hK
  have h_le_6700 : (E + (polynomial_pair_index f g : ℝ) + isi_100 hh + 1) * δ = ε := by
    rw [h_arg_13908]; field_simp
  set y' : OnePoint (ZMod p) → SignOrderData r := fun v => ((e v : ℝ≥0)⁻¹) • y v with hy'
  have h_loc_6945 : ∀ v, sign_order_condition_1 n (y' v) := fun v i => com_125.PrimeMeasure_15.family_bound_smul_of_le (hy v i) _
  have hyy' : ∀ v, (e v : ℝ≥0) • y' v = y v := by
    intro v
    show (e v : ℝ≥0) • ((e v : ℝ≥0)⁻¹ • y v) = y v
    by_cases h0 : e v = 0
    · rw [hy0 v h0, h0]; simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
  have h_loc_10854 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y' v i.castSucc l μ ≤ y' v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ eva_108
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    by_cases h0 : e v = 0
    · simp [h0]
    · have h := weight_difference_bound v i l μ hμ eva_108
      have hm : ((e v : ℝ) * μ).toNNReal = (e v : ℝ≥0) * μ.toNNReal := by
        rw [Real.toNNReal_mul (Nat.cast_nonneg _)]; simp
      rw [hm] at h
      calc (e v : ℝ≥0)⁻¹ * y v i.castSucc l μ
          ≤ (e v : ℝ≥0)⁻¹ * (y v i.succ l μ + (e v : ℝ≥0) * μ.toNNReal) := by gcongr
        _ = (e v : ℝ≥0)⁻¹ * y v i.succ l μ + μ.toNNReal := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  have h_loc_8977 : ∀ v, ℓ v = none → denominator_growth_condition p (y' v) := by
    intro v wed_100 i j μ hμ
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_loc_16416 v wed_100 i j μ hμ) zero_le
  have hgr : ∀ v, sign_order_distance p n (y v) σ = (e v : ℝ) * sign_order_distance p n (y' v) σ := by
    intro v
    rw [← pairing_residue_weights S (hy v) hσ int_109 (some 0), ← hyy' v, optional_residue_weight_smul S (h_loc_6945 v) _ int_109, bilinear_form_smul_left,
      pairing_residue_weights S (h_loc_6945 v) hσ int_109]
    simp
  let analytic_jet_coordinates : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → SignOrderData r := Sum.elim y' y₀
  have h_loc_7969 : ∀ j, sign_order_condition_1 n (analytic_jet_coordinates j) := by
    rintro (v | v)
    · exact h_loc_6945 v
    · exact hy₀ v
  obtain ⟨c⟩ := nonempty_bounded_theta_measure_witness S hW hn int_109 hσ h_loc_2414 analytic_jet_coordinates h_loc_7969 prime_measure_eq_3
  obtain ⟨η, h_ne_zero_1283, h_arg_13673, h_arg_3789, h_arg_7315, h_arg_6503, -⟩ := polynomial_pair_coefficient_bound f g hfg hδ c.frobenius_scaling_of_admissible
  have hinj : Function.Injective (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective
  have hcon : ∀ v ∈ N, sign_order_distance p n (y v) σ - (e v : ℝ) * δ ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (optional_residue_weight S n (y v) Z (ℓ v)) η := by
    intro v wed_100
    by_cases h0 : e v = 0
    · have house_zero_2 : optional_residue_weight S n (y v) Z (ℓ v) = 0 := by
        rw [← hyy' v, optional_residue_weight_smul S (h_loc_6945 v) _ int_109, h0, Nat.cast_zero, MetricCone.nnreal_zero_smul]
      rw [house_zero_2, TranscendentalParameter.estimate_zero, hgr v, h0]; simp
    · obtain ⟨hfix, hle⟩ := he v wed_100 h0
      have hlo_118 : 0 < local_polynomial_order f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have h1 := c.con (Sum.inl v) (h_loc_10854 v) (ℓ v) (h_loc_8977 v)
      simp only [analytic_jet_coordinates, Sum.elim_inl] at h1
      rw [hℓ v] at h1
      have abv_100 := h_arg_7315 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (optional_residue_weight S n (y' v) Z (ℓ v))
      rw [hfix] at abv_100
      set R : ℕ := local_polynomial_order f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) with h_loc_18331
      set a : ℝ≥0 := (e v : ℝ≥0) / (R : ℝ≥0) with ha
      have h_ne_zero_1222 : (R : ℝ≥0) ≠ 0 := by exact_mod_cast hlo_118.ne'
      have harnack_imaginary_part : a ≤ 1 := by
        rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hle) zero_le
      have h_mem_925 : a * (R : ℝ≥0) = (e v : ℝ≥0) := by rw [ha, div_mul_cancel₀ _ h_ne_zero_1222]
      have h_loc_1348 : (a : ℝ) * (R : ℝ) = (e v : ℝ) := by exact_mod_cast h_mem_925
      have h_loc_21646 := TranscendentalParameter.depth_weight_measure_condition (ξ := η) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) 0
        ((R : ℝ≥0) • optional_residue_weight S n (y' v) Z (ℓ v)) (a : ℝ) ⟨a.2, by exact_mod_cast harnack_imaginary_part⟩
      beta_reduce at h_loc_21646
      rw [ContinuousWeights.zero_iterate_eq_smul _ harnack_imaginary_part, smul_smul, h_mem_925, TranscendentalParameter.estimate_zero,
        ← optional_residue_weight_smul S (h_loc_6945 v) (e v : ℝ≥0) int_109, hyy' v] at h_loc_21646
      have h7 : (a : ℝ) * ((R : ℝ) * (sign_order_distance p n (y' v) σ - δ)) ≤
          (a : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) ((R : ℝ≥0) • optional_residue_weight S n (y' v) Z (ℓ v)) η :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) abv_100) a.2
      have h_loc_9582 : (a : ℝ) * ((R : ℝ) * (sign_order_distance p n (y' v) σ - δ)) =
          (e v : ℝ) * sign_order_distance p n (y' v) σ - (e v : ℝ) * δ := by
        rw [← mul_assoc, h_loc_1348]; ring
      rw [hgr v]
      linarith
  have ind_103 : ∀ v ∈ N, sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ - ((e v : ℝ) + 1) * δ ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) η := by
    intro v wed_100
    have h1 := hcon v wed_100
    have h2 := c.gen (Sum.inr v) (h_loc_13143 v) (h_loc_1138 v)
    have h3 := c.pos (u v) (hu v)
    simp only [analytic_jet_coordinates, Sum.elim_inr] at h2
    rw [← h_arg_6503] at h2 h3
    have h4 := TranscendentalParameter.estimate_add_limit_le_translate (ξ := η) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z := optional_residue_weight S n (y v) Z (ℓ v))
      (z' := optional_residue_weight S n (y₀ v) Z (h_loc_1138 v))
    have h5 := TranscendentalParameter.estimate_add_limit_le_translate (ξ := η) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
      (z := optional_residue_weight S n (y v) Z (ℓ v) ⊞₂ optional_residue_weight S n (y₀ v) Z (h_loc_1138 v)) (z' := u v)
    simp only [hz]
    linarith
  set N' : Finset (OnePoint (padic_matrix_set_transform p)) := N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) with hN'
  set z' : OnePoint (padic_matrix_set_transform p) → W.M.F := fun w => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w) with hz'
  have h_loc_20426 : ∀ v, z' (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have h_loc_12608 : L - E * δ - (polynomial_pair_index f g : ℝ) * δ ≤ TranscendentalParameter.PolynomialGrowthFiltration N' z' η := by
    have hsum : ∑ v ∈ N, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ - ((e v : ℝ) + 1) * δ) ≤
        ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) η := Finset.sum_le_sum ind_103
    have h_loc_18705 : TranscendentalParameter.PolynomialGrowthFiltration N' z' η = ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) η - η.coefficient_bound_of_algebraic_independence := by
      simp only [TranscendentalParameter.PolynomialGrowthFiltration, hN', Finset.sum_map, h_loc_20426]
    have h_le_329 : ∑ v ∈ N, ((e v : ℝ) + 1) * δ = E * δ := by rw [hE, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, h_le_329] at hsum
    have con_105 : η.coefficient_bound_of_algebraic_independence ≤ (polynomial_pair_index f g : ℝ) * (sign_order_measure p n σ + δ) :=
      le_trans h_arg_3789 (mul_le_mul_of_nonneg_left c.index_le_of_coeff_not_dvd hlo_200)
    rw [mul_add] at con_105
    rw [h_loc_18705, hL]
    linarith
  have hle := (transcendental_submodule_condition p N' z').le η h_ne_zero_1283
  have hlo_133 := TranscendentalParameter.bilinear_form_le_specialization (ξ := η) (η := linear_relation_space p N' z') (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p))
  have hCf : (linear_relation_space p N' z').exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p)) = hh := by
    rw [finite_fiber_map_eq_modification]; rfl
  have h_loc_22427 : η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p)) = c.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (t.exists_multiple_of_eigenvalue_mem p)) := by
    rw [h_arg_13673, ← ht]
  rw [hCf, h_loc_22427] at hlo_133
  have h_loc_19040 := c.residue_dist_le t
  have hlip := pairing_sub_profile_bound hh (c.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (t.exists_multiple_of_eigenvalue_mem p))) (optional_residue_weight S n σ Z t)
  rw [matrix_family_pairing_comm hh, matrix_family_pairing_comm hh] at hlip
  have h_loc_19254 := (abs_le.1 hlip).2
  have hm : isi_100 hh * dist (c.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (t.exists_multiple_of_eigenvalue_mem p))) (optional_residue_weight S n σ Z t) ≤ isi_100 hh * δ :=
    mul_le_mul_of_nonneg_left h_loc_19040 (matrix_norm_nonneg _)
  rw [matrix_family_pairing_comm]
  nlinarith [h_le_6700]

end ExtendedRiemannHypothesis_1.ring_lift_compatible
