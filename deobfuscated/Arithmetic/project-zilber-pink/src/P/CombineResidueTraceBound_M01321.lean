module
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.UniformProjectiveFiberEstimate_M76381
public import P.LocalProfileAdd_M51836
public import P.LocalFamilySumBound_M84224

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem combine_residue_trace_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), local_family_condition p δ' (combined_weight_family p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (transform_germ_unique : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → characteristic_locus → ZMod (p ^ n)), (∀ v ∈ N, projective_direction_relation E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (sum_100 p n (combine_residue_coordinates_with_add_hom (transform_germ_unique v) + relation_idempotent_presentation (transform_germ_unique v)) C +
            ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation (transform_germ_unique v) m + ρ (transform_germ_unique v) m)) (com_125.mat_100 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (ρ (transform_germ_unique v) m)) (com_125.mat_100 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p - N.card * δ ≤
        TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
          (fun v => sum_filtration_increments S n (combine_residue_coordinates_with_add_hom (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) (L (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
            sum_filtration_increments S n (relation_idempotent_presentation (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) (L' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) (modular_event_scalar S n N' U A C E₁ E₂) := by
  obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
  choose Int_101 hBc using fun j => (h_loc_7048 j).2.1
  set h_ge_7 : ℝ≥0 := ∑ j, Int_101 j with h_arg_12329
  have h_loc_13168 : ∀ j m μ, relation_idempotent_presentation j m μ ≤ h_ge_7 := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := Int_101) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (rea_101 p).real Set.univ with h_arg_9078
  have h_le_3902 : 0 ≤ Λ := measureReal_nonneg
  have val_151 : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have congruent_one_pow : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_151
  set zilber_pink_height_conjecture : ℝ := (1 + 4 * n) * (p ^ 2 + mem_top_of_mem_bot * p) + (2 * n + 3) * mem_top_of_mem_bot * p ^ 2 with h_arg_13950
  set PrimeAdicLiftingHypotheses : ℝ := n * (h_ge_7 * p * Λ + zilber_pink_height_conjecture * Λ) with h_arg_1188
  have h_le_1872 : 0 ≤ PrimeAdicLiftingHypotheses := by positivity
  refine ⟨δ / (PrimeAdicLiftingHypotheses + 1), by positivity, fun δ' parameter_le h_le_6382 ι _ U hU N hNN' transform_germ_unique L L' h_le_8086 => ?_⟩
  have hlo_101 : δ' * PrimeAdicLiftingHypotheses ≤ δ := by
    calc δ' * PrimeAdicLiftingHypotheses ≤ δ / (PrimeAdicLiftingHypotheses + 1) * PrimeAdicLiftingHypotheses := mul_le_mul_of_nonneg_right h_le_6382 h_le_1872
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  have hφ := disjoint_partition_estimate hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have h_loc_18809 : ∀ μ ∈ ima_100 p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have h_measurable_15 : MeasurableSet (ima_100 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = v := fun v =>
    Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective v
  unfold modular_event_scalar
  refine le_trans ?_ ((disjoint_family_estimate S hW hN' hE hU.1 hU.2.1 hUI (indexed_profile_mass n U A C) hγ hφ).2.2.2
    (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) _)
  set section_coordinate_condition : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with h_arg_13903
  set ScaledAdjointPair_1 : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    sum_100 p n (combine_residue_coordinates_with_add_hom (transform_germ_unique v) + relation_idempotent_presentation (transform_germ_unique v)) (pri_103 q.1 (recursive_weight_bound (U q.2))) +
      pri_101 p (com_125.mat_100 p (relation_idempotent_presentation (transform_germ_unique v) q.1)) (recursive_weight_bound (U q.2)) +
      ((⨅ μ : U q.2, ρ (transform_germ_unique v) q.1 μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound (U q.2)) * section_coordinate_condition with h_arg_3875
  have h_loc_8839 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (indexed_profile_mass n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, ScaledAdjointPair_1 v q - pri_101 p (recursive_weight_bound (U q.2)) (recursive_weight_bound (U q.2))) ≤
        (indexed_profile_mass n U A C q.1 q.2 : ℝ) * TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
          (fun v => sum_filtration_increments S n (combine_residue_coordinates_with_add_hom (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))
              (L (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
            sum_filtration_increments S n (relation_idempotent_presentation (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))
              (L' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ indexed_profile_mass n U A C m i from zero_le) with h0 | h_lt_1150
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold TranscendentalParameter.PolynomialGrowthFiltration
    rw [Finset.sum_map]
    have con_105 := prime_pairing_contraction S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ pri_101 p (recursive_weight_bound (U i)) (recursive_weight_bound (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have h_le_2147 : (theta_scalar_extension S n N' (U i) m E₁ E₂).coefficient_bound_of_algebraic_independence ≤ pri_101 p (recursive_weight_bound (U i)) (recursive_weight_bound (U i)) := by
      refine con_105.trans ?_
      nlinarith
    have wed_100 : ∀ v ∈ N, ScaledAdjointPair_1 v (m, i) ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
        (sum_filtration_increments S n (combine_residue_coordinates_with_add_hom (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v))))
            (L (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v))) ⊞₂
          sum_filtration_increments S n (relation_idempotent_presentation (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v))))
            (L' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v))))
        (theta_scalar_extension S n N' (U i) m E₁ E₂) := by
      intro v wed_100
      rw [hinv v]
      obtain ⟨lo, hlo, h_arg_13891⟩ := hU.2.2.2.1 i
      refine exists_subset_of_card_ge_three S hW hN' hE (hU.1 i) (hUI i) hlo parameter_le.le h_arg_13891 hm
        (Finset.disjoint_left.1 hNN' wed_100) (h_le_8086 v wed_100) (haJ _) (h_loc_7048 _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine h_loc_19504 _ m μ (hUI i hμ) ?_
        have h1 := indexed_profile_mass_mul_le_sub (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < indexed_profile_mass n U A C m i * μ.toNNReal :=
          mul_pos h_lt_1150 (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases h_mem_2241 (transform_germ_unique v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum wed_100
    simp only [ScaledAdjointPair_1] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, sum_100 p n (combine_residue_coordinates_with_add_hom (transform_germ_unique v) + relation_idempotent_presentation (transform_germ_unique v)) (combine_profiles n U A C) ≤
      TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
          (fun v => sum_filtration_increments S n (combine_residue_coordinates_with_add_hom (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))
              (L (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
            sum_filtration_increments S n (relation_idempotent_presentation (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))
              (L' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))
        (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (projective_residue_weight S n (combine_profiles n U A C) (combine_profiles n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [TranscendentalParameter.pairing_eq_sum_local_pairings, Finset.sum_map]
    refine Finset.sum_le_sum fun v wed_100 => ?_
    simp only [hinv v]
    have h := one_point_weight_bound S (haJ (transform_germ_unique v)) (h_loc_7048 (transform_germ_unique v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (h_le_8086 v wed_100)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (combine_residue_coordinates_with_add_hom (transform_germ_unique v) m ⊓ relation_idempotent_presentation (transform_germ_unique v) m))
        (com_125.mat_100 p (combine_profiles n U A C m - combine_profiles n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [pri_101, com_125.mat_100]
    linarith
  have h_loc_24752 : ∀ v ∈ N,
      sum_100 p n (combine_residue_coordinates_with_add_hom (transform_germ_unique v) + relation_idempotent_presentation (transform_germ_unique v)) C +
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation (transform_germ_unique v) m + ρ (transform_germ_unique v) m)) (com_125.mat_100 p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (ρ (transform_germ_unique v) m)) (com_125.mat_100 p (A m - C m)) ≤
        sum_100 p n (combine_residue_coordinates_with_add_hom (transform_germ_unique v) + relation_idempotent_presentation (transform_germ_unique v)) (combine_profiles n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (indexed_profile_mass n U A C q.1 q.2 : ℝ) * ScaledAdjointPair_1 v q + δ :=
    fun v _ => combined_family_estimate hW hA hC hAC hBA h_loc_13168 hρ parameter_le.le hU (transform_germ_unique v) (haJ (transform_germ_unique v)) (h_loc_7048 (transform_germ_unique v)) hε0 congruent_one_pow hlo_101
  have h_loc_6445 := local_family_sum_bound hW hA hC hAC hU
  have hsum := Finset.sum_le_sum h_loc_8839
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (indexed_profile_mass n U A C q.1 q.2 : ℝ) * ScaledAdjointPair_1 v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (indexed_profile_mass n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, ScaledAdjointPair_1 v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have outside_exceptional_primes := Finset.sum_le_sum h_loc_24752
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at outside_exceptional_primes
  linarith

end com_125.Cone.PrimeIntegrals_2
