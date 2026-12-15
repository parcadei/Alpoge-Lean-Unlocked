module
public import P.DisjointFamilyEstimate_M10878
public import P.HomogeneousIdealVanishesSmul_M26364
public import P.TwoTermWeightSum_M61024
public import P.BilinearFormLeSumForm_M11992
public import P.PrimeProfilePairingComm_M73323
public import P.BoundedProjectiveResidueWeight_M44331
public import P.AggregateProfileBound_M90746
public import P.MeasurableBoundedOfFamilyBound_M36513
public import P.ProjectiveLineMapCondition_M33943

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]


private theorem inner_product_bound_comm_1 (f g : ℕ → ℝ → ℝ≥0) : sum_100 p n f g = sum_100 p n g f := by
  unfold sum_100
  exact Finset.sum_congr rfl fun i _ => PrimeSampling.prime_profile_pairing_comm_1 _ _

private theorem local_transform_weighted_sum {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℕ → ℝ → ℝ≥0)
    {δ F g : ℕ → ℝ → ℝ≥0} (hδ : nonnegative_function_family_bound n δ) (hf : ∀ q ∈ t, nonnegative_function_family_bound n (f q)) (hg : nonnegative_function_family_bound n g)
    (hF : ∀ i, com_125.mat_100 p (F i) = ∑ q ∈ t, w q • com_125.mat_100 p (f q i) + com_125.mat_100 p (g i)) :
    sum_100 p n δ F = ∑ q ∈ t, (w q : ℝ) * sum_100 p n δ (f q) + sum_100 p n δ g := by
  have hi : ∀ i, pri_101 p (com_125.mat_100 p (δ i)) (com_125.mat_100 p (F i)) =
      ∑ q ∈ t, (w q : ℝ) * pri_101 p (com_125.mat_100 p (δ i)) (com_125.mat_100 p (f q i)) +
        pri_101 p (com_125.mat_100 p (δ i)) (com_125.mat_100 p (g i)) := by
    intro i
    rw [hF i, prime_profile_pairing_add_right_1 (PrimeSampling.measurable_bounded_weighted_sum t _ fun q hq => (PrimeProfilePairing.measurable_bounded_of_family_bound (hf q hq) i).smul (w q))
      (PrimeProfilePairing.measurable_bounded_of_family_bound hg i) (PrimeProfilePairing.measurable_bounded_of_family_bound hδ i),
      PrimeSampling.prime_profile_pairing_weighted_sum t w _ (fun q hq => PrimeProfilePairing.measurable_bounded_of_family_bound (hf q hq) i)
        (PrimeProfilePairing.measurable_bounded_of_family_bound hδ i)]
  unfold sum_100
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem combined_weight_family_bound {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (H : PrimeSampling.ProjectiveWeightBounds N n a c U ω) {φ : ℕ → ℝ → ℝ≥0}
    (hφ : nonnegative_function_family_bound n φ) (hA : nonnegative_function_family_bound n (combine_point_weights N a c)) (hC : nonnegative_function_family_bound n (aggregate_projective_profiles N a c)) :
    sum_100 p n (combine_point_weights N a c) φ + sum_100 p n (aggregate_projective_profiles N a c) φ = ∑ w ∈ N, (sum_100 p n (a w) φ + sum_100 p n (c w) φ) := by
  have hi : ∀ i, pri_101 p (com_125.mat_100 p (φ i)) (com_125.mat_100 p (combine_point_weights N a c i)) +
      pri_101 p (com_125.mat_100 p (φ i)) (com_125.mat_100 p (aggregate_projective_profiles N a c i)) =
        ∑ w ∈ N, (pri_101 p (com_125.mat_100 p (φ i)) (com_125.mat_100 p (a w i)) + pri_101 p (com_125.mat_100 p (φ i)) (com_125.mat_100 p (c w i))) := by
    intro i
    have e1 : ∑ w ∈ N, (com_125.mat_100 p (a w i) + com_125.mat_100 p (c w i)) =
        ∑ w ∈ N, (1 : ℝ≥0) • (com_125.mat_100 p (a w i) + com_125.mat_100 p (c w i)) := by simp
    rw [← prime_profile_pairing_add_right_1 (PrimeProfilePairing.measurable_bounded_of_family_bound hA i) (PrimeProfilePairing.measurable_bounded_of_family_bound hC i) (PrimeProfilePairing.measurable_bounded_of_family_bound hφ i),
      PrimeSampling.local_mean_square_add_bound H i, e1,
      PrimeSampling.prime_profile_pairing_weighted_sum N _ _ (fun w _ => (PrimeProfilePairing.measurable_bounded_of_family_bound (H.ha w) i).add
        (PrimeProfilePairing.measurable_bounded_of_family_bound (H.hc w) i)) (PrimeProfilePairing.measurable_bounded_of_family_bound hφ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NNReal.coe_one, one_mul, prime_profile_pairing_add_right_1 (PrimeProfilePairing.measurable_bounded_of_family_bound (H.ha w) i) (PrimeProfilePairing.measurable_bounded_of_family_bound (H.hc w) i)
      (PrimeProfilePairing.measurable_bounded_of_family_bound hφ i)]
  have rhs : ∑ w ∈ N, (sum_100 p n (a w) φ + sum_100 p n (c w) φ) = ∑ w ∈ N, (sum_100 p n φ (a w) + sum_100 p n φ (c w)) :=
    Finset.sum_congr rfl fun w _ => by rw [inner_product_bound_comm_1 (a w), inner_product_bound_comm_1 (c w)]
  rw [rhs, inner_product_bound_comm_1 (combine_point_weights N a c), inner_product_bound_comm_1 (aggregate_projective_profiles N a c)]
  unfold sum_100
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib

theorem interlaced_projective_family_estimate (hW : pri_102) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, nonnegative_function_family_bound n (a v))
    (hc : ∀ v, nonnegative_function_family_bound n (c v)) (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {U : ι → Set ℝ} (h_loc_6669 : ∀ i, MeasurableSet (U i))
    (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = ima_100 p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep (exi_114 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ nonnegative_function_family_bound n φ ∧
      (∀ m, ∀ μ ∈ ima_100 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * weighted_set_profile U γ m μ = projective_family_weight N (a - c) m μ ∧
        piecewise_weighted_profile n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * weighted_set_profile U γ m μ = aggregate_projective_profiles N a c m μ) ∧
      (theta_residue_extension S n N U γ φ E₁ E₂ ⊞₂ projective_scalar_extension N y).transcendental_parameter_condition ∧
      (∀ s : OnePoint (ZMod p), (theta_residue_extension S n N U γ φ E₁ E₂ ⊞₂ projective_scalar_extension N y).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) =
        projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s ⊞₂ real_place_factor p N y s) ∧
      ∀ s : OnePoint (ZMod p), isi_100 (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s ⊞₂ real_place_factor p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (theta_scalar_extension S n N (U q.2) q.1 E₁ E₂)) +
          TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (projective_scalar_extension N y) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0,
      ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal := by
    refine ⟨fun v m i => if h : v ∈ N then Classical.choose (hconst v h m i) else 0, ?_⟩
    intro v wed_100 m i μ hμ
    simp only [wed_100, ↓reduceDIte]
    exact Classical.choose_spec (hconst v wed_100 m i) μ hμ
  have H : PrimeSampling.ProjectiveWeightBounds N n a c U ω := ⟨hW, ha, hc, hac, hk, pairwise_disjoint_1, hUc, hω⟩
  set γ := PrimeSampling.projective_weight_transform N n ω with h_arg_3359
  set φ := PrimeSampling.combined_prime_profile N n a c U γ with h_loc_3056
  have hγ : ∀ m, n ≤ m → γ m = 0 := by
    intro m hm
    funext i
    simp [h_arg_3359, PrimeSampling.projective_weight_transform, not_lt.2 hm]
  have hφ : nonnegative_function_family_bound n φ := PrimeSampling.combined_prime_profile_bounded H h_loc_6669
  have hUI : ∀ i, U i ⊆ ima_100 p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hsfin, -, h_arg_400, -⟩ := disjoint_family_estimate S hW hk hE h_loc_6669 pairwise_disjoint_1 hUI γ hγ hφ
  have hA := nonnegative_bound_combine (N := N) hW ha hc hac
  have hC := aggregate_profile_bound (N := N) hW ha hc hac
  have hCA : ∀ i, ∀ μ ∈ ima_100 p, aggregate_projective_profiles N a c i μ ≤ combine_point_weights N a c i μ := fun i μ hμ =>
    (aggregate_le_combined_weights (N := N) hW ha hc hac i μ hμ).1
  have congruent_one_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  have h_loc_1336 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_loc_7603 : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_right congruent_one_pow, ← NNReal.coe_le_coe]
    push_cast
    have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h_loc_1336
    linarith
  have h_loc_17958 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hoff : ∀ m μ, μ ∉ ima_100 p → weighted_set_profile U γ m μ = 0 := by
    intro m μ hμ
    unfold weighted_set_profile
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (PrimeMeasure_15.local_measure_tendsto_zero (hUI i)) μ
    rw [← h]
    simp [com_125.mat_100, hμ]
  have h_loc_5430 : ∀ j μ, μ ∉ ima_100 p → φ j μ = 0 := by
    intro j μ hμ
    simp [h_loc_3056, PrimeSampling.combined_prime_profile, aggregate_projective_profiles, com_125.mat_100, hμ]
  have h_loc_20057 : (fun m μ => piecewise_weighted_profile n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * weighted_set_profile U γ m μ) = aggregate_projective_profiles N a c := by
    funext m μ
    by_cases hμ : μ ∈ ima_100 p
    · exact PrimeSampling.projective_profile_eq_aggregate H hμ m
    · simp [piecewise_weighted_profile, hoff _ _ hμ, h_loc_5430 _ _ hμ, aggregate_projective_profiles, com_125.mat_100, hμ]
  have h_mem_1180 : (fun m μ => piecewise_weighted_profile n U γ φ m μ + weighted_set_profile U γ m μ - (N.card : ℝ≥0)⁻¹ * weighted_set_profile U γ m μ) =
      combine_point_weights N a c := by
    funext m μ
    by_cases hμ : μ ∈ ima_100 p
    · have hle : (N.card : ℝ≥0)⁻¹ * weighted_set_profile U γ m μ ≤ piecewise_weighted_profile n U γ φ m μ + weighted_set_profile U γ m μ :=
        (mul_le_of_le_one_left (by positivity) congruent_one_pow).trans le_add_self
      have e1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (PrimeSampling.projective_profile_eq_difference H m hμ)
      have e2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (PrimeSampling.projective_profile_eq_aggregate H hμ m)
      simp only [NNReal.coe_mul, NNReal.coe_add, PrimeSampling.coe_one_sub_two_inv_card N hk, NNReal.coe_inv,
        NNReal.coe_natCast] at e1 e2
      rw [PrimeSampling.aggregate_profile_eq_half_sub H m hμ] at e2
      apply NNReal.eq
      rw [NNReal.coe_sub hle, PrimeSampling.pair_sum_eq_half_total H m hμ]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      linear_combination e2 + e1
    · simp [piecewise_weighted_profile, hoff _ _ hμ, h_loc_5430 _ _ hμ, combine_point_weights, com_125.mat_100, hμ]
  have hT : ∀ s : OnePoint (ZMod p), (theta_residue_extension S n N U γ φ E₁ E₂).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) =
      projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s := by
    intro s
    rw [h_arg_400 s, h_mem_1180, h_loc_20057]
  have h_loc_1101 : ∀ s, bou_100 Z (real_place_factor p N y s) := fun s => by
    refine PrimeResidueMeasure_1.finite_modification_preserves_boundedness (fun v wed_100 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    simpa only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] using hy w hw
  have h_loc_4533 : ∀ {b e : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n b → nonnegative_function_family_bound n e → ∀ (t : OnePoint (ZMod p)) (x : W.M.F),
      bou_100 Z x → matrix_family_bilinear_form (projective_residue_weight S n b e E₁ E₂ t) x = 0 := fun hb he t x hx =>
    bilinear_form_eq_zero_of_indep int_109 (PrimeSampling.projective_residue_weight_mem_polar_cone S hb he hE t) (PrimeMoments.bou_100.bounded_projective_residue_weight S hb he hE t) hx
  have h_exists_120 : ∀ s : OnePoint (ZMod p), matrix_family_bilinear_form ((theta_residue_extension S n N U γ φ E₁ E₂).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s))
      ((projective_scalar_extension N y).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) ≤ matrix_family_bilinear_form (theta_residue_extension S n N U γ φ E₁ E₂) (projective_scalar_extension N y) := by
    intro s
    rw [hT s, projective_family_fiber, h_loc_4533 hA hC s _ (h_loc_1101 s), matrix_family_pairing_comm]
    have hpc : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        0 ≤ matrix_family_bilinear_form (γ q.1 q.2 • theta_scalar_extension S n N (U q.2) q.1 E₁ E₂) (projective_scalar_extension N y) := by
      intro q hq
      rw [matrix_family_pairing_comm, matrix_family_bilinear_form_smul_right, theta_scalar_extension, matrix_family_bilinear_form_smul_right]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      refine le_trans (le_of_eq ?_) (pairing_projective_scalar_extension N y _)
      refine (Finset.sum_eq_zero fun v wed_100 => Finset.sum_eq_zero fun w _ => ?_).symm
      rw [matrix_family_pairing_comm]
      exact h_loc_4533 (PrimeMeasure_15.projection_bound_of_measurable (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq))
        (PrimeMeasure_15.projection_bound_of_measurable (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq).le) w _ (hy v wed_100)
    have hcc : 0 ≤ matrix_family_bilinear_form (projective_scalar_extension N y) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
      rw [matrix_family_pairing_comm]
      refine le_trans (le_of_eq ?_) (sum_bilinear_le_extension N y _)
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      rw [matrix_family_pairing_comm]
      exact h_loc_4533 hφ hφ _ _ (hy w hw)
    have height_bound_scaled_monomial := PrimeSampling.bilinear_form_le_sum_form (Finset.range n ×ˢ Finset.univ)
      (fun q : ℕ × ι => γ q.1 q.2 • theta_scalar_extension S n N (U q.2) q.1 E₁ E₂) (projective_scalar_extension N y)
    unfold theta_residue_extension
    refine le_trans (add_nonneg ?_ hcc) (pairing_box_add_of_opposite _ _ _)
    rw [matrix_family_pairing_comm]
    exact (Finset.sum_nonneg hpc).trans height_bound_scaled_monomial
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨PrimeSampling.projective_profile_eq_difference H m hμ, PrimeSampling.projective_profile_eq_aggregate H hμ m⟩,
    hsfin.box (projective_line_map_condition N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [TranscendentalParameter.fiber_add _ _ _ (h_exists_120 s), hT s, projective_family_fiber]
  have hn : isi_100 (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s ⊞₂ real_place_factor p N y s) ^ 2 =
      isi_100 (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s) ^ 2 + isi_100 (real_place_factor p N y s) ^ 2 :=
    PrimeSampling.indep_norm_sq_bound int_109 (PrimeSampling.projective_residue_weight_mem_polar_cone S hA hC hE s)
      (PrimeMoments.bou_100.bounded_projective_residue_weight S hA hC hE s) (h_loc_1101 s)
  have h_loc_10516 : isi_100 (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s) ^ 2 =
      sum_100 p n (combine_point_weights N a c) (combine_point_weights N a c) + sum_100 p n (aggregate_projective_profiles N a c) (aggregate_projective_profiles N a c) := by
    rw [← pairing_self_eq_norm_sq]
    exact modular_estimate_of_domination S hA hA hC hC hCA hCA hE s
  have h_loc_24806 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), nonnegative_function_family_bound n (interval_weight_sequence (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => PrimeMeasure_15.interval_weight_sequence_bound (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq)
  have h_ne_zero_828 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), nonnegative_function_family_bound n (scale_weight_1 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => PrimeMeasure_15.scale_weight_bound (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq) congruent_one_pow
  have h_loc_8839 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (sum_100 p n (combine_point_weights N a c) (interval_weight_sequence (U q.2) q.1 (N.card : ℝ≥0)⁻¹) +
        sum_100 p n (aggregate_projective_profiles N a c) (scale_weight_1 (U q.2) q.1 (N.card : ℝ≥0)⁻¹)) ≤
      (γ q.1 q.2 : ℝ) * TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (theta_scalar_extension S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← modular_estimate_of_domination S hA (h_loc_24806 q hq) hC (h_ne_zero_828 q hq) hCA (fun i μ _ => PrimeMeasure_15.scale_weight_le_interval_weight h_loc_7603 i μ) hE s]
    refine projective_family_pairing_bound S hW (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq) hk hE ha hc hac (fun v => ω v q.1 q.2)
      (fun v wed_100 μ hμ => hω v wed_100 q.1 q.2 μ hμ) ?_ int_109 hy s
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans one_pos (PrimeSampling.one_lt_parameter hW (hUI q.2 hμ))
    rw [PrimeSampling.profile_difference_on_cell N hω q.1 q.2 hμ0 hμ]
    have hg : PrimeSampling.projective_weight_profile N ω q.1 q.2 ≠ 0 := by
      intro hg0
      apply h0
      simp only [h_arg_3359, PrimeSampling.projective_weight_transform, hg0, zero_div, ite_self]
    exact mul_pos (pos_iff_ne_zero.2 hg) (Real.toNNReal_pos.2 hμ0)
  have hsum := Finset.sum_le_sum h_loc_8839
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have h_loc_1476 : ∑ w ∈ N, (sum_100 p n (a w) φ + sum_100 p n (c w) φ) ≤ TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
      (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [TranscendentalParameter.pairing_eq_sum_local_pairings, Finset.sum_map]
    simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [matrix_family_pairing_comm, ← projective_residue_weight_diag S hφ hE w]
    refine le_trans (le_of_eq ?_) (pairing_box_add_of_opposite _ _ _)
    rw [matrix_family_pairing_comm (projective_residue_weight S n φ φ E₁ E₂ w), modular_estimate_of_domination S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, h_loc_4533 hφ hφ w _ (hy w hw), add_zero]
  have hlo_117 : isi_100 (real_place_factor p N y s) ^ 2 ≤ TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (projective_scalar_extension N y) := by
    have h1 : isi_100 (projective_scalar_extension N y) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, matrix_family_bilinear_form (y w) (projective_residue_weight S n (a v) (c v) E₁ E₂ v) ≤
        TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂
          projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
            (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (projective_scalar_extension N y) :=
      polynomial_growth_map N y fun w => projective_residue_weight S n (a w) (c w) E₁ E₂ w
    have h0 : ∑ v ∈ N, ∑ w ∈ N, matrix_family_bilinear_form (y w) (projective_residue_weight S n (a v) (c v) E₁ E₂ v) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        rw [matrix_family_pairing_comm]
        exact h_loc_4533 (ha v) (hc v) v _ (hy w hw)
    have outside_exceptional_primes : (fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂
          projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
            (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) = (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) := funext fun v => binary_sum_comm _ _
    have h_loc_6445 : isi_100 (real_place_factor p N y s) = isi_100 (projective_scalar_extension N y) := by rw [← projective_family_fiber N y s, TranscendentalParameter.integrality_invariant_under_modification_1]
    rw [outside_exceptional_primes, h0, add_zero, ← h_loc_6445] at h1
    exact h1
  have h_loc_22760 := local_transform_weighted_sum (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => interval_weight_sequence (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hA h_loc_24806 hφ (fun i => PrimeSampling.inverse_card_profile_estimate H i)
  have h_le_4260 := local_transform_weighted_sum (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => scale_weight_1 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hC h_ne_zero_828 hφ (fun i => PrimeSampling.inverse_card_profile_sum_bound H i)
  beta_reduce at h_loc_22760 h_le_4260
  have h_loc_9914 := combined_weight_family_bound H hφ hA hC
  rw [hn, h_loc_10516]
  linarith

end com_125.Cone
