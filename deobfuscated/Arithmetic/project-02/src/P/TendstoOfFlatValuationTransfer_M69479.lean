module
public import P.LieRepresentationOfAdjointGeneration_M73837
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.AffineRelationSystem_M06503
public import P.EventuallyHomogeneousVanishingBound_M95445
public import P.EventuallyCountingScaleBounds_M94695
public import P.EventuallyDistanceBoundOfRationality_M54252
public import P.SqrtLePrimeMeasureBound_M99457
public import P.CoprimeSumHypotheses_M25981
public import P.TendstoOfFlatValuationTransfer_M15198

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.w_arith.ResidueBasisLifts.residue_measure_zero (a : ℕ) : w_arith.ResidueBasisLifts.residue_measure_condition_2 d n C₀ 0 a 0 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by linarith [hs.t]) (by simp), hol_101.pri_100 (hs.scale_function_pos a).le fun p E hE => ?_⟩
  have red : A.map_105 p.1 0 = 0 := gauge_eq_zero_iff.1 ((residue_map_preserves_invariants p.1 0).2.trans prime_local_map_zero)
  beta_reduce
  rw [red, (𝒮 p).T.residue_sum_zero_index E hE.1, EquivariantResidueModel.relation_at_zero, dist_self]
  exact (hs.scale_function_pos a).le
include h₀
theorem _root_.w_arith.ResidueBasisLifts.eventually_exists_prime_measure_data {j a c : ℕ} (h : w_arith.ResidueBasisLifts.residue_measure_condition_2 d n C₀ j a c)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s,
    ∃ (B : modular_scale_family s n C₀ j) (G : A.M.F), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) := by
  filter_upwards [h,
    w_arith.ResidueBasisLifts.geometric_bound_of_generators n h₀] with s h h_loc_15316 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (h_loc_15316 (ex n j) 0 (one_le_exponent_1 n j)) (abs_residue_representative_le_modulus _)
  obtain ⟨I, hI⟩ := exists_finite_variable_support hG.fin
  obtain ⟨l, hl⟩ := exists_factorial_index_outside (s.hom_100 n C₀ (ex n j + 1)) (insert (sum_sq_norm_inner_matrix_mul_vec_eq (s.hom_100 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := exists_box_of_factorial_bound_ne (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.w_arith.ResidueBasisLifts.eventually_compatible_reduction_lift
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → CompatibleReductionLift 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ k) l)) → isi_100 G ≤ 2 := by
  filter_upwards [w_arith.ResidueBasisLifts.adjoint_residual_estimate_1 n h₀,
    w_arith.ResidueBasisLifts.eventually_integral_uniformization_tests n,
    w_arith.ResidueBasisLifts.eventually_prime_weight_pos h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := hol_101.weighted_finset_estimate lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := cone_norm_le_add_dist (A.map_105 p.1 G) ((𝒮 p).exi_102 ((𝒮 p).T.G j E))
  rw [(residue_map_preserves_invariants p.1 G).2, (EquivariantResidueModel.projection_preserves_invariants _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.w_arith.ResidueBasisLifts.rat_of_projective_point_conditions (k c : ℕ) (hk : 2 ≤ k)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 36 * k + 183 ≤ w_arith.ResidueBasisLifts.Ari_100.be) (h_arg_2363 : c + 1 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (nonpos_of_binary_coordinates : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → projective_point_field_condition s q → projective_point_field_condition s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, bou_100 (exi_114 B.X B.Y) (nonpos_of_binary_coordinates p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (filtration_level_condition_bounded_filtration_map B.X w) ≤ s.inu_100 2 ∧
      isi_100 w ≤ 3 * isi_100 z + s.lam * s.t / 5 + 20 ∧ hol_101 (s.inu_100 1) fun p =>
        let e := 3 * dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) + 20
        let u := differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (nonpos_of_binary_coordinates p)
        dist (B.g 6 • A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e ∧ isi_100 (exi_148 u) ≤ e ∧ isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e) := by
  obtain ⟨C₁, h_arg_5657, hQ⟩ := w_arith.ResidueBasisLifts.siegel_family_level_comparison (n := n) hA h₀ k (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    hQ,
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s hs hQ blo_104 𝒮 q q' B z R nonpos_of_binary_coordinates hq hq' sq sq' hz hR fix
  clear h_loc_7519 h_arg_2363 h_arg_5657
  unfold projective_point_field_condition at sq sq'
  have ht := hs.prime_measure_estimate_pos
  obtain ⟨w, hw, mab_100, h_loc_6445, red⟩ := hQ 𝒮 B z R _ nonpos_of_binary_coordinates hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.one_le_relation_prime_pow k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, mab_100.trans (hs.inverse_unit_intertwines_antitone hk), h_loc_6445.trans ?_, red.mono (hs.inverse_unit_intertwines_antitone (by omega)) fun _ h => h⟩
  · linarith [hs.scaled_square_le_lambda_sq, hs.pow_le_span_bounded_monomials hk, hs.one_le_relation_prime_pow k]
  · linarith [hs.norm_pow_sub_pow_lt_one (show c < c + C₁ + 1 by omega), hs.norm_pow_sub_pow_lt_one (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_relation_prime_pow (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.eventually_lambda_pos]
theorem _root_.w_arith.ResidueBasisLifts.tendsto_of_flat_valuation_transfer (a' : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : 3 * a' + 9 ≤ w_arith.ResidueBasisLifts.Ari_100.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ w_arith.ResidueBasisLifts.Ari_100.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G : A.M.F), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) →
    ∃ y, RationalShadowApproximation d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.eval_append_rename_right a') ∧ isi_100 y ≤ s.t * s.lam)) := by
  obtain ⟨a₁, h_arg_5657, hloc⟩ := w_arith.ResidueBasisLifts.exists_uniform_box_bound n h₀ (a' + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_loc_7519 => ?_⟩
  obtain ⟨C₁, h_arg_1518, height_bound_scaled_monomial⟩ := w_arith.ResidueBasisLifts.exists_prime_measure_data hA h₀ 2 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_767, hQ⟩ := w_arith.ResidueBasisLifts.rat_of_projective_point_conditions (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    hloc,
    height_bound_scaled_monomial,
    hQ,
    w_arith.ResidueBasisLifts.eventually_homogeneous_vanishing_bound n h₀,
    w_arith.ResidueBasisLifts.adjoint_residual_estimate_1 n h₀,
    w_arith.ResidueBasisLifts.eventually_compatible_reduction_lift (A := A) (n := n) h₀,
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 (c + 1) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_one_le_scaled_weight (a₁ + a' + 2) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_scale_multiple_le 1 (a' + 1) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))]
    with s hs hloc height_bound_scaled_monomial hQ small hat h_loc_6445 blo_104 one inu_100 𝒮 j hj B G hG
  clear h_ne_zero_218 h_loc_7519 h_arg_5657 h_arg_1518 h_arg_767
  set ε := s.eval_append_rename_right (a₁ + a' + 2)
  have hl := hs.eventually_lambda_pos
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.prime_measure_le_square]
  have level_ne_one : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.two_le_homogeneous_vanishing_bound n C₀ (ex n j + 1)
  have h_loc_18329 := hG.rat.smul hA s.height_one_prime_weight
  rw [hs.height_one_prime_weight, ← pow_succ'] at h_loc_18329
  obtain ⟨z, hz, h_arg_4409, h_loc_559⟩ := height_bound_scaled_monomial B.X _ _ _ (residue_generator_uniformization hq _) (small _ (ex_le_exp_mul n j)) h_loc_18329
    (by linarith [hs.scaled_square_le_lambda_sq]) (by linarith)
  have h_loc_3735 := h_loc_6445 𝒮 j hj.le _ _ _ G (one_le_exponent_1 n j) (by linarith [hs.scaled_evaluation_le_one (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [gauss_valuation_smul, hs.height_one_prime_weight] at h_arg_4409
  choose nonpos_of_binary_coordinates fix mab_100 sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, dist_map_le, h_le_4671, h_arg_8009⟩ := hQ 𝒮 B z _ nonpos_of_binary_coordinates hq (s.two_le_homogeneous_vanishing_bound n C₀ _) (small _ (ex_le_exp_mul n j))
    (small _ ((Nat.le_succ _).trans (ex_le_exp_mul n j)))
    (hz.mono le_rfl (hs.abs_add_pow_le (by omega) (by omega)))
    (by linarith [hs.scaled_square_le_lambda_sq, hs.exi_138]) fix
  refine ⟨y, ⟨hy, dist_map_le, ((h_loc_559.eve_100 hG.lift).eve_100 h_arg_8009).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.exi_138]⟩
  · linarith [hs.hundred_mul_succ_le a', hs.weighted_valuation_bound (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.scale_function_pos (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.prime_exponent (one_le_exponent_1 n j) p
  have hz₀ : dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := mab_100 p E hE
    rw [← (𝒮 p).dist_embedding_eq, binary_sum_comm, EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_nnreal_smul,
      EquivariantResidueModel.map_valuation_matrix_of_loc _ (residue_generator_uniformization hq _).1, dist_comm] at h₁
    have h₂ := dist_translate_scaled_sum (A.map_105 p.1 (s.height_one_prime_weight • G)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X) (s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E))
      (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X)
    rw [dist_self, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, hs.height_one_prime_weight, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.map_105 p.1 z) (A.map_105 p.1 (s.height_one_prime_weight • G) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X)
      (s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p))]
  have h_loc_23411 := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_loc_2265 := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_loc_24295 := mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le a') hl.le
  have range : filtration_level_condition y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, h_loc_20222, hrange, h_loc_19040⟩ := equivariant_residue_model_estimate (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, h_loc_20222.mono (by linarith), hrange, by linarith⟩
end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
