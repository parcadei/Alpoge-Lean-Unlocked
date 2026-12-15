module
public import P.TendstoOfFlatValuationTransfer_M15198
public import P.ExLeExpMul_M88908
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem prime_power_modulus_comparison {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, LieFactorIsomorphism d n C₀ j a c → triple_place_condition d n C₀ j a' C' := by
  obtain ⟨r, b, hloc⟩ := eventual_tuple_closure_bound n h₀ (a' + 1)
  refine ⟨b + a' + 3 + r, fun c => ?_⟩
  obtain ⟨C₁, h_loc_14297⟩ := exists_prime_measure_bound (n := n) hA h₀ r 3 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_counting_scale_bounds, h, h_loc_14297, eventually_distance_bound_of_rationality (n := n) hA h₀ 4, hloc, eventual_tower_estimates n h₀, eventually_homogeneous_vanishing_bound n h₀,
    eventually_one_le_scaled_weight (b + a' + 3), eventually_one_le_scaled_weight (b + 1), eventually_scale_multiple_le 3 (a' + 1), eventually_mul_pow_le_scale 1 C₁]
    with s hs h h_loc_14297 hcop hloc hper small one one' inu_100 blo_104 𝒮
  set q := s.hom_100 n C₀ (ex n j + 1)
  set q' := s.hom_100 n C₀ (ex n (j + 1) + 1)
  set e := s.eval_append_rename_right (b + a' + 3)
  have hl := hs.eventually_lambda_pos
  obtain ⟨l, y, hy, field_condition_of_adjoint_spectrum⟩ := h 𝒮
  obtain ⟨yo, hyo⟩ := choose_outside_small_exception field_condition_of_adjoint_spectrum
  obtain ⟨l', hl'⟩ := exists_ne_factorial_exp_bound q' (sum_sq_norm_inner_matrix_mul_vec_eq q l)
  obtain ⟨B, hBX, scale_eq⟩ := exists_box_of_factorial_bound_ne (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ _) hl'
  have hu : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators q l) (exists_geometric_bound_of_generators q' l')) :=
    hBX ▸ scale_eq ▸ B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ _)
  obtain ⟨hX, hX', hi⟩ := uniform_pair_iff.1 hu
  have hW : siegel_uniformization_1 (valuation_of_directional_difference (exists_geometric_bound_of_generators q l) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' l'))) :=
    uniformization_of_indep hX (hi.mono (fun _ _ e => e) fun _ _ e => by simp only [exists_uniform_adjoint_residual_bound, e])
  obtain ⟨w, hw, mab_100⟩ := h_loc_14297 𝒮 (exists_geometric_bound_of_generators q' l') (valuation_of_directional_difference (exists_geometric_bound_of_generators q l) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' l'))) y
    (fun p => yo p (exists_geometric_bound_of_generators q l)) hX'.1 hW (small _ (ex_le_exp_mul n j)) hy
  have hcop := hcop 𝒮 w _ _ (fun p => filtration_level_condition_bounded_filtration_map (exists_geometric_bound_of_generators q' l') (s.lie_representation_of_adjoint_generation r • yo p (exists_geometric_bound_of_generators q l) ⊞₂
    s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference (exists_geometric_bound_of_generators q l) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' l')))))
    hw le_rfl (by linarith [hs.parameter_le_twice_square])
  refine ⟨l', w, hw, ((hyo.eve_100 mab_100).eve_100 hcop).mono ?_ fun p hp => ?_⟩
  · linarith [hs.weighted_valuation_bound (show a' + 1 ≤ b + a' + 3 + r by omega), hs.hundred_mul_succ_le a', hs.scale_function_pos (a' + 1),
      hs.inverse_unit_intertwines_antitone (show 1 ≤ 4 by omega)]
  obtain ⟨⟨⟨h_loc_20222, h_loc_5859, exists_gl_of_dyadic_inverse⟩, iterated_directional_deriv⟩, hpr⟩ := hp
  have tr : s.t ^ r * dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo p (exists_geometric_bound_of_generators q l))) ≤ e * s.lam := by
    refine (mul_le_mul_of_nonneg_left exists_gl_of_dyadic_inverse (pow_nonneg hs.prime_measure_estimate_pos.le r)).trans_eq ?_
    rw [← mul_assoc, hs.pow_mul_shift]
  have complex_linear_part_basis := mul_le_mul_of_nonneg_right (hs.weighted_valuation_bound (show b ≤ b + a' + 3 + r by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.weighted_valuation_bound (show b + 1 ≤ b + a' + 3 + r by omega)) hl.le
  have antilinear_part_eq := mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le b) hl.le
  have eb' := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show b < b + a' + 3 by omega)) hl.le
  have aeval_tower_eq_eval_map := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a' + 1 < b + a' + 3 by omega)) hl.le
  have exists_valuation_witnesses := mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le a') hl.le
  have integral_base_of_positive_level := hs.inverse_unit_weight_le_one 4
  obtain ⟨yh, mid, hd⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) (exists_geometric_bound_of_generators q l) (exists_geometric_bound_of_generators q' l')
    (h_loc_20222.mono complex_linear_part_basis)
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ h_loc_20222 h_loc_5859).mono (by linarith)) hu (by linarith)
  refine ⟨yh, mid.mono (by linarith), fun E hE => ?_⟩
  have := dist_triangle (A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map (exists_geometric_bound_of_generators q' l') (s.lie_representation_of_adjoint_generation r • yo p (exists_geometric_bound_of_generators q l) ⊞₂
    s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference (exists_geometric_bound_of_generators q l) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' l')))))) ((𝒮 p).exi_102 (yh E))
  rw [(𝒮 p).dist_embedding_eq] at this
  linarith [hd E hE]

theorem exists_admissible_scale_index {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, triple_place_condition d n C₀ j a c → residue_measure_condition_2 d n C₀ j a c → CoprimeSumHypotheses d n C₀ j a' C' := by
  obtain ⟨b, h4⟩ := exists_box_vanishing_bound n h₀ (a' + 1)
  refine ⟨b + a' + 3, fun c => ?_⟩
  obtain ⟨C₁, height_bound_scaled_monomial⟩ := eventually_exists_rat_combination hA h₀ 5
  obtain ⟨C₂, h_loc_15247⟩ := rat_of_projective_point_conditions (n := n) hA h₀ 5 (c + C₁ + 2) (by norm_num)
  refine ⟨C₂, fun h3 exists_bounded_automorphy_factor_1 => ?_⟩
  filter_upwards [eventually_counting_scale_bounds, h3, exists_bounded_automorphy_factor_1, height_bound_scaled_monomial, h_loc_15247, h4, eventually_homogeneous_vanishing_bound n h₀,
    adjoint_residual_estimate_1 n h₀, geometric_bound_of_generators n h₀,
    exists_prime_power_lower_bound n (C₀ := C₀) (by omega), eventually_one_le_scaled_weight (b + a' + 3), eventually_scale_multiple_le 2 (a' + 1), eventually_mul_pow_le_scale 1 (c + 1)]
    with s hs h3 exists_bounded_automorphy_factor_1 height_bound_scaled_monomial h_loc_15247 h4 small hat h_loc_15316 hb one inu_100 blo_104 𝒮
  set q' := s.hom_100 n C₀ (ex n (j + 1) + 1)
  set a := b + a' + 3
  have hl := hs.eventually_lambda_pos
  obtain ⟨l, y, hy, field_condition_of_adjoint_spectrum⟩ := h3 𝒮
  obtain ⟨l₂, hl₂⟩ := exists_ne_factorial_exp_bound (s.hom_100 n C₀ 1) (sum_sq_norm_inner_matrix_mul_vec_eq q' l)
  obtain ⟨B, rfl, rfl⟩ := exists_box_of_factorial_bound_ne (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ 1) hl₂
  obtain ⟨G, hG, h_loc_20603⟩ := exists_bounded_automorphy_factor_1 𝒮 (exists_uniform_adjoint_residual_bound B.Y) (h_loc_15316 1 B.prime_exponent le_rfl) fun ω =>
    (abs_residue_representative_le_modulus B.Y ω).trans (by exact_mod_cast homogeneous_bound_prod_pow hb (one_le_exponent_1 n j))
  have h_loc_18329 := hG.smul hA s.height_one_prime_weight
  rw [hs.height_one_prime_weight] at h_loc_18329
  have h₁ : s.lam * (100 * s.t) ≤ s.lam * s.t ^ 2 := mul_le_mul_of_nonneg_left hs.prime_measure_le_square hl.le
  have h₂ : 100 * s.lam ≤ s.lam * s.lam := mul_le_mul_of_nonneg_right hs.exi_138 hl.le
  have hc : s.lam ^ c ≤ s.lam ^ (c + 1) := hs.pow_le_span_bounded_monomials c.le_succ
  obtain ⟨dou_100, hzt, -, h_loc_559⟩ := height_bound_scaled_monomial y (s.height_one_prime_weight • G) _ _ _ _ hy h_loc_18329 (hs.pow_le_span_bounded_monomials (by norm_num))
    (by linarith [hs.scaled_square_le_lambda_sq, hs.pow_le_span_bounded_monomials (show 2 ≤ 5 by norm_num)]) (by linarith [hs.le_cube])
    (by rw [← pow_succ']; linarith [hs.le_cube])
  have hQ : hol_101 (s.eval_append_rename_right a) fun p => ∃ z : {z : (𝒮 p).W.M.F // bou_100 (exi_114 B.X B.Y) z},
      (∃ yh : (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F,
        (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.X) → dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yh E)) ≤ s.eval_append_rename_right a * s.lam) ∧
        ∀ E₁ E₂, prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) →
          dist z.1 (yh E₁ ⊞₂ s.height_one_prime_weight • (𝒮 p).T.G j E₂) ≤ 4 * (s.eval_append_rename_right a * s.lam) + 1) ∧
      (s.eval_append_rename_right a * s.lam ≤ s.eval_append_rename_right b * s.lam → isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z.1)) ≤ s.eval_append_rename_right b * s.lam →
        isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z.1))) ≤ s.eval_append_rename_right b * s.lam →
        ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.box_residue) → dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z.1)) ((𝒮 p).T.q j E) ≤
          s.eval_append_rename_right (a' + 1) * s.lam) :=
    field_condition_of_adjoint_spectrum.mono le_rfl fun p ⟨yh, mid, mab_100⟩ => by
      obtain ⟨z, finite_of_separating_valuations, nz, fin⟩ := h4 p (𝒮 p).W (𝒮 p).T j hj B _ yh mid
      exact ⟨⟨z, finite_of_separating_valuations⟩, ⟨yh, mab_100, nz⟩, fin⟩
  have : ∀ p : TupleClosureAxioms C₀ s.J, Nonempty {z : (𝒮 p).W.M.F // bou_100 (exi_114 B.X B.Y) z} :=
    fun _ => ⟨⟨0, bounded_parameter_set_at_zero _⟩⟩
  obtain ⟨nonpos_of_binary_coordinates, h_ne_208⟩ := choose_outside_small_exception hQ
  have ht : s.lam ^ c + s.lam * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    rw [← pow_succ']
    linarith [hs.norm_pow_sub_pow_lt_one (show c < c + C₁ + 2 by omega),
      hs.norm_pow_sub_pow_lt_one (show c + 1 < c + C₁ + 2 by omega),
      hs.norm_pow_sub_pow_lt_one (show C₁ < c + C₁ + 2 by omega), hs.one_le_relation_prime_pow (c + C₁ + 2)]
  have hR : 4 * (s.lam ^ 4 + s.lam * (s.t + 1) + 1) ≤ s.lam ^ 5 := by
    linarith [hs.norm_pow_sub_pow_lt_one (show 4 < 5 by omega), hs.pow_le_span_bounded_monomials (show 2 ≤ 4 by omega), hs.one_le_relation_prime_pow 4,
      hs.scaled_square_le_lambda_sq, h₁, h₂]
  obtain ⟨w, hw, -, -, h_arg_3712⟩ := h_loc_15247 𝒮 B dou_100 _ (fun p => (nonpos_of_binary_coordinates p).1)
    (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ 1)
    (small _ (ex_le_exp_mul n (j + 1))) (small 1 (by omega)) (hzt.mono le_rfl ht) hR fun p => (nonpos_of_binary_coordinates p).2
  refine ⟨B.prime_level, w, hw, (((h_ne_208.eve_100 h_loc_20603).eve_100 h_loc_559).eve_100 h_arg_3712).mono ?_ fun p hp E hE => ?_⟩
  · linarith [hs.hundred_mul_le_of_lt (show a' + 1 < a by omega), hs.hundred_mul_succ_le a',
      hs.scale_function_pos a, hs.inverse_unit_intertwines_antitone (show 1 ≤ 5 by omega)]
  obtain ⟨⟨⟨⟨⟨yh, h_loc_18248, nz⟩, fin⟩, hlo_121⟩, h_lt_49⟩, w₁, w₂, w₃⟩ := hp
  obtain ⟨E₁, h_loc_9427⟩ := hat (ex n (j + 1) + 1) B.prime_level (by omega) p
  obtain ⟨E₂, h_loc_11752⟩ := hat 1 B.prime_exponent le_rfl p
  rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at h_lt_49
  have d₁ := dist_translate_scaled_sum (A.map_105 p.1 y) (s.height_one_prime_weight • A.map_105 p.1 G) ((𝒮 p).exi_102 (yh E₁))
    (s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E₂))
  rw [MetricCone.dist_smul_smul, hs.height_one_prime_weight] at d₁
  have d₂ := nz E₁ E₂ h_loc_9427 h_loc_11752
  rw [← (𝒮 p).dist_embedding_eq, EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, dist_comm] at d₂
  have d₃ := dist_triangle4 (A.map_105 p.1 dou_100) (A.map_105 p.1 y ⊞₂ s.height_one_prime_weight • A.map_105 p.1 G)
    ((𝒮 p).exi_102 (yh E₁) ⊞₂ s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E₂)) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p).1)
  have hD := mul_le_mul_of_nonneg_left (hlo_121 E₂ h_loc_11752) hl.le
  have complex_linear_part_basis := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show b < a by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a' + 1 < a by omega)) hl.le
  have e₀ : 3 * dist (A.map_105 p.1 dou_100) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p).1) + 20 ≤ 44 * (s.eval_append_rename_right a * s.lam) := by
    linarith [h_loc_18248 E₁ h_loc_9427, hs.inverse_unit_weight_le_one 5]
  have projective_realization_bound := fin (mul_le_mul_of_nonneg_right (hs.weighted_valuation_bound (show b ≤ a by omega)) hl.le)
    (w₂.trans (by linarith))
    (w₃.trans (by linarith)) _ (hE.prime_power_lift_condition_reindex (locality_preserved (residue_generator_uniformization (s.two_le_homogeneous_vanishing_bound n C₀ _) B.prime_level).1) (B.g 6))
  rw [← ((𝒮 p).T.transfer_eq j hj).eqv (B.g 6) E hE.1, ← (𝒮 p).dist_embedding_eq, EquivariantResidueModel.relation_map_smul] at projective_realization_bound
  rw [← _root_.dist_smul (B.g 6)]
  linarith [dist_triangle (B.g 6 • A.map_105 p.1 w)
    ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (nonpos_of_binary_coordinates p).1)))
    (B.g 6 • (𝒮 p).exi_102 ((𝒮 p).T.q j E)), mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le a') hl.le]

theorem exists_auxiliary_scale {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, CoprimeSumHypotheses d n C₀ j a c → residue_measure_condition_2 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := eventual_tuple_closure_condition n h₀ (a' + 1)
  refine ⟨a' + 2 + r, fun c => ?_⟩
  obtain ⟨C₁, h_loc_14297⟩ := exists_prime_measure_bound (n := n) hA h₀ r 5 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_counting_scale_bounds, h, h_loc_14297, hloc, exists_integrable_prime_family (n := n) hA h₀ 1, eventually_integral_uniformization_tests n, eventually_homogeneous_vanishing_bound n h₀,
    eventually_scale_multiple_le 6 (a' + 1)] with s hs h h_loc_14297 hloc h_le_3629 hG small inu_100 𝒮 V h_loc_15316 hV
  set q' := s.hom_100 n C₀ (ex n (j + 1) + 1)
  have hl := hs.eventually_lambda_pos
  have hj' : j + 1 ≤ n := hj
  obtain ⟨l, y, hy, hlift⟩ := h 𝒮
  obtain ⟨I, hI⟩ := h_loc_15316.1
  obtain ⟨g, l', hl', hg⟩ := reindex_generated_subspace q' l I
  have hX := residue_generator_uniformization (s.two_le_homogeneous_vanishing_bound n C₀ (ex n (j + 1) + 1)) l'
  have hi : Indep (exists_geometric_bound_of_generators q' l') V :=
    indep_of_disjoint_supports (depends_on_single_prime_index q' l') hI (Finset.disjoint_singleton_left.2 hl')
  have hlift' := hlift.g (fun p => ((𝒮 p).T.transfer_eq j hj).eqv)
    (locality_preserved (residue_generator_uniformization (s.two_le_homogeneous_vanishing_bound n C₀ _) l).1) g
  have hV' : prime_power_lift_condition_reindex g (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' l)) = exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' l') := by rw [← hg]; rfl
  rw [hV'] at hlift'
  choose E₀ h_loc_16118 hd using fun p : TupleClosureAxioms C₀ s.J =>
    hloc p (𝒮 p).W (𝒮 p).T j hj (exists_geometric_bound_of_generators q' l') V hX hi h_loc_15316 hV
  obtain ⟨w, hw, mab_100⟩ := h_loc_14297 𝒮 V (valuation_of_directional_difference (exists_geometric_bound_of_generators q' l') V) (g • y)
    (fun p => (𝒮 p).T.q j (E₀ p)) h_loc_15316.1
    (uniformization_of_indep hX hi) (small _ (ex_le_exp_mul n (j + 1))) (hy.g hA g)
  set k := (s.lam⁻¹).toNNReal
  have hk : (k : ℝ) = s.lam⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hl.le)
  have exists_compatible_local_transform : k * s.height_one_prime_weight = 1 := NNReal.eq
    (by rw [NNReal.coe_mul, hk, hs.height_one_prime_weight, NNReal.coe_one, inv_mul_cancel₀ hl.ne'])
  have lift : CompatibleReductionLift 𝒮 (s.eval_append_rename_right (a' + 2 + r) + 2 * s.inu_100 1)
      (s.eval_append_rename_right (a' + 2) + 3 * s.inu_100 1 + s.eval_append_rename_right (a' + 1)) (k • w)
      (fun p => (𝒮 p).T.G (j + 1)) V := (hlift'.eve_100 mab_100).mono le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have e₁ : (𝒮 p).exi_102 ((𝒮 p).T.G (j + 1) E) = k • (𝒮 p).exi_102 (s.height_one_prime_weight • (𝒮 p).T.G (j + 1) E) := by
      rw [EquivariantResidueModel.map_nnreal_smul, smul_smul, exists_compatible_local_transform, one_smul]
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, e₁, MetricCone.dist_smul_smul, hk, inv_mul_le_iff₀ hl]
    have tr : s.t ^ r * dist (A.map_105 p.1 (g • y)) ((𝒮 p).exi_102 ((𝒮 p).T.q j (E₀ p))) ≤
        s.eval_append_rename_right (a' + 2) * s.lam := by
      refine (mul_le_mul_of_nonneg_left (h₁ _ (h_loc_16118 p)) (pow_nonneg hs.prime_measure_estimate_pos.le r)).trans_eq ?_
      rw [← mul_assoc, hs.pow_mul_shift]
    have h₃ := hd p E hE
    rw [← (𝒮 p).dist_embedding_eq] at h₃
    linarith [dist_triangle (A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map V (s.lie_representation_of_adjoint_generation r • (𝒮 p).T.q j (E₀ p) ⊞₂
      s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference (exists_geometric_bound_of_generators q' l') V))))
      ((𝒮 p).exi_102 (s.height_one_prime_weight • (𝒮 p).T.G (j + 1) E)), hs.scale_mul_inverse_one]
  have e₂ := hs.weighted_valuation_bound (show a' + 1 ≤ a' + 2 by omega)
  have e₃ := hs.weighted_valuation_bound (show a' + 1 ≤ a' + 2 + r by omega)
  have e₄ := hs.scaled_evaluation_le_one (show 0 < a' + 1 by omega)
  have e₅ := hs.hundred_mul_succ_le a'
  have t₁ := hs.inverse_unit_bound_pos 1
  obtain ⟨y', hy', hl'⟩ := h_le_3629 𝒮 _ _ _ _ (k • w) _ V
    (fun p E hE => ⟨((𝒮 p).T.norm_sq_and_integrability (j + 1) hj' E hE).2,
    hG (𝒮 p).T (j + 1) hj' E hE, (((𝒮 p).T.equivariant_filtration_of_le (j + 1) hj').preserved_under_nonneg_shift E hE).mul_volume_ball_le_lintegral_of_circle_average⟩) h_loc_15316 (by linarith)
    (by linarith) (hw.smul hA k) lift
  refine ⟨y', hy'.mono le_rfl ?_, hl'.mono (by linarith) (by linarith)⟩
  rw [hk]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs.one_le_log_norm_discr_sum)

end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
