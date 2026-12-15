module
public import P.CoprimeSumHypotheses_M25581
public import P.ExistsRightInverseMinorBound_M22128
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.EvalAppendRenameRight_M50171
public import P.ExistsRightInverseMinorBound_M88537
public import P.CoprimeSumHypotheses_M59837
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
namespace CountingScaleBounds
variable {s : Sc} (h : w_arith.Pri_100.CountingScaleBounds s)
include h
theorem _root_.w_arith.Pri_100.CountingScaleBounds.height_one_prime_weight : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lambda_pos.le
theorem _root_.w_arith.Pri_100.CountingScaleBounds.lie_representation_of_adjoint_generation (r : ℕ) : ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r : ℝ) = (w_arith.Pri_100.hom_200 s) ^ r := Real.coe_toNNReal _ (pow_pos h.prime_measure_estimate_pos r).le
theorem _root_.w_arith.Pri_100.CountingScaleBounds.error_le_inv_two_pow : 0 < (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ∧ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 := ⟨h.scale_function_pos 2, h.weighted_valuation_bound (Nat.zero_le 2)⟩
theorem _root_.w_arith.Pri_100.CountingScaleBounds.twisted_pairing_le : (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.error_le_inv_two_pow
  have := h.eventually_lambda_pos
  rw [nonnegative_scale_3, specialize_at_vanishing_parameter, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem _root_.w_arith.Pri_100.CountingScaleBounds.abs_entry_list_prod_le : det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) := by
  obtain ⟨h₀, h₁⟩ := h.error_le_inv_two_pow
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end CountingScaleBounds
def _root_.w_arith.Pri_100.projective_point_field_condition (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (w_arith.Pri_100.hom_200 s) ^ 2
theorem _root_.w_arith.Pri_100.eventually_homogeneous_vanishing_bound (n : ℕ) (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k ≤ 2 * n + 51, w_arith.Pri_100.projective_point_field_condition s (s.hom_100 n C₀ k) :=
  w_arith.Pri_100.uniform_log_bound_on_powers n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.w_arith.Pri_100.geometric_bound_of_generators (n : ℕ) (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k l, 1 ≤ k →
    EncodingSizeBounds s n C₀ (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ k) l)) := by
  filter_upwards [w_arith.Pri_100.eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega),
    w_arith.Pri_100.one_le_valuation_coordinate_bound n (C₀ := C₀) (by omega)] with s h_loc_15316 hb k l hk
  refine h_loc_15316 _ _ (le_trans ?_ (homogeneous_bound_prod_pow hb hk)) (residue_generator_uniformization (s.two_le_homogeneous_vanishing_bound n C₀ k) l)
  simp [Sc.hom_100]
theorem _root_.w_arith.Pri_100.adjoint_residual_estimate_1 (n : ℕ) (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k l, 1 ≤ k → ∀ p : TupleClosureAxioms C₀ s.J,
    ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ k) l)) := by
  filter_upwards [w_arith.Pri_100.geometric_bound_of_generators n h₀,
    w_arith.Pri_100.exists_prime_power_residue_map] with s h_loc_15316 hat k l hk using hat (h_loc_15316 k l hk)
theorem _root_.w_arith.Pri_100.eventually_integral_uniformization_tests (n : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p}
    (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)), ∀ j ≤ n, ∀ E, siegel_uniformization_1 E → isi_100 (T.G j E) ≤ 1 := by
  filter_upwards [w_arith.Pri_100.eventually_counting_scale_bounds,
    w_arith.Pri_100.eventually_weighted_shift_le n 0 0 (w_arith.Pri_100.le_family_threshold (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (matrix_norm_nonneg _), (T.norm_sq_and_integrability j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ j * (w_arith.Pri_100.eval_append_rename_right s) 2 := mul_le_mul_of_nonneg_left hs.abs_entry_list_prod_le (Nat.cast_nonneg _)
    _ ≤ n * (w_arith.Pri_100.eval_append_rename_right s) 1 := mul_le_mul hj' (hs.weighted_valuation_bound one_le_two) (hs.scale_function_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [w_arith.Pri_100.eval_append_rename_right] using hn
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]
variable [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X] [SMulCommClass residue_coordinate_space ℝ≥0 X]
end Cone
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w_arith.Pri_100.exists_prime_measure_data (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 3 * c + 10 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ {q : ℕ} [NeZero q] (W : characteristic_locus → ZMod q) (u : A.M.F) (R D : ℝ),
    siegel_uniformization_1 W → w_arith.Pri_100.projective_point_field_condition s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 + 1) (D + s.lam ^ C') ∧ isi_100 v ≤ isi_100 u + s.lam * (w_arith.Pri_100.hom_200 s) / 20 + 2 ∧
      hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J => dist (A.map_105 p.1 v) (A.map_105 p.1 u ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, h_arg_5657, hF⟩ := w_arith.Pri_100.eventually_entropy_le_of_local hA 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_1518, height_bound_scaled_monomial⟩ := w_arith.Pri_100.eventually_exists_rat_combination hA h₀ (c + 2) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.eventually_counting_scale_bounds,
    hF,
    height_bound_scaled_monomial,
    w_arith.Pri_100.eventually_mul_pow_le_scale 1 (C₁ + 1) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s hs hF height_bound_scaled_monomial blo_104 q _ W u R D hW hq hu hR hD
  clear h_loc_7519 h_arg_5657 h_arg_1518
  have hH : 400 * H W ≤ (w_arith.Pri_100.hom_200 s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_arg_4069, h_loc_2347⟩ := hF W hW.1 (by linarith [entropy_nonneg W])
  have h_loc_20849 := h_arg_4069.smul hA s.height_one_prime_weight
  rw [hs.height_one_prime_weight, ← pow_succ'] at h_loc_20849
  have hl := hs.eventually_lambda_pos
  have ht := hs.prime_measure_estimate_pos
  obtain ⟨v, wed_100, mab_100, red⟩ := height_bound_scaled_monomial u _ _ _ _ _ hu h_loc_20849 (hR.trans (hs.pow_le_span_bounded_monomials (by omega)))
    (by linarith [hs.scaled_square_le_lambda_sq, hs.pow_le_span_bounded_monomials (show 2 ≤ c + 2 by omega), show 0 < s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 by positivity])
    (hD.trans (hs.le_cube)) (by linarith [hs.le_cube])
  refine ⟨v, wed_100.mono le_rfl ?_, ?_, red.mono (hs.inverse_unit_intertwines_antitone (by omega)) fun p hp => ?_⟩
  · linarith [hs.abs_add_pow_le (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_le_891 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction W) ≤ (w_arith.Pri_100.hom_200 s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [local_value_sq_eq hW.1]; linarith) (by positivity) |>.2
    have h_le_3012 : isi_100 (s.height_one_prime_weight • F) ≤ s.lam * ((w_arith.Pri_100.hom_200 s) / 20 + s.inu_100 1) := by
      rw [gauss_valuation_smul, hs.height_one_prime_weight]
      gcongr
      linarith [cone_norm_le_add_dist F (witt_lift_matrix_condition A.toNormalizedMeasureAction W)]
    linarith [cone_norm_le_add_dist v (u ⊞₂ s.height_one_prime_weight • F), uniformization_weighted_bound u (s.height_one_prime_weight • F), hs.inverse_unit_weight_le_one (c + 2), hs.scale_mul_inverse_one]
  · have h_loc_10644 : dist (A.map_105 p.1 (s.height_one_prime_weight • F)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ≤ 1 := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, hs.height_one_prime_weight, ← residue_map_valuation_matrix p.1 hW.1, ← hs.scale_mul_inverse_one]
      gcongr
      exact (dist_map_to_residue_field_le p.1 _ _).trans h_loc_2347
    have := dist_translate_scaled_sum (A.map_105 p.1 u) (A.map_105 p.1 (s.height_one_prime_weight • F)) (A.map_105 p.1 u) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.map_105 p.1 v) (A.map_105 p.1 u ⊞₂ A.map_105 p.1 (s.height_one_prime_weight • F))
      (A.map_105 p.1 u ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W), hs.inverse_unit_weight_le_one (c + 2)]
theorem _root_.w_arith.Pri_100.exists_prime_measure_bound (r k c : ℕ) (hk : 1 ≤ k)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : r + 1 ≤ w_arith.Pri_100.Ari_100.al) (h_loc_7519 : 30 * k + 79 ≤ w_arith.Pri_100.Ari_100.be) (h_arg_2363 : c + 3 * k + 17 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) {Γ : Type} (Z : characteristic_locus → Γ)
    {q : ℕ} [NeZero q] (W : characteristic_locus → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → siegel_uniformization_1 W → w_arith.Pri_100.projective_point_field_condition s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ hol_101 (2 * s.inu_100 1) fun p =>
      dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map Z ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • yo p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W W))) ≤
        (w_arith.Pri_100.hom_200 s) ^ r * dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo p)) + 3) := by
  obtain ⟨C₁, h_arg_5657, height_bound_scaled_monomial⟩ := w_arith.Pri_100.exists_prime_measure_data hA h₀ (k + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_1518, h_loc_10773⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) hA h₀ (k + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.eventually_counting_scale_bounds,
    height_bound_scaled_monomial,
    h_loc_10773,
    w_arith.Pri_100.aeval_bind_of_aeval_eq 4 r (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 1 (c + C₁ + 2) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))]
    with s hs height_bound_scaled_monomial h_loc_10773 hr blo_104 𝒮 Γ Z q _ W y yo int_109 hW hq hy
  clear h_ne_zero_218 h_loc_7519 h_arg_2363 h_arg_5657 h_arg_1518
  have h_mem_134 := hy.smul hA ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r)
  rw [hs.lie_representation_of_adjoint_generation] at h_mem_134
  have weight : ∀ m, 4 * ((w_arith.Pri_100.hom_200 s) ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.eventually_lambda_pos m).le
  have hrange : (w_arith.Pri_100.hom_200 s) ^ r * s.lam ^ k + s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.scaled_square_le_lambda_sq, hs.pow_le_span_bounded_monomials (show 2 ≤ k + 1 by omega), hs.norm_pow_sub_pow_lt_one (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have h_loc_19600 : (w_arith.Pri_100.hom_200 s) ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.pow_le_span_bounded_monomials (show c + 1 ≤ c + C₁ + 1 by omega), hs.norm_pow_sub_pow_lt_one (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_relation_prime_pow (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.pow_le_span_bounded_monomials (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 := mul_pos hs.eventually_lambda_pos (pow_pos hs.prime_measure_estimate_pos 2)
  obtain ⟨v, wed_100, -, h_arg_7127⟩ := height_bound_scaled_monomial W _ _ _ hW hq h_mem_134 (by linarith) (by linarith [hs.one_le_relation_prime_pow C₁])
  obtain ⟨w, hw, -, h_arg_3712⟩ := h_loc_10773 𝒮 Z v _ _ (fun p => (w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • yo p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W W) int_109 wed_100 (by linarith)
    (by linarith [hs.parameter_le_twice_square])
  refine ⟨w, hw.mono hrange ?_, (h_arg_7127.eve_100 h_arg_3712).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left h_loc_19600 _).trans (hs.abs_add_pow_le (by omega) (by omega))
  · linarith [hs.inverse_unit_intertwines_antitone (show 1 ≤ k + 1 by omega)]
  · have := dist_translate_scaled_sum (A.map_105 p.1 ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • y)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • (𝒮 p).exi_102 (yo p))
      (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)
    rw [dist_self, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, hs.lie_representation_of_adjoint_generation, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2] at this
    have h_loc_1503 : (𝒮 p).exi_102 ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • yo p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W W) =
        (w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • (𝒮 p).exi_102 (yo p) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W := by
      rw [EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_valuation_matrix_of_loc _ hW.1]
    have h₂ := hp.2
    rw [h_loc_1503] at h₂
    linarith [hp.1, hs.inverse_unit_weight_le_one (k + 1), dist_triangle (A.map_105 p.1 v)
      (A.map_105 p.1 ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • y) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • (𝒮 p).exi_102 (yo p) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)]
end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
