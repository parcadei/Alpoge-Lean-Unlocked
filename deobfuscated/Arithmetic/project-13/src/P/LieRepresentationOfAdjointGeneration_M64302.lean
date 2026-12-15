import P.CoprimeSumHypotheses_M25581
import P.ExistsRightInverseMinorBound_M22128
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.EvalAppendRenameRight_M50171
import P.ExistsRightInverseMinorBound_M88537
import P.CoprimeSumHypotheses_M59837
import P.LieRepresentationOfAdjointGeneration_M73837

section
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
theorem _root_.w_arith.Pri_100.CountingScaleBounds.error_le_inv_two_pow : 0 < (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ∧ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 :=
  ⟨h.scale_function_pos 2, h.weighted_valuation_bound (Nat.zero_le 2)⟩
theorem _root_.w_arith.Pri_100.CountingScaleBounds.abs_entry_list_prod_le : det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) := by
  obtain ⟨h₀, h₁⟩ := h.error_le_inv_two_pow
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end CountingScaleBounds
def _root_.w_arith.Pri_100.projective_point_field_condition (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (w_arith.Pri_100.hom_200 s) ^ 2
theorem _root_.w_arith.Pri_100.geometric_bound_of_generators (n : ℕ) (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k l, 1 ≤ k →
    EncodingSizeBounds s n C₀ (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ k) l)) := by
  filter_upwards [w_arith.Pri_100.eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega),
    w_arith.Pri_100.one_le_valuation_coordinate_bound n (C₀ := C₀) (by omega)] with s h_loc_15316 hb k l hk
  refine h_loc_15316 _ _ (le_trans ?_ (homogeneous_bound_prod_pow hb hk)) (residue_generator_uniformization (s.two_le_homogeneous_vanishing_bound n C₀ k) l)
  simp [Sc.hom_100]
theorem _root_.w_arith.Pri_100.eventually_integral_uniformization_tests (n : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data,
        ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p}
    (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)), ∀ j ≤ n, ∀ E, siegel_uniformization_1 E → isi_100 (T.G j E) ≤ 1 := by
  filter_upwards [w_arith.Pri_100.eventually_counting_scale_bounds,
    w_arith.Pri_100.eventually_weighted_shift_le n 0 0 (w_arith.Pri_100.le_family_threshold (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (matrix_norm_nonneg _), (T.norm_sq_and_integrability j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ j * (w_arith.Pri_100.eval_append_rename_right s) 2 :=
        mul_le_mul_of_nonneg_left hs.abs_entry_list_prod_le (Nat.cast_nonneg _)
    _ ≤ n * (w_arith.Pri_100.eval_append_rename_right s) 1 := mul_le_mul hj' (hs.weighted_valuation_bound one_le_two) (hs.scale_function_pos _).le
        (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [w_arith.Pri_100.eval_append_rename_right] using hn
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w_arith.Pri_100.exists_prime_measure_data (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 3 * c + 10 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧
        (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ {q : ℕ} [NeZero q] (W : characteristic_locus → ZMod q) (u : A.M.F) (R D : ℝ),
    siegel_uniformization_1 W → w_arith.Pri_100.projective_point_field_condition s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 + 1) (D + s.lam ^ C') ∧ isi_100 v ≤
        isi_100 u + s.lam * (w_arith.Pri_100.hom_200 s) / 20 + 2 ∧
      hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J =>
          dist (A.map_105 p.1 v) (A.map_105 p.1 u ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, h_arg_5657, hF⟩ := w_arith.Pri_100.eventually_entropy_le_of_local hA 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_1518, height_bound_scaled_monomial⟩ := w_arith.Pri_100.eventually_exists_rat_combination hA h₀ (c + 2) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.eventually_counting_scale_bounds,
    hF,
    height_bound_scaled_monomial,
    w_arith.Pri_100.eventually_mul_pow_le_scale 1 (C₁ + 1) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))
        (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s hs hF height_bound_scaled_monomial blo_104 q _ W u R D hW hq hu hR hD
  clear h_loc_7519 h_arg_5657 h_arg_1518
  have hH : 400 * H W ≤ (w_arith.Pri_100.hom_200 s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_arg_4069, h_loc_2347⟩ := hF W hW.1 (by linarith [entropy_nonneg W])
  have h_loc_20849 := h_arg_4069.smul hA s.height_one_prime_weight
  rw [hs.height_one_prime_weight, ← pow_succ'] at h_loc_20849
  have hl := hs.eventually_lambda_pos
  have ht := hs.prime_measure_estimate_pos
  obtain ⟨v, wed_100, mab_100, red⟩ := height_bound_scaled_monomial u _ _ _ _ _ hu h_loc_20849 (hR.trans (hs.pow_le_span_bounded_monomials (by omega)))
    (by linarith [hs.scaled_square_le_lambda_sq, hs.pow_le_span_bounded_monomials (show 2 ≤ c + 2 by omega),
          show 0 < s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 by positivity])
    (hD.trans (hs.le_cube)) (by linarith [hs.le_cube])
  refine ⟨v, wed_100.mono le_rfl ?_, ?_, red.mono (hs.inverse_unit_intertwines_antitone (by omega)) fun p hp => ?_⟩
  · linarith [hs.abs_add_pow_le (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_le_891 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction W) ≤ (w_arith.Pri_100.hom_200 s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [local_value_sq_eq hW.1]; linarith) (by positivity) |>.2
    have h_le_3012 : isi_100 (s.height_one_prime_weight • F) ≤ s.lam * ((w_arith.Pri_100.hom_200 s) / 20 + s.inu_100 1) := by
      rw [gauss_valuation_smul, hs.height_one_prime_weight]
      gcongr
      linarith [cone_norm_le_add_dist F (witt_lift_matrix_condition A.toNormalizedMeasureAction W)]
    linarith [cone_norm_le_add_dist v (u ⊞₂ s.height_one_prime_weight • F), uniformization_weighted_bound u (s.height_one_prime_weight • F), hs.inverse_unit_weight_le_one (c + 2),
        hs.scale_mul_inverse_one]
  · have h_loc_10644 : dist (A.map_105 p.1 (s.height_one_prime_weight • F)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ≤ 1 := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, hs.height_one_prime_weight, ← residue_map_valuation_matrix p.1 hW.1, ← hs.scale_mul_inverse_one]
      gcongr
      exact (dist_map_to_residue_field_le p.1 _ _).trans h_loc_2347
    have := dist_translate_scaled_sum (A.map_105 p.1 u) (A.map_105 p.1 (s.height_one_prime_weight • F)) (A.map_105 p.1 u) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.map_105 p.1 v) (A.map_105 p.1 u ⊞₂ A.map_105 p.1 (s.height_one_prime_weight • F))
      (A.map_105 p.1 u ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W), hs.inverse_unit_weight_le_one (c + 2)]
end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
