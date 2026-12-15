module

public import P.CoprimeSumHypotheses_M75099
public import P.ExistsRightInverseMinorBound_M22128
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
export _root_.Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain (CountingScaleBounds eventually_counting_scale_bounds uniform_log_bound_on_powers residue_generator_uniformization)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (UniformBoxBounds eventually_entropy_le_of_local eventually_exists_rat_combination residue_map_valuation_matrix dist_map_to_residue_field_le)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (weight_pairing_of_twisted_conjugacy inu_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

namespace CountingScaleBounds
open _root_.Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.CountingScaleBounds
variable {s : Sc} (h : CountingScaleBounds s)
include h
theorem height_one_prime_weight : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lambda_pos.le

theorem lie_representation_of_adjoint_generation (r : ℕ) : (s.lie_representation_of_adjoint_generation r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.prime_measure_estimate_pos.le r)

theorem error_le_inv_two_pow : 0 < s.weight_pairing_of_twisted_conjugacy ∧ s.weight_pairing_of_twisted_conjugacy ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.weight_pairing_of_twisted_conjugacy; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem twisted_pairing_le : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ≤ 2 * s.lam := by
  rw [nonnegative_scale_3, Real.coe_toNNReal', specialize_at_vanishing_parameter]
  exact max_le (by nlinarith [h.error_le_inv_two_pow, h.eventually_lambda_pos]) (by linarith [h.eventually_lambda_pos])

theorem abs_entry_list_prod_le : det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ s.weight_pairing_of_twisted_conjugacy := by
  obtain ⟨h0, h1⟩ := h.error_le_inv_two_pow
  have hd : 0 < 1 - s.weight_pairing_of_twisted_conjugacy / 4 := by linarith
  rw [det_scaled_evaluations_eq_smul]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end CountingScaleBounds

def projective_point_field_condition (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem eventually_homogeneous_vanishing_bound (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k ≤ 2 * n + 51, projective_point_field_condition s (s.hom_100 n C₀ k) :=
  (uniform_log_bound_on_powers n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem ex_le_exp_mul (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem one_le_exponent_1 (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem homogeneous_bound_prod_pow {s : Sc} (h : 1 ≤ s.exists_valuation_adapted_coordinates n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.hom_100 n C₀ k ≤ s.hom_100 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem geometric_bound_of_generators (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k l, 1 ≤ k →
    EncodingSizeBounds s n C₀ (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ k) l)) := by
  filter_upwards [eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega)] with s lie_representation_subquotient k l hk
  exact lie_representation_subquotient _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (residue_generator_uniformization (Nat.le_add_left 2 _) l)

theorem adjoint_residual_estimate_1 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k l, 1 ≤ k → ∀ p : TupleClosureAxioms C₀ s.J,
    ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ k) l)) := by
  filter_upwards [geometric_bound_of_generators n h₀, EncodingSizeBounds.hat] with s lie_representation_subquotient hat k l hk p using hat (lie_representation_subquotient k l hk) p

theorem eventually_integral_uniformization_tests (n : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p}
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy), ∀ j ≤ n, ∀ E, siegel_uniformization_1 E → isi_100 (T.G j E) ≤ 1 := by
  filter_upwards [eventually_counting_scale_bounds, eval_threshold_atom n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy := by
    rw [det_scaled_evaluations_eq_smul]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.error_le_inv_two_pow.2])]; linarith [h.error_le_inv_two_pow.1]
  have hη : (j : ℝ) * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ 1 :=
    calc (j : ℝ) * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ s.t * s.weight_pairing_of_twisted_conjugacy := by
          gcongr; exacts [h.prime_measure_estimate_pos.le, (Nat.cast_le.2 hj).trans hn, h.abs_entry_list_prod_le]
      _ = s.t⁻¹ := by rw [Sc.weight_pairing_of_twisted_conjugacy, ← Sc.t]; field_simp [h.prime_measure_estimate_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.norm_sq_and_integrability j hj E hE).1, matrix_norm_nonneg (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]
omit [Had_100 X] in
theorem cone_norm_le_add_dist (x y : X) : isi_100 x ≤ isi_100 y + dist x y := by
  rw [isi_100, isi_100, add_comm]; exact dist_triangle x y 0

theorem uniformization_weighted_bound (x y : X) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  nlinarith [norm_add_sq_1 x y, abs_bilinear_form_le_1 x y, le_abs_self (matrix_family_bilinear_form x y), matrix_norm_nonneg (x ⊞₂ y),
    matrix_norm_nonneg x, matrix_norm_nonneg y]

variable [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X] [SMulCommClass residue_coordinate_space ℝ≥0 X]
theorem bounded_filtration_map_mem {Γ : Type} (Z : characteristic_locus → Γ) (u : X) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z u) :=
  Had_100.proj_mem ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) u

theorem bounded_parameter_set_at_zero {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : X) :=
  fun g _ => pri_109 g

end Cone

variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem exists_prime_measure_data (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {q : ℕ} [NeZero q] (W : characteristic_locus → ZMod q)
    (u : A.M.F) (R D : ℝ), siegel_uniformization_1 W → projective_point_field_condition s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      isi_100 v ≤ isi_100 u + s.lam * s.t / 20 + 2 ∧ hol_101 (s.inu_100 1) fun p : TupleClosureAxioms C₀ s.J =>
        dist (A.map_105 p.1 v) (A.map_105 p.1 u ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ≤ 2 := by
  obtain ⟨polynomial_index_type_3, hF0⟩ := eventually_entropy_le_of_local hA 2
  obtain ⟨finite_size_condition_1, hB0⟩ := eventually_exists_rat_combination hA h₀ (c + 3)
  refine ⟨polynomial_index_type_3 + finite_size_condition_1 + 2, ?_⟩
  filter_upwards [hF0, hB0, eventually_counting_scale_bounds, eventually_mul_pow_le_scale 1 (polynomial_index_type_3 + 1)] with s hF hB h blo_104 q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.eventually_lambda_pos
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold projective_point_field_condition at hq; linarith
  obtain ⟨w, hw, iterated_directional_deriv⟩ := hF W hW.1 (by nlinarith)
  have hlo_119 := hw.smul hA s.height_one_prime_weight
  rw [h.height_one_prime_weight, ← pow_succ'] at hlo_119
  have exc_100 : s.lam * s.inu_100 2 = s.inu_100 1 := by unfold Sc.inu_100; field_simp
  have h_loc_20774 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction W) ≤ s.t / 20 := by
    nlinarith [local_value_sq_eq (W := A.toNormalizedMeasureAction) hW.1, matrix_norm_nonneg (witt_lift_matrix_condition A.toNormalizedMeasureAction W), h.prime_measure_estimate_pos]
  obtain ⟨v, wed_100, exists_monic_division_degree_bound, mv⟩ := hB u _ R _ D _ hu hlo_119 (hR.trans (h.pow_le_span_bounded_monomials (by omega)))
    (by nlinarith [h.scaled_square_le_lambda_sq, h.pow_le_span_bounded_monomials (show 2 ≤ c + 3 by omega)])
    (hD.trans h.le_cube) (by linarith [h.le_cube])
  have t1 := h.inverse_unit_weight_le_one 1
  have matrix_submodule_bound_combined := h.inverse_unit_intertwines_antitone (show 1 ≤ c + 3 by omega)
  refine ⟨v, wed_100.mono le_rfl ?_, ?_, mv.mono matrix_submodule_bound_combined fun p hp => ?_⟩
  · linarith [h.abs_add_pow_le (show polynomial_index_type_3 + 1 < polynomial_index_type_3 + finite_size_condition_1 + 2 by omega) (show finite_size_condition_1 < polynomial_index_type_3 + finite_size_condition_1 + 2 by omega)]
  · have e1 := cone_norm_le_add_dist v (u ⊞₂ s.height_one_prime_weight • w)
    have e2 := uniformization_weighted_bound u (s.height_one_prime_weight • w)
    rw [gauss_valuation_smul, h.height_one_prime_weight] at e2
    have spe_100 := mul_le_mul_of_nonneg_left
      ((cone_norm_le_add_dist w (witt_lift_matrix_condition A.toNormalizedMeasureAction W)).trans (add_le_add h_loc_20774 iterated_directional_deriv)) hl.le
    nlinarith
  · have integral_polynomial_hypothesis_of_aux_conditions : dist (A.map_105 p.1 (s.height_one_prime_weight • w)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W) ≤ s.inu_100 1 := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, ← residue_map_valuation_matrix p.1 hW.1, MetricCone.dist_smul_smul, h.height_one_prime_weight, ← exc_100]
      exact mul_le_mul_of_nonneg_left ((dist_map_to_residue_field_le _ _ _).trans iterated_directional_deriv) hl.le
    have e := dist_translate_scaled_sum (A.map_105 p.1 u) (A.map_105 p.1 (s.height_one_prime_weight • w)) (A.map_105 p.1 u)
      (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.map_105 p.1 v) (A.map_105 p.1 u ⊞₂ A.map_105 p.1 (s.height_one_prime_weight • w))
      (A.map_105 p.1 u ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)]

theorem exists_prime_measure_bound (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s)
    {Γ : Type} (Z : characteristic_locus → Γ) {q : ℕ} [NeZero q] (W : characteristic_locus → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → siegel_uniformization_1 W → projective_point_field_condition s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      hol_101 (2 * s.inu_100 1) fun p =>
        dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map Z (s.lie_representation_of_adjoint_generation r • yo p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo p)) + 3 := by
  obtain ⟨C1, hlo_156⟩ := exists_prime_measure_data hA h₀ (k + 1)
  obtain ⟨card_common_zeros_le_of_not_dvd, h_le_6587⟩ := exists_eventual_scale_bound (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + card_common_zeros_le_of_not_dvd + 3, ?_⟩
  filter_upwards [hlo_156, h_le_6587, eventually_counting_scale_bounds, aeval_bind_of_aeval_eq 100 r, eventually_mul_pow_le_scale 1 (c + C1 + 2)]
    with s h1 h2 h hr blo_104 𝒮 Γ Z q _ W y yo int_109 hW hq hy
  clear hlo_156 h_le_6587
  have hl := h.eventually_lambda_pos
  have hρ := hy.smul hA (s.lie_representation_of_adjoint_generation r)
  rw [h.lie_representation_of_adjoint_generation r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.abs_add_pow_le (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.one_le_relation_prime_pow (c + 1)]
  obtain ⟨v, wed_100, -, mv⟩ := h1 W (s.lie_representation_of_adjoint_generation r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.one_le_relation_prime_pow (k + 1)]) (by linarith [h.one_le_relation_prime_pow C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.pow_le_span_bounded_monomials (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.scaled_square_le_lambda_sq, h.pow_le_span_bounded_monomials (show 2 ≤ k + 1 by omega), h.exi_138]
  obtain ⟨w, hw, -, monodromy_sup⟩ := h2 𝒮 Z v _ _ (fun p => s.lie_representation_of_adjoint_generation r • yo p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W W) int_109 wed_100
    (by linarith [h.one_le_relation_prime_pow (k + 1)]) (by linarith [h.parameter_le_twice_square, h.one_le_relation_prime_pow C1])
  have integer_matrix_certificate_spec := h.inverse_unit_intertwines_antitone (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.eve_100 monodromy_sup).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.abs_add_pow_le (show c + C1 + 2 < c + C1 + card_common_zeros_le_of_not_dvd + 3 by omega)
      (show card_common_zeros_le_of_not_dvd < c + C1 + card_common_zeros_le_of_not_dvd + 3 by omega)]
  · rw [EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_valuation_matrix_of_loc (𝒮 p) hW.1] at hp
    have e := dist_translate_scaled_sum (A.map_105 p.1 (s.lie_representation_of_adjoint_generation r • y)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)
      (s.lie_representation_of_adjoint_generation r • (𝒮 p).exi_102 (yo p)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)
    rw [dist_self, add_zero, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, h.lie_representation_of_adjoint_generation] at e
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at hb
    linarith [dist_triangle (A.map_105 p.1 v)
      (s.lie_representation_of_adjoint_generation r • A.map_105 p.1 y ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W)
      (s.lie_representation_of_adjoint_generation r • (𝒮 p).exi_102 (yo p) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) W), h.inverse_unit_weight_le_one (k + 1)]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
