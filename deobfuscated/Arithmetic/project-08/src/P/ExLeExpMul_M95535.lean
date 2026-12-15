module
public import P.SqrtLePrimeMeasureBound_M37473
import P.ExistsModularCoordinates_M92858
import P.HomogeneousSpanBoundOfNullstellensatz_M74619
import P.PrimePowerModulusComparison_M13212
public import P.EvalAppendRenameRight_M50171
public import P.ResidualAdditivityException_M49742
public import P.ExistsModularCoordinates_M65723
public import P.PrimeMeasureScaleBound_M29148
public import P.ExLeExpMul_M88908

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone ModularMeasure_3
private theorem exponent_eq_successor_exponent_plus_two {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem one_le_ex (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem ex_le_exp_mul (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem coordinate_bound_le_vanishing_bound (s : Sc) (n C₀ k : ℕ) : s.exists_valuation_adapted_coordinates n C₀ ≤ s.hom_100 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem eval_double_index {s : Sc} {n C₀ p : ℕ} (h : w_arith.Pri_100.FiniteScaleParameters s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / (w_arith.Pri_100.lie_representation_of_adjoint_generation s) (2 * a)) = (w_arith.Pri_100.eval_append_rename_right s) a * s.lam := by
  have ht : 0 < (w_arith.Pri_100.hom_200 s) := by linarith [h.two_le_order]
  have := h.eventually_lambda_pos
  rw [(h.one_le_power_representation _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold w_arith.Pri_100.eval_append_rename_right; positivity), w_arith.Pri_100.eval_append_rename_right, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w_arith.Pri_100.eventual_tower_estimates
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s))
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) → W.M.F), HomogeneousMonomialCircuit T j δ yo →
    EquivariantAnalyticProjection T s j δ (s.hom_100 n C₀ (ex n j)) yo → DirectionalOscillationBound T j (10 * δ + 1) (2 * s.hom_100 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [w_arith.Pri_100.exists_finite_scale_parameters_1 n h₀,
    w_arith.Pri_100.eventually_encoding_size_bounds_1 n (by omega : 1 ≤ C₀)] with s num lie_representation_subquotient p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.log_card_residue_ring_le (ex_le_exp_mul n j)
  have exists_invariant_lift_mod_submodule := fun (Y : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j))) hY =>
    (lie_representation_subquotient _ Y (by rw [one_le_ex n j]; exact coordinate_bound_le_vanishing_bound s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, successor_subspace, -⟩ := exists_independent_subset_rank_bound (ZMod (s.hom_100 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_loc_3626, h_arg_12467⟩ := exists_independent_subset_rank_bound (ZMod (s.hom_100 n C₀ (ex n j + 1))) successor_subspace.1
    exact dist_nonneg.trans (hS.up E' E (uniformization_of_pair_transform h_loc_3626 successor_subspace h_arg_12467))
  refine ⟨fun X V hX hi hV => (w_arith.Pri_100.directional_difference_distance_bound h hj hq hS hP exists_invariant_lift_mod_submodule ?_ hX hi hV).trans (by linarith),
    fun X E hu => (w_arith.Pri_100.twisted_conjugacy_weight_pairing h hj hq hS hP exists_invariant_lift_mod_submodule ?_ hu).trans (by linarith)⟩
  · exact h.height_lower_bound_matrix_log (by exact_mod_cast NeZero.pos _) (by rw [exponent_eq_successor_exponent_plus_two hj]; exact h.ratio _)
  · rw [one_le_ex n j]
    exact_mod_cast h.prime_pow_div_vanishing_bound_le _
theorem _root_.w_arith.Pri_100.eventual_tuple_closure_bound (a' : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_ne_zero_218 : 6 * a' + 9 ≤ w_arith.Pri_100.Ari_100.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) (j : ℕ), j < n → ∀ (yo : (characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) → W.M.F)
    (X : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) (X' : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n (j + 1) + 1))),
    HomogeneousMonomialCircuit T j ((w_arith.Pri_100.eval_append_rename_right s) a * s.lam) yo → DirectionalOscillationBound T j ((w_arith.Pri_100.eval_append_rename_right s) a * s.lam) (2 * s.hom_100 n C₀ (ex n (j + 1) + 1)) yo →
    siegel_uniformization_1 (exi_114 X X') →
    let v := filtration_level_condition_bounded_filtration_map X' ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')))
    isi_100 (exi_148 v) ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam →
    ∃ yh, AdjointInvariantProjector T j ((w_arith.Pri_100.eval_append_rename_right s) a' * s.lam) yh ∧ ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound X') → dist v (yh E) ≤ (w_arith.Pri_100.eval_append_rename_right s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [w_arith.Pri_100.exists_finite_scale_parameters_1 n h₀,
    w_arith.Pri_100.eventually_encoding_size_bounds_1 n (by omega : 1 ≤ C₀),
    w_arith.Pri_100.eventually_one_le_scaled_weight (r + (2 * r + 1) + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.eventually_weighted_shift_le 10 r (a' + 1) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_weighted_shift_le 30 (2 * r + 1) r (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_weighted_shift_le 5 0 a' (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s num lie_representation_subquotient one ⟨pos, anti, _⟩ lin exists_hermitian_quadratic_potential last p W _ T j hj yo X X' hS hP hu v wed_100
  clear h_ne_zero_218
  have h := num p
  have hl := h.eventually_lambda_pos
  have ht : 0 < (w_arith.Pri_100.hom_200 s) := by linarith [h.two_le_order]
  obtain ⟨E₀, h_arg_7045, h_arg_4110⟩ := (lie_representation_subquotient _ X' (coordinate_bound_le_vanishing_bound s n C₀ _) (uniform_pair_iff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.one_le_power_representation r
  have e₁ : 10 * ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r * ((w_arith.Pri_100.eval_append_rename_right s) (r + (2 * r + 1) + 1) * s.lam)) ≤ (w_arith.Pri_100.eval_append_rename_right s) (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * (w_arith.Pri_100.hom_200 s) ^ r * (w_arith.Pri_100.eval_append_rename_right s) (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * (w_arith.Pri_100.hom_200 s) ^ r * (w_arith.Pri_100.eval_append_rename_right s) (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * (w_arith.Pri_100.lie_representation_of_adjoint_generation s) r * s.lam * (w_arith.Pri_100.hom_200 s)) * (5 * ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r * ((w_arith.Pri_100.eval_append_rename_right s) (r + (2 * r + 1) + 1) * s.lam)))) ≤
      (w_arith.Pri_100.eval_append_rename_right s) (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * (w_arith.Pri_100.hom_200 s) ^ (2 * r + 1) * (w_arith.Pri_100.eval_append_rename_right s) (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ (w_arith.Pri_100.eval_append_rename_right s) r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, w_arith.Pri_100.eval_append_rename_right, w_arith.Pri_100.eval_append_rename_right]; ring
  obtain ⟨yh, hM, hd⟩ := w_arith.Pri_100.prime_modulus_measure_bound h hj (h.log_card_residue_ring_le (ex_le_exp_mul n j)) (h.prime_pow_div_vanishing_bound_le _) (h.prime_power_le_successor_bound _) ρ₁ one e₁ e₂
    (eval_double_index h (a' + 1)).le hS hP hu h_arg_7045 h_arg_4110 wed_100
  have fin : 5 * ((w_arith.Pri_100.eval_append_rename_right s) (a' + 1) * s.lam) ≤ (w_arith.Pri_100.eval_append_rename_right s) a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem _root_.w_arith.Pri_100.eventual_tuple_closure_condition (a' : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_ne_zero_218 : 2 * a' + 3 ≤ w_arith.Pri_100.Ari_100.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) (j : ℕ), j < n → ∀ (X' : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n (j + 1) + 1))) (V : characteristic_locus → ℤ),
    siegel_uniformization_1 X' → Indep X' V → EncodingSizeBounds s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n C₀ (ex n (j + 1))) →
    ∃ E₀, prime_power_residue_family_condition s E₀ (exists_uniform_adjoint_residual_bound X') ∧ ∀ E, prime_power_residue_family_condition s E V →
      dist (filtration_level_condition_bounded_filtration_map V ((w_arith.Pri_100.lie_representation_of_adjoint_generation s) r • T.q j E₀ ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X' V))) (s.height_one_prime_weight • T.G (j + 1) E) ≤ (w_arith.Pri_100.eval_append_rename_right s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.exists_finite_scale_parameters_1 n h₀,
    w_arith.Pri_100.eventually_encoding_size_bounds_1 n (by omega : 1 ≤ C₀),
    w_arith.Pri_100.eventually_one_le_scaled_weight (a' + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_weighted_shift_le 4 0 a' (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.aeval_bind_of_aeval_eq 1 (2 * (a' + 1)) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s num lie_representation_subquotient one last hρ p W _ T j hj X' V hX hi hV hm
  clear h_ne_zero_218
  have h := num p
  obtain ⟨X₀, h_arg_12311, h_arg_18⟩ := (lie_representation_subquotient _ X' (coordinate_bound_le_vanishing_bound s n C₀ _) hX).2 p
  obtain ⟨L₀, h_arg_13921, h_arg_1167⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.one_le_power_representation (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.hom_100 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.prime_power_le_successor_bound (ex n (j + 1)), h.prime_pow_le_succ] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.hom_100 n C₀ (ex n (j + 1) + 1))
  have parabolic_lie_automorphism_iff_real : (s.hom_100 n C₀ (ex n (j + 1)) : ℝ) / s.hom_100 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.height_lower_bound_matrix_log (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.scale_power_mul_succ_le]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.hom_100 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, h_loc_16118, hd⟩ := w_arith.Pri_100.prime_power_tower_measure_bound h (T := T) hj (h.log_vanishing_bound_le_1 _ (ex_le_exp_mul n (j + 1))) (h.prime_pow_div_vanishing_bound_le _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm parabolic_lie_automorphism_iff_real h_arg_12311 h_arg_18 h_arg_13921 h_arg_1167
  refine ⟨E₀, h_loc_16118, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.eventually_lambda_pos.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [eval_double_index h]
  linarith
theorem _root_.w_arith.Pri_100.dense_prime_measure_estimate (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_loc_7519 : 4 * c + 5 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (x x' : (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : characteristic_locus → ℤ) (Q : ℤ) (E' : characteristic_locus → ZMod ((p.1 : ℕ) ^ n)),
    EquivariantFiltrationAssignment x → EquivariantFiltrationAssignment x' → Le x (witt_lift_matrix_condition W) → Le x' (witt_lift_matrix_condition W) → Loc X → Loc Y → EncodingSizeBounds s n C₀ (fun ω => X ω + Q * Y ω) →
    siegel_uniformization_1 E' → Indep E' (fun ω => X ω + Q * Y ω) → thi_100 (fun ω => E' ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) ∧ thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, prime_power_residue_family_condition s E (fun ω => X ω + Q * Y ω) →
        dist (filtration_level_condition_bounded_filtration_map (fun ω => X ω + Q * Y ω) (x (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.inu_100 c := by
  filter_upwards [w_arith.Pri_100.exists_finite_scale_parameters_1 n h₀,
    w_arith.Pri_100.eventually_scale_pow_mul_le (c + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scaled_shift_le 8 0 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ lie_representation_subquotient h_loc_3626 hi h_loc_16975
  clear h_loc_7519
  obtain ⟨L₀, h_arg_13921, h_arg_1167⟩ := lie_representation_subquotient.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := w_arith.Pri_100.siegel_frame_comparison (num p) hx hx' le h_arg_13921 h_arg_1167 h_loc_3626 hi h_loc_16975
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (integral_lift_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end Ari_102.PrimeLocalAnalysis
