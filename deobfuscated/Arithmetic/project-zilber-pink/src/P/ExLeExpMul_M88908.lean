module

public import P.SqrtLePrimeMeasureBound_M37473
import P.ExistsModularCoordinates_M92858
import P.HomogeneousSpanBoundOfNullstellensatz_M74619
import P.PrimePowerModulusComparison_M13212

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone ModularMeasure_3

private theorem exponent_eq_successor_exponent_plus_two {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem one_le_ex (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem ex_le_exp_mul (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem coordinate_bound_le_vanishing_bound (s : Sc) (n C₀ k : ℕ) : s.exists_valuation_adapted_coordinates n C₀ ≤ s.hom_100 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem eval_double_index {s : Sc} {n C₀ p : ℕ} (h : FiniteScaleParameters s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.lie_representation_of_adjoint_generation (2 * a)) = s.eval_append_rename_right a * s.lam := by
  have ht : 0 < s.t := by linarith [h.two_le_order]
  rw [(h.one_le_power_representation _).2, Sc.eval_append_rename_right, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.eventually_lambda_pos).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem eventual_tower_estimates : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) → W.M.F), HomogeneousMonomialCircuit T j δ yo →
    EquivariantAnalyticProjection T s j δ (s.hom_100 n C₀ (ex n j)) yo →
    DirectionalOscillationBound T j (10 * δ + 1) (2 * s.hom_100 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [exists_finite_scale_parameters_1 n h₀, eventually_encoding_size_bounds_1 n (by omega : 1 ≤ C₀)]
    with s hN h_loc_15316 p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.log_card_residue_ring_le (ex_le_exp_mul n j)
  have lie_representation_subquotient : ∀ Y : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j)), siegel_uniformization_1 Y → ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n),
      siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (h_loc_15316 _ Y (by rw [one_le_ex n j]; exact coordinate_bound_le_vanishing_bound s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, successor_subspace, -⟩ := exists_independent_subset_rank_bound (ZMod (s.hom_100 n C₀ (ex n j + 1)))
      (Z := fun _ : characteristic_locus => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_loc_3626, h_arg_12467⟩ := exists_independent_subset_rank_bound (ZMod (s.hom_100 n C₀ (ex n j + 1))) successor_subspace.1
    exact dist_nonneg.trans (hS.up E' E (uniformization_of_pair_transform h_loc_3626 successor_subspace h_arg_12467))
  have hm : (2 * s.hom_100 n C₀ (ex n (j + 1) + 1) : ℝ) / s.hom_100 n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.height_lower_bound_matrix_log (Nat.cast_pos.2 (by have := s.two_le_homogeneous_vanishing_bound n C₀ (ex n j); omega))
      (by rw [exponent_eq_successor_exponent_plus_two hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (directional_difference_distance_bound h hj hq hS hP lie_representation_subquotient hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (twisted_conjugacy_weight_pairing h hj hq hS hP lie_representation_subquotient (by rw [one_le_ex n j]; exact h.prime_pow_div_vanishing_bound_le _) hu).trans
    (by linarith)

theorem eventual_tuple_closure_bound (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1)
    [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n →
    ∀ (yo : (characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) → W.M.F)
    (X : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) (X' : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n (j + 1) + 1))),
    HomogeneousMonomialCircuit T j (s.eval_append_rename_right a * s.lam) yo →
    DirectionalOscillationBound T j (s.eval_append_rename_right a * s.lam) (2 * s.hom_100 n C₀ (ex n (j + 1) + 1)) yo →
    siegel_uniformization_1 (exi_114 X X') →
    let v := filtration_level_condition_bounded_filtration_map X' (s.lie_representation_of_adjoint_generation r • yo X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound X')))
    isi_100 (exi_148 v) ≤ s.eval_append_rename_right a * s.lam →
    ∃ yh, AdjointInvariantProjector T j (s.eval_append_rename_right a' * s.lam) yh ∧
      ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound X') → dist v (yh E) ≤ s.eval_append_rename_right a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [exists_finite_scale_parameters_1 n h₀, eventually_encoding_size_bounds_1 n (by omega : 1 ≤ C₀), eventually_weighted_shift_le 10 r (a' + 1),
    eventually_weighted_shift_le 30 (2 * r + 1) r, eventually_weighted_shift_le 5 0 a', eventually_pos_and_antitone, eventually_one_le_scaled_weight (r + (2 * r + 1) + 1)]
    with s hN h_loc_15316 frame_sub_ne_zero h_loc_6294 integral_polynomial_hypothesis_of_aux_conditions anti h1 p W _ T j hj yo X X' hS hP hu v wed_100
  have h := hN p
  have ht : 0 < s.t := by linarith [h.two_le_order]
  have hl : 0 < s.lam := h.eventually_lambda_pos
  have hρ := (h.one_le_power_representation r).2
  have complex_linear_part_basis : s.eval_append_rename_right (r + (2 * r + 1) + 1) ≤ s.eval_append_rename_right (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.lie_representation_of_adjoint_generation r : ℝ) * (s.eval_append_rename_right (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.eval_append_rename_right (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left complex_linear_part_basis (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right frame_sub_ne_zero hl.le]
  have e₂ : √(2 * (3 * (s.lie_representation_of_adjoint_generation r : ℝ) * s.lam * s.t) *
      (5 * ((s.lie_representation_of_adjoint_generation r : ℝ) * (s.eval_append_rename_right (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.eval_append_rename_right (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.eval_append_rename_right (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.eval_append_rename_right r * s.lam ^ 2 := mul_le_mul_of_nonneg_right h_loc_6294 (sq_nonneg _)
      _ = _ := by rw [hr, Sc.eval_append_rename_right, Sc.eval_append_rename_right]; ring
  have e₃ : √(s.lam ^ 2 / s.lie_representation_of_adjoint_generation r) ≤ s.eval_append_rename_right (a' + 1) * s.lam := (hr ▸ eval_double_index h _).le
  have fin : 5 * (s.eval_append_rename_right (a' + 1) * s.lam) ≤ s.eval_append_rename_right a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at integral_polynomial_hypothesis_of_aux_conditions; nlinarith
  obtain ⟨h_loc_6993, h_arg_8250, -⟩ := uniform_pair_iff.1 hu
  obtain ⟨E₀, h_arg_7045, h_arg_4110⟩ := (h_loc_15316 _ X' (coordinate_bound_le_vanishing_bound s n C₀ _) h_arg_8250).2 p
  obtain ⟨yh, hm, hd⟩ := prime_power_modulus_comparison h hj (h.log_card_residue_ring_le (ex_le_exp_mul n j)) (h.prime_pow_div_vanishing_bound_le _) (h.prime_power_le_successor_bound _)
    (h.one_le_power_representation r).1 h1 e₁ e₂ e₃ hS hP hu h_arg_7045 h_arg_4110 wed_100
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem eventual_tuple_closure_condition (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1)
    [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n →
    ∀ (X' : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n (j + 1) + 1))) (V : characteristic_locus → ℤ),
    siegel_uniformization_1 X' → Indep X' V → EncodingSizeBounds s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n C₀ (ex n (j + 1))) →
    ∃ E₀, prime_power_residue_family_condition s E₀ (exists_uniform_adjoint_residual_bound X') ∧ ∀ E, prime_power_residue_family_condition s E V →
      dist (filtration_level_condition_bounded_filtration_map V (s.lie_representation_of_adjoint_generation r • T.q j E₀ ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X' V))) (s.height_one_prime_weight • T.G (j + 1) E) ≤
        s.eval_append_rename_right a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [exists_finite_scale_parameters_1 n h₀, eventually_encoding_size_bounds_1 n (by omega : 1 ≤ C₀), aeval_bind_of_aeval_eq 1 (2 * (a' + 1)),
    eventually_one_le_scaled_weight (a' + 1), eventually_weighted_shift_le 4 0 a'] with s hN h_loc_15316 hl h1 finite_prime_condition_of_max_valuation_diff p W _ T j hj X' V h_arg_8250 hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.hom_100 n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.prime_power_le_successor_bound (ex n (j + 1)), h.prime_pow_le_succ,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have parabolic_lie_automorphism_iff_real : (s.hom_100 n C₀ (ex n (j + 1)) : ℝ) / s.hom_100 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.height_lower_bound_matrix_log (Nat.cast_pos.2 (by have := s.two_le_homogeneous_vanishing_bound n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.scale_power_mul_succ_le] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.hom_100 n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, h_arg_12311, h_arg_18⟩ := (h_loc_15316 _ X' (coordinate_bound_le_vanishing_bound s n C₀ _) h_arg_8250).2 p
  obtain ⟨L₀, h_arg_13921, h_arg_1167⟩ := hV.2 p
  obtain ⟨E₀, h_loc_16118, hd⟩ := exists_auxiliary_scale h (T := T) hj (h.log_vanishing_bound_le_1 _ (ex_le_exp_mul n (j + 1))) (h.prime_pow_div_vanishing_bound_le _)
    (by exact_mod_cast hP) (h.one_le_power_representation _).1 (by rw [(h.one_le_power_representation _).2]; linarith) h_arg_8250 hi hm
    parabolic_lie_automorphism_iff_real h_arg_12311 h_arg_18 h_arg_13921 h_arg_1167
  refine ⟨E₀, h_loc_16118, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at finite_prime_condition_of_max_valuation_diff
  rw [eval_double_index h]
  nlinarith [h.eventually_lambda_pos]

theorem dense_prime_measure_estimate (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (x x' : (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : characteristic_locus → ℤ) (Q : ℤ)
    (E' : characteristic_locus → ZMod ((p.1 : ℕ) ^ n)),
    EquivariantFiltrationAssignment x → EquivariantFiltrationAssignment x' → Le x (witt_lift_matrix_condition W) → Le x' (witt_lift_matrix_condition W) → Loc X → Loc Y →
    EncodingSizeBounds s n C₀ (fun ω => X ω + Q * Y ω) →
    siegel_uniformization_1 E' → Indep E' (fun ω => X ω + Q * Y ω) → thi_100 (fun ω => E' ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) ∧ thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, prime_power_residue_family_condition s E (fun ω => X ω + Q * Y ω) →
        dist (filtration_level_condition_bounded_filtration_map (fun ω => X ω + Q * Y ω) (x (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.inu_100 c := by
  filter_upwards [exists_finite_scale_parameters_1 n h₀, eventually_scale_pow_mul_le (c + 1), eventually_scaled_shift_le 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ h_loc_15316 h_loc_3626 hi h_loc_16975
  have h := hN p
  obtain ⟨L₀, h_arg_13921, h_arg_1167⟩ := h_loc_15316.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := homogeneous_span_bound_of_nullstellensatz h hx hx' le h_arg_13921 h_arg_1167 h_loc_3626 hi h_loc_16975
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (integral_lift_nonneg s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.two_le_order, h.scale_product_le_lambda] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end Ari_102.PrimeLocalAnalysis
