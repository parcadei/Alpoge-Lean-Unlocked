module

public import P.ResidueDerivationData_M13863
public import P.ExLeExpMul_M88908

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

theorem siegel_estimate_mono {s : Sc} {𝒮 : Inv_100 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : siegel_family_estimate d 𝒮 x z ε D) (hε : ε ≤ ε') (hD : D ≤ D') : siegel_family_estimate d 𝒮 x z ε' D' := fun L hL => by
  obtain ⟨y, hy, hl⟩ := h L hL
  exact ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem scale_index_log_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ nat_floor_exp_half z ∧ z / 2 - 1 ≤ Real.log (nat_floor_exp_half z) ∧ Real.log (nat_floor_exp_half z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ nat_floor_exp_half z :=
    by exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < nat_floor_exp_half z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem eventually_siegel_family_estimate : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) x (y : A.M.F) (L : characteristic_locus → ℤ)
    (z ς e ε D : ℝ), (∀ p, Eqv (x p) ∧ Le (x p) (witt_lift_matrix_condition (𝒮 p).W)) → s.FinitePlacePairing n C₀ ≤ z →
    locus_weight_bound s.J z L → IsRat d y (s.t + 1) D → CompatibleReductionLift 𝒮 ς e y x L → ς ≤ ε → e + s.inu_100 1 ≤ ε →
    siegel_family_estimate d 𝒮 x z ε D := by
  filter_upwards [locus_weight_bound.lie_representation_subquotient n (C₀ := C₀) (by omega), exists_uniform_siegel_bound_1 (A := A) (n := n) h₀ 1]
    with s lie_representation_subquotient mab_100 𝒮 x y L z ς e ε D hx hz hL hy lift h_arg_11528 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (mab_100 𝒮 ς e _ x _ L' hx (lie_representation_subquotient z L' hz hL') hg
    (lift.g (fun p => (hx p).1) hL.exists_column_choice_for_det_product g)).mono h_arg_11528 he⟩

theorem exists_eventual_arithmetic_bound (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ)
    (α z ς e ε D : ℝ) (L : characteristic_locus → ℤ) (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n →
    α ∈ Set.Icc (0 : ℝ) 1 → s.FinitePlacePairing n C₀ ≤ z → locus_weight_bound s.J z L → IsRat d w (s.lam ^ C₁) D →
    D ≤ 2 * s.J ^ 2 → (hol_101 ς fun p => dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (u p)) ≤ e) →
    (∀ p E, prime_power_residue_family_condition s E L → dist (filtration_level_condition_bounded_filtration_map L (u p)) ((𝒮 p).T.EquivariantPeriodMap j α E) ≤ s.inu_100 1) →
    ς + s.inu_100 1 ≤ ε → e + 4 * s.inu_100 1 ≤ ε → ε ≤ 1 / 2 →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hC'⟩ := exists_eventual_scale_bound (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', exists_integrable_prime_family (n := n) hA h₀ 1, eventually_siegel_family_estimate (n := n) hA h₀,
    locus_weight_bound.lie_representation_subquotient n (C₀ := C₀) (by omega), eventually_pos_and_antitone, eventually_le_scale_parameter 1, eventually_number_field_approximation, eval_threshold_atom (n + 1)]
    with s proj clip move lie_representation_subquotient ⟨_, _, tpos, anti⟩ hl exists_group_factorization ht 𝒮 j α z ς e ε D L w u hj hα hz hL hw hD
      mab_100 hpr h_arg_11528 he hε
  obtain ⟨w', hw', -, red⟩ := proj 𝒮 L w _ D u hL.exists_column_choice_for_det_product hw (pow_le_pow_right₀ hl C₁.le_succ) hD
  have small : s.inu_100 (C₁ + 1) ≤ s.inu_100 1 := anti (by omega)
  have lift : CompatibleReductionLift 𝒮 (ς + s.inu_100 (C₁ + 1)) (e + s.inu_100 (C₁ + 1) + s.inu_100 1) w'
      (fun p => (𝒮 p).T.EquivariantPeriodMap j α) L := hol_101.mono (mab_100.eve_100 red) le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have h₃ := hpr p E hE
    rw [← (𝒮 p).dist_embedding_eq] at h₃
    linarith [dist_triangle (A.map_105 p.1 w') ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map L (u p)))
      ((𝒮 p).exi_102 ((𝒮 p).T.EquivariantPeriodMap j α E))]
  have one : √(n * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ≤ 1 := by
    have hu : s.t⁻¹ * s.t = 1 := inv_mul_cancel₀ (by linarith)
    have : (n : ℝ) * s.t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
    exact Real.sqrt_le_one.2 ((mul_le_mul_of_nonneg_left exists_group_factorization.abs_entry_list_prod_le n.cast_nonneg).trans this)
  obtain ⟨y, hy, uniform_points_of_field_descent⟩ := clip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.interpolation_sq_bound j hj α hα E hE).1,
    (period_map_norm_le _ hj hα (by linarith [exists_group_factorization.half_le_step, exists_group_factorization.pos]) hE).trans one,
    ((equivariant_period_map_filtration _ hj hα).preserved_under_nonneg_shift E hE).mul_volume_ball_le_lintegral_of_circle_average⟩) (lie_representation_subquotient z L hz hL) (by linarith) (by linarith [tpos 1]) hw' lift
  exact move 𝒮 _ y L z _ _ ε _ (fun p => ⟨(equivariant_period_map_filtration _ hj hα).eqv, period_map_le _ hj hα⟩) hz hL hy uniform_points_of_field_descent
    (by linarith) (by linarith)

set_option maxHeartbeats 400000 in
theorem exists_auxiliary_constant (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j k : ℕ),
    j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.FinitePlacePairing n C₀ ≤ z →
    z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) (z / 2 + s.FinitePlacePairing n C₀) ε₁ D₁ →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (nat_floor_exp_half z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j (α - 1 / k)) z
      (ε₁ + ε₂ + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k + s.eval_append_rename_right (κ + 5))
      (D₁ + D₂ + s.finsum_over_fiber_eq_base_add_ite * Real.log (nat_floor_exp_half z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Filter.Eventually.of_forall fun s 𝒮 j k hj => absurd hj j.not_lt_zero⟩
  obtain ⟨C₂, fibre⟩ := exists_eventual_measure_bound hA h₀ C₁ κ
  obtain ⟨C₃, exists_entire_extension_of_bounded⟩ := exists_eventual_arithmetic_bound (n := n) hA h₀ 4
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [fibre, exists_entire_extension_of_bounded, shifted_exponentials_ne n (C₀ := C₀) (by omega), dense_prime_measure_estimate n h₀ 1,
    locus_weight_bound.lie_representation_subquotient n (C₀ := C₀) (by omega), scale_separation_estimates hn κ, eventually_number_field_approximation, eventually_half_inv_le_sqrt_and_sqrt_le_inv, eventually_scaled_lower_bound, eventually_pos_and_antitone,
    eventually_scale_multiple_le 16 (κ + 5), eval_threshold_atom 4, aeval_bind_of_aeval_eq 2 κ, eventually_le_scale_parameter 2, eventually_mul_pow_le_scale (2 * C₁) 1, eventually_mul_pow_le_scale 2 C₂, eventually_le_scale 4,
    eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega)]
    with s fibre exists_entire_extension_of_bounded vars loc lie_representation_subquotient ⟨b₁, _, _⟩ exists_group_factorization hlo_119 sl ⟨_, _, h_arg_12502, _⟩ h_arg_6287 ht hlt hl hJC hJ2
      blo_104 h_le_8653 𝒮 j k hj hk prime_condition_of_integral_matrix α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h_arg_6225 h_arg_8639 hε h_le_6526 h_loc_679
  have h_loc_8439 : 0 ≤ z := by linarith [h_le_8653.1]
  obtain ⟨h_loc_3705, -, h_le_947⟩ := scale_index_log_bounds h_loc_8439
  have h_loc_2990 : 0 ≤ Real.log (nat_floor_exp_half z) := Real.log_nonneg (by exact_mod_cast h_loc_3705)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
  have hk₁ : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hα₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk₁.1]⟩
  obtain ⟨l', hl'⟩ := exists_factorial_index_outside (2 * ⌊Real.exp (z - Real.log (nat_floor_exp_half z))⌋₊ + 1)
    {prime_measure_parameter (z / 2 + s.FinitePlacePairing n C₀) 0}
  have V := vars z 0 l' hz fun e => hl' (Finset.mem_singleton.2 e.symm)
  dsimp only at V
  obtain ⟨hL, shift, hat⟩ := V
  have product_mem_shifted_level := exp_satisfies_measure_bound (J := s.J) (z := z / 2 + s.FinitePlacePairing n C₀) (by linarith) (by linarith) 0
  have sY := exp_satisfies_measure_bound (J := s.J) (z := z - Real.log (nat_floor_exp_half z)) (by linarith) (by linarith) l'
  obtain ⟨y₁, r₁, l₁⟩ := h_arg_6225 _ product_mem_shifted_level
  obtain ⟨y₂, r₂, l₂⟩ := h_arg_8639 _ sY
  generalize sized_of_auxiliary_bounds (z / 2 + s.FinitePlacePairing n C₀) 0 = X at *
  generalize sized_of_auxiliary_bounds (z - Real.log (nat_floor_exp_half z)) l' = Y at *
  choose g hg using fun v : Fin k => shift (prime_ideal_extension_step k v) (by
    rw [prime_ideal_extension_step, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg v.1.cast_nonneg]
    exact (show ((v : ℕ) : ℝ) ≤ k by exact_mod_cast v.2.le).trans (prime_condition_of_integral_matrix.trans hlt))
  choose E' h_loc_3626 h_arg_12467 h_loc_16975 using hat
  choose E₁ E₂ u₁₂ mab_100 proj using fun p : TupleClosureAxioms C₀ s.J => loc p (𝒮 p).W ((𝒮 p).T.EquivariantPeriodMap j (α - 1 / k))
    ((𝒮 p).T.EquivariantPeriodMap j (1 / k)) _ _ _ (E' p) (equivariant_period_map_filtration _ hj hα₁) (equivariant_period_map_filtration _ hj hk₁) (period_map_le _ hj hα₁)
    (period_map_le _ hj hk₁) product_mem_shifted_level.exists_column_choice_for_det_product sY.exists_column_choice_for_det_product (lie_representation_subquotient z _ (by linarith) hL) (h_loc_3626 p) (h_arg_12467 p) (h_loc_16975 p)
  let U : ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂ := ⟨X, Y, product_mem_shifted_level.exists_column_choice_for_det_product, sY.exists_column_choice_for_det_product, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    u₁₂, fun p v => filtration_exceptional_set_bound (by linarith) (u₁₂ p) (mab_100 p) (hg v)⟩
  obtain ⟨w, hw, red⟩ := fibre 𝒮 j k (nat_floor_exp_half z) α ε₁ ε₂ D₁ D₂ U hj hk prime_condition_of_integral_matrix h_loc_3705 (by linarith) hα hα'
    hε h_le_6526 h_loc_679
  have hε₀ : ε₁ + ε₂ ≤ 1 / 80 := by
    by_contra h
    nlinarith [hε.trans b₁]
  have hN : 0 ≤ 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k := by have := exists_group_factorization.pos; positivity
  have integral_base_of_positive_level : s.t⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hN' : 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [exists_group_factorization.small, exists_group_factorization.pos, hlo_119.2, Real.sqrt_nonneg (det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy)]
  have torsion_points_modular_matrix_property : s.eval_append_rename_right (κ + 5) ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans integral_base_of_positive_level
  have hD : D₁ + D₂ + s.finsum_over_fiber_eq_base_add_ite * Real.log (nat_floor_exp_half z) + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by
    have h₁ := mul_le_mul (show s.finsum_over_fiber_eq_base_add_ite ≤ s.lam from sl.2) (show Real.log (nat_floor_exp_half z) ≤ C₁ * s.J by
      linarith) h_loc_2990 (by linarith)
    rw [pow_one] at hJC
    nlinarith
  change hol_101 _ (fun p => dist (A.map_105 p.1 w) ((𝒮 p).exi_102 ((𝒮 p).T.EquivariantPeriodMap j (α - 1 / k)
    (homogeneous_gluing_base_change (E₁ p) (E₂ p) (nat_floor_exp_half z)) ⊞₂ (𝒮 p).T.EquivariantPeriodMap j (1 / k) (E₂ p))) ≤ _) at red
  have h_loc_14065 := exists_entire_extension_of_bounded 𝒮 j (α - 1 / k) z (ε₁ + ε₂ + 3 * s.inu_100 1)
    (ε₁ + ε₂ + 12 * s.inu_100 1 + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k)
    (ε₁ + ε₂ + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k + s.eval_append_rename_right (κ + 5)) _ _ w _ hj hα₁ (by linarith) hL hw hD red
    proj (by linarith only [h_arg_6287, h_arg_12502 1, hN]) (by linarith only [h_arg_6287, hN])
    (by linarith only [hε₀, hN', torsion_points_modular_matrix_property])
  exact siegel_estimate_mono h_loc_14065 le_rfl (by linarith [add_powers_le_large_power hl C₂ C₃])

end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
