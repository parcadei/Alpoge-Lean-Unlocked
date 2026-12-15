module
public import P.FiniteScaleParameters_M19417
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : FiniteScaleParameters s n C₀ p)

omit [NeZero p] in
theorem equivariant_order_comparison {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (characteristic_locus → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : characteristic_locus → Γ} {Q : characteristic_locus → Δ} (hu : siegel_uniformization_1 (exi_114 E Q)) (hL : siegel_uniformization_1 L)
    (hi : Indep (exi_114 E Q) L) :
    filtration_level_condition_bounded_filtration_map L (y (fun ω => E ω - L ω) ⊞₂ l • witt_lift_matrix_condition W (exi_114 E Q)) = bounded_multiplier_of_cell_bounds W l y L := by
  obtain ⟨successor_subspace, generated_coordinate_element, h_arg_1672⟩ := uniform_pair_iff.1 hu
  obtain ⟨uD, h_arg_12412⟩ := uniform_independent_sub_observable successor_subspace (hi.mono (observable_relation_prime_power_zero_one E Q) (random_variable_relation_refl L)) (random_variable_relation_refl L)
  have polynomial_size_bound_of_real_parameter : Indep Q (exi_114 L E) := (hi.symm.indep_pair_reassoc h_arg_1672).1.symm
  have specialize_bivariate_coeffs_2 : observable_relation (fun ω => E ω - L ω) (exi_114 L E) := by analytic_polynomial_condition_holds_2
  have h_loc_20795 : mem_polar_cone_1 (l • witt_lift_matrix_condition W Q) := (mem_polar_cone_of_local generated_coordinate_element.1).smul l
  have jet_eval : bou_100 Q (l • witt_lift_matrix_condition W Q) := bounded_and_zero_smul (bounded_parameter_set_of_loc generated_coordinate_element.1) l
  have exists_map_of_commuting_action : bou_100 (exi_114 L E) (y fun ω => E ω - L ω) := (hy.exists_base_coordinates_of_galois_stable_line uD).mono specialize_bivariate_coeffs_2
  have even_coordinate_form : bou_100 (exi_114 L E) (l • witt_lift_matrix_condition W E) := bounded_and_zero_smul ((bounded_parameter_set_of_loc successor_subspace.1).mono (coordinate_pair_relation L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(independent_sum_and_orthogonality h_arg_1672).1, smul_metric_cone_box, binary_sum_comm (l • witt_lift_matrix_condition W E), ← independent_parameter_bound polynomial_size_bound_of_real_parameter h_loc_20795 jet_eval exists_map_of_commuting_action even_coordinate_form,
    filtration_add_independent polynomial_size_bound_of_real_parameter (observable_relation_prime_power_zero_one L E) h_loc_20795 jet_eval (exists_uniform_witt_bound_1 exists_map_of_commuting_action even_coordinate_form), equivariant_transport_eq hy l (uniformization_of_pair_transform hL uD h_arg_12412.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem residual_additivity_exception {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : characteristic_locus → ZMod q}
    {E : characteristic_locus → ZMod m} {Q : characteristic_locus → Fin (q / m)} (hX : Loc X) (hu : Loc (exi_114 E Q))
    (hpr : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W (exi_114 E Q)) ≤ 2 * exists_integral_lift_of_integer s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : characteristic_locus → ZMod q := fun ω => (f (exi_114 E Q ω) : ZMod q)
  have sta_101 : witt_lift_matrix_condition W (exi_114 E Q) = witt_lift_matrix_condition W Z := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (exi_114 E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : characteristic_locus → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [sta_101]
  refine rare_error_frame_bound (by linarith [h.scale_power_mul_succ_le]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((event_functional_mono fun ω eva_108 heq => eva_108 ?_).trans hpr)
  rw [← integer_lift_mod X ω, heq]; simp [Z, f, exists_uniform_adjoint_residual_bound]

theorem exists_auxiliary_scale {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (h_loc_3991 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (h_loc_17569 : ρ ≤ s.lam)
    {X' : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (parabolic_lie_automorphism_iff_real : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : characteristic_locus → ZMod (p ^ n)}
    (h_arg_12311 : siegel_uniformization_1 X₀)
    (h_arg_18 : thi_100 (fun ω => X₀ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') ω) ≤ 2 * s.J⁻¹ ^ 5) (h_arg_13921 : siegel_uniformization_1 L₀)
    (h_arg_1167 : thi_100 (fun ω => L₀ ω ≠ derivation_residue_set _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, prime_power_residue_family_condition s E₀ (exists_uniform_adjoint_residual_bound X') ∧ ∀ E, prime_power_residue_family_condition s E V →
      dist (filtration_level_condition_bounded_filtration_map V (ρ • T.q j E₀ ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X' V))) (s.height_one_prime_weight • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨h_loc_7414, h_arg_298⟩ := uniform_indep_shift_of_observable hX hi (random_variable_relation_refl V)
  have definable_iterate_growth_bounds : observable_relation (derivation_residue_set (p ^ n) V) V := by analytic_polynomial_condition_holds_2
  obtain ⟨L, h_loc_24651, h_arg_5627, local_property_of_uniform_presentations⟩ := exists_independent_uniform_coupling h_arg_298.symm definable_iterate_growth_bounds h_arg_13921
  obtain ⟨E, Q, h_arg_11712, h_arg_1672, pS⟩ := exists_uniform_indep_residue_pair hle h_loc_7414 h_arg_5627.symm
  have h_loc_12007 : Indep (exi_114 E Q) V := h_arg_1672.mono (random_variable_relation_refl _) (coordinate_pair_relation L V)
  have successor_subspace := (uniform_pair_iff.1 h_arg_11712).1
  obtain ⟨h_arg_7045, -⟩ := uniform_independent_sub_observable successor_subspace (h_loc_12007.mono (observable_relation_prime_power_zero_one E Q) (random_variable_relation_refl V)) definable_iterate_growth_bounds
  obtain ⟨uD, -⟩ := uniform_independent_sub_observable successor_subspace (h_arg_1672.mono (observable_relation_prime_power_zero_one E Q) (observable_relation_prime_power_zero_one L V)) (random_variable_relation_refl L)
  obtain ⟨p₄, h4⟩ := h.equivariant_prime_family_bound 3; obtain ⟨p₅, h5⟩ := h.equivariant_prime_family_bound 4
  have blo_104 := h.two_le_index; have hl := h.log_card_prime_power_le
  have h_loc_6557 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X' V) ω ≠ exists_uniform_adjoint_residual_bound E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact h_loc_3991)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - derivation_residue_set (p ^ n) V ω, ⟨h_arg_7045, (measure_le_add_of_cover h_loc_6557 ((measure_lift_add_error_le hX hi hm).trans parabolic_lie_automorphism_iff_real)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun h_loc_18442 h_loc_13119 => ?_⟩
  · have e : exists_uniform_adjoint_residual_bound E ω = exists_uniform_adjoint_residual_bound X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((exists_uniform_adjoint_residual_bound X' ω : ℤ) : ZMod (p ^ n))
    rw [← integer_lift_mod E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := frame_smul_equiv (T.transfer_eq j hj).eqv ρ
  have h_loc_5278 : bou_100 (exi_114 E Q) (s.height_one_prime_weight • witt_lift_matrix_condition W (exi_114 E Q)) := bounded_and_zero_smul (bounded_parameter_set_of_loc h_arg_11712.1) _
  have specialize_bivariate_coeffs_2 : observable_relation (fun ω => E ω - L ω) (exi_114 (exi_114 E Q) L) := by analytic_polynomial_condition_holds_2
  have f₀ : observable_relation (fun ω => E ω - derivation_residue_set (p ^ n) V ω) (exi_114 (exi_114 E Q) (derivation_residue_set (p ^ n) V)) := by analytic_polynomial_condition_holds_2
  have transform_polynomial_pair := exists_uniform_witt_bound_1 (bounded_smul_of_uniform (T.transfer_eq j hj).eqv uD specialize_bivariate_coeffs_2 ρ) (h_loc_5278.mono (observable_relation_prime_power_zero_one _ L))
  have h_loc_774 := exists_uniform_witt_bound_1 (bounded_smul_of_uniform (T.transfer_eq j hj).eqv h_arg_7045 f₀ ρ)
    (h_loc_5278.mono (observable_relation_prime_power_zero_one _ (derivation_residue_set (p ^ n) V)))
  have h_loc_1215 : observable_relation (derivation_residue_set (p ^ n) V) (exi_114 L V) := by analytic_polynomial_condition_holds_2
  have d₂ : dist (filtration_level_condition_bounded_filtration_map V (ρ • T.q j (fun ω => E ω - derivation_residue_set (p ^ n) V ω) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (exi_114 E Q)))
      (bounded_multiplier_of_cell_bounds W s.height_one_prime_weight (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * exists_integral_lift_of_integer s) := by
    rw [← equivariant_order_comparison hy s.height_one_prime_weight h_arg_11712 h_loc_24651 (h_arg_1672.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one L V)), filtration_map_eq_of_common_extension h_loc_12007 definable_iterate_growth_bounds h_loc_774,
      ← filtration_map_eq_of_common_extension h_arg_1672 h_loc_1215 h_loc_774, ← filtration_map_eq_of_common_extension h_arg_1672 (observable_relation_prime_power_zero_one L V) transform_polynomial_pair]
    refine (dist_filtration_map_le_1 _ _ _).trans ((uniform_pair_bounded_comparison _ _ _).trans_eq (MetricCone.dist_smul_smul _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (mab_100 blo_104 hl (T.transfer_eq j hj).eqv (valuation_le_iff_inv_mul_mem_comap.1 (T.conjugate_diagonal_quadratic_le j hj)) h_arg_7045 uD ?_) ρ.2))
    exact (event_functional_mono fun ω hA hB => hA (by rw [hB])).trans (local_property_of_uniform_presentations.trans (by linarith))
  have d₃ : dist (bounded_multiplier_of_cell_bounds W s.height_one_prime_weight (fun E' => ρ • T.q j E') L) (s.height_one_prime_weight • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.scaled_mem_polar_cone j hj ρ hρ L h_loc_24651).2)
  have h_loc_18670 : thi_100 (fun ω => L ω ≠ h_loc_18442 ω) ≤ s.J⁻¹ ^ 3 := (measure_le_add_of_cover local_property_of_uniform_presentations h_loc_13119.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have h_le_4040 := (MetricCone.dist_smul_smul s.height_one_prime_weight (T.G (j + 1) L) (T.G (j + 1) h_loc_18442)).trans_le
    (mul_le_mul_of_nonneg_left
      (mab_100 blo_104 hl (T.equivariant_filtration_of_le (j + 1) hj).eqv (residue_bound_of_divisibility (T.g_mono_of_inseparable_residue_comparison (j + 1) hj)) h_loc_24651 h_loc_13119.1 h_loc_18670) s.height_one_prime_weight.2)
  have h_loc_18788 := residual_additivity_exception (W := W) h hq h_loc_7414.1 h_arg_11712.1 (h_loc_6557.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.scale_product_le_lambda, h.two_le_order]
  have h_ne_zero_180 : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.two_le_order; unfold Sc.t at ht
  have he : s.weight_pairing_of_twisted_conjugacy ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ≤ 2 * s.lam := by
    rw [nonnegative_scale_3, Real.coe_toNNReal', Ari_102.PrimeLocalAnalysis.specialize_at_vanishing_parameter]; exact max_le (by nlinarith) (by linarith)
  have k₀ := integral_lift_nonneg s
  have B : s.lam * exists_integral_lift_of_integer s ≤ 32⁻¹ := by nlinarith [h.lift_le_mul_sq, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * exists_integral_lift_of_integer s ≤ s.lam * (2 * s.lam) * exists_integral_lift_of_integer s :=
    mul_le_mul_of_nonneg_right (mul_le_mul h_loc_17569 hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_filtration_map_le_1 V _ _).trans ((dist_add_right_le _ _ _).trans_eq
      (MetricCone.dist_smul_smul _ _ _))) d₂) d₃)) h_le_4040)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left h_loc_18788 (by linarith : (0 : ℝ) ≤ s.lam)
  rw [h_ne_zero_180, NNReal.coe_one]
  linarith [h.lift_le_mul_sq]

theorem homogeneous_span_bound_of_nullstellensatz {x x' : (characteristic_locus → ZMod (p ^ n)) → W.M.F} {X Y : characteristic_locus → ℤ} {Q : ℤ} {E' L₀ : characteristic_locus → ZMod (p ^ n)}
    (hx : EquivariantFiltrationAssignment x) (hx' : EquivariantFiltrationAssignment x') (le : Le x (witt_lift_matrix_condition W)) (h_arg_13921 : siegel_uniformization_1 L₀)
    (h_arg_1167 : thi_100 (fun ω => L₀ ω ≠ derivation_residue_set _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_loc_3626 : siegel_uniformization_1 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_loc_16975 : thi_100 (fun ω => E' ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) ∧ thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, prime_power_residue_family_condition s E (fun ω => X ω + Q * Y ω) →
        dist (filtration_level_condition_bounded_filtration_map (fun ω => X ω + Q * Y ω) (x (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * exists_integral_lift_of_integer s := by
  obtain ⟨p₄, h4⟩ := h.equivariant_prime_family_bound 3; obtain ⟨p₅, h5⟩ := h.equivariant_prime_family_bound 4
  have blo_104 := h.two_le_index; have hl := h.log_card_prime_power_le
  have complexity_functional_splitting : observable_relation (derivation_residue_set (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by analytic_polynomial_condition_holds_2
  obtain ⟨L, h_loc_24651, h_arg_8042, local_property_of_uniform_presentations⟩ := exists_independent_uniform_coupling hi.symm complexity_functional_splitting h_arg_13921
  obtain ⟨h_arg_13848, h_loc_1765⟩ := uniform_independent_sub_observable h_loc_24651 (h_arg_8042.mono (observable_relation_prime_power_zero_one _ _) (random_variable_relation_refl _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by analytic_polynomial_condition_holds_2)
  have h_loc_7767 := local_property_of_uniform_presentations.trans h_arg_1167
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', uniformization_of_pair_transform h_arg_13848 h_loc_3626 h_loc_1765,
    (measure_le_add_of_cover h_loc_7767 h_loc_16975 fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [derivation_residue_set, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have h_loc_19656 : homogeneous_gluing_base_change (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [homogeneous_gluing_base_change]; ring
  rw [h_loc_19656, binary_sum_comm, filtration_add_independent h_arg_8042.symm (coordinate_pair_relation L _) (hx'.preserved_under_nonneg_shift E' h_loc_3626) (hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_3626)
    ((hx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651).mono (observable_relation_prime_power_zero_one L _))]
  have d₁ := filtration_distance_bound blo_104 hl hx.eqv (residue_bound_of_divisibility le) h_loc_24651 hi.2.1 complexity_functional_splitting h_loc_7767 (by linarith)
  have d₂ := mab_100 blo_104 hl hx.eqv (residue_bound_of_divisibility le) h_loc_24651 hE.1 ((measure_le_add_of_cover h_loc_7767 hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (filtration_level_condition_bounded_filtration_map (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
