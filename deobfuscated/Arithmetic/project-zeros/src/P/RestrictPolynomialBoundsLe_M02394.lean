module

public import P.WeightBoundOfPointwiseLe_M11702
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.GaloisFieldMeasureCondition_M09036
public import P.SkewPairingOfTendsto_M19991
public import P.UniformizationDistanceBound_M90437
public import P.BilinearFormLowerBound_M83736
public import P.ConePairingEq_M89077
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.MatrixFamilyPairingComm_M10674
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsUniformTraceBound_M17797

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem restrict_polynomial_bounds_le (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    restrict_polynomial_bounds E f A τ j ≤ f τ j := by
  unfold restrict_polynomial_bounds
  split_ifs <;> omega

theorem conditional_complexity_restrict_le (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)}
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.lie_word_functional_of_graph_condition (restrict_polynomial_bounds E f A) + E.lie_word_functional_of_graph_condition (transform_polynomial_list E f V) ≤ E.lie_word_functional_of_graph_condition f := by
  unfold BlowupSequenceOpenCover.lie_word_functional_of_graph_condition transform_polynomial_list restrict_polynomial_bounds
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · rw [Finset.mem_singleton] at h2
    exact absurd (h2.2 ▸ h1.2) hV
  all_goals omega

theorem relative_point_data_mono (E : BlowupSequenceOpenCover L) {m r r' q : ℕ} (hr : r' ≤ r) (h : E.RelativeDifferentialPointData m r q) : E.RelativeDifferentialPointData m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem coordinate_extension_of_uniformization (E : BlowupSequenceOpenCover L) {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension E.w.D q} (hX : siegel_uniformization_1 X) :
    E.coordinate_extension_condition (q := fun _ : Option Empty => q) (fun _ => X) := by
  let e : mem_of_coordinate_extension E.w.D q ≃ (Option Empty → mem_of_coordinate_extension E.w.D q) :=
    { toFun := fun x _ => x
      invFun := fun g => g none
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by
        cases i with
        | none => rfl
        | some x => exact x.elim }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hX e

theorem univ_option_empty : (Finset.univ : Finset (Option Empty)) = {none} := by
  ext i
  cases i with
  | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
  | some x => exact x.elim

theorem empty_family_different_bound (E : BlowupSequenceOpenCover L) (a : galois_weight_type L) (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) :
    E.residue_family_element (fun _ : Option Empty => a) (fun _ => q) (fun _ => X) = E.ℛ.pow_100 a q X := by
  unfold BlowupSequenceOpenCover.residue_family_element prime_power_fiber_scaling_finset_sum
  rw [univ_option_empty, Finset.toList_singleton]
  simp [MetricCone.box_zero_eq_top]

theorem different_bound_uniformization (E : BlowupSequenceOpenCover L) {m q : ℕ} [NeZero q] {a : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension E.w.D q} (h1 : 1 ≤ m)
    (hn : m ≤ E.sc.n) (ha : galois_weight_type.power_series_evaluation_condition E.g m a) (hq : SmallRangeSequence E.w E.sc m q) (hX : siegel_uniformization_1 X) :
    (E.ℛ.pow_100 a q X).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem projection_fixed_of_action_zero (E : BlowupSequenceOpenCover L) {y : E.w.W.M.F} (h : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : y.exists_maximal_ideal_of_valuation = y := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [h, neg_zero]
  exact Mri_100.scalar_action_zero y

open Classical in
theorem bounded_coordinate_family_estimate_1 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (v : PrimeSumParameters_1 L) (f : PolynomialListBounds L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v) →
      (∀ τ j μ, E.frame_vanishing_and_independence v τ j μ ≤ E.exists_multiple_of_eigenvalue_mem f τ j μ) → SmallRangeSequence E.w E.sc m q → E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f) q → siegel_uniformization_1 X →
      dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence v) q X) (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X) ≤
        (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, hc₁⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_matrix_bound hH 0 (2 * k + 6)
  refine ⟨max c₁ (2 * k + 8), ?_⟩
  intro E hE m q _ v f X h_loc_10182 h_loc_17113 hmn hf hon hle hadm h_le_8100 hX
  have h_loc_9427 : E.AffineRelationSystem c₁ := BlowupSequenceOpenCover.AffineRelationSystem.mono (le_max_left _ _) hE
  have hcR : 2 * k + 8 ≤ E.nat_matrix_to_real := le_trans (le_max_right _ _) hE.1
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ map_zeta_ratio (by omega : 2 * k + 8 ≠ 0))
      (le_trans (pow_le_pow_right₀ map_zeta_ratio (le_max_right c₁ (2 * k + 8))) hE.2.1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (E.Z ^ (k + 3))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
  have hx2 : x ^ 2 = (E.Z ^ (2 * k + 6))⁻¹ := by
    rw [hx, inv_pow, ← pow_mul]
    ring_nf
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.log_terms_le_fractional_powers.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 6 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
            (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff.le hZT _)
  have h_loc_14658 : ∀ a : galois_weight_type L, galois_weight_type.power_series_evaluation_condition E.g m a → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun a ha => ⟨h_loc_10182, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha⟩
  have h_loc_19433 : ∀ s, galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (restrict_galois_prime_data E v s)) := fun s => series_condition_restrict E hon s
  have h_loc_23406 : ∀ V, galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.transform_prime_data v V)) := by
    intro V
    rw [← restrict_singleton_1]
    exact series_condition_restrict E hon {V}
  have step : ∀ (s : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ s → ∀ Y : E.S.R.F,
      dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (restrict_galois_prime_data E v (insert V s))) q X) (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X ⊞₂ Y) ≤
        3 * x + dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (restrict_galois_prime_data E v s)) q X) Y := by
    intro s V hV Y
    have hab : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (restrict_galois_prime_data E v s) + E.frame_vanishing_and_independence (E.transform_prime_data v V)) := by
      rw [← galois_prime_data_add_bound E v hV]
      exact h_loc_19433 _
    rw [galois_prime_data_add_bound E v hV]
    set a := E.frame_vanishing_and_independence (restrict_galois_prime_data E v s) with h_arg_1638
    set b := E.frame_vanishing_and_independence (E.transform_prime_data v V) with h_arg_11181
    have hA : galois_weight_type.power_series_evaluation_condition E.g m a := h_loc_19433 s
    have hB : galois_weight_type.power_series_evaluation_condition E.g m b := h_loc_23406 V
    set distinguished_group_element := E.ℛ.pow_100 a q X with hya
    set yb := E.ℛ.pow_100 b q X with hyb
    have h1 : dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (a + b) q X)) (E.S.dist_le_of_rare_residue_error (distinguished_group_element ⊞₂ yb)) ≤ x := by
      refine le_trans (E.S.res.dist_residue_map_le_1 _ _) ?_
      refine le_trans (EquivariantArithmeticFamily.FinitePlaceMeasure_1.coordinate_extension_uniformization_2 E.ℛ hc1 (h_loc_14658 a hA) (h_loc_14658 b hB) (h_loc_14658 _ hab) hadm hX) ?_
      nlinarith
    have hca : distinguished_group_element.exists_maximal_ideal_of_valuation = distinguished_group_element := projection_fixed_of_action_zero E (different_bound_uniformization E h_loc_10182 hmn hA hadm hX)
    have hcb : yb.exists_maximal_ideal_of_valuation = yb := projection_fixed_of_action_zero E (different_bound_uniformization E h_loc_10182 hmn hB hadm hX)
    have h_loc_21365 : (E.S.res.map_105 distinguished_group_element).exists_maximal_ideal_of_valuation = E.S.res.map_105 distinguished_group_element := by rw [← E.S.res.map_residue_centered, hca]
    have h_loc_1621 : (E.S.res.map_105 yb).exists_maximal_ideal_of_valuation = E.S.res.map_105 yb := by rw [← E.S.res.map_residue_centered, hcb]
    have height_bound_scaled_monomial : dist (E.S.dist_le_of_rare_residue_error (distinguished_group_element ⊞₂ yb)) (E.S.dist_le_of_rare_residue_error distinguished_group_element ⊞₂ E.S.dist_le_of_rare_residue_error yb) ^ 2 ≤
        2 * (matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error distinguished_group_element) (E.S.dist_le_of_rare_residue_error yb) - matrix_family_bilinear_form distinguished_group_element yb) := by
      have h := ExtendedRiemannHypothesis_1.EquivariantResidueModel.lifted_pairing_bound E.S.res distinguished_group_element yb
      rw [h_loc_21365, h_loc_1621, hca, hcb] at h
      exact h
    have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form distinguished_group_element yb :=
      EquivariantArithmeticFamily.AdelicIntegration_5.galois_pair_comparison E.ℛ hc1 (h_loc_14658 a hA) (h_loc_14658 b hB) hadm hadm hX hX
    have h_le_3987 := conditional_complexity_restrict_le E f hV
    have h_loc_23581 : ((E.lie_word_functional_of_graph_condition (restrict_polynomial_bounds E f s) + E.lie_word_functional_of_graph_condition (transform_polynomial_list E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      have h3 := lifting_degree_decomposition E h_loc_17113 hf
      have h4 : ((E.lie_word_functional_of_graph_condition (restrict_polynomial_bounds E f s) + E.lie_word_functional_of_graph_condition (transform_polynomial_list E f V) : ℕ) : ℝ) ≤ (E.lie_word_functional_of_graph_condition f : ℝ) := by
        exact_mod_cast h_le_3987
      have h5 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
      linarith
    have module_condition_of_valuation_and_aut : E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition (restrict_polynomial_bounds E f s) + E.lie_word_functional_of_graph_condition (transform_polynomial_list E f V)) q := relative_point_data_mono E h_le_3987 h_le_8100
    have blo_104 := coordinate_extension_of_uniformization E hX
    have hpr : ∀ i : Option Empty,
        thi_100 (fun ω => E.exists_residue_specialization (E.lie_word_functional_of_graph_condition (restrict_polynomial_bounds E f s) + E.lie_word_functional_of_graph_condition (transform_polynomial_list E f V)) ((fun _ => X) i) ω ≠
          E.matrix_prime_power_coordinates 1 (E.lie_word_functional_of_graph_condition (restrict_polynomial_bounds E f s) + E.lie_word_functional_of_graph_condition (transform_polynomial_list E f V)) (q := fun _ => q) (fun _ => X) i ω) ≤
          E.sc.τ / 16 := by
      intro i
      rw [FiniteMeasureModels.measure_eq_zero_of_forall_not]
      · have := E.sc.tau_pos
        positivity
      · intro ω h
        apply h
        cases i with
        | none =>
          simp only [BlowupSequenceOpenCover.matrix_prime_power_coordinates, univ_option_empty, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
        | some x => exact x.elim
    have h_loc_869 : ∀ (i : Option Empty) τ j μ', (fun _ : Option Empty => b) i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem (transform_polynomial_list E f V) τ j μ' := by
      intro _ τ j μ'
      simp only [h_arg_11181]
      rw [← restrict_singleton_1]
      exact restricted_polynomial_bound E hle {V} τ j μ'
    have ho := hc₁ E h_loc_9427 (μ := Empty) m (restrict_polynomial_bounds E f s) (transform_polynomial_list E f V) (fun _ => a) (fun _ => b) 1
      (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) h_loc_10182 h_loc_17113 hmn
      (fun τ j => (restrict_polynomial_bounds_le E f s τ j).trans (hf τ j)) (fun τ j => (restrict_polynomial_bounds_le E f {V} τ j).trans (hf τ j))
      (restrict_polynomial_bounds_compatible E f f hV) h_loc_23581 (fun _ => ⟨h_loc_10182, hmn, h_loc_17113, hA, hadm⟩) (fun _ => ⟨h_loc_10182, hmn, h_loc_17113, hB, hadm⟩)
      (fun _ => restricted_polynomial_bound E hle s) h_loc_869 (fun _ => module_condition_of_valuation_and_aut) (fun _ => module_condition_of_valuation_and_aut) blo_104 blo_104 hpr
    rw [empty_family_different_bound, empty_family_different_bound, ← hx2] at ho
    have h2 : dist (E.S.dist_le_of_rare_residue_error (distinguished_group_element ⊞₂ yb)) (E.S.dist_le_of_rare_residue_error distinguished_group_element ⊞₂ E.S.dist_le_of_rare_residue_error yb) ≤ 2 * x := by
      have hd := dist_nonneg (x := E.S.dist_le_of_rare_residue_error (distinguished_group_element ⊞₂ yb)) (y := E.S.dist_le_of_rare_residue_error distinguished_group_element ⊞₂ E.S.dist_le_of_rare_residue_error yb)
      nlinarith
    have h3 : dist (E.S.dist_le_of_rare_residue_error distinguished_group_element ⊞₂ E.S.dist_le_of_rare_residue_error yb) (E.S.dist_le_of_rare_residue_error yb ⊞₂ Y) ≤ dist (E.S.dist_le_of_rare_residue_error distinguished_group_element) Y := by
      rw [MetricCone.binary_sum_comm (E.S.dist_le_of_rare_residue_error yb) Y]
      have h := MetricCone.dist_translate_scaled_sum (E.S.dist_le_of_rare_residue_error distinguished_group_element) (E.S.dist_le_of_rare_residue_error yb) Y (E.S.dist_le_of_rare_residue_error yb)
      rw [dist_self, add_zero] at h
      exact h
    have h4 := dist_triangle4 (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (a + b) q X)) (E.S.dist_le_of_rare_residue_error (distinguished_group_element ⊞₂ yb))
      (E.S.dist_le_of_rare_residue_error distinguished_group_element ⊞₂ E.S.dist_le_of_rare_residue_error yb) (E.S.dist_le_of_rare_residue_error yb ⊞₂ Y)
    show dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (a + b) q X)) (E.S.dist_le_of_rare_residue_error yb ⊞₂ Y) ≤ 3 * x + dist (E.S.dist_le_of_rare_residue_error distinguished_group_element) Y
    linarith
  have key : ∀ l : List ((L ≃ₐ[ℚ] L) × ℕ), l.Nodup →
      dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (restrict_galois_prime_data E v l.toFinset)) q X)
          ((l.map fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X).foldr (· ⊞₂ ·) 0) ≤
        l.length * (3 * x) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h0 : E.frame_vanishing_and_independence (restrict_galois_prime_data E v (([] : List ((L ≃ₐ[ℚ] L) × ℕ)).toFinset)) = 0 := by
        funext τ j μ
        simp [BlowupSequenceOpenCover.frame_vanishing_and_independence, restrict_galois_prime_data]
      rw [h0]
      show dist (E.S.res.map_105 (E.ℛ.pow_100 0 q X)) 0 ≤ _
      rw [E.ℛ.zero q X]
      have h := (E.S.res.residue_map_preserves_invariants 0).2
      unfold MetricCone.isi_100 at h
      rw [h]
      simp
    | cons V t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      have hV : V ∉ t.toFinset := by simpa using hl.1
      have hs := step t.toFinset V hV ((t.map fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X).foldr (· ⊞₂ ·) 0)
      have hi := ih hl.2
      simp only [List.toFinset_cons, List.map_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key E.configuration_weight_sum.toList E.configuration_weight_sum.nodup_toList
  rw [Finset.toList_toFinset, frame_data_eq_vanishing, Finset.length_toList] at hfin
  have hcard := configuration_card_le_sq E
  have h_loc_13710 : dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence v) q X) (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X) ≤
      E.Z ^ 2 * (3 * x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine le_trans h_loc_13710 ?_
  have h_lt_1098 : 0 < E.Z ^ k := by positivity
  have heq : E.Z ^ 2 * (3 * x) = 3 / E.Z * (E.Z ^ k)⁻¹ := by
    rw [hx, pow_add]
    field_simp
  rw [heq]
  have h_le_6586 : 3 / E.Z ≤ 1 := by
    rw [div_le_one h_diff]
    linarith [E.number_field_measure_eq]
  calc 3 / E.Z * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_le_6586 (by positivity)
    _ = (E.Z ^ k)⁻¹ := one_mul _

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10

end

